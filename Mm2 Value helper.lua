if _G.MM2ValuesCleanup then
	pcall(_G.MM2ValuesCleanup)
end

local alive = true
local enabled = true

local Players = game:GetService("Players")
local HttpService = game:GetService("HttpService")
local ReplicatedStorage = game:GetService("ReplicatedStorage")

local LocalPlayer = Players.LocalPlayer
if not LocalPlayer then
	Players:GetPropertyChangedSignal("LocalPlayer"):Wait()
	LocalPlayer = Players.LocalPlayer
end

-- ============================================================
-- Multi-URL value sources (fallback chain)
-- ============================================================
local RAW_JSON_URLS = {
	"https://raw.githubusercontent.com/Namedadude/Supreme-Values-MM2-Scraper/refs/heads/main/scraper/values.json",
	"https://cdn.jsdelivr.net/gh/Namedadude/Supreme-Values-MM2-Scraper@main/scraper/values.json",
	"https://raw.githack.com/Namedadude/Supreme-Values-MM2-Scraper/main/scraper/values.json",
}

local WHITE = Color3.fromRGB(255, 255, 255)
local BLACK = Color3.fromRGB(0, 0, 0)
local COLOR_WIN = Color3.fromRGB(85, 255, 127)
local COLOR_FAIR = Color3.fromRGB(255, 225, 85)
local COLOR_LOSE = Color3.fromRGB(255, 85, 85)

local HIGH_TIER_RARITIES = {
	godly = true,
	ancient = true,
	chroma = true,
	vintage = true,
	unique = true,
	corrupt = true
}

local UNTRADABLE_TYPES = {
	emote = true,
	effect = true,
	perk = true,
	untradable = true,
	power = true,
	ability = true,
	skill = true,
	radio = true,
	toy = true,
	toys = true,
	mysterybox = true,
	itembundle = true
}

local DatabaseExact = {}
local DatabaseByName = {}
local DatabaseSingle = {}
local valueSource = "none"
local valueVersion = 0

local Sync = nil
local syncAssetIndex = {}
local syncNameIndex = {}
local syncIdIndex = {}
local syncKeyIndex = {}
local syncSortedIds = {}
local indexBuilt = false

local detailsCache = {}
local valueCache = {}
local slotMetaCache = setmetatable({}, { __mode = "k" })
local slotSigCache = setmetatable({}, { __mode = "k" })
local createdLabels = {}
local titleState = {
	yourBase = nil,
	yourTitle = nil,
	theirBase = nil,
	theirTitle = nil
}

local lastTradeState = {
	active = false,
	yourValue = 0,
	theirValue = 0,
	diff = 0,
	gainValue = 0,
	plusValue = 0,
	ratio = 0,
	verdict = "WAITING",
	isWin = false,
	isFair = false,
	isLose = false,
	isHighTier = false,
	otherPlayer = nil,
	yourCount = 0,
	theirCount = 0,
	yourItems = {},
	theirItems = {}
}
local tradeListeners = {}

local function fireTradeListeners(state)
	for i = #tradeListeners, 1, -1 do
		local fn = tradeListeners[i]
		if type(fn) == "function" then
			pcall(fn, state)
		end
	end
end

local function cleanString(s)
	if not s then return "" end
	s = tostring(s):lower()
	s = s:gsub("[\194\160\226\128\139\239\187\191]", " ")
	s = s:gsub("^%s+", ""):gsub("%s+$", "")
	s = s:gsub("[\226\128\153\226\128\152`]", "'")
	s = s:gsub("’", "'"):gsub("`", "'")
	s = s:gsub("%s*%b()", ""):gsub("%s*%b[]", "")
	s = s:gsub("%s*[xX]%s*%d+%s*$", "")
	s = s:gsub("^%s*%d+%s*[xX]%s+", "")
	s = s:gsub("%s+knife$", ""):gsub("%s+gun$", ""):gsub("%s+pistol$", ""):gsub("%s+revolver$", ""):gsub("%s+pet$", "")
	s = s:gsub("^%s+", ""):gsub("%s+$", "")
	s = s:gsub("(%a)%s+(%d+)", "%1%2")
	s = s:gsub("%-", "")
	return s
end

local function addNameVariant(map, key, entry)
	if key == "" then return end
	local bucket = map[key]
	if not bucket then
		bucket = {}
		map[key] = bucket
	end
	bucket[#bucket + 1] = entry
end

local function getWordVariations(base)
	local vars = { base }
	local no_space = base:gsub("%s+", "")
	if no_space ~= base then
		vars[#vars + 1] = no_space
	end

	local len = #base
	if base:match("ies$") and len > 3 then
		vars[#vars + 1] = base:sub(1, -4) .. "y"
	elseif base:match("y$") and len > 1 then
		vars[#vars + 1] = base:sub(1, -2) .. "ies"
	end

	if base:match("ves$") and len > 3 then
		vars[#vars + 1] = base:sub(1, -4) .. "f"
		vars[#vars + 1] = base:sub(1, -4) .. "fe"
	elseif base:match("fe$") and len > 2 then
		vars[#vars + 1] = base:sub(1, -3) .. "ves"
	elseif base:match("f$") and len > 1 then
		vars[#vars + 1] = base:sub(1, -2) .. "ves"
	end

	if base:match("es$") and len > 2 then
		vars[#vars + 1] = base:sub(1, -3)
		vars[#vars + 1] = base:sub(1, -2)
	elseif base:match("[cs]h$") or base:match("[xsz]$") then
		vars[#vars + 1] = base .. "es"
	end

	if base:match("s$") and not base:match("ss$") and len > 1 then
		vars[#vars + 1] = base:sub(1, -2)
	elseif not base:match("s$") then
		vars[#vars + 1] = base .. "s"
	end

	local res = {}
	local seen = {}
	for _, v in ipairs(vars) do
		if v ~= "" and not seen[v] then
			seen[v] = true
			res[#res + 1] = v
		end
	end
	return res
end

-- ============================================================
-- HTTP GET with retry (uses request/HttpGet/HttpAsync fallbacks)
-- ============================================================
local function httpGetOnce(url)
	local fn = (syn and syn.request) or (http and http.request) or http_request or request or (fluxus and fluxus.request)
	if fn then
		local ok, res = pcall(fn, { Url = url, Method = "GET" })
		if ok and res then
			if type(res) == "table" then
				local body = res.Body or res.body
				if type(body) == "string" and #body > 10 then
					return body
				end
			elseif type(res) == "string" and #res > 10 then
				return res
			end
		end
	end
	local ok2, res2 = pcall(function() return game:HttpGet(url) end)
	if ok2 and type(res2) == "string" and #res2 > 10 then
		return res2
	end
	local ok3, res3 = pcall(function() return game:HttpGetAsync(url) end)
	if ok3 and type(res3) == "string" and #res3 > 10 then
		return res3
	end
	return nil
end

local function httpGet(url, maxAttempts)
	maxAttempts = maxAttempts or 2
	for attempt = 1, maxAttempts do
		local body = httpGetOnce(url)
		if body then return body end
		if attempt < maxAttempts then
			task.wait(0.35 * attempt)
		end
	end
	return nil
end

local function withCacheBust(url)
	if not url then return url end
	local sep = url:find("?") and "&" or "?"
	return url .. sep .. "nocache=" .. tostring(math.random(1, 1000000)) .. "_" .. tostring(os.time())
end

-- ============================================================
-- Numeric value parsing (handles k/m/b/t, commas, $)
-- ============================================================
local function parseNumericValue(info, valStr)
	if type(info) == "table" and info.numericValue ~= nil then
		local n = tonumber(info.numericValue)
		if n then return n end
	end
	local lower = tostring(valStr or ""):lower()
	if lower == "" or lower == "n/a" or lower:match("^x") or lower:match("^t1") then
		return 0
	end
	local stripped = lower:gsub(",", ""):gsub("%$", ""):gsub("%s+", "")
	local mult = 1
	if stripped:match("k$") then
		mult = 1000
		stripped = stripped:sub(1, -2)
	elseif stripped:match("m$") then
		mult = 1000000
		stripped = stripped:sub(1, -2)
	elseif stripped:match("b$") then
		mult = 1000000000
		stripped = stripped:sub(1, -2)
	elseif stripped:match("t$") then
		mult = 1000000000000
		stripped = stripped:sub(1, -2)
	end
	local num = tonumber(stripped)
	return num and (num * mult) or 0
end

-- ============================================================
-- Live value loading (multi-URL + retry)
-- ============================================================
local function loadLiveValues()
	local body
	local lastErr = "no response"
	for _, baseUrl in ipairs(RAW_JSON_URLS) do
		local got = httpGet(withCacheBust(baseUrl), 2)
		if got then
			body = got
			break
		end
		lastErr = "no response from " .. baseUrl
	end

	if not body then
		valueSource = "failed (" .. lastErr .. ")"
		return false
	end

	local ok, data = pcall(function()
		return HttpService:JSONDecode(body)
	end)
	if not ok or type(data) ~= "table" then
		valueSource = "failed (bad json)"
		return false
	end

	local items = data.items or data
	if type(items) ~= "table" then
		valueSource = "failed (no items)"
		return false
	end

	DatabaseExact = {}
	DatabaseByName = {}
	DatabaseSingle = {}
	detailsCache = {}
	valueCache = {}
	slotSigCache = setmetatable({}, { __mode = "k" })

	local count = 0
	for key, info in pairs(items) do
		if type(info) == "table" then
			local valStr = tostring(info.value or "N/A")
			local num = parseNumericValue(info, valStr)
			local keyLower = tostring(key):lower():gsub("’", "'")
			local rarityLower = info.rarity and tostring(info.rarity):lower() or "unknown"
			local entry = {
				key = keyLower,
				name = info.name or tostring(key),
				value = valStr,
				val = num,
				stability = info.stability,
				demand = info.demand,
				type = info.type and tostring(info.type):lower() or "unknown",
				rarity = rarityLower,
				year = info.year and tonumber(info.year) or nil,
				tier = info.tier,
				isChroma = (info.isChroma == true) or (rarityLower == "chroma") or keyLower:find("^chroma") ~= nil
			}

			DatabaseExact[keyLower] = entry

			local base = cleanString(entry.name)
			if base ~= "" then
				if entry.year then
					local yrStr = tostring(entry.year)
					DatabaseExact[base .. yrStr] = entry
					DatabaseExact[base .. " " .. yrStr] = entry
					DatabaseExact[base .. " (" .. yrStr .. ")"] = entry
				end
				addNameVariant(DatabaseByName, base, entry)
				for _, var in ipairs(getWordVariations(base)) do
					if var ~= base then
						addNameVariant(DatabaseByName, var, entry)
					end
				end
			end

			local rawNameClean = cleanString(info.name)
			if rawNameClean ~= "" and rawNameClean ~= base then
				addNameVariant(DatabaseByName, rawNameClean, entry)
				for _, var in ipairs(getWordVariations(rawNameClean)) do
					if var ~= rawNameClean then
						addNameVariant(DatabaseByName, var, entry)
					end
				end
			end

			count = count + 1
		end
	end

	for base, list in pairs(DatabaseByName) do
		if #list == 1 then
			DatabaseSingle[base] = list[1]
		end
	end

	if count < 1 then
		valueSource = "failed (empty db)"
		return false
	end

	valueVersion = valueVersion + 1
	valueSource = "live (" .. tostring(count) .. ")"
	return true
end

local initialLoadOk = loadLiveValues()

-- Background retry loop if initial fetch failed
task.spawn(function()
	local attempts = 0
	while alive and not initialLoadOk and attempts < 10 do
		attempts = attempts + 1
		task.wait(3 + attempts * 2)
		if not alive then break end
		if loadLiveValues() then
			initialLoadOk = true
			break
		end
	end
end)

local function extractAssetId(img)
	if type(img) ~= "string" or img == "" then return nil end
	local id = img:lower():match("[?&]assetid=(%d+)")
		or img:lower():match("[?&]id=(%d+)")
		or img:lower():match("rbxassetid://(%d+)")
		or img:lower():match("id=(%d+)")
		or img:lower():match("(%d+)")
	return id and tonumber(id) or nil
end

local function indexSyncItem(itemData, itemKey, bagName)
	if type(itemData) ~= "table" then return end
	itemData.BagName = bagName
	itemData.SyncKey = itemKey

	local numId = extractAssetId(itemData.Image)
	if numId then
		syncAssetIndex[numId] = itemData
		syncSortedIds[#syncSortedIds + 1] = numId
	end

	local cId = itemData.ItemID or itemData.id or itemKey
	if cId then
		syncIdIndex[tostring(cId):lower()] = itemData
		local parsedId = tonumber(cId)
		if parsedId then
			syncAssetIndex[parsedId] = itemData
		end
	end

	local cName = itemData.ItemName or itemData.Name or itemData.DisplayName or itemKey
	if cName then
		local clean = cleanString(tostring(cName))
		if clean ~= "" then
			syncNameIndex[clean] = itemData
		end
	end

	if itemKey then
		syncKeyIndex[tostring(itemKey):lower()] = itemData
	end
end

local function buildSyncAssetIndex()
	if not Sync then return end
	syncAssetIndex = {}
	syncNameIndex = {}
	syncIdIndex = {}
	syncKeyIndex = {}
	syncSortedIds = {}

	for bagName, bag in pairs(Sync) do
		if type(bag) == "table" then
			local isSubTableOfItems = false
			for k, v in pairs(bag) do
				if type(v) == "table" then
					isSubTableOfItems = true
					indexSyncItem(v, k, tostring(bagName))
				end
			end
			if not isSubTableOfItems and (bag.Image or bag.ItemID or bag.ItemName) then
				indexSyncItem(bag, bagName, "Items")
			end
		end
	end
	table.sort(syncSortedIds)
	indexBuilt = true
	detailsCache = {}
	valueCache = {}
	slotSigCache = setmetatable({}, { __mode = "k" })
end

-- Sync module load with retry
task.spawn(function()
	local attempts = 0
	while alive and not Sync and attempts < 30 do
		attempts = attempts + 1
		local ok, mod = pcall(function()
			local root = ReplicatedStorage:FindFirstChild("ReplicatedStorage") or ReplicatedStorage
			local db = root:FindFirstChild("Database") or root:WaitForChild("Database", 5)
			local syncMod = db and (db:FindFirstChild("Sync") or db:WaitForChild("Sync", 5))
			if not syncMod then
				for _, d in ipairs(ReplicatedStorage:GetDescendants()) do
					if d:IsA("ModuleScript") and d.Name == "Sync" then
						syncMod = d
						break
					end
				end
			end
			if not syncMod then return nil end
			return require(syncMod)
		end)
		if ok and mod then
			Sync = mod
			pcall(buildSyncAssetIndex)
			break
		end
		task.wait(2)
	end
end)

local function getSlotMeta(slot)
	if not slot then return nil end
	local cached = slotMetaCache[slot]
	if cached then return cached end

	local itemId = slot:GetAttribute("ItemID") or slot:GetAttribute("ID") or slot:GetAttribute("ItemId")
	if not itemId then
		for _, name in ipairs({ "ItemID", "ID", "ItemId", "WeaponID" }) do
			local v = slot:FindFirstChild(name, true)
			if v and v:IsA("ValueBase") then
				itemId = tostring(v.Value)
				break
			end
		end
	end
	if not itemId then
		local sName = slot.Name
		local sLower = sName:lower()
		if sLower ~= "item" and sLower ~= "newitem" and sLower ~= "container" and sLower ~= "slot" and sLower ~= "template" and sLower ~= "gun" and sLower ~= "knife" and not sName:match("^%d+$") then
			itemId = sName
		end
	end

	local icon = slot:FindFirstChild("Icon", true) or slot:FindFirstChild("ItemIcon", true)
	local amountLabel = nil
	for _, d in ipairs(slot:GetDescendants()) do
		local dName = d.Name:lower()
		if (dName == "amount" or dName == "quantity" or dName == "count" or dName == "stack") and (d:IsA("TextLabel") or d:IsA("TextButton") or d:IsA("TextBox")) then
			amountLabel = d
			break
		end
	end

	local meta = {
		itemId = itemId and tostring(itemId) or nil,
		icon = (icon and icon:IsA("ImageLabel")) and icon or nil,
		amountLabel = amountLabel
	}
	slotMetaCache[slot] = meta
	return meta
end

local function findItemId(slot)
	local meta = getSlotMeta(slot)
	return meta and meta.itemId or nil
end

local function findItemIdByIcon(slot)
	local meta = getSlotMeta(slot)
	if not meta or not meta.icon then return nil end
	return extractAssetId(meta.icon.Image)
end

local function findNearbyAssetMatch(assetId, cleanDisp)
	if not assetId or #syncSortedIds == 0 then return nil end
	local lo, hi = 1, #syncSortedIds
	local startIdx = 1
	while lo <= hi do
		local mid = math.floor((lo + hi) * 0.5)
		if syncSortedIds[mid] < assetId - 15 then
			lo = mid + 1
		else
			startIdx = mid
			hi = mid - 1
		end
	end
	for i = startIdx, #syncSortedIds do
		local id = syncSortedIds[i]
		if id > assetId + 15 then break end
		local candidate = syncAssetIndex[id]
		if candidate then
			local cName = candidate.ItemName or candidate.Name or candidate.DisplayName or candidate.SyncKey
			if cName and cleanString(cName) == cleanDisp then
				return candidate
			end
		end
	end
	return nil
end

local function getItemDetails(slot, displayName)
	if not indexBuilt and Sync then
		pcall(buildSyncAssetIndex)
	end

	local assetId = findItemIdByIcon(slot)
	local slotPath = slot and ((slot.Parent and slot.Parent.Name .. "/" .. slot.Name) or slot.Name) or ""
	local dKey = tostring(assetId or "nil") .. "_" .. tostring(displayName or "") .. "_" .. slotPath
	local cached = detailsCache[dKey]
	if cached and (cached.fromSync or not Sync) then
		return cached.englishName, cached.rarity, cached.itemType, cached.isChroma, cached.year
	end

	local itemId = findItemId(slot)
	local data = nil

	if assetId and syncAssetIndex[assetId] then
		data = syncAssetIndex[assetId]
	end

	if not data and itemId then
		local idLower = tostring(itemId):lower()
		data = syncIdIndex[idLower] or syncKeyIndex[idLower] or syncNameIndex[idLower]
	end

	if not data and displayName then
		local cleanDisp = cleanString(displayName)
		if cleanDisp ~= "" then
			data = syncNameIndex[cleanDisp] or syncKeyIndex[cleanDisp]
		end
	end

	if not data and assetId and Sync and displayName then
		local cleanDisp = cleanString(displayName)
		if cleanDisp ~= "" then
			data = findNearbyAssetMatch(assetId, cleanDisp)
		end
	end

	local englishName, rarity, itemType, year = nil, nil, nil, nil
	local isChroma = false

	if data then
		englishName = data.ItemName or data.Name or data.DisplayName or data.SyncKey
		rarity = data.Rarity

		local rawType = tostring(data.ItemType or data.Type or ""):lower()
		if rawType == "weapon skin" or rawType == "weapon" then
			itemType = "weapon skin"
		elseif rawType == "misc" then
			itemType = "misc"
		elseif UNTRADABLE_TYPES[rawType] or rawType:find("emote") or rawType:find("toy") or rawType:find("radio") or rawType:find("effect") or rawType:find("perk") or rawType:find("power") or rawType:find("ability") or rawType:find("bundle") or rawType:find("box") then
			itemType = "untradable"
		elseif rawType ~= "" then
			itemType = rawType
		end

		local bag = data.BagName
		if bag then
			local bLower = bag:lower()
			if bLower:find("pet") or bLower == "walking" or bLower:find("egg") then
				itemType = "pet"
			elseif bLower:find("emote") or bLower:find("toy") or bLower:find("effect") or bLower:find("power") or bLower:find("ability") or bLower:find("perk") or bLower:find("skill") or bLower:find("radio") or bLower:find("box") or bLower:find("bundle") or bLower:find("material") or bLower:find("currenc") or bLower:find("recipe") or bLower:find("badge") or bLower:find("nametag") then
				if itemType ~= "misc" then
					itemType = "untradable"
				end
			elseif bLower:find("knife") or bLower:find("knives") then
				itemType = "knife"
			elseif bLower:find("gun") or bLower:find("guns") then
				itemType = "gun"
			end
		end

		local dataId = tostring(data.ItemID or data.id or data.SyncKey or ""):lower()
		if itemType ~= "untradable" and itemType ~= "misc" then
			if dataId:find("_gun") or dataId:find("_g$") or dataId:find("gun") then
				itemType = "gun"
			elseif dataId:find("_knife") or dataId:find("_k$") or dataId:find("knife") then
				itemType = "knife"
			end
		end

		local extractedYear = data.Year
		if not extractedYear then
			for _, keyName in ipairs({ "Event", "Season", "ItemID", "id", "ItemName", "Name", "DisplayName", "SyncKey" }) do
				local val = data[keyName]
				if val then
					local y = tostring(val):match("(20%d%d)")
					if y then
						extractedYear = tonumber(y)
						break
					end
				end
			end
		end
		year = extractedYear

		if dataId:find("chroma") and not dataId:find("chromatic") then
			isChroma = true
		end
	end

	if not englishName then
		englishName = displayName
	end

	if (not itemType or itemType == "weapon skin" or itemType == "weapon" or itemType == "unknown") and itemId then
		local idLower = tostring(itemId):lower()
		if idLower:find("_gun") or idLower:find("_g$") or idLower:find("gun") then
			itemType = "gun"
		elseif idLower:find("_knife") or idLower:find("_k$") or idLower:find("knife") then
			itemType = "knife"
		end
	end

	if slot then
		local current = slot
		local depth = 0
		local ancestorType = nil
		while current and current ~= game and depth < 15 do
			depth = depth + 1
			local name = current.Name:lower()
			if name:find("emote") or name:find("toy") or name:find("radio") or name:find("effect") or name:find("perk") or name:find("power") or name:find("ability") then
				ancestorType = "untradable"
				break
			elseif name:find("pet") then
				ancestorType = "pet"
				break
			elseif name == "gun" or name == "guns" or name == "items2" or name == "inventory2" then
				if not ancestorType then ancestorType = "gun" end
			elseif name == "knife" or name == "knives" then
				if not ancestorType then ancestorType = "knife" end
			elseif name == "weapons" then
				if not ancestorType then ancestorType = "weapon skin" end
			end
			current = current.Parent
		end

		if ancestorType == "untradable" then
			itemType = "untradable"
		elseif ancestorType and (not itemType or itemType == "weapon skin" or itemType == "weapon" or itemType == "unknown") then
			itemType = ancestorType
		end
	end

	if (not itemType or itemType == "weapon skin" or itemType == "weapon" or itemType == "unknown") and englishName then
		local lowerName = englishName:lower()
		if lowerName:find("%(gun%)") or lowerName:find("%s+gun$") or lowerName:find("pistol") or lowerName:find("revolver") or lowerName:find("luger") or lowerName:find("blaster") then
			itemType = "gun"
		elseif lowerName:find("%(knife%)") or lowerName:find("%s+knife$") or lowerName:find("scythe") or lowerName:find("blade") or lowerName:find("dagger") or lowerName:find("axe") or lowerName:find("sword") then
			itemType = "knife"
		elseif lowerName:find("pet") then
			itemType = "pet"
		end
	end

	if (not rarity or rarity == "" or rarity == "unknown") and slot then
		local slotRarity = slot:GetAttribute("Rarity") or slot:FindFirstChild("Rarity", true)
		if slotRarity then
			if typeof(slotRarity) == "Instance" and slotRarity:IsA("ValueBase") then
				rarity = tostring(slotRarity.Value):lower()
			else
				rarity = tostring(slotRarity):lower()
			end
		end
	end

	if itemType == "weapon skin" or itemType == "weapon" then
		itemType = "unknown"
	end

	if slot then
		local function checkChromaTag(p)
			if not p then return false end
			for _, c in ipairs(p:GetChildren()) do
				if c:IsA("GuiObject") and c.Visible then
					local cName = c.Name:lower()
					if cName:find("chroma") or cName:find("хрома") then return true end
					if c:IsA("TextLabel") and (c.Text:lower():find("chroma") or c.Text:lower():find("хрома")) then return true end
				end
			end
			return false
		end
		local tagsFrame = slot:FindFirstChild("Tags", true)
		if checkChromaTag(tagsFrame) or checkChromaTag(slot:FindFirstChild("Container")) or checkChromaTag(slot) then
			isChroma = true
		end
	end

	local dispLower = displayName and tostring(displayName):lower() or ""
	if dispLower:find("chroma") or dispLower:find("хрома") then
		isChroma = true
	end

	if englishName then englishName = tostring(englishName) end
	if rarity then rarity = tostring(rarity):lower() end
	if isChroma and englishName and not englishName:lower():find("^chroma") then
		englishName = "Chroma " .. englishName
	end

	if englishName and cleanString(englishName) == "scratch" then
		local idStr = itemId and tostring(itemId):lower() or ""
		local slotName = slot and slot.Name:lower() or ""
		if idStr:find("blue") or slotName:find("blue") then
			englishName = "Blue Scratch"
		elseif idStr:find("red") or slotName:find("red") then
			englishName = "Red Scratch"
		end
	end

	detailsCache[dKey] = {
		englishName = englishName,
		rarity = rarity,
		itemType = itemType,
		isChroma = isChroma,
		year = year,
		fromSync = (Sync ~= nil)
	}

	return englishName, rarity, itemType, isChroma, year
end

local function isWeaponPetConflict(itemType, matchType)
	return itemType and (itemType == "knife" or itemType == "gun") and matchType == "pet"
end

local function filterPool(pool, predicate)
	local out = {}
	for _, item in ipairs(pool) do
		if predicate(item) then
			out[#out + 1] = item
		end
	end
	return #out > 0 and out or pool
end

local function smartMatchDatabase(englishName, itemType, rarity, year, isChroma)
	if not englishName or englishName == "" then return nil end

	local cleanName = tostring(englishName):lower():gsub("’", "'"):gsub("^%s+", ""):gsub("%s+$", "")

	local exact = DatabaseExact[cleanName]
	if exact and not isWeaponPetConflict(itemType, exact.type) then
		return exact
	end

	local base = cleanString(cleanName)
	if base == "" then return nil end

	exact = DatabaseExact[base]
	if exact and not isWeaponPetConflict(itemType, exact.type) then
		return exact
	end

	if year then
		exact = DatabaseExact[base .. tostring(year)]
		if exact and not isWeaponPetConflict(itemType, exact.type) then
			return exact
		end
	end

	local single = DatabaseSingle[base]
	if single and not isWeaponPetConflict(itemType, single.type) then
		if not isChroma or single.isChroma then
			return single
		end
	end

	local candidates = DatabaseByName[base]
	if not candidates or #candidates == 0 then
		for _, var in ipairs(getWordVariations(base)) do
			if DatabaseByName[var] and #DatabaseByName[var] > 0 then
				candidates = DatabaseByName[var]
				break
			end
		end
	end

	if candidates and #candidates > 0 then
		if #candidates == 1 then
			return candidates[1]
		end

		local pool = candidates

		if isChroma then
			pool = filterPool(pool, function(c)
				return c.isChroma or c.rarity == "chroma" or c.key:find("^chroma") ~= nil
			end)
		else
			pool = filterPool(pool, function(c)
				return not c.isChroma and c.rarity ~= "chroma" and not c.key:find("^chroma")
			end)
		end
		if #pool == 1 then return pool[1] end

		if year then
			local yr = tonumber(year)
			if yr then
				pool = filterPool(pool, function(c) return c.year == yr end)
				if #pool == 1 then return pool[1] end
			end
		end

		if rarity and rarity ~= "" and rarity ~= "unknown" then
			local rLower = tostring(rarity):lower()
			pool = filterPool(pool, function(c) return c.rarity == rLower end)
			if #pool == 1 then return pool[1] end
		end

		if itemType and itemType ~= "" and itemType ~= "unknown" and itemType ~= "weapon" and itemType ~= "weapon skin" then
			local tLower = tostring(itemType):lower()
			local exactTypePool = {}
			local unknownTypePool = {}
			for _, c in ipairs(pool) do
				if c.type == tLower then
					exactTypePool[#exactTypePool + 1] = c
				elseif c.type == "unknown" then
					unknownTypePool[#unknownTypePool + 1] = c
				end
			end
			if #exactTypePool > 0 then
				pool = exactTypePool
			elseif #unknownTypePool > 0 then
				pool = unknownTypePool
			end
			if #pool == 1 then return pool[1] end
		end

		local noTrophies = {}
		for _, c in ipairs(pool) do
			if (c.val or 0) < 100000 then
				noTrophies[#noTrophies + 1] = c
			end
		end
		if #noTrophies > 0 and #noTrophies < #pool then
			pool = noTrophies
		end

		return pool[1]
	end

	local types = {}
	if itemType and itemType ~= "unknown" and itemType ~= "weapon skin" and itemType ~= "weapon" then
		types[1] = itemType
	else
		types[1] = "knife"
		types[2] = "gun"
	end

	local baseVars = getWordVariations(base)
	for _, b in ipairs(baseVars) do
		for _, t in ipairs(types) do
			if year and rarity then
				local k = b .. " (" .. t .. ") (" .. rarity .. ") (" .. tostring(year) .. ")"
				if DatabaseExact[k] then return DatabaseExact[k] end
			end
			if rarity then
				local k = b .. " (" .. t .. ") (" .. rarity .. ")"
				if DatabaseExact[k] then return DatabaseExact[k] end
			end
			if year then
				local k = b .. " (" .. t .. ") (" .. tostring(year) .. ")"
				if DatabaseExact[k] then return DatabaseExact[k] end
			end
			local k = b .. " (" .. t .. ")"
			if DatabaseExact[k] then return DatabaseExact[k] end
		end

		if year and rarity then
			local k = b .. " (" .. rarity .. ") (" .. tostring(year) .. ")"
			if DatabaseExact[k] then return DatabaseExact[k] end
		end
		if rarity then
			local k = b .. " (" .. rarity .. ")"
			if DatabaseExact[k] then return DatabaseExact[k] end
		end
		if year then
			local k = b .. " (" .. tostring(year) .. ")"
			if DatabaseExact[k] then return DatabaseExact[k] end
		end
	end

	return nil
end

local function lookupDisplayAndNumericValue(displayName, slot)
	local assetId = findItemIdByIcon(slot)
	local slotPath = slot and ((slot.Parent and slot.Parent.Name .. "/" .. slot.Name) or slot.Name) or ""
	local cacheKey = tostring(displayName) .. "_" .. tostring(assetId or "nil") .. "_" .. slotPath
	local cached = valueCache[cacheKey]
	if cached and (cached.fromSync or not Sync) and cached.version == valueVersion then
		return cached.disp, cached.val, cached.stability, cached.tier, cached.rarity, cached.resolvedName, cached.demand
	end

	local englishName, rarity, itemType, isChroma, year = getItemDetails(slot, displayName)
	if isChroma then
		rarity = "chroma"
	end

	if not englishName or englishName == "" then
		if Sync ~= nil and assetId ~= nil then
			valueCache[cacheKey] = { disp = "N/A", val = 0, stability = "N/A", tier = nil, rarity = rarity or "unknown", resolvedName = displayName, demand = nil, fromSync = true, version = valueVersion }
		end
		return "N/A", 0, "N/A", nil, rarity or "unknown", displayName, nil
	end

	if itemType and UNTRADABLE_TYPES[itemType] then
		valueCache[cacheKey] = { disp = nil, val = 0, stability = nil, tier = nil, rarity = rarity or "unknown", resolvedName = englishName, demand = nil, fromSync = (Sync ~= nil), version = valueVersion }
		return nil, 0, nil, nil, rarity or "unknown", englishName, nil
	end

	local match = smartMatchDatabase(englishName, itemType, rarity, year, isChroma)
	if match then
		local resolvedRarity = (match.rarity and match.rarity ~= "unknown" and match.rarity ~= "") and match.rarity or (rarity or "unknown")
		local resolvedName = match.name or englishName
		valueCache[cacheKey] = {
			disp = match.value,
			val = match.val or 0,
			stability = match.stability,
			tier = match.tier,
			rarity = resolvedRarity,
			resolvedName = resolvedName,
			demand = match.demand,
			fromSync = (Sync ~= nil),
			version = valueVersion
		}
		return match.value, match.val or 0, match.stability, match.tier, resolvedRarity, resolvedName, match.demand
	end

	if Sync ~= nil and assetId ~= nil then
		valueCache[cacheKey] = { disp = "N/A", val = 0, stability = "N/A", tier = nil, rarity = rarity or "unknown", resolvedName = englishName, demand = nil, fromSync = true, version = valueVersion }
	end
	return "N/A", 0, "N/A", nil, rarity or "unknown", englishName, nil
end

local function fmt(v)
	if not v or v == 0 then return "0" end
	local sign = v < 0 and "-" or ""
	v = math.abs(v)
	if v < 1 and v > 0 then
		local s = string.format("%.4f", v):gsub("0+$", ""):gsub("%.$", "")
		return sign .. s
	end
	local formatted = tostring(math.floor(v + 0.5))
	local k
	while true do
		formatted, k = formatted:gsub("^(-?%d+)(%d%d%d)", "%1,%2")
		if k == 0 then break end
	end
	return sign .. formatted
end

local function shortenTierText(s)
	if not s then return "" end
	s = tostring(s)
	s = s:gsub("[Uu]ncommons?", "unc")
	s = s:gsub("[Ll]egendaries", "leg"):gsub("[Ll]egendary", "leg")
	s = s:gsub("[Cc]ommons?", "com")
	s = s:gsub("[Rr]ares?", "rare")
	return s
end

local function textCount(text)
	if type(text) ~= "string" then return nil end
	local clean = text:gsub(",", ""):gsub("^%s+", ""):gsub("%s+$", "")
	local n = tonumber(clean:match("^[xX]%s*(%d+)$"))
		or tonumber(clean:match("^(%d+)%s*[xX]$"))
		or tonumber(clean:match("[xX]%s*(%d+)"))
		or tonumber(clean:match("(%d+)%s*[xX]"))
		or tonumber(clean:match("^(%d+)$"))
	if n and n > 0 then return n end
	return nil
end

local function slotCount(slot, labelText)
	if slot then
		for _, attr in ipairs({ "Amount", "Quantity", "Count", "Stack" }) do
			local val = slot:GetAttribute(attr)
			if type(val) == "number" and val > 1 then
				return val
			end
		end

		local meta = getSlotMeta(slot)
		if meta and meta.amountLabel and meta.amountLabel.Parent and meta.amountLabel.Visible then
			local n = textCount(tostring(meta.amountLabel.Text or ""))
			if n and n > 1 then return n end
		end

		for _, desc in ipairs(slot:GetDescendants()) do
			if (desc:IsA("TextLabel") or desc:IsA("TextButton")) and desc.Visible and desc.Name ~= "ValueLabel" and desc.Name ~= "StabilityLabel" and desc.Name ~= "TierLabel" then
				local txt = tostring(desc.Text or "")
				if txt:match("^[xX]%s*%d+$") or txt:match("^%d+%s*[xX]$") then
					local n = textCount(txt)
					if n and n > 1 then return n end
				end
			end
		end
	end

	if type(labelText) == "string" then
		local n = tonumber(labelText:match("%s*[xX]%s*(%d+)%s*$"))
			or tonumber(labelText:match("%s*(%d+)%s*[xX]%s*$"))
			or tonumber(labelText:match("^%s*(%d+)%s*[xX]%s+"))
			or tonumber(labelText:match("^%s*[xX]%s*(%d+)%s+"))
		if n and n > 0 then return n end
	end

	return 1
end

local function trackLabel(list, lbl)
	for i = 1, #list do
		if list[i] == lbl then return end
	end
	list[#list + 1] = lbl
end

local function ensureOverlayLabel(parent, name, text, yPos, height, trackList)
	local lbl = parent:FindFirstChild(name)
	if lbl and not lbl:IsA("TextLabel") then
		pcall(function() lbl:Destroy() end)
		lbl = nil
	end
	if not lbl then
		lbl = Instance.new("TextLabel")
		lbl.Name = name
		lbl.Size = UDim2.new(0.95, 0, 0, height)
		lbl.TextXAlignment = Enum.TextXAlignment.Left
		lbl.BackgroundTransparency = 1
		lbl.TextScaled = true
		lbl.Font = Enum.Font.SourceSansBold
		lbl.TextStrokeTransparency = 0.45
		lbl.TextStrokeColor3 = BLACK
		lbl.Parent = parent
	end
	if lbl.Text ~= text then
		lbl.Text = text
	end
	lbl.TextColor3 = WHITE
	local pos = UDim2.new(0, 4, 0, yPos)
	if lbl.Position ~= pos then
		lbl.Position = pos
	end
	lbl.ZIndex = 150
	if trackList then
		trackLabel(trackList, lbl)
	end
	return lbl
end

local function destroyOverlayLabel(parent, name)
	local lbl = parent:FindFirstChild(name)
	if lbl then
		pcall(function() lbl:Destroy() end)
	end
end

local function resolveSlotNameLabel(child, container)
	local nameFrame = child:FindFirstChild("ItemName") or container:FindFirstChild("ItemName")
	local label = nameFrame and (
		nameFrame:IsA("TextLabel") and nameFrame
		or nameFrame:FindFirstChild("Label")
		or nameFrame:FindFirstChildWhichIsA("TextLabel")
	)
	if not label then
		label = child:FindFirstChild("ItemName", true) or child:FindFirstChild("Label", true)
	end
	if label and label:IsA("TextLabel") and label.Text ~= "" and label.Text ~= "Loading..." then
		return label
	end
	return nil
end

local function addValueLabel(parent, itemName, slot, isOffer, stackCount)
	if not enabled or not parent then return end

	local disp, _, stability, tier = lookupDisplayAndNumericValue(itemName, slot)
	local count = stackCount or slotCount(slot, itemName)
	if not disp then
		destroyOverlayLabel(parent, "ValueLabel")
		destroyOverlayLabel(parent, "StabilityLabel")
		destroyOverlayLabel(parent, "TierLabel")
		return
	end

	local displayText
	if disp:lower() == "n/a" then
		displayText = "N/A"
	elseif disp:sub(1, 1):lower() == "x" then
		displayText = shortenTierText(disp)
	else
		local num = tonumber((disp:gsub(",", "")))
		if num then
			displayText = fmt(num * count)
		else
			displayText = shortenTierText(disp)
		end
	end
	if count > 1 then
		displayText = displayText .. " (x" .. tostring(count) .. ")"
	end

	local offerList = isOffer and createdLabels or nil
	ensureOverlayLabel(parent, "ValueLabel", displayText, 4, 14, offerList)

	if stability and stability ~= "N/A" and stability ~= "" then
		ensureOverlayLabel(parent, "StabilityLabel", tostring(stability), 18, 10, offerList)
	else
		destroyOverlayLabel(parent, "StabilityLabel")
	end

	if tier and tier ~= "N/A" and tier ~= "" then
		ensureOverlayLabel(parent, "TierLabel", tostring(tier), 28, 10, offerList)
	else
		destroyOverlayLabel(parent, "TierLabel")
	end
end

local function clearValueLabels()
	for i = 1, #createdLabels do
		local lbl = createdLabels[i]
		if lbl then
			pcall(function() lbl:Destroy() end)
		end
	end
	createdLabels = {}

	local pg = LocalPlayer:FindFirstChild("PlayerGui")
	if pg then
		local hud = pg:FindFirstChild("MM2ValuesWFL_HUD")
		if hud then
			pcall(function() hud:Destroy() end)
		end
	end
end

local function processContainerDescendants(parent, isOffer, groupCounts)
	if not enabled or not parent then return end
	for _, child in ipairs(parent:GetDescendants()) do
		if child:IsA("GuiObject") then
			local container = child:FindFirstChild("Container") or child
			local meta = getSlotMeta(child)
			local icon = (meta and meta.icon) or container:FindFirstChild("Icon") or container:FindFirstChild("ItemIcon")
			if container and icon and icon:IsA("ImageLabel") then
				local label = resolveSlotNameLabel(child, container)
				if label then
					local cnt = slotCount(child, label.Text)
					local _, _, _, _, _, resolvedName = lookupDisplayAndNumericValue(label.Text, child)
					local itemKey = cleanString(resolvedName or label.Text)
					local effectiveCnt = (groupCounts and itemKey ~= "" and groupCounts[itemKey]) or cnt
					local sig = tostring(label.Text) .. "|" .. tostring(icon.Image) .. "|" .. tostring(effectiveCnt) .. "|" .. tostring(valueSource) .. "|" .. tostring(valueVersion)
					if slotSigCache[child] ~= sig or not container:FindFirstChild("ValueLabel") then
						slotSigCache[child] = sig
						addValueLabel(container, label.Text, child, isOffer, effectiveCnt)
					end
				end
			end
		end
	end
end

local function removeLabelsIn(inst)
	if not inst then return end
	for _, desc in ipairs(inst:GetDescendants()) do
		if desc.Name == "ValueLabel" or desc.Name == "StabilityLabel" or desc.Name == "TierLabel" or desc.Name == "WFLBanner" then
			pcall(function() desc:Destroy() end)
		end
	end
end

local function stripBracketSuffix(text)
	if not text then return "" end
	return (text:gsub("%s*%[.-%]%s*$", ""))
end

local function removeAllLabels()
	clearValueLabels()
	slotSigCache = setmetatable({}, { __mode = "k" })

	local pg = LocalPlayer:FindFirstChild("PlayerGui")
	if pg then
		removeLabelsIn(pg:FindFirstChild("TradeGUI"))
		removeLabelsIn(pg:FindFirstChild("TradeGUI_Phone"))
		removeLabelsIn(pg:FindFirstChild("MainGUI"))
		removeLabelsIn(pg:FindFirstChild("InventoryPhone"))
		removeLabelsIn(pg:FindFirstChild("Inventory_Phone"))
	end

	local rep = ReplicatedStorage:FindFirstChild("ReplicatedStorage") or ReplicatedStorage
	if rep then
		removeLabelsIn(rep:FindFirstChild("MainGUI"))
	end

	if titleState.yourTitle and titleState.yourTitle:IsA("TextLabel") then
		local base = titleState.yourBase or stripBracketSuffix(titleState.yourTitle.Text)
		if base == "" then base = "YOUR OFFER" end
		if titleState.yourTitle.Text ~= base then
			titleState.yourTitle.Text = base
		end
	end
	if titleState.theirTitle and titleState.theirTitle:IsA("TextLabel") then
		local base = titleState.theirBase or stripBracketSuffix(titleState.theirTitle.Text)
		if base == "" then base = "THEIR OFFER" end
		if titleState.theirTitle.Text ~= base then
			titleState.theirTitle.Text = base
		end
	end
	titleState.yourBase = nil
	titleState.yourTitle = nil
	titleState.theirBase = nil
	titleState.theirTitle = nil
end

local function inspectOffer(offer)
	local total = 0
	local totalCount = 0
	local hasItems = false
	local hasHighTier = false
	local entries = {}
	local stackedMap = {}
	local stackedOrder = {}
	if not offer then return total, hasItems, hasHighTier, entries, totalCount end

	local seenSlots = {}
	for _, child in ipairs(offer:GetDescendants()) do
		if child:IsA("GuiObject") and child.Visible and not seenSlots[child] then
			local container = child:FindFirstChild("Container") or child
			local meta = getSlotMeta(child)
			local icon = (meta and meta.icon)
				or container:FindFirstChild("Icon")
				or container:FindFirstChild("ItemIcon")

			if container and icon and icon:IsA("ImageLabel") and icon.Image ~= "" then
				local label = resolveSlotNameLabel(child, container)
				if label then
					seenSlots[child] = true
					hasItems = true
					local disp, val, stability, tier, rarity, resolvedName, demand = lookupDisplayAndNumericValue(label.Text, child)
					local count = slotCount(child, label.Text)
					local unitVal = val or 0
					local lineVal = unitVal * count
					total = total + lineVal
					totalCount = totalCount + count
					if rarity and HIGH_TIER_RARITIES[tostring(rarity):lower()] then
						hasHighTier = true
					end
					local itemKey = cleanString(resolvedName or label.Text)
					if itemKey == "" then
						itemKey = tostring(resolvedName or label.Text) .. "_" .. tostring(#stackedOrder + 1)
					end
					if not stackedMap[itemKey] then
						stackedMap[itemKey] = {
							rawName = label.Text,
							name = resolvedName or label.Text,
							count = count,
							unitValue = unitVal,
							totalValue = lineVal,
							displayValue = disp or "N/A",
							rarity = rarity or "unknown",
							stability = stability,
							demand = demand,
							tier = tier
						}
						stackedOrder[#stackedOrder + 1] = itemKey
					else
						local st = stackedMap[itemKey]
						st.count = st.count + count
						st.totalValue = st.totalValue + lineVal
					end
				end
			end
		end
	end

	for _, k in ipairs(stackedOrder) do
		entries[#entries + 1] = stackedMap[k]
	end

	return total, hasItems, hasHighTier, entries, totalCount
end

local function computeTradeVerdict(you, them, hasItems, isHighTier)
	if not hasItems and you == 0 and them == 0 then
		return "WAITING", 0, 0, 0, "WAITING FOR ITEMS...", WHITE
	end

	local diff = them - you
	local gainValue = diff > 0 and diff or 0
	local ratio = (you > 0) and (them / you) or (them > 0 and math.huge or 1)
	local statusText, statusColor, verdict

	local fairBuffer = isHighTier and 5 or 0
	if diff > fairBuffer then
		verdict = "WIN"
		statusText = "WIN  (+" .. fmt(diff) .. ")"
		statusColor = COLOR_WIN
	elseif diff >= -fairBuffer and (isHighTier or diff == 0) then
		verdict = "FAIR"
		local signStr = diff > 0 and ("+" .. fmt(diff)) or (diff < 0 and fmt(diff) or "0")
		statusText = "FAIR  (" .. signStr .. ")"
		statusColor = COLOR_FAIR
	else
		verdict = "LOSE"
		statusText = "LOSE  (" .. fmt(diff) .. ")"
		statusColor = COLOR_LOSE
	end

	return verdict, diff, gainValue, ratio, statusText, statusColor
end

local function isTradeActive(tradeGui)
	if not tradeGui or not tradeGui.Enabled then return false end
	local container = tradeGui:FindFirstChild("Container")
	if not container or not container.Visible then return false end
	local trade = container:FindFirstChild("Trade")
	return trade and trade.Visible or false
end

local function isPhoneTradeActive(tradeGUIPhone)
	if not tradeGUIPhone or not tradeGUIPhone.Enabled then return false end
	local container = tradeGUIPhone:FindFirstChild("Container")
	local trade = container and container:FindFirstChild("Trade")
	if trade and container.Visible and trade.Visible then return true end

	local inactive = tradeGUIPhone:FindFirstChild("Inactive")
	local frame = inactive and inactive:FindFirstChild("Frame")
	local main = frame and frame:FindFirstChild("Main")
	local trade2 = main and main:FindFirstChild("Trade")
	if trade2 and frame.Visible and main.Visible and trade2.Visible then return true end

	local yourOffer = tradeGUIPhone:FindFirstChild("YourOffer", true)
	local theirOffer = tradeGUIPhone:FindFirstChild("TheirOffer", true)
	if yourOffer and theirOffer and yourOffer:IsA("GuiObject") and theirOffer:IsA("GuiObject") and yourOffer.Visible and theirOffer.Visible then
		return true
	end

	return false
end

local function getActiveTradeSection()
	local pg = LocalPlayer:FindFirstChild("PlayerGui")
	if not pg then return nil end

	local tradeGUI = pg:FindFirstChild("TradeGUI")
	if isTradeActive(tradeGUI) then
		local container = tradeGUI:FindFirstChild("Container")
		local trade = container and container:FindFirstChild("Trade")
		if trade and trade.Visible then return trade end
	end

	local tradeGUIPhone = pg:FindFirstChild("TradeGUI_Phone")
	if isPhoneTradeActive(tradeGUIPhone) then
		local container = tradeGUIPhone:FindFirstChild("Container")
		local trade = container and container:FindFirstChild("Trade")
		if trade and trade.Visible then return trade end

		local inactive = tradeGUIPhone:FindFirstChild("Inactive")
		local frame = inactive and inactive:FindFirstChild("Frame")
		local main = frame and frame:FindFirstChild("Main")
		local trade2 = main and main:FindFirstChild("Trade")
		if trade2 and trade2.Visible then return trade2 end

		local yourOffer = tradeGUIPhone:FindFirstChild("YourOffer", true)
		if yourOffer and yourOffer.Parent then
			return yourOffer.Parent
		end
	end

	return nil
end

local function resolveOtherPlayer(tradeSection)
	if not tradeSection then return nil end
	local candidateNames = {}
	for _, d in ipairs(tradeSection:GetDescendants()) do
		if d:IsA("TextLabel") and d.Visible and d.Text ~= "" then
			local n = d.Name:lower()
			if n:find("player") or n:find("trader") or n:find("other") or n:find("partner") or n:find("username") then
				candidateNames[#candidateNames + 1] = d.Text
			end
		end
	end
	for _, txt in ipairs(candidateNames) do
		local cleaned = txt:gsub("^Trading%s+with%s+", ""):gsub("^%s+", ""):gsub("%s+$", "")
		if cleaned ~= "" and cleaned ~= LocalPlayer.Name and cleaned ~= LocalPlayer.DisplayName then
			for _, plr in ipairs(Players:GetPlayers()) do
				if plr ~= LocalPlayer and (plr.Name:lower() == cleaned:lower() or plr.DisplayName:lower() == cleaned:lower()) then
					return plr.Name
				end
			end
			return cleaned
		end
	end
	return nil
end

local function updateWFLBanner(you, them, hasItems, isHighTier, otherPlayer, yourCount, theirCount)
	local pg = LocalPlayer:FindFirstChild("PlayerGui")
	if not pg then return end

	local hud = pg:FindFirstChild("MM2ValuesWFL_HUD")
	if not hud then
		hud = Instance.new("ScreenGui")
		hud.Name = "MM2ValuesWFL_HUD"
		hud.ResetOnSpawn = false
		hud.IgnoreGuiInset = true
		hud.DisplayOrder = 999999
		hud.Parent = pg
	end

	local banner = hud:FindFirstChild("WFLBanner")
	if not banner then
		banner = Instance.new("TextLabel")
		banner.Name = "WFLBanner"
		banner.Size = UDim2.new(0.92, 0, 0, 38)
		local sizeConstraint = Instance.new("UITextSizeConstraint")
		sizeConstraint.MaxTextSize = 16
		sizeConstraint.MinTextSize = 10
		sizeConstraint.Parent = banner
		banner.AnchorPoint = Vector2.new(0.5, 0)
		banner.Position = UDim2.new(0.5, 0, 0, 44)
		banner.BackgroundColor3 = Color3.fromRGB(18, 18, 22)
		banner.BackgroundTransparency = 0.12
		banner.Font = Enum.Font.GothamBlack
		banner.TextScaled = true
		banner.TextStrokeTransparency = 0.3
		banner.TextStrokeColor3 = BLACK

		local maxSize = Instance.new("UISizeConstraint")
		maxSize.MaxSize = Vector2.new(540, 42)
		maxSize.MinSize = Vector2.new(220, 30)
		maxSize.Parent = banner

		local corner = Instance.new("UICorner")
		corner.CornerRadius = UDim.new(0, 8)
		corner.Parent = banner

		local stroke = Instance.new("UIStroke")
		stroke.Thickness = 2
		stroke.Color = Color3.fromRGB(80, 80, 95)
		stroke.ApplyStrokeMode = Enum.ApplyStrokeMode.Border
		stroke.Parent = banner

		banner.Parent = hud
	end

	local verdict, diff, gainValue, ratio, statusText, statusColor = computeTradeVerdict(you, them, hasItems, isHighTier)
	if verdict == "WAITING" then
		banner.Visible = true
		banner.Text = otherPlayer and ("TRADING W/ " .. tostring(otherPlayer) .. "  •  WAITING...") or statusText
		banner.TextColor3 = statusColor
		return verdict, diff, gainValue, ratio
	end

	local gainStr = gainValue > 0 and ("  |  +" .. fmt(gainValue)) or "  |  +0"
	local oppStr = otherPlayer and (" (" .. tostring(otherPlayer) .. ")") or ""
	banner.Visible = true
	banner.Text = string.format("%s%s  |  You (%d): %s  •  Them (%d): %s%s", statusText, gainStr, yourCount or 0, fmt(you), theirCount or 0, fmt(them), oppStr)
	banner.TextColor3 = statusColor
	return verdict, diff, gainValue, ratio
end

local function recordTradeSnapshot(active, you, them, diff, gainValue, ratio, verdict, isHighTier, otherPlayer, yourItems, theirItems, yourCount, theirCount)
	local changed = (lastTradeState.active ~= active)
		or (lastTradeState.yourValue ~= you)
		or (lastTradeState.theirValue ~= them)
		or (lastTradeState.verdict ~= verdict)
		or (lastTradeState.otherPlayer ~= otherPlayer)
		or (lastTradeState.yourCount ~= (yourCount or 0))
		or (lastTradeState.theirCount ~= (theirCount or 0))

	lastTradeState = {
		active = active,
		yourValue = you,
		theirValue = them,
		diff = diff,
		gainValue = gainValue,
		plusValue = gainValue,
		ratio = ratio,
		verdict = verdict,
		isWin = (verdict == "WIN"),
		isFair = (verdict == "FAIR"),
		isLose = (verdict == "LOSE"),
		isHighTier = isHighTier,
		otherPlayer = otherPlayer,
		yourCount = yourCount or 0,
		theirCount = theirCount or 0,
		yourItems = yourItems or {},
		theirItems = theirItems or {}
	}

	if changed then
		fireTradeListeners(lastTradeState)
	end
end

local function applyOfferTotalTitle(offerFrame, total, count, hasItems, stateKeyBase, stateKeyTitle)
	if not offerFrame then return end
	local titleLbl = offerFrame:FindFirstChild("Title") or offerFrame:FindFirstChild("Title", true)
	if not titleLbl or not titleLbl:IsA("TextLabel") then return end

	if titleState[stateKeyTitle] ~= titleLbl then
		titleState[stateKeyTitle] = titleLbl
		titleState[stateKeyBase] = nil
	end

	local base = titleState[stateKeyBase]
	if not base then
		base = stripBracketSuffix(titleLbl.Text)
		if base == "" then
			base = (stateKeyBase == "yourBase") and "YOUR OFFER" or "THEIR OFFER"
		end
		titleState[stateKeyBase] = base
	end

	local nextText = hasItems and (base .. "  [" .. tostring(count or 0) .. "x | " .. fmt(total) .. "]") or base
	if titleLbl.Text ~= nextText then
		titleLbl.Text = nextText
	end
end

local function buildOfferGroupCounts(items)
	local map = {}
	if type(items) ~= "table" then return map end
	for _, entry in ipairs(items) do
		local k = cleanString(entry.name or entry.rawName)
		if k ~= "" then
			map[k] = (map[k] or 0) + (tonumber(entry.count) or 1)
		end
	end
	return map
end

local function updateTitles(tradeSection)
	if not enabled or not tradeSection then return end
	local yourOffer = tradeSection:FindFirstChild("YourOffer") or tradeSection:FindFirstChild("YourOffer", true)
	local theirOffer = tradeSection:FindFirstChild("TheirOffer") or tradeSection:FindFirstChild("TheirOffer", true)

	local you, youHasItems, youHasHighTier, yourItems, yourCount = inspectOffer(yourOffer)
	local them, themHasItems, themHasHighTier, theirItems, theirCount = inspectOffer(theirOffer)

	if yourOffer then
		processContainerDescendants(yourOffer, true, buildOfferGroupCounts(yourItems))
	end
	if theirOffer then
		processContainerDescendants(theirOffer, true, buildOfferGroupCounts(theirItems))
	end

	local hasItems = youHasItems or themHasItems
	local isHighTier = youHasHighTier or themHasHighTier
	local otherPlayer = resolveOtherPlayer(tradeSection)

	local verdict, diff, gainValue, ratio = updateWFLBanner(you, them, hasItems, isHighTier, otherPlayer, yourCount, theirCount)
	recordTradeSnapshot(true, you, them, diff, gainValue, ratio, verdict, isHighTier, otherPlayer, yourItems, theirItems, yourCount, theirCount)

	applyOfferTotalTitle(yourOffer, you, yourCount, youHasItems, "yourBase", "yourTitle")
	applyOfferTotalTitle(theirOffer, them, theirCount, themHasItems, "theirBase", "theirTitle")
end

local function resetTitlesIfTradeClosed()
	local pg = LocalPlayer:FindFirstChild("PlayerGui")
	local desktop = pg and pg:FindFirstChild("TradeGUI")
	local phone = pg and pg:FindFirstChild("TradeGUI_Phone")

	if not isTradeActive(desktop) and not isPhoneTradeActive(phone) then
		if titleState.yourTitle and titleState.yourTitle:IsA("TextLabel") then
			local base = titleState.yourBase or stripBracketSuffix(titleState.yourTitle.Text)
			if base == "" then base = "YOUR OFFER" end
			if titleState.yourTitle.Text ~= base then titleState.yourTitle.Text = base end
		end
		if titleState.theirTitle and titleState.theirTitle:IsA("TextLabel") then
			local base = titleState.theirBase or stripBracketSuffix(titleState.theirTitle.Text)
			if base == "" then base = "THEIR OFFER" end
			if titleState.theirTitle.Text ~= base then titleState.theirTitle.Text = base end
		end
		titleState.yourBase = nil
		titleState.yourTitle = nil
		titleState.theirBase = nil
		titleState.theirTitle = nil
		clearValueLabels()
		recordTradeSnapshot(false, 0, 0, 0, 0, 0, "WAITING", false, nil, {}, {}, 0, 0)
	end
end

local function processTradeSection(sectionRoot)
	if not sectionRoot then return end
	local yourOffer = sectionRoot:FindFirstChild("YourOffer") or sectionRoot:FindFirstChild("YourOffer", true)
	local theirOffer = sectionRoot:FindFirstChild("TheirOffer") or sectionRoot:FindFirstChild("TheirOffer", true)
	local _, _, _, yourItems = inspectOffer(yourOffer)
	local _, _, _, theirItems = inspectOffer(theirOffer)
	if yourOffer then processContainerDescendants(yourOffer, true, buildOfferGroupCounts(yourItems)) end
	if theirOffer then processContainerDescendants(theirOffer, true, buildOfferGroupCounts(theirItems)) end
	updateTitles(sectionRoot)
end

local function scanGuiFrames(pg)
	local rep = ReplicatedStorage:FindFirstChild("ReplicatedStorage") or ReplicatedStorage
	local repMain = rep and rep:FindFirstChild("MainGUI")

	local targets = {}
	if pg then
		local mainGUI = pg:FindFirstChild("MainGUI")
		local gameFrame = mainGUI and mainGUI:FindFirstChild("Game")
		if gameFrame then targets[#targets + 1] = gameFrame end

		local lobby = mainGUI and mainGUI:FindFirstChild("Lobby")
		if lobby and lobby.Visible then
			processContainerDescendants(lobby, false)
		end
	end

	if repMain then
		local gameFrame = repMain:FindFirstChild("Game")
		if gameFrame then targets[#targets + 1] = gameFrame end
	end

	local subNames = { "Inventory", "Inventory2", "ViewProfile", "Crafting" }
	for _, gameFrame in ipairs(targets) do
		local isRep = (gameFrame.Parent == repMain)
		for _, subName in ipairs(subNames) do
			local sub = gameFrame:FindFirstChild(subName)
			if sub and (sub.Visible or isRep) then
				processContainerDescendants(sub, false)
			end
		end
		local leaderboard = gameFrame:FindFirstChild("Leaderboard")
		local inspect = leaderboard and leaderboard:FindFirstChild("Inspect")
		if inspect and (inspect.Visible or isRep) then
			processContainerDescendants(inspect, false)
		end
	end

	local phoneInv = pg and (pg:FindFirstChild("InventoryPhone") or pg:FindFirstChild("Inventory_Phone"))
	if phoneInv and phoneInv.Visible then
		processContainerDescendants(phoneInv, false)
	end
end

task.spawn(function()
	while alive and task.wait(0.2) do
		if enabled then
			pcall(resetTitlesIfTradeClosed)

			pcall(function()
				local pg = LocalPlayer:FindFirstChild("PlayerGui")
				if not pg then return end

				local activeSection = getActiveTradeSection()
				if activeSection then
					processTradeSection(activeSection)
				end

				local tradeGUI = pg:FindFirstChild("TradeGUI")
				if isTradeActive(tradeGUI) then
					local container = tradeGUI:FindFirstChild("Container")
					local items = container and container:FindFirstChild("Items")
					if items and items.Visible then processContainerDescendants(items, false) end
					local items2 = container and container:FindFirstChild("Items2")
					if items2 and items2.Visible then processContainerDescendants(items2, false) end
				end

				local tradeGUIPhone = pg:FindFirstChild("TradeGUI_Phone")
				if isPhoneTradeActive(tradeGUIPhone) then
					local container = tradeGUIPhone:FindFirstChild("Container")
					if container and container.Visible then
						local items = container:FindFirstChild("Items")
						if items and items.Visible then processContainerDescendants(items, false) end
						local items2 = container:FindFirstChild("Items2")
						if items2 and items2.Visible then processContainerDescendants(items2, false) end
					end

					local inactive = tradeGUIPhone:FindFirstChild("Inactive")
					local frame = inactive and inactive:FindFirstChild("Frame")
					local main = frame and frame:FindFirstChild("Main")
					if main and frame.Visible and main.Visible then
						local items = main:FindFirstChild("Items")
						if items and items.Visible then processContainerDescendants(items, false) end
						local items2 = main:FindFirstChild("Items2")
						if items2 and items2.Visible then processContainerDescendants(items2, false) end
					end
				end

				scanGuiFrames(pg)
			end)
		end
	end
end)

local function setEnabled(state)
	local newState
	if state == nil then
		newState = not enabled
	else
		newState = (state == true)
	end
	if enabled == newState then return enabled end
	enabled = newState
	if not enabled then
		pcall(removeAllLabels)
	else
		task.spawn(function()
			pcall(function()
				local pg = LocalPlayer:FindFirstChild("PlayerGui")
				if not pg then return end
				local activeSection = getActiveTradeSection()
				if activeSection then
					processTradeSection(activeSection)
				end
				local mainGUI = pg:FindFirstChild("MainGUI")
				local gameFrame = mainGUI and mainGUI:FindFirstChild("Game")
				local inv = gameFrame and gameFrame:FindFirstChild("Inventory")
				if inv and inv.Visible then
					processContainerDescendants(inv, false)
				end
			end)
		end)
	end
	return enabled
end

local function toggleEnabled()
	return setEnabled(not enabled)
end

local function isEnabled()
	return enabled
end

local function destroyScript()
	alive = false
	enabled = false
	tradeListeners = {}
	pcall(removeAllLabels)
	if _G.MM2ValuesCleanup then
		_G.MM2ValuesCleanup = nil
	end
end

_G.MM2ValuesCleanup = function()
	destroyScript()
end

local MM2Values = {}

function MM2Values.SetEnabled(selfOrState, maybeState)
	local state = (maybeState ~= nil) and maybeState or selfOrState
	if selfOrState == MM2Values and maybeState == nil then
		state = nil
	end
	return setEnabled(state)
end

function MM2Values.Toggle(self)
	return toggleEnabled()
end

function MM2Values.IsEnabled(self)
	return isEnabled()
end

function MM2Values.Clear(self)
	pcall(removeAllLabels)
end

function MM2Values.Destroy(self)
	destroyScript()
end

function MM2Values.Reload(self)
	if not alive then return false, "destroyed" end
	local ok = loadLiveValues()
	return ok, valueSource
end

function MM2Values.Refresh(self)
	return MM2Values.Reload(MM2Values)
end

function MM2Values.GetSource(self)
	return valueSource
end

function MM2Values.IsLoaded(self)
	return valueSource:find("^live") ~= nil
end

function MM2Values.WaitForValues(selfOrTimeout, maybeTimeout)
	local timeout
	if selfOrTimeout == MM2Values then
		timeout = maybeTimeout or 10
	else
		timeout = selfOrTimeout or 10
	end
	local deadline = tick() + timeout
	while tick() < deadline do
		if valueSource:find("^live") then return true end
		task.wait(0.1)
	end
	return valueSource:find("^live") ~= nil
end

function MM2Values.GetStats(self)
	local exactCount = 0
	for _ in pairs(DatabaseExact) do exactCount = exactCount + 1 end
	local nameCount = 0
	for _ in pairs(DatabaseByName) do nameCount = nameCount + 1 end
	local singleCount = 0
	for _ in pairs(DatabaseSingle) do singleCount = singleCount + 1 end
	return {
		source = valueSource,
		version = valueVersion,
		exactEntries = exactCount,
		nameVariants = nameCount,
		singleEntries = singleCount,
		syncLoaded = Sync ~= nil,
		syncIndexed = indexBuilt,
		enabled = enabled,
		alive = alive,
	}
end

function MM2Values.IsTradeActive(self)
	return getActiveTradeSection() ~= nil
end

function MM2Values.GetItemValue(selfOrName, maybeName)
	local name = (selfOrName == MM2Values) and maybeName or selfOrName
	if not name or tostring(name) == "" then
		return nil, 0
	end
	local disp, val, stability, tier, rarity, resolvedName, demand = lookupDisplayAndNumericValue(tostring(name), nil)
	return disp, val or 0, {
		name = resolvedName or tostring(name),
		displayValue = disp or "N/A",
		numericValue = val or 0,
		rarity = rarity,
		stability = stability,
		demand = demand,
		tier = tier
	}
end

function MM2Values.GetItemInfo(selfOrName, maybeName)
	local name = (selfOrName == MM2Values) and maybeName or selfOrName
	if not name or tostring(name) == "" then
		return nil
	end
	local disp, val, stability, tier, rarity, resolvedName, demand = lookupDisplayAndNumericValue(tostring(name), nil)
	if not disp then return nil end
	return {
		name = resolvedName or tostring(name),
		displayValue = disp,
		numericValue = val or 0,
		rarity = rarity,
		stability = stability,
		demand = demand,
		tier = tier
	}
end

function MM2Values.GetTradeSummary(self)
	local section = getActiveTradeSection()
	if not section then
		return {
			active = false,
			yourValue = 0,
			theirValue = 0,
			diff = 0,
			gainValue = 0,
			plusValue = 0,
			ratio = 0,
			verdict = "WAITING",
			isWin = false,
			isFair = false,
			isLose = false,
			isHighTier = false,
			otherPlayer = nil,
			yourCount = 0,
			theirCount = 0,
			yourItems = {},
			theirItems = {}
		}
	end
	local yourOffer = section:FindFirstChild("YourOffer") or section:FindFirstChild("YourOffer", true)
	local theirOffer = section:FindFirstChild("TheirOffer") or section:FindFirstChild("TheirOffer", true)
	local you, youHasItems, youHasHighTier, yourItems, yourCount = inspectOffer(yourOffer)
	local them, themHasItems, themHasHighTier, theirItems, theirCount = inspectOffer(theirOffer)
	local hasItems = youHasItems or themHasItems
	local isHighTier = youHasHighTier or themHasHighTier
	local otherPlayer = resolveOtherPlayer(section)
	local verdict, diff, gainValue, ratio = computeTradeVerdict(you, them, hasItems, isHighTier)
	return {
		active = true,
		yourValue = you,
		theirValue = them,
		diff = diff,
		gainValue = gainValue,
		plusValue = gainValue,
		ratio = ratio,
		verdict = verdict,
		isWin = (verdict == "WIN"),
		isFair = (verdict == "FAIR"),
		isLose = (verdict == "LOSE"),
		isHighTier = isHighTier,
		otherPlayer = otherPlayer,
		yourCount = yourCount,
		theirCount = theirCount,
		yourItems = yourItems,
		theirItems = theirItems
	}
end

function MM2Values.GetYourValue(self)
	return MM2Values.GetTradeSummary().yourValue
end

function MM2Values.GetTheirValue(self)
	return MM2Values.GetTradeSummary().theirValue
end

function MM2Values.GetGainValue(self)
	return MM2Values.GetTradeSummary().gainValue
end

function MM2Values.GetOtherPlayer(self)
	return MM2Values.GetTradeSummary().otherPlayer
end

function MM2Values.EvaluateTrade(selfOrOpts, maybeOpts)
	local opts = (selfOrOpts == MM2Values) and maybeOpts or selfOrOpts
	opts = (type(opts) == "table") and opts or {}
	local summary = MM2Values.GetTradeSummary()
	if not summary.active or summary.verdict == "WAITING" then
		return false, "WAITING", summary
	end

	local minDiff = tonumber(opts.minDiff)
	local minGain = tonumber(opts.minGain)
	local minRatio = tonumber(opts.minRatio)
	local allowFair = (opts.allowFair ~= false)
	local requireHighTier = (opts.requireHighTier == true)

	if requireHighTier and not summary.isHighTier then
		return false, summary.verdict, summary
	end
	if minDiff and summary.diff < minDiff then
		return false, summary.verdict, summary
	end
	if minGain and summary.gainValue < minGain then
		return false, summary.verdict, summary
	end
	if minRatio and summary.ratio < minRatio then
		return false, summary.verdict, summary
	end

	if summary.verdict == "WIN" then
		return true, "WIN", summary
	end
	if summary.verdict == "FAIR" and allowFair then
		return true, "FAIR", summary
	end
	return false, summary.verdict, summary
end

function MM2Values.OnTradeUpdate(selfOrCb, maybeCb)
	local cb = (selfOrCb == MM2Values) and maybeCb or selfOrCb
	if type(cb) ~= "function" then return function() end end
	tradeListeners[#tradeListeners + 1] = cb
	return function()
		for i = #tradeListeners, 1, -1 do
			if tradeListeners[i] == cb then
				table.remove(tradeListeners, i)
				break
			end
		end
	end
end

_G.MM2Values = MM2Values
_G.SetMM2ValuesEnabled = setEnabled
_G.ToggleMM2Values = toggleEnabled
_G.IsMM2ValuesEnabled = isEnabled
_G.RefreshMM2Values = function() return MM2Values.Reload(MM2Values) end
_G.MM2ValuesReady = function() return valueSource:find("^live") ~= nil end

if type(getgenv) == "function" then
	local g = getgenv()
	if type(g) == "table" then
		g.MM2Values = MM2Values
		g.SetMM2ValuesEnabled = setEnabled
		g.ToggleMM2Values = toggleEnabled
		g.IsMM2ValuesEnabled = isEnabled
		g.RefreshMM2Values = function() return MM2Values.Reload(MM2Values) end
		g.MM2ValuesReady = function() return valueSource:find("^live") ~= nil end
	end
end

return MM2Values