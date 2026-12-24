-- The facts that something is a set, by what it is.
local facts = fact_index(function(statement)
  return statement.head == "nd" and statement[2].head == "isset" and statement[2][1]
end)

-- The rules that conclude it from the same of other sets, by the term.
local rules = rule_index(function(name, conclusion, ...)
  local function subject(s) return s.head == "nd" and s[2].head == "isset" and s[2][1] end
  for _, premise in ipairs { ... } do
    if not subject(premise) then return end
  end
  return subject(conclusion) and subject(conclusion).head
end)

local function members(context, into)
  if context.head == "join" then
    members(context[1], into)
    members(context[2], into)
  elseif context.head ~= "emp" then
    into[context] = true
  end
  return into
end

local function within(small, big)
  for member in pairs(members(small, {})) do
    if not big[member] then return false end
  end
  return true
end

local function prove(goal, context)
  local set = goal[2][1]
  if context[term.hyp(goal[2])] then return rule.ax {} end
  for statement, proof in facts(set) do
    if statement == goal then return proof end
    if within(statement[1], context) then return rule.weaken { proof, h = goal[1] } end
  end
  if set.kind ~= "app" then fail("nothing says that " .. tostring(set) .. " is a set") end
  for name in rules(set.head) do
    local premises = match(name, goal)
    if premises then
      for i, premise in ipairs(premises) do premises[i] = prove(premise, context) end
      return rule[name](premises)
    end
  end
  fail("no rule makes " .. tostring(set) .. " a set")
end

tactic("side", function(goal)
  if goal.head ~= "nd" or goal[2].head ~= "isset" then fail "the goal is no side condition" end
  return prove(goal, members(goal[1], {}))
end)
