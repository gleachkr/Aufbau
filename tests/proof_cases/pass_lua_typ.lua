-- typ!: type inference. What a term's type is, the rule for its head says;
-- a type not known yet is a hole, and `value` holds what the holes were found
-- to be.

local value = {}

-- The typing rules, by the head of the terms they are for. A theorem proved
-- before is a rule too, but one for a term with parts of a certain form.
local rules = rule_index(function(name, conclusion)
  if conclusion.head ~= "nd" or conclusion[2].head ~= "is" then return end
  local t, seen = conclusion[2][1], {}
  for i = 1, #t do
    if t[i].head or seen[t[i]] then return end
    seen[t[i]] = true
  end
  return t.head
end)

local function resolve(t)
  while value[t] do t = value[t] end
  return t
end

-- `t` with what is known put in.
local function known(t)
  t = resolve(t)
  if not t.head then return t end
  local args = {}
  for i = 1, #t do args[i] = known(t[i]) end
  return term[t.head](table.unpack(args))
end

local function occurs(h, t)
  t = resolve(t)
  if t == h then return true end
  for i = 1, #t do if occurs(h, t[i]) then return true end end
  return false
end

local function unify(a, b)
  a, b = resolve(a), resolve(b)
  if a == b then return true end
  if a.kind ~= "hole" then a, b = b, a end
  if a.kind == "hole" then
    if occurs(a, b) then return false end
    value[a] = b
    return true
  end
  if not a.head or a.head ~= b.head then return false end
  for i = 1, #a do if not unify(a[i], b[i]) then return false end end
  return true
end

-- The type the context gives `t`, the latest first.
local function assumed(context, t)
  context = resolve(context)
  if context.head == "join" then return assumed(context[2], t) or assumed(context[1], t) end
  if context.head == "ty_" and resolve(context[1]) == t then return context[2] end
end

-- Infer the types in `goal`. The result makes the proof, once all are known.
local function infer(goal)
  local context, t, wanted = goal[1], resolve(goal[2][1]), goal[2][2]
  local function check(found, ok)
    if not ok then
      fail(tostring(t) .. " has type " .. tostring(known(found)) .. ", not " .. tostring(known(wanted)))
    end
  end
  local declared = assumed(context, t)
  if declared then
    check(declared, unify(declared, wanted))
    return function() return have(known(goal), rule.t_var { A = known(declared) }) end
  end
  for name in rules(t.head or "") do
    local conclusion, parts = statement(name)
    check(conclusion[2][2], unify(conclusion, goal))
    local premises = {}
    for i, premise in ipairs(parts) do premises[i] = infer(premise) end
    return function()
      local proof = {}
      for i, premise in ipairs(premises) do proof[i] = premise() end
      for variable, h in pairs(parts) do proof[variable] = proof[variable] or known(h) end
      return have(known(goal), rule[name](proof))
    end
  end
  fail("nothing gives " .. tostring(t) .. " a type")
end

tactic("typ", function(goal)
  if goal.head ~= "nd" or goal[2].head ~= "is" then fail "typ! proves that a term has a type" end
  return infer(goal)()
end)
