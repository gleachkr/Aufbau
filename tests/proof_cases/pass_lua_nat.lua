-- add!: the value of a sum or product of binary numerals. Each function
-- returns the value and a proof of the equation.

-- The last digit of a numeral and the rest of it; nothing for zero.
local function split(a)
  if a.head == "b0" then return 0, a[1] end
  if a.head == "b1" then return 1, a[1] end
  if a.head ~= "zero" then fail(tostring(a) .. " is not a numeral") end
end

local digit = { [0] = term.b0, [1] = term.b1 }

local function suc(a)
  local d, rest = split(a)
  if not d then return term.b1(a), rule.suc_z() end
  if d == 0 then return term.b1(rest), rule.suc_0() end
  local c, p = suc(rest)
  return term.b0(c), rule.suc_1 { p }
end

local add_carry
local function add(x, y)
  local d, x1 = split(x)
  local e, y1 = split(y)
  if not d then return y, rule.add_z() end
  if not e then return x, rule.add0() end
  local c, p
  if d + e == 2 then c, p = add_carry(x1, y1) else c, p = add(x1, y1) end
  return digit[(d + e) % 2](c), rule["add_" .. d .. e] { p }
end

function add_carry(x, y)
  local d, x1 = split(x)
  local e, y1 = split(y)
  if not d then
    local c, p = suc(y)
    return c, rule.adc_z { p }
  end
  if not e then
    local c, p = suc(x)
    return c, rule.adc_0 { p }
  end
  local c, p
  if d + e >= 1 then c, p = add_carry(x1, y1) else c, p = add(x1, y1) end
  return digit[(d + e + 1) % 2](c), rule["adc_" .. d .. e] { p }
end

local function mul(x, y)
  local d, rest = split(x)
  if not d then return x, rule.mul_z() end
  local c, p = mul(rest, y)
  if d == 0 then return term.b0(c), rule.mul_0 { p } end
  local s, q = add(term.b0(c), y)
  return s, rule.mul_1 { p, q }
end

tactic("add", function(goal)
  local value = goal.head == "eq" and ({ add = add, mul = mul })[goal[1].head]
  if not value then fail "the goal is no equation with a sum or a product on the left" end
  local c, p = value(goal[1][1], goal[1][2])
  if goal[2].kind ~= "hole" and goal[2] ~= c then fail("the value is " .. tostring(c)) end
  return p
end)

-- rw! [fact, equations..], congr! [equations..]: replace equals by equals.

local relation = {
  nat = { refl = "eq_refl", sym = "eq_sym" },
  wff = { refl = "iff_refl", sym = "iff_sym" },
}

-- Their first argument is the variable they bind, no premise of a congruence.
local binds = { all = true, ex = true }

-- A proof that `s` and `t` are equal, by congruence and `equations`.
local function equal(s, t, equations)
  local rel = relation[s.sort]
  if s == t then return rule[rel.refl]() end
  for _, e in ipairs(equations) do
    if e.left == s and e.right == t then return e.proof end
    if e.left == t and e.right == s then return rule[rel.sym] { e.proof } end
  end
  if s.head and s.head == t.head then
    local congr = rule[s.head .. "_congr"]
    if congr then
      local premises = {}
      for i = binds[s.head] and 2 or 1, #s do
        premises[#premises + 1] = equal(s[i], t[i], equations)
      end
      return congr(premises)
    end
    -- Both with the same hidden variables, or their bodies never meet.
    local unfolded = { unfold(s) }
    if unfolded[1] then
      return equal(unfolded[1], (unfold(t, table.unpack(unfolded, 2))), equations)
    end
  end
  fail("nothing says that " .. tostring(s) .. " is " .. tostring(t))
end

local function equations(from, statements)
  local out = {}
  for i = from, #statements do
    local s = statements[i]
    if s then out[#out + 1] = { left = s[1], right = s[2], proof = cited[i] } end
  end
  return out
end

tactic("rw", function(goal, ...)
  local statements = { ... }
  if not statements[1] then fail "cite the fact to rewrite first: rw! [fact, equations..]" end
  return rule.iff_mp { equal(statements[1], goal, equations(2, statements)), cited[1] }
end)

tactic("congr", function(goal, ...)
  return equal(goal[1], goal[2], equations(1, { ... }))
end)

-- induct! (at := $ n $) [base, step]

local function replace(t, a, b)
  if t == a then return b end
  if not t.head then return t end
  local args = {}
  for i = 1, #t do args[i] = replace(t[i], a, b) end
  return term[t.head](table.unpack(args))
end

tactic("induct", function(goal)
  local at = given "at" or fail "say what the induction is on: induct! (at := $ n $)"
  local z = fresh("nat", goal) or fail "no variable is left for the induction"
  return rule.ind { cited[1], cited[2], x = z, t = at, p = replace(goal, at, z) }
end)
