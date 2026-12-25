-- ring!: an equation of polynomials. Each function returns a value and a
-- proof that what it was asked for equals it. A rule without premises gets
-- its variables: in the middle of a proof nothing else says what they are.

local zero, one, add, mul

-- Numerals.

local function split(a)
  if a.head == "b0" then return 0, a[1] end
  if a.head == "b1" then return 1, a[1] end
end

local function numeral(a)
  while split(a) do a = a[1] end
  return a.head == "zero"
end

local digit = { [0] = term.b0, [1] = term.b1 }

local function successor(a)
  local d, rest = split(a)
  if not d then return term.b1(a), rule.suc_z() end
  if d == 0 then return term.b1(rest), rule.suc_0 { a = rest } end
  local c, p = successor(rest)
  return term.b0(c), rule.suc_1 { p }
end

local function sum(a, b)
  local d, a1 = split(a)
  local e, b1 = split(b)
  if not d then return b, rule.add_z { a = b } end
  if not e then return a, rule.add_n { a = a } end
  local c, p = sum(a1, b1)
  if d + e < 2 then return digit[d + e](c), rule["add_" .. d .. e] { p } end
  local s, q = successor(c)
  return term.b0(s), rule.add_11 { p, q }
end

local function product(a, b)
  local d, rest = split(a)
  if not d then return a, rule.mul_z { b = b } end
  local c, p = product(rest, b)
  if d == 0 then return term.b0(c), rule.mul_0 { p } end
  local s, q = sum(term.b0(c), b)
  return s, rule.mul_1 { p, q }
end

-- Products of atoms, in the order the atoms were met.

local rank, count = {}, 0

local function meet(atom)
  if not rank[atom] then
    count = count + 1
    rank[atom] = count
  end
end

-- Whether `m` comes before `n`, which differs from it: 1 comes last.
local function before(m, n)
  while m[1] == n[1] do m, n = m[2], n[2] end
  if m == one or n == one then return n == one end
  return rank[m[1]] < rank[n[1]]
end

local function join(m, n)
  if m == one then return n, rule.mm_1 { m = n } end
  if n ~= one and rank[n[1]] < rank[m[1]] then
    local r, p = join(m, n[2])
    return mul(n[1], r), rule.mm_r { p }
  end
  local r, p = join(m[2], n)
  return mul(m[1], r), rule.mm_l { p }
end

-- Sums of products.

local steps = 0

-- The step `p`, that `a` is `b`, of a proof with one for each product. A
-- proof can nest 200 steps, so that some get a line of their own.
local function nested(a, b, p)
  steps = steps + 1
  if steps % 50 == 0 then p = have(term.eq(a, b), p) end
  return b, p
end

local function plus(a, b)
  if a == zero then return b, rule.add_z { a = b } end
  if b == zero then return a, rule.add_n { a = a } end
  local s, t = a[1], b[1]
  if s[2] == t[2] then
    local c, p = sum(s[1], t[1])
    local r, q = plus(a[2], b[2])
    return nested(add(a, b), add(mul(c, s[2]), r), rule.padd_eq { p, q })
  elseif before(s[2], t[2]) then
    local r, p = plus(a[2], b)
    return nested(add(a, b), add(s, r), rule.padd_lt { p })
  end
  local r, p = plus(a, b[2])
  return nested(add(a, b), add(t, r), rule.padd_gt { p })
end

-- One product of a sum, `s`, by a sum.
local function scale(s, b)
  if b == zero then return zero, rule.tm_0 { t = s } end
  local t = b[1]
  local c, p = product(s[1], t[1])
  local m, q = join(s[2], t[2])
  local r, h = scale(s, b[2])
  return nested(mul(s, b), add(mul(c, m), r), rule.tm { p, q, h })
end

local function times(a, b)
  if a == zero then return zero, rule.mul_z { b = b } end
  local r, p = scale(a[1], b)
  local s, q = times(a[2], b)
  local u, h = plus(r, s)
  return u, have(term.eq(mul(a, b), u), rule.pmul { p, q, h })
end

local memo = {}
local norm

local function evaluate(t)
  if t == zero then return zero, rule.eq_refl { a = zero } end
  if t == one then return add(mul(term.b1(zero), one), zero), rule.num1() end
  if numeral(t) then return add(mul(t, one), zero), rule.num() end
  if t.head == "add" or t.head == "mul" then
    local a, p = norm(t[1])
    local b, q = norm(t[2])
    local c, r = (t.head == "add" and plus or times)(a, b)
    return c, rule["ev_" .. t.head] { p, q, r }
  end
  local body = unfold(t)
  if body then
    local c, p = norm(body)
    -- The checker sees through the definition.
    return c, rule.eq_trans { rule.eq_refl { a = body }, p }
  end
  meet(t)
  return add(mul(term.b1(zero), mul(t, one)), zero), rule.atom()
end

function norm(t)
  if not memo[t] then
    local c, p = evaluate(t)
    memo[t] = { c, have(term.eq(t, c), p) }
  end
  return memo[t][1], memo[t][2]
end

tactic("ring", function(goal)
  if goal.head ~= "eq" then fail "ring! proves an equation" end
  zero, one, add, mul = term.zero(), term.one(), term.add, term.mul
  local a, p = norm(goal[1])
  local b, q = norm(goal[2])
  if a ~= b then fail("the sides differ: " .. tostring(a) .. " and " .. tostring(b)) end
  return rule.eq_trans { p, rule.eq_sym { q } }
end)
