-- What the proofs beside this file rely on; pass_lua_import.lua changes all
-- of it.
LOOK = { P = "p" }

function key(name, conclusion) return conclusion.head end
local by_head = rule_index(function(name, conclusion) return key(name, conclusion) end)

tactic("use", function(goal)
  local name = LOOK[goal.head]
  return name and rule[name] {}
end)

tactic("first", function(goal)
  for name in by_head(goal.head) do
    if name == "p" or name == "q" then return rule[name] {} end
  end
end)

-- Runs `use` in a state of its own.
tactic("nested", function(goal) return try(goal, call.use {}) end)
