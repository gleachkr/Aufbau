-- The proofs of lib/lua_use.auf still check: this is not for them.
assert(LOOK.P == "p")
LOOK.P = nil
LOOK.Q = "q"
function key(name, conclusion) return conclusion.head == "Q" and "Q" or nil end
