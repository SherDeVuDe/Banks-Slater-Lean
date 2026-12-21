import FE.BanksSlater.Check

namespace BanksSlater

/-! Certificate for n = 6, generated from certnb6.jsonl by gencert.py: (0, [], p) = order p; (1, c, []) = lad0 c; (2, c, p) = ladv c p. -/

def raw6_0 : List (Nat × List Nat × List Nat) := [
  (1, [0], []),
  (1, [0, 1], []),
  (1, [0, 2], []),
  (0, [], [2, 0, 3, 4, 5, 1]),
  (0, [], [2, 4, 0, 1, 3, 5]),
  (1, [0, 1, 2], []),
  (2, [1, 3, 4], [1, 4, 0, 2, 3, 5]),
  (2, [4, 0], [4, 0, 1, 2, 3, 5]),
  (1, [0, 1, 3], []),
  (2, [1, 2], [1, 2, 0, 3, 4, 5]),
  (2, [2, 0], [2, 0, 1, 3, 4, 5])]

def raw6 : List (Nat × List Nat × List Nat) :=
  raw6_0

def cert6 : List (Line 6) := moves 6 ++ raw6.map (toLine (by decide))

end BanksSlater
