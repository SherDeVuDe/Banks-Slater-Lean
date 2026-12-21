import Mathlib

/-!
# Banks set and Slater set of a tournament: definitions

A tournament on `n` players (`Fin n`): for each pair of distinct players exactly one beats the other.
Rankings are lists of players, best first.
-/

namespace BanksSlater

/-- A tournament on players `0, …, n-1`. -/
structure Tournament (n : ℕ) where
  beats : Fin n → Fin n → Bool
  irrefl : ∀ i, beats i i = false
  asymm : ∀ i j, i ≠ j → beats i j = !beats j i

variable {n : ℕ}

@[ext] theorem Tournament.ext' {S T : Tournament n} (h : ∀ i j, S.beats i j = T.beats i j) : S = T := by
  cases S; cases T; congr; funext i j; exact h i j

/-- Number of upsets of the ranking `l` (best first): pairs where `a` is ranked above `b`
but `b` beats `a`. -/
def upsets (T : Tournament n) : List (Fin n) → ℕ
  | [] => 0
  | a :: l => l.countP (fun b => T.beats b a) + upsets T l

/-- `l` is a ranking of all players (each exactly once). -/
def IsOrder (l : List (Fin n)) : Prop := l.Perm (List.finRange n)

/-- A Slater order: a ranking with the fewest upsets. -/
def IsSlaterOrder (T : Tournament n) (l : List (Fin n)) : Prop :=
  IsOrder l ∧ ∀ l', IsOrder l' → upsets T l ≤ upsets T l'

/-- A Slater winner: the top of some Slater order. -/
def SlaterWinner (T : Tournament n) (v : Fin n) : Prop :=
  ∃ l, IsSlaterOrder T (v :: l)

/-- A Banks winner: `v` heads a chain `v :: c` in which every member beats all later members
(a transitive subtournament listed from its top) such that no player beats every member of the chain.
(This is the usual "top of an inclusion-maximal transitive subtournament".) -/
def BanksWinner (T : Tournament n) (v : Fin n) : Prop :=
  ∃ c : List (Fin n), (v :: c).Pairwise (fun a b => T.beats a b = true) ∧
    ∀ z, ∃ x ∈ v :: c, T.beats z x = false

/-- The Banks and Slater sets are disjoint. -/
def Separated (T : Tournament n) : Prop := ∀ v, SlaterWinner T v → ¬ BanksWinner T v

end BanksSlater
