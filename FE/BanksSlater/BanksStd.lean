import FE.BanksSlater.Defs

/-!
# The Banks set: agreement with the textbook definition

Textbook: `v` is a Banks winner iff `v` is the top of an inclusion-maximal transitive subtournament.
A transitive subtournament is the same thing as a chain (a list in which every member beats all
later members); it is inclusion-maximal iff no further player can be inserted anywhere in the chain.
`BanksWinnerMax` states this; `banksWinner_iff_max` shows it is equivalent to the definition used
in `Defs.lean` (a chain headed by `v` that no player beats entirely).
-/

namespace BanksSlater
variable {n : ℕ}

abbrev Chain (T : Tournament n) (l : List (Fin n)) : Prop :=
  l.Pairwise (fun a b => T.beats a b = true)

/-- `v` heads a chain into which no player can be inserted (an inclusion-maximal transitive
subtournament with top `v`). -/
def BanksWinnerMax (T : Tournament n) (v : Fin n) : Prop :=
  ∃ c : List (Fin n), Chain T (v :: c) ∧
    ¬ ∃ (z : Fin n) (l₁ l₂ : List (Fin n)), v :: c = l₁ ++ l₂ ∧ Chain T (l₁ ++ z :: l₂)

theorem chain_nodup (T : Tournament n) {l : List (Fin n)} (h : Chain T l) : l.Nodup :=
  h.imp (fun {a b} h heq => by subst heq; simp [T.irrefl] at h)

theorem chain_length_le (T : Tournament n) {l : List (Fin n)} (h : Chain T l) : l.length ≤ n := by
  simpa using (chain_nodup T h).length_le_card

theorem banksWinner_iff_max (T : Tournament n) (v : Fin n) :
    BanksWinner T v ↔ BanksWinnerMax T v := by
  constructor
  · intro hB
    -- take an undominated chain headed by `v` of maximal length
    have hex : ∃ k, ∃ c : List (Fin n), c.length = k ∧ Chain T (v :: c) ∧
        ∀ z, ∃ x ∈ v :: c, T.beats z x = false := by
      obtain ⟨c, h1, h2⟩ := hB
      exact ⟨_, c, rfl, h1, h2⟩
    have hbound : ∀ k, (∃ c : List (Fin n), c.length = k ∧ Chain T (v :: c) ∧
        ∀ z, ∃ x ∈ v :: c, T.beats z x = false) → k ≤ n := by
      rintro k ⟨c, rfl, h1, _⟩
      have := chain_length_le T h1
      simp at this; omega
    classical
    obtain ⟨c, hlen, hc, hund⟩ := Nat.findGreatest_spec (P := fun k => ∃ c : List (Fin n),
      c.length = k ∧ Chain T (v :: c) ∧ ∀ z, ∃ x ∈ v :: c, T.beats z x = false)
      (hbound _ hex.choose_spec) hex.choose_spec
    refine ⟨c, hc, ?_⟩
    rintro ⟨z, l₁, l₂, hsplit, hins⟩
    cases l₁ with
    | nil =>
      -- `z` in front: `z` beats the whole chain
      simp only [List.nil_append] at hsplit hins
      obtain ⟨x, hx, hzx⟩ := hund z
      rw [hsplit] at hx
      have := (List.pairwise_cons.1 hins).1 x hx
      simp [hzx] at this
    | cons w l₁ =>
      -- `z` further down: a longer undominated chain headed by `v`
      simp only [List.cons_append, List.cons.injEq] at hsplit
      obtain ⟨rfl, rfl⟩ := hsplit
      have hlong : ∃ c' : List (Fin n), c'.length = (l₁ ++ l₂).length + 1 ∧ Chain T (v :: c') ∧
          ∀ z, ∃ x ∈ v :: c', T.beats z x = false := by
        refine ⟨l₁ ++ z :: l₂, by simp; omega, hins, fun y => ?_⟩
        obtain ⟨x, hx, hyx⟩ := hund y
        refine ⟨x, ?_, hyx⟩
        simp only [List.mem_cons, List.mem_append] at hx ⊢
        tauto
      have hle := Nat.le_findGreatest (P := fun k => ∃ c : List (Fin n),
        c.length = k ∧ Chain T (v :: c) ∧ ∀ z, ∃ x ∈ v :: c, T.beats z x = false)
        (hbound _ hlong) hlong
      omega
  · rintro ⟨c, hc, hmax⟩
    refine ⟨c, hc, fun z => ?_⟩
    by_contra hz
    push Not at hz
    refine hmax ⟨z, [], v :: c, rfl, ?_⟩
    exact List.pairwise_cons.2 ⟨fun x hx => by simpa using hz x hx, hc⟩

end BanksSlater
