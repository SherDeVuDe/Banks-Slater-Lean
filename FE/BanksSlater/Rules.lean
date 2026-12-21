import FE.BanksSlater.Defs

/-!
# Soundness of the rules behind the SAT certificate (general n)

Setting: `T` is a tournament whose Banks and Slater sets are disjoint (`Separated T`) and the
natural ranking `0 > 1 > … > n-1` (`List.finRange n`) is a Slater order.
-/

namespace BanksSlater
variable {n : ℕ}

/-! ## Counting form of "ranking `l` versus the natural ranking" (rule A) -/

/-- Number of pairs that the ranking `l` orders against the natural order
(the later one has the smaller label). -/
def rev : List (Fin n) → ℕ
  | [] => 0
  | x :: l => l.countP (fun b => decide (b < x)) + rev l

/-- Among the pairs counted by `rev`, those won by the player with the smaller label. -/
def revWon (T : Tournament n) : List (Fin n) → ℕ
  | [] => 0
  | x :: l => l.countP (fun b => decide (b < x) && T.beats b x) + revWon T l

/-- Upsets of the natural order restricted to the members of `l` (symmetric in `l`). -/
def natUps (T : Tournament n) : List (Fin n) → ℕ
  | [] => 0
  | x :: l => l.countP (fun b => decide (x < b) && T.beats b x)
      + l.countP (fun b => decide (b < x) && T.beats x b) + natUps T l

theorem countP_identity (T : Tournament n) (x : Fin n) (l : List (Fin n)) (hx : x ∉ l) :
    l.countP (fun b => T.beats b x) + l.countP (fun b => decide (b < x))
      = l.countP (fun b => decide (x < b) && T.beats b x)
        + l.countP (fun b => decide (b < x) && T.beats x b)
        + 2 * l.countP (fun b => decide (b < x) && T.beats b x) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have hbx : b ≠ x := fun h => hx (by simp [h])
    have hx' : x ∉ l := fun h => hx (by simp [h])
    have ih := ih hx'
    have has := T.asymm x b (Ne.symm hbx)
    simp only [List.countP_cons]
    rcases lt_or_gt_of_ne hbx with h | h
    · have h' : ¬ x < b := not_lt_of_gt h
      cases hb : T.beats b x <;> simp [hb, h, h', has] <;> omega
    · have h' : ¬ b < x := not_lt_of_gt h
      cases hb : T.beats b x <;> simp [hb, h, h', has] <;> omega

theorem upsets_add_rev_aux (T : Tournament n) (l : List (Fin n)) (hl : l.Nodup) :
    upsets T l + rev l = natUps T l + 2 * revWon T l := by
  induction l with
  | nil => simp [upsets, rev, natUps, revWon]
  | cons x l ih =>
    have h1 := countP_identity T x l (List.nodup_cons.1 hl).1
    have h2 := ih (List.nodup_cons.1 hl).2
    simp only [upsets, rev, natUps, revWon]
    omega

theorem natUps_perm (T : Tournament n) {l l' : List (Fin n)} (h : l.Perm l') :
    natUps T l = natUps T l' := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [natUps, h.countP_eq, ih]
  | swap x y l =>
    simp only [natUps, List.countP_cons]
    have := T.asymm x y
    by_cases hxy : x = y
    · subst hxy; simp
    · rcases lt_or_gt_of_ne hxy with h | h
      · have h' : ¬ y < x := not_lt_of_gt h
        simp [h, h']; omega
      · have h' : ¬ x < y := not_lt_of_gt h
        simp [h, h']; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem rev_eq_zero_of_sorted (l : List (Fin n)) (h : l.Pairwise (· < ·)) : rev l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    simp only [rev, ih h.2, Nat.add_zero, List.countP_eq_zero]
    intro b hb
    simpa using not_lt_of_gt (h.1 b hb)

theorem revWon_le_rev (T : Tournament n) (l : List (Fin n)) : revWon T l ≤ rev l := by
  induction l with
  | nil => simp [revWon, rev]
  | cons x l ih =>
    simp only [revWon, rev]
    have : l.countP (fun b => decide (b < x) && T.beats b x) ≤ l.countP (fun b => decide (b < x)) :=
      List.countP_mono_left (by intro b _; simp; intro h _; exact h)
    omega

/-- **Rule A, counting form.** For every ranking `l`:
`upsets(l) + rev(l) = upsets(natural ranking) + 2 * revWon(l)`. -/
theorem upsets_add_rev (T : Tournament n) (l : List (Fin n)) (hl : IsOrder l) :
    upsets T l + rev l = upsets T (List.finRange n) + 2 * revWon T l := by
  have h1 := upsets_add_rev_aux T l (hl.nodup_iff.2 (List.nodup_finRange n))
  have h2 := upsets_add_rev_aux T (List.finRange n) (List.nodup_finRange n)
  have h3 : rev (List.finRange n) = 0 := rev_eq_zero_of_sorted _ (List.pairwise_lt_finRange n)
  have h4 := revWon_le_rev T (List.finRange n)
  have h5 := natUps_perm T hl
  omega

/-- **Rule A.** If the natural ranking is a Slater order then, for every ranking `l`, at least half
of the pairs that `l` reverses are won by the player with the smaller label. -/
theorem ruleA (T : Tournament n) (hid : IsSlaterOrder T (List.finRange n))
    (l : List (Fin n)) (hl : IsOrder l) : rev l ≤ 2 * revWon T l := by
  have h1 := upsets_add_rev T l hl
  have h2 := hid.2 l hl
  omega

/-- **Rule C.** If `v` is not a Banks winner, every chain headed by `v` has a common dominator. -/
theorem ruleC (T : Tournament n) (v : Fin n) (hv : ¬ BanksWinner T v) (c : List (Fin n))
    (hc : (v :: c).Pairwise (fun a b => T.beats a b = true)) :
    ∃ z, ∀ x ∈ v :: c, T.beats z x = true := by
  by_contra hcon
  refine hv ⟨c, hc, fun z => ?_⟩
  by_contra hz
  refine hcon ⟨z, fun x hx => ?_⟩
  by_contra hx'
  exact hz ⟨x, hx, by simpa using hx'⟩

/-- **Rule C for player 0** (top of the natural ranking, which is a Slater order). -/
theorem ruleC0 (T : Tournament (n + 1)) (hsep : Separated T)
    (hid : IsSlaterOrder T (List.finRange (n + 1))) (c : List (Fin (n + 1)))
    (hc : ((0 : Fin (n + 1)) :: c).Pairwise (fun a b => T.beats a b = true)) :
    ∃ z, ∀ x ∈ (0 : Fin (n + 1)) :: c, T.beats z x = true := by
  refine ruleC T 0 (hsep 0 ⟨(List.finRange n).map Fin.succ, ?_⟩) c hc
  rwa [← List.finRange_succ]

/-- **Rule D.** If a chain headed by `v` is transitive and has no common dominator, then every
ranking `v :: l` headed by `v` reverses pairs of which strictly more than half are won by the
smaller label (i.e. it has strictly more upsets than the natural ranking). -/
theorem ruleD (T : Tournament n) (hsep : Separated T) (hid : IsSlaterOrder T (List.finRange n))
    (v : Fin n) (c l : List (Fin n)) (hl : IsOrder (v :: l))
    (hc : (v :: c).Pairwise (fun a b => T.beats a b = true))
    (hdom : ¬ ∃ z, ∀ x ∈ v :: c, T.beats z x = true) :
    rev (v :: l) < 2 * revWon T (v :: l) := by
  have hB : BanksWinner T v := by
    by_contra hv
    exact hdom (ruleC T v hv c hc)
  have hS : ¬ SlaterWinner T v := fun h => hsep v h hB
  have h1 := upsets_add_rev T (v :: l) hl
  by_contra hlt
  refine hS ⟨l, hl, fun l' hl' => ?_⟩
  have := hid.2 l' hl'
  omega

end BanksSlater
