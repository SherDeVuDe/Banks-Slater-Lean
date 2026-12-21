import FE.BanksSlater.Defs

/-!
# Relabelling: without loss of generality the natural ranking is a Slater order
-/

namespace BanksSlater
variable {n : ℕ}

theorem isOrder_iff (l : List (Fin n)) : IsOrder l ↔ l.Nodup ∧ ∀ a, a ∈ l := by
  constructor
  · intro h
    exact ⟨h.nodup_iff.2 (List.nodup_finRange n), fun a => h.mem_iff.2 (List.mem_finRange a)⟩
  · rintro ⟨h1, h2⟩
    exact (List.perm_ext_iff_of_nodup h1 (List.nodup_finRange n)).2 (fun a => by simp [h2 a])

theorem isOrder_map (σ : Fin n ≃ Fin n) {l : List (Fin n)} (h : IsOrder l) : IsOrder (l.map σ) := by
  rw [isOrder_iff] at h ⊢
  refine ⟨h.1.map σ.injective, fun a => ?_⟩
  exact List.mem_map.2 ⟨σ.symm a, h.2 _, by simp⟩

/-- Every tournament has a Slater order. -/
theorem exists_slaterOrder (T : Tournament n) : ∃ l, IsSlaterOrder T l := by
  classical
  have hex : ∃ k, ∃ l, IsOrder l ∧ upsets T l = k := ⟨_, List.finRange n, List.Perm.refl _, rfl⟩
  obtain ⟨l, hl, hk⟩ := Nat.find_spec hex
  refine ⟨l, hl, fun l' hl' => ?_⟩
  rw [hk]
  exact Nat.find_min' hex ⟨l', hl', rfl⟩

/-- Rename the players: player `i` of the new tournament is player `σ i` of the old one. -/
def Tournament.relabel (T : Tournament n) (σ : Fin n ≃ Fin n) : Tournament n where
  beats i j := T.beats (σ i) (σ j)
  irrefl _ := T.irrefl _
  asymm _ _ h := T.asymm _ _ (σ.injective.ne h)

theorem upsets_relabel (T : Tournament n) (σ : Fin n ≃ Fin n) (l : List (Fin n)) :
    upsets (T.relabel σ) l = upsets T (l.map σ) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [upsets, List.map_cons, ih, List.countP_map]
    rfl

theorem slaterWinner_relabel (T : Tournament n) (σ : Fin n ≃ Fin n) (v : Fin n)
    (h : SlaterWinner (T.relabel σ) v) : SlaterWinner T (σ v) := by
  obtain ⟨l, hl, hmin⟩ := h
  refine ⟨l.map σ, isOrder_map σ hl, fun l' hl' => ?_⟩
  have h1 := hmin (l'.map σ.symm) (isOrder_map σ.symm hl')
  rw [upsets_relabel, upsets_relabel] at h1
  simpa [Function.comp_def] using h1

theorem banksWinner_relabel (T : Tournament n) (σ : Fin n ≃ Fin n) (v : Fin n)
    (h : BanksWinner (T.relabel σ) v) : BanksWinner T (σ v) := by
  obtain ⟨c, hc, hz⟩ := h
  refine ⟨c.map σ, ?_, fun z => ?_⟩
  · have : (σ v :: c.map σ) = (v :: c).map σ := rfl
    rw [this, List.pairwise_map]
    exact hc
  · obtain ⟨x, hx, hb⟩ := hz (σ.symm z)
    refine ⟨σ x, ?_, ?_⟩
    · have : (σ v :: c.map σ) = (v :: c).map σ := rfl
      rw [this]; exact List.mem_map_of_mem hx
    · simpa [Tournament.relabel] using hb

theorem separated_relabel (T : Tournament n) (σ : Fin n ≃ Fin n) (h : Separated T) :
    Separated (T.relabel σ) :=
  fun v hs hb => h (σ v) (slaterWinner_relabel T σ v hs) (banksWinner_relabel T σ v hb)

/-- **Normalisation.** If some tournament on `n` players has disjoint Banks and Slater sets, then so
does one in which the natural ranking `0 > 1 > … > n-1` is a Slater order. -/
theorem exists_normalized (T : Tournament n) (hsep : Separated T) :
    ∃ T' : Tournament n, Separated T' ∧ IsSlaterOrder T' (List.finRange n) := by
  obtain ⟨l, hl, hmin⟩ := exists_slaterOrder T
  have hlen : l.length = n := by rw [hl.length_eq, List.length_finRange]
  have hnd : l.Nodup := ((isOrder_iff l).1 hl).1
  let f : Fin n → Fin n := fun i => l[i.val]'(by rw [hlen]; exact i.2)
  have hinj : Function.Injective f := by
    intro i j hij
    have := (hnd.getElem_inj_iff).1 hij
    exact Fin.ext this
  let σ : Fin n ≃ Fin n := Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
  have hmap : (List.finRange n).map σ = l := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_finRange]
      rfl
  refine ⟨T.relabel σ, separated_relabel T σ hsep, List.Perm.refl _, fun l' hl' => ?_⟩
  rw [upsets_relabel, upsets_relabel, hmap]
  exact hmin _ (isOrder_map σ hl')

end BanksSlater
