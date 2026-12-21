import FE.BanksSlater.Defs

/-!
# Sanity check of the definitions: brute force for n ≤ 5 by kernel computation
-/

namespace BanksSlater
variable {n : ℕ}

theorem slaterWinner_iff (T : Tournament n) (v : Fin n) :
    SlaterWinner T v ↔ ∃ l ∈ (List.finRange n).permutations', l.head? = some v ∧
      ∀ l' ∈ (List.finRange n).permutations', upsets T l ≤ upsets T l' := by
  constructor
  · rintro ⟨l, hl, hmin⟩
    exact ⟨v :: l, List.mem_permutations'.2 hl, rfl, fun l' hl' => hmin l' (List.mem_permutations'.1 hl')⟩
  · rintro ⟨l, hl, hh, hmin⟩
    cases l with
    | nil => simp at hh
    | cons a l =>
      simp at hh; subst hh
      exact ⟨l, List.mem_permutations'.1 hl, fun l' hl' => hmin l' (List.mem_permutations'.2 hl')⟩

theorem banksWinner_iff (T : Tournament n) (v : Fin n) :
    BanksWinner T v ↔ ∃ c ∈ (List.finRange n).sublists.flatMap List.permutations',
      (v :: c).Pairwise (fun a b => T.beats a b = true) ∧
      ∀ z ∈ List.finRange n, ∃ x ∈ v :: c, T.beats z x = false := by
  constructor
  · rintro ⟨c, hp, hz⟩
    refine ⟨c, ?_, hp, fun z _ => hz z⟩
    have hnd : (v :: c).Nodup := hp.imp (fun {a b} h heq => by subst heq; simp [T.irrefl] at h)
    have hc : c.Nodup := (List.nodup_cons.1 hnd).2
    rw [List.mem_flatMap]
    refine ⟨(List.finRange n).filter (· ∈ c), ?_, ?_⟩
    · exact List.mem_sublists.2 List.filter_sublist
    · rw [List.mem_permutations']
      exact (List.perm_ext_iff_of_nodup hc ((List.nodup_finRange n).filter _)).2 (fun a => by simp)
  · rintro ⟨c, _, hp, hz⟩
    exact ⟨c, hp, fun z => hz z (List.mem_finRange z)⟩

instance (T : Tournament n) (v : Fin n) : Decidable (SlaterWinner T v) :=
  decidable_of_iff _ (slaterWinner_iff T v).symm

instance (T : Tournament n) (v : Fin n) : Decidable (BanksWinner T v) :=
  decidable_of_iff _ (banksWinner_iff T v).symm

/-- Some Slater winner is a Banks winner. -/
def Meets (T : Tournament n) : Prop := ∃ v ∈ List.finRange n, SlaterWinner T v ∧ BanksWinner T v

instance (T : Tournament n) : Decidable (Meets T) := by unfold Meets; infer_instance

/-- Position of the pair `i < j` in the code of a tournament. -/
def idx (i j : ℕ) : ℕ := j * (j - 1) / 2 + i

/-- The tournament whose result for the pair `i < j` is bit `idx i j` of `code`. -/
def ofCode (n : ℕ) (code : ℕ) : Tournament n where
  beats i j := if i.val < j.val then code.testBit (idx i j)
    else if j.val < i.val then !code.testBit (idx j i) else false
  irrefl := by intro i; simp
  asymm := by
    intro i j h
    have h' : i.val ≠ j.val := Fin.val_ne_of_ne h
    rcases Nat.lt_or_gt_of_ne h' with h | h <;> simp [h, Nat.lt_asymm h]

/-- Every tournament is `ofCode n code` for some `code < 2 ^ m`, provided `idx` is injective and `< m`
on pairs `i < j < n` (checked by `decide` for each concrete `n`). -/
theorem forall_of_codes (m : ℕ) (hlt : ∀ i j : Fin n, i < j → idx i j < m)
    (hinj : ∀ i j i' j' : Fin n, i < j → i' < j' → idx i j = idx i' j' → i = i' ∧ j = j')
    (P : Tournament n → Prop) (h : ∀ code < 2 ^ m, P (ofCode n code)) : ∀ T, P T := by
  intro T
  let f : Fin m → Bool := fun k => decide (∃ i j : Fin n, i < j ∧ idx i j = k.val ∧ T.beats i j = true)
  have key : ∀ i j : Fin n, i < j → (Nat.ofBits f).testBit (idx i j) = T.beats i j := by
    intro i j hij
    rw [Nat.testBit_ofBits_lt _ _ (hlt i j hij)]
    cases hb : T.beats i j
    · simp only [f, decide_eq_false_iff_not]
      rintro ⟨i', j', h1, h2, h3⟩
      obtain ⟨rfl, rfl⟩ := hinj i' j' i j h1 hij h2
      simp [hb] at h3
    · simp only [f, decide_eq_true_eq]
      exact ⟨i, j, hij, rfl, hb⟩
  have hT : ofCode n (Nat.ofBits f) = T := by
    ext i j
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [ofCode, hij, key i j hij]
    · subst hij; simp [ofCode, T.irrefl]
    · simp [ofCode, hij, not_lt_of_gt hij, key j i hij, T.asymm i j (ne_of_gt hij)]
  rw [← hT]
  exact h _ (Nat.ofBits_lt_two_pow f)

/-- The least number of upsets over all rankings (computed once). -/
def minUps (T : Tournament n) : ℕ :=
  (((List.finRange n).permutations').map (upsets T)).foldl min (upsets T (List.finRange n))

theorem foldl_min_le (L : List ℕ) (a : ℕ) : L.foldl min a ≤ a ∧ ∀ x ∈ L, L.foldl min a ≤ x := by
  induction L generalizing a with
  | nil => simp
  | cons b L ih =>
    obtain ⟨h1, h2⟩ := ih (min a b)
    refine ⟨le_trans h1 (min_le_left _ _), ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans h1 (min_le_right _ _)
    · exact h2 x hx

/-- Efficient Boolean test: some ranking attains the least number of upsets and its top is a Banks winner. -/
def check (T : Tournament n) : Bool :=
  ((List.finRange n).permutations').any fun l =>
    decide (upsets T l ≤ minUps T) && match l with
      | [] => false
      | v :: _ => decide (BanksWinner T v)

theorem meets_of_check (T : Tournament n) (h : check T = true) : Meets T := by
  unfold check at h
  rw [List.any_eq_true] at h
  obtain ⟨l, hl, h⟩ := h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hmin, hb⟩ := h
  cases l with
  | nil => simp at hb
  | cons v l =>
    simp only [decide_eq_true_eq] at hb
    refine ⟨v, List.mem_finRange v, ⟨l, List.mem_permutations'.1 hl, ?_⟩, hb⟩
    intro l' hl'
    refine le_trans hmin ((foldl_min_le _ _).2 _ ?_)
    exact List.mem_map.2 ⟨l', List.mem_permutations'.2 hl', rfl⟩

theorem meets_1 : ∀ T : Tournament 1, Meets T :=
  forall_of_codes 0 (by decide) (by decide) _ (fun c hc => meets_of_check _
    ((by decide +kernel : ∀ c < 2 ^ 0, check (ofCode 1 c) = true) c hc))
theorem meets_2 : ∀ T : Tournament 2, Meets T :=
  forall_of_codes 1 (by decide) (by decide) _ (fun c hc => meets_of_check _
    ((by decide +kernel : ∀ c < 2 ^ 1, check (ofCode 2 c) = true) c hc))
theorem meets_3 : ∀ T : Tournament 3, Meets T :=
  forall_of_codes 3 (by decide) (by decide) _ (fun c hc => meets_of_check _
    ((by decide +kernel : ∀ c < 2 ^ 3, check (ofCode 3 c) = true) c hc))
theorem meets_4 : ∀ T : Tournament 4, Meets T :=
  forall_of_codes 6 (by decide) (by decide) _ (fun c hc => meets_of_check _
    ((by decide +kernel : ∀ c < 2 ^ 6, check (ofCode 4 c) = true) c hc))
theorem chk5_0 : ∀ c < 128, check (ofCode 5 (c + 0)) = true := by decide +kernel
theorem chk5_1 : ∀ c < 128, check (ofCode 5 (c + 128)) = true := by decide +kernel
theorem chk5_2 : ∀ c < 128, check (ofCode 5 (c + 256)) = true := by decide +kernel
theorem chk5_3 : ∀ c < 128, check (ofCode 5 (c + 384)) = true := by decide +kernel
theorem chk5_4 : ∀ c < 128, check (ofCode 5 (c + 512)) = true := by decide +kernel
theorem chk5_5 : ∀ c < 128, check (ofCode 5 (c + 640)) = true := by decide +kernel
theorem chk5_6 : ∀ c < 128, check (ofCode 5 (c + 768)) = true := by decide +kernel
theorem chk5_7 : ∀ c < 128, check (ofCode 5 (c + 896)) = true := by decide +kernel

theorem chk5 : ∀ c < 2 ^ 10, check (ofCode 5 c) = true := by
  intro c hc
  have hc' : c < 1024 := hc
  rcases (by omega : (0 ≤ c ∧ c < 128) ∨ (128 ≤ c ∧ c < 256) ∨ (256 ≤ c ∧ c < 384) ∨ (384 ≤ c ∧ c < 512) ∨ (512 ≤ c ∧ c < 640) ∨ (640 ≤ c ∧ c < 768) ∨ (768 ≤ c ∧ c < 896) ∨ (896 ≤ c ∧ c < 1024)) with h | h | h | h | h | h | h | h
  · have h := chk5_0 (c - 0) (by omega)
    rwa [show c - 0 + 0 = c by omega] at h
  · have h := chk5_1 (c - 128) (by omega)
    rwa [show c - 128 + 128 = c by omega] at h
  · have h := chk5_2 (c - 256) (by omega)
    rwa [show c - 256 + 256 = c by omega] at h
  · have h := chk5_3 (c - 384) (by omega)
    rwa [show c - 384 + 384 = c by omega] at h
  · have h := chk5_4 (c - 512) (by omega)
    rwa [show c - 512 + 512 = c by omega] at h
  · have h := chk5_5 (c - 640) (by omega)
    rwa [show c - 640 + 640 = c by omega] at h
  · have h := chk5_6 (c - 768) (by omega)
    rwa [show c - 768 + 768 = c by omega] at h
  · have h := chk5_7 (c - 896) (by omega)
    rwa [show c - 896 + 896 = c by omega] at h

theorem meets_5 : ∀ T : Tournament 5, Meets T :=
  forall_of_codes 10 (by decide) (by decide) _ (fun c hc => meets_of_check _ (chk5 c hc))

/-- Every tournament on 1 to 5 players has a Slater winner that is a Banks winner. -/
theorem meets_le_5 (n : ℕ) (h1 : 1 ≤ n) (h5 : n ≤ 5) (T : Tournament n) :
    ∃ v, SlaterWinner T v ∧ BanksWinner T v := by
  have h : Meets T := by
    interval_cases n
    · exact meets_1 T
    · exact meets_2 T
    · exact meets_3 T
    · exact meets_4 T
    · exact meets_5 T
  obtain ⟨v, _, hv⟩ := h
  exact ⟨v, hv⟩

#print axioms meets_le_5

end BanksSlater
