import FE.BanksSlater.Defs

/-!
# A 14-player tournament with disjoint Banks and Slater sets

The tournament `T14` is the one in `league14.txt` (found by our SAT search; Östergård and
Vaskelainen (2010) were the first to exhibit a 14-player example). Slater set `{0}`, Banks set
`{1, 3, 7, 8, 13}`.

* "player `v ≠ 0` is not a Slater winner" is proved from a table `tbl` of lower bounds indexed by
  sets of players (bit masks): `tbl[S] ≤` upsets of any ranking of `S`. The table is *checked*, not
  trusted: only the local inequality `tbl[S ∪ {x}] ≤ (members of S beating x) + tbl[S]` is needed.
* "player 0 is not a Banks winner" is proved by enumerating all chains among the players 0 beats.
-/

namespace BanksSlater
variable {n : ℕ}

/-! ## Lower bounds on upsets from a checked table -/

def maskOf : List (Fin n) → ℕ
  | [] => 0
  | a :: l => maskOf l ||| 2 ^ a.val

theorem testBit_maskOf (l : List (Fin n)) (y : Fin n) :
    (maskOf l).testBit y.val = decide (y ∈ l) := by
  induction l with
  | nil => simp [maskOf]
  | cons a l ih =>
    simp only [maskOf, Nat.testBit_or, ih, Nat.testBit_two_pow, List.mem_cons]
    by_cases h : y = a
    · subst h; simp
    · have h' : ¬ a.val = y.val := fun e => h (Fin.ext e.symm)
      simp [h, h']

theorem maskOf_lt (l : List (Fin n)) : maskOf l < 2 ^ n := by
  induction l with
  | nil => simp [maskOf]
  | cons a l ih => exact Nat.or_lt_two_pow ih (Nat.pow_lt_pow_right (by omega) a.2)

/-- Number of members of the set `S` (a bit mask) that beat `x`. -/
def cost (T : Tournament n) (S : ℕ) (x : Fin n) : ℕ :=
  (List.finRange n).countP (fun y => S.testBit y.val && T.beats y x)

theorem countP_mem (l : List (Fin n)) (hl : l.Nodup) (p : Fin n → Bool) :
    (List.finRange n).countP (fun y => decide (y ∈ l) && p y) = l.countP p := by
  have hperm : ((List.finRange n).filter (fun y => decide (y ∈ l))).Perm l :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) hl).2 (by simp)
  rw [← hperm.countP_eq, List.countP_filter]
  congr 1
  funext y
  exact Bool.and_comm _ _

theorem cost_maskOf (T : Tournament n) (l : List (Fin n)) (hl : l.Nodup) (x : Fin n) :
    cost T (maskOf l) x = l.countP (fun y => T.beats y x) := by
  unfold cost
  simp only [testBit_maskOf]
  exact countP_mem l hl _

/-- The table satisfies the local inequalities. -/
def TblOk (T : Tournament n) (tbl : Array ℕ) : Prop :=
  tbl.getD 0 0 = 0 ∧ ∀ S < 2 ^ n, ∀ x ∈ List.finRange n, S.testBit x.val = false →
    tbl.getD (S ||| 2 ^ x.val) 0 ≤ cost T S x + tbl.getD S 0

instance (T : Tournament n) (tbl : Array ℕ) : Decidable (TblOk T tbl) := by
  unfold TblOk; infer_instance

theorem tbl_le_upsets (T : Tournament n) (tbl : Array ℕ) (hok : TblOk T tbl)
    (l : List (Fin n)) (hl : l.Nodup) : tbl.getD (maskOf l) 0 ≤ upsets T l := by
  induction l with
  | nil => simp [maskOf, hok.1]
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    have h1 := hok.2 (maskOf l) (maskOf_lt l) a (List.mem_finRange a)
      (by rw [testBit_maskOf]; simp [ha])
    rw [cost_maskOf T l hl'] at h1
    have h2 := ih hl'
    simp only [maskOf, upsets]
    omega

/-- Every ranking headed by `v` has more upsets than the natural ranking (as certified by `tbl`). -/
def HeadOk (T : Tournament n) (tbl : Array ℕ) (v : Fin n) : Prop :=
  ∀ S < 2 ^ n, (S.testBit v.val = false ∧
      (List.finRange n).all (fun y => y == v || S.testBit y.val) = true) →
    upsets T (List.finRange n) < cost T S v + tbl.getD S 0

instance (T : Tournament n) (tbl : Array ℕ) (v : Fin n) : Decidable (HeadOk T tbl v) := by
  unfold HeadOk; infer_instance

theorem not_slaterWinner_of_headOk (T : Tournament n) (tbl : Array ℕ) (hok : TblOk T tbl)
    (v : Fin n) (hv : HeadOk T tbl v) : ¬ SlaterWinner T v := by
  rintro ⟨l, hl, hmin⟩
  have hnd : (v :: l).Nodup := hl.nodup_iff.2 (List.nodup_finRange n)
  obtain ⟨hvl, hl'⟩ := List.nodup_cons.1 hnd
  have h1 := hv (maskOf l) (maskOf_lt l) ⟨by rw [testBit_maskOf]; simp [hvl], by
    rw [List.all_eq_true]
    intro y _
    rw [testBit_maskOf]
    have : y ∈ v :: l := hl.mem_iff.2 (List.mem_finRange y)
    by_cases hy : y = v
    · simp [hy]
    · simpa [hy] using this⟩
  rw [cost_maskOf T l hl'] at h1
  have h2 := tbl_le_upsets T tbl hok l hl'
  have h3 := hmin (List.finRange n) (List.Perm.refl _)
  simp only [upsets] at h3
  omega

/-- A table of lower bounds, computed by dynamic programming over sets. Nothing about this function
is trusted: its output is checked by `TblOk`. -/
def computeTbl (T : Tournament n) : Array ℕ :=
  (List.range (2 ^ n)).foldl (fun tbl S =>
    tbl.push (if S = 0 then 0 else
      ((List.finRange n).filter (fun x => S.testBit x.val)).foldl
        (fun m x => min m (cost T (S ^^^ 2 ^ x.val) x + tbl.getD (S ^^^ 2 ^ x.val) 0)) (n * n))) #[]

/-! ## Banks winners: chains live among the players that `v` beats -/

theorem banksWinner_iff_out (T : Tournament n) (v : Fin n) :
    BanksWinner T v ↔
      ∃ c ∈ ((List.finRange n).filter (fun x => T.beats v x)).sublists.flatMap List.permutations',
        (v :: c).Pairwise (fun a b => T.beats a b = true) ∧
        ∀ z ∈ List.finRange n, ∃ x ∈ v :: c, T.beats z x = false := by
  constructor
  · rintro ⟨c, hp, hz⟩
    refine ⟨c, ?_, hp, fun z _ => hz z⟩
    have hnd : (v :: c).Nodup := hp.imp (fun {a b} h heq => by subst heq; simp [T.irrefl] at h)
    have hc : c.Nodup := (List.nodup_cons.1 hnd).2
    have hvc := (List.pairwise_cons.1 hp).1
    rw [List.mem_flatMap]
    refine ⟨(List.finRange n).filter (· ∈ c), ?_, ?_⟩
    · rw [List.mem_sublists]
      exact List.monotone_filter_right _ (fun x hx => hvc x (by simpa using hx))
    · rw [List.mem_permutations']
      exact (List.perm_ext_iff_of_nodup hc ((List.nodup_finRange n).filter _)).2 (fun a => by simp)
  · rintro ⟨c, _, hp, hz⟩
    exact ⟨c, hp, fun z => hz z (List.mem_finRange z)⟩

instance decBanksOut (T : Tournament n) (v : Fin n) : Decidable (BanksWinner T v) :=
  decidable_of_iff _ (banksWinner_iff_out T v).symm

/-! ## The 14-player tournament -/

/-- Row `i` is the bit mask of the players that `i` beats (from `league14.txt`). -/
def masks14 : List ℕ :=
  [0x1336, 0xc7c, 0xc78, 0x3ff1, 0x17e0, 0x1fc0, 0x3781, 0x1f07, 0x3e06, 0x3c06, 0x3801, 0x3051,
   0x2006, 0xb7]

def T14 : Tournament 14 where
  beats i j := (masks14.getD i.val 0).testBit j.val
  irrefl := by decide +kernel
  asymm := by decide +kernel

set_option trustEvalAsAxioms true in
theorem tblOk14 : TblOk T14 (computeTbl T14) := by native_decide

set_option trustEvalAsAxioms true in
theorem headOk14 : ∀ v ∈ List.finRange 14, v ≠ 0 → HeadOk T14 (computeTbl T14) v := by native_decide

set_option maxRecDepth 100000 in
theorem not_banks14_0 : ¬ BanksWinner T14 0 := by decide +kernel

/-- The Banks and Slater sets of `T14` are disjoint. -/
theorem separated14 : Separated T14 := by
  intro v hs hb
  by_cases hv : v = 0
  · subst hv; exact not_banks14_0 hb
  · exact not_slaterWinner_of_headOk T14 _ tblOk14 v (headOk14 v (List.mem_finRange v) hv) hs

#print axioms separated14

end BanksSlater
