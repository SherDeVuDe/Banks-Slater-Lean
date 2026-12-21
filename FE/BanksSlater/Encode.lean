import FE.BanksSlater.Rules

/-!
# The clause set built from a certificate, and its soundness

Variables are *self-describing* (each carries its meaning), so that the soundness of every clause
is a statement about tournaments only. `sem T` is the intended assignment for a tournament `T`.
-/

namespace BanksSlater
variable {n : ℕ}

/-- Propositional variables. -/
inductive Var (n : ℕ) where
  /-- `a` beats `b` -/
  | arc (a b : Fin n)
  /-- `z` beats every member of the chain `c` -/
  | dom (z : Fin n) (c : List (Fin n))
  /-- among the first `i` pairs reversed by the ranking `p`, more than `j` are won by the smaller label -/
  | cnt (p : List (Fin n)) (i j : ℕ)
  /-- the ranking `p` has strictly more upsets than the natural ranking -/
  | strict (p : List (Fin n))
  deriving DecidableEq, Hashable

abbrev Lit (n : ℕ) := Var n × Bool
abbrev Cl (n : ℕ) := List (Lit n)

/-- The pairs `(b, x)` with `b < x` that the ranking places in the order `x` before `b`. -/
def lits : List (Fin n) → List (Fin n × Fin n)
  | [] => []
  | x :: l => (l.filter (fun b => decide (b < x))).map (fun b => (b, x)) ++ lits l

theorem length_lits (l : List (Fin n)) : (lits l).length = rev l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [lits, rev, List.countP_eq_length_filter, ih]

theorem countP_lits (T : Tournament n) (l : List (Fin n)) :
    (lits l).countP (fun q => T.beats q.1 q.2) = revWon T l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [lits, revWon, List.countP_append, List.countP_map, List.countP_filter, ih,
      Function.comp_def]
    congr 2
    funext b
    exact Bool.and_comm _ _

def cntUpTo (T : Tournament n) (p : List (Fin n)) (i : ℕ) : ℕ :=
  ((lits p).take i).countP (fun q => T.beats q.1 q.2)

/-- The intended assignment. -/
def sem (T : Tournament n) : Var n → Bool
  | .arc a b => T.beats a b
  | .dom z c => c.all (fun x => T.beats z x)
  | .cnt p i j => decide (j < cntUpTo T p i)
  | .strict p => decide (rev p < 2 * revWon T p)

@[simp] theorem sem_arc (T : Tournament n) (a b : Fin n) : sem T (.arc a b) = T.beats a b := rfl
@[simp] theorem sem_dom (T : Tournament n) (z : Fin n) (c : List (Fin n)) :
    sem T (.dom z c) = c.all (fun x => T.beats z x) := rfl
@[simp] theorem sem_cnt (T : Tournament n) (p : List (Fin n)) (i j : ℕ) :
    sem T (.cnt p i j) = decide (j < cntUpTo T p i) := rfl
@[simp] theorem sem_strict (T : Tournament n) (p : List (Fin n)) :
    sem T (.strict p) = decide (rev p < 2 * revWon T p) := rfl

def evalCl (a : Var n → Bool) (c : Cl n) : Bool := c.any (fun l => a l.1 == l.2)

/-- The literal "`a` beats `b`", using only arc variables with increasing labels. -/
def lit (a b : Fin n) : Lit n := if b < a then (.arc b a, false) else (.arc a b, true)

theorem sem_lit (T : Tournament n) (a b : Fin n) : (sem T (lit a b).1 == (lit a b).2) = T.beats a b := by
  unfold lit
  split
  · rename_i h
    simp [T.asymm a b (ne_of_gt h)]
  · simp

theorem cntUpTo_succ (T : Tournament n) (p : List (Fin n)) (i : ℕ) (q : Fin n × Fin n)
    (h : (lits p)[i]? = some q) :
    cntUpTo T p (i + 1) = cntUpTo T p i + (if T.beats q.1 q.2 then 1 else 0) := by
  unfold cntUpTo
  rw [List.take_add_one, h]
  simp [List.countP_append, List.countP_cons]

theorem cntUpTo_le (T : Tournament n) (p : List (Fin n)) (i : ℕ) : cntUpTo T p i ≤ i := by
  unfold cntUpTo
  exact le_trans List.countP_le_length (by simp)

theorem cntUpTo_len (T : Tournament n) (p : List (Fin n)) :
    cntUpTo T p (lits p).length = revWon T p := by
  unfold cntUpTo
  rw [List.take_length, countP_lits]

/-- Clauses forcing "`guard` or at least `k` of the pairs reversed by `p` are won by the smaller
label" (a sequential counter; only the implications needed for this direction). -/
def atLeast (p : List (Fin n)) (k : ℕ) (guard : Cl n) : List (Cl n) :=
  (if k = 0 then [] else if (lits p).length < k then [guard]
    else [guard ++ [(.cnt p (lits p).length (k - 1), true)]]) ++
  (List.range (lits p).length).flatMap (fun i =>
    match (lits p)[i]? with
    | none => []
    | some q =>
      (List.range k).flatMap (fun j =>
        if j ≤ i ∧ k + i ≤ j + (lits p).length then
          [(.cnt p (i + 1) j, false) :: lit q.1 q.2 :: (if j < i then [(.cnt p i j, true)] else [])] ++
          (if 0 < j then [[(.cnt p (i + 1) j, false), (.cnt p i (j - 1), true)]] else [])
        else []))

theorem atLeast_sound (T : Tournament n) (p : List (Fin n)) (k : ℕ) (guard : Cl n)
    (h : evalCl (sem T) guard = true ∨ k ≤ revWon T p) :
    ∀ c ∈ atLeast p k guard, evalCl (sem T) c = true := by
  intro c hc
  have hrw := revWon_le_rev T p
  have hlen := length_lits p
  simp only [atLeast, List.mem_append] at hc
  rcases hc with hc | hc
  · split_ifs at hc with h0 h1
    · simp at hc
    · simp only [List.mem_singleton] at hc
      subst hc
      rcases h with h | h
      · exact h
      · omega
    · simp only [List.mem_singleton] at hc
      subst hc
      rcases h with h | h
      · simp only [evalCl, List.any_append] at h ⊢
        simp [h]
      · simp only [evalCl, List.any_append, List.any_cons, List.any_nil, sem_cnt, cntUpTo_len]
        simp
        right; omega
  · simp only [List.mem_flatMap, List.mem_range] at hc
    obtain ⟨i, _, hc⟩ := hc
    split at hc
    · simp at hc
    · rename_i q hq
      simp only [List.mem_flatMap, List.mem_range] at hc
      obtain ⟨j, _, hc⟩ := hc
      have hs := cntUpTo_succ T p i q hq
      have hle := cntUpTo_le T p i
      split_ifs at hc with hcond hji hj0 hj0
      all_goals simp only [List.mem_append, List.mem_singleton, List.mem_cons, List.not_mem_nil,
        or_false, List.append_nil] at hc
      all_goals rcases hc with hc | hc
      all_goals (try subst hc)
      all_goals (try simp at hc)
      all_goals
        simp only [evalCl, List.any_cons, List.any_nil, sem_cnt, sem_lit, Bool.or_false]
        cases hb : T.beats q.1 q.2 <;> simp [hb] at hs ⊢ <;> omega

/-- Negations of "earlier member beats later member" over all pairs of the chain. -/
def pairsNeg : List (Fin n) → Cl n
  | [] => []
  | x :: l => l.map (fun b => ((lit x b).1, !(lit x b).2)) ++ pairsNeg l

theorem pairsNeg_sound (T : Tournament n) (c : List (Fin n)) :
    evalCl (sem T) (pairsNeg c) = true ∨ c.Pairwise (fun a b => T.beats a b = true) := by
  induction c with
  | nil => right; exact List.Pairwise.nil
  | cons x l ih =>
    rcases ih with ih | ih
    · left
      simp only [evalCl, pairsNeg, List.any_append] at ih ⊢
      simp [ih]
    · by_cases hx : ∀ b ∈ l, T.beats x b = true
      · right; exact List.pairwise_cons.2 ⟨hx, ih⟩
      · left
        push Not at hx
        obtain ⟨b, hb, hxb⟩ := hx
        simp only [evalCl, pairsNeg, List.any_append, List.any_map, Bool.or_eq_true, List.any_eq_true]
        left
        refine ⟨b, hb, ?_⟩
        have := sem_lit T x b
        simp only [Function.comp]
        cases h1 : sem T (lit x b).1 <;> cases h2 : (lit x b).2 <;> simp [h1, h2] at this ⊢ <;>
          simp [this] at hxb

/-- "If the chain `c` is transitive in the listed order then `extra` holds or some player beats all
of `c`", with the definitions of the dominator variables. -/
def chainClauses (c : List (Fin n)) (extra : Cl n) : List (Cl n) :=
  (extra ++ pairsNeg c ++
    ((List.finRange n).filter (fun z => decide (z ∉ c))).map (fun z => (Var.dom z c, true))) ::
  ((List.finRange n).filter (fun z => decide (z ∉ c))).flatMap
    (fun z => c.map (fun x => [(Var.dom z c, false), lit z x]))

theorem chainClauses_sound (T : Tournament n) (c : List (Fin n)) (extra : Cl n)
    (h : evalCl (sem T) extra = true ∨
      (c.Pairwise (fun a b => T.beats a b = true) → ∃ z, ∀ x ∈ c, T.beats z x = true)) :
    ∀ cl ∈ chainClauses c extra, evalCl (sem T) cl = true := by
  intro cl hcl
  simp only [chainClauses, List.mem_cons] at hcl
  rcases hcl with hcl | hcl
  · subst hcl
    simp only [evalCl, List.any_append, Bool.or_eq_true]
    rcases h with h | h
    · left; left; exact h
    · rcases pairsNeg_sound T c with hp | hp
      · left; right; exact hp
      · right
        obtain ⟨z, hz⟩ := h hp
        simp only [List.any_map, List.any_eq_true]
        have hzc : z ∉ c := fun hmem => by simpa [T.irrefl] using hz z hmem
        exact ⟨z, List.mem_filter.2 ⟨List.mem_finRange z, by simpa using hzc⟩, by simpa using hz⟩
  · simp only [List.mem_flatMap, List.mem_map] at hcl
    obtain ⟨z, _, x, hx, rfl⟩ := hcl
    simp only [evalCl, List.any_cons, List.any_nil, sem_dom, sem_lit, Bool.or_false]
    by_cases hd : c.all (fun x => T.beats z x) = true
    · have := List.all_eq_true.1 hd x hx
      simp [this]
    · simp at hd
      obtain ⟨y, hy, hyb⟩ := hd
      have : c.all (fun x => T.beats z x) = false := by
        rw [List.all_eq_false]; exact ⟨y, hy, by simp [hyb]⟩
      simp [this]

instance (l : List (Fin n)) : Decidable (IsOrder l) := by unfold IsOrder; infer_instance

/-- One line of a certificate. -/
inductive Line (n : ℕ) where
  | order (p : List (Fin n))
  | lad0 (c : List (Fin n))
  | ladv (c p : List (Fin n))

def lineClauses : Line n → List (Cl n)
  | .order p => if IsOrder p then atLeast p ((rev p + 1) / 2) [] else []
  | .lad0 c =>
    match c with
    | [] => []
    | v :: _ => if v.val = 0 then chainClauses c [] else []
  | .ladv c p =>
    match c, p with
    | v :: _, w :: _ =>
      if v = w ∧ IsOrder p then
        atLeast p (rev p / 2 + 1) [(.strict p, false)] ++ chainClauses c [(.strict p, true)]
      else []
    | _, _ => []

theorem slaterWinner_zero (T : Tournament n) (hid : IsSlaterOrder T (List.finRange n))
    (v : Fin n) (hv : v.val = 0) : SlaterWinner T v := by
  cases n with
  | zero => exact v.elim0
  | succ m =>
    have : v = 0 := Fin.ext hv
    subst this
    refine ⟨(List.finRange m).map Fin.succ, ?_⟩
    rwa [← List.finRange_succ]

/-- **Soundness.** In a tournament with disjoint Banks and Slater sets whose natural ranking is a
Slater order, the intended assignment satisfies every clause of every certificate line. -/
theorem lineClauses_sound (T : Tournament n) (hsep : Separated T)
    (hid : IsSlaterOrder T (List.finRange n)) (ln : Line n) :
    ∀ cl ∈ lineClauses ln, evalCl (sem T) cl = true := by
  intro cl hcl
  cases ln with
  | order p =>
    simp only [lineClauses] at hcl
    split_ifs at hcl with hp
    · refine atLeast_sound T p _ [] (Or.inr ?_) cl hcl
      have := ruleA T hid p hp
      omega
    · simp at hcl
  | lad0 c =>
    cases c with
    | nil => simp [lineClauses] at hcl
    | cons v c =>
      simp only [lineClauses] at hcl
      split_ifs at hcl with hv
      · refine chainClauses_sound T (v :: c) [] (Or.inr ?_) cl hcl
        intro hc
        exact ruleC T v (hsep v (slaterWinner_zero T hid v hv)) c hc
      · simp at hcl
  | ladv c p =>
    cases c with
    | nil => simp [lineClauses] at hcl
    | cons v c =>
      cases p with
      | nil => simp [lineClauses] at hcl
      | cons w l =>
        simp only [lineClauses] at hcl
        split_ifs at hcl with hvw
        · obtain ⟨rfl, hp⟩ := hvw
          rw [List.mem_append] at hcl
          by_cases hs : rev (v :: l) < 2 * revWon T (v :: l)
          · rcases hcl with hcl | hcl
            · exact atLeast_sound T _ _ _ (Or.inr (by omega)) cl hcl
            · exact chainClauses_sound T _ _ (Or.inl (by simp [evalCl, hs])) cl hcl
          · rcases hcl with hcl | hcl
            · exact atLeast_sound T _ _ _ (Or.inl (by simp [evalCl, hs])) cl hcl
            · refine chainClauses_sound T _ _ (Or.inr ?_) cl hcl
              intro hc
              by_contra hdom
              exact hs (ruleD T hsep hid v c l hp hc hdom)
        · simp at hcl

/-- All clauses of a certificate. -/
def build (cert : List (Line n)) : List (Cl n) := cert.flatMap lineClauses

theorem build_sound (T : Tournament n) (hsep : Separated T)
    (hid : IsSlaterOrder T (List.finRange n)) (cert : List (Line n)) :
    ∀ cl ∈ build cert, evalCl (sem T) cl = true := by
  intro cl hcl
  obtain ⟨ln, _, h⟩ := List.mem_flatMap.1 hcl
  exact lineClauses_sound T hsep hid ln cl h

end BanksSlater
