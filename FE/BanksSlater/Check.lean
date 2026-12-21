import FE.BanksSlater.Encode
import FE.BanksSlater.Relabel
import Std.Tactic.BVDecide

/-!
# From a checked LRAT refutation to the theorem

`checkCert cert proof = true` means: the clause set built from `cert` (see `Encode.lean`), with its
variables numbered, is refuted by the LRAT proof `proof` according to Lean's verified LRAT checker
(`Std.Tactic.BVDecide.LRAT.check`, the one behind `bv_decide`).
-/

open Std.Internal.Sat Std.Tactic.BVDecide

namespace BanksSlater
variable {n : ℕ}

/-- Number the variables in order of first occurrence (no property of this function is needed:
the numbering is validated by `numberingOk`). -/
def number (F : List (Cl n)) : Std.HashMap (Var n) Nat × Array (Var n) :=
  F.foldl (fun acc cl => cl.foldl (fun acc l =>
    if acc.1.contains l.1 then acc else (acc.1.insert l.1 acc.2.size, acc.2.push l.1)) acc) (∅, #[])

def toStd (r : Var n → Nat) (F : List (Cl n)) : CNF Nat :=
  ⟨(F.map (fun cl => CNF.Clause.ofLiterals (cl.map (fun l => (r l.1, l.2))))).toArray⟩

/-- Every variable occurrence is mapped to a number from which it can be read back. -/
def numberingOk (r : Var n → Nat) (inv : Array (Var n)) (F : List (Cl n)) : Bool :=
  F.all (fun cl => cl.all (fun l => inv[r l.1]? == some l.1))

theorem eval_toStd (r : Var n → Nat) (inv : Array (Var n)) (F : List (Cl n))
    (hok : numberingOk r inv F = true) (a : Var n → Bool) (dflt : Var n)
    (ha : ∀ cl ∈ F, evalCl a cl = true) :
    CNF.eval (fun k => a (inv.getD k dflt)) (toStd r F) = true := by
  simp only [CNF.eval, toStd, List.all_toArray, List.all_map, List.all_eq_true, Function.comp]
  intro cl hcl
  have h1 := ha cl hcl
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 hok cl hcl)
  simp only [CNF.Clause.eval, CNF.Clause.literals_ofLiterals, List.any_map, List.any_eq_true,
    Function.comp] at h1 ⊢
  simp only [evalCl, List.any_eq_true] at h1
  obtain ⟨l, hl, hl2⟩ := h1
  refine ⟨l, hl, ?_⟩
  have h3 := h2 l hl
  simp only [beq_iff_eq] at h3
  simp only [Array.getD_eq_getD_getElem?, h3, Option.getD_some]
  exact hl2

def checkCert (cert : List (Line n)) (proof : Array LRAT.IntAction) : Bool :=
  let F := build cert
  let nb := number F
  let r := fun v => nb.1.getD v 0
  numberingOk r nb.2 F && LRAT.check proof (toStd r F)

/-- **Main reduction.** If the certificate check succeeds, no tournament on `n` players has disjoint
Banks and Slater sets. -/
theorem not_separated_of_checkCert (cert : List (Line n)) (proof : Array LRAT.IntAction)
    (h : checkCert cert proof = true) (T : Tournament n) : ¬ Separated T := by
  intro hsep
  obtain ⟨T', hsep', hid⟩ := exists_normalized T hsep
  simp only [checkCert, Bool.and_eq_true] at h
  obtain ⟨hok, hchk⟩ := h
  have hunsat := LRAT.check_sound _ _ hchk
  have htrue := eval_toStd _ _ _ hok (sem T') (.strict []) (build_sound T' hsep' hid cert)
  rw [hunsat _] at htrue
  exact Bool.false_ne_true htrue

theorem meets_of_checkCert (cert : List (Line n)) (proof : Array LRAT.IntAction)
    (h : checkCert cert proof = true) (T : Tournament n) :
    ∃ v, SlaterWinner T v ∧ BanksWinner T v := by
  by_contra hcon
  exact not_separated_of_checkCert cert proof h T (fun v hs hb => hcon ⟨v, hs, hb⟩)

/-- All one-player moves of the natural ranking. -/
def moves (n : ℕ) : List (Line n) :=
  (List.finRange n).flatMap fun k =>
    (List.range n).map fun pos => .order (((List.finRange n).erase k).insertIdx pos k)

/-- Read a certificate line from plain numbers: `(0, [], p)` = order `p`; `(1, c, [])` = chain of
player 0; `(2, c, p)` = chain `c` and ranking `p` of another player. -/
def toLine (h : 0 < n) (e : Nat × List Nat × List Nat) : Line n :=
  let f : Nat → Fin n := fun x => ⟨x % n, Nat.mod_lt _ h⟩
  match e.1 with
  | 0 => .order (e.2.2.map f)
  | 1 => .lad0 (e.2.1.map f)
  | _ => .ladv (e.2.1.map f) (e.2.2.map f)

/-- The numbered formula in DIMACS text (to hand to a SAT solver). -/
def dimacs (cert : List (Line n)) : String :=
  let F := build cert
  let nb := number F
  let body := F.foldl (fun (s : String) cl =>
    (cl.foldl (fun (s : String) l =>
      s ++ (if l.2 then "" else "-") ++ toString (nb.1.getD l.1 0 + 1) ++ " ") s) ++ "0\n") ""
  s!"p cnf {nb.2.size} {F.length}\n" ++ body

#print axioms meets_of_checkCert

end BanksSlater
