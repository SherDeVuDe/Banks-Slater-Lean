import FE.BanksSlater.Cert7

/-! n = 7: the certificate check, run by compiled evaluation (`native_decide`). -/

open Std.Tactic.BVDecide

namespace BanksSlater

def proof7 : Array LRAT.IntAction :=
  match LRAT.parseLRATProof (include_str "lrat/l7.lrat").toUTF8 with
  | .ok p => p
  | .error _ => #[]

set_option trustEvalAsAxioms true in
theorem check7 : checkCert cert7 proof7 = true := by native_decide

/-- Every tournament on 7 players has a Slater winner that is also a Banks winner. -/
theorem meets_7 (T : Tournament 7) : ∃ v, SlaterWinner T v ∧ BanksWinner T v :=
  meets_of_checkCert cert7 proof7 check7 T

#print axioms meets_7

end BanksSlater
