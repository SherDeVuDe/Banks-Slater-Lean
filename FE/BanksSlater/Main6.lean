import FE.BanksSlater.Cert6

/-! n = 6: the certificate check, run by compiled evaluation (`native_decide`). -/

open Std.Tactic.BVDecide

namespace BanksSlater

def proof6 : Array LRAT.IntAction :=
  match LRAT.parseLRATProof (include_str "lrat/l6.lrat").toUTF8 with
  | .ok p => p
  | .error _ => #[]

set_option trustEvalAsAxioms true in
theorem check6 : checkCert cert6 proof6 = true := by native_decide

/-- Every tournament on 6 players has a Slater winner that is also a Banks winner. -/
theorem meets_6 (T : Tournament 6) : ∃ v, SlaterWinner T v ∧ BanksWinner T v :=
  meets_of_checkCert cert6 proof6 check6 T

#print axioms meets_6

end BanksSlater
