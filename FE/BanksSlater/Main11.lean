import FE.BanksSlater.Cert11

/-! n = 11: the certificate check, run by compiled evaluation (`native_decide`). -/

open Std.Tactic.BVDecide

namespace BanksSlater

def proof11 : Array LRAT.IntAction :=
  match LRAT.parseLRATProof (include_str "lrat/l11.lrat").toUTF8 with
  | .ok p => p
  | .error _ => #[]

set_option trustEvalAsAxioms true in
theorem check11 : checkCert cert11 proof11 = true := by native_decide

/-- Every tournament on 11 players has a Slater winner that is also a Banks winner. -/
theorem meets_11 (T : Tournament 11) : ∃ v, SlaterWinner T v ∧ BanksWinner T v :=
  meets_of_checkCert cert11 proof11 check11 T

#print axioms meets_11

end BanksSlater
