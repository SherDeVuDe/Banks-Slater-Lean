import FE.BanksSlater.Cert12

/-! n = 12: the certificate check, run by compiled evaluation (`native_decide`). -/

open Std.Tactic.BVDecide

namespace BanksSlater

def proof12 : Array LRAT.IntAction :=
  match LRAT.parseLRATProof (include_str "lrat/l12.lrat").toUTF8 with
  | .ok p => p
  | .error _ => #[]

set_option trustEvalAsAxioms true in
theorem check12 : checkCert cert12 proof12 = true := by native_decide

/-- Every tournament on 12 players has a Slater winner that is also a Banks winner. -/
theorem meets_12 (T : Tournament 12) : ∃ v, SlaterWinner T v ∧ BanksWinner T v :=
  meets_of_checkCert cert12 proof12 check12 T

#print axioms meets_12

end BanksSlater
