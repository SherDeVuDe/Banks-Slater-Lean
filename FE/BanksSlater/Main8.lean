import FE.BanksSlater.Cert8

/-! n = 8: the certificate check, run by compiled evaluation (`native_decide`). -/

open Std.Tactic.BVDecide

namespace BanksSlater

def proof8 : Array LRAT.IntAction :=
  match LRAT.parseLRATProof (include_str "lrat/l8.lrat").toUTF8 with
  | .ok p => p
  | .error _ => #[]

set_option trustEvalAsAxioms true in
theorem check8 : checkCert cert8 proof8 = true := by native_decide

/-- Every tournament on 8 players has a Slater winner that is also a Banks winner. -/
theorem meets_8 (T : Tournament 8) : ∃ v, SlaterWinner T v ∧ BanksWinner T v :=
  meets_of_checkCert cert8 proof8 check8 T

#print axioms meets_8

end BanksSlater
