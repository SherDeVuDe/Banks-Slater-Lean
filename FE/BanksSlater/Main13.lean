import FE.BanksSlater.Cert13

/-! n = 13: the certificate check, run by compiled evaluation (`native_decide`). -/

open Std.Tactic.BVDecide

namespace BanksSlater

def proof13 : Array LRAT.IntAction :=
  match LRAT.parseLRATProof (include_str "lrat/l13.lrat").toUTF8 with
  | .ok p => p
  | .error _ => #[]

set_option trustEvalAsAxioms true in
theorem check13 : checkCert cert13 proof13 = true := by native_decide

/-- Every tournament on 13 players has a Slater winner that is also a Banks winner. -/
theorem meets_13 (T : Tournament 13) : ∃ v, SlaterWinner T v ∧ BanksWinner T v :=
  meets_of_checkCert cert13 proof13 check13 T

#print axioms meets_13

end BanksSlater
