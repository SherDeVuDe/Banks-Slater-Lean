import FE.BanksSlater.Cert10

/-! n = 10: the certificate check, run by compiled evaluation (`native_decide`). -/

open Std.Tactic.BVDecide

namespace BanksSlater

def proof10 : Array LRAT.IntAction :=
  match LRAT.parseLRATProof (include_str "lrat/l10.lrat").toUTF8 with
  | .ok p => p
  | .error _ => #[]

set_option trustEvalAsAxioms true in
theorem check10 : checkCert cert10 proof10 = true := by native_decide

/-- Every tournament on 10 players has a Slater winner that is also a Banks winner. -/
theorem meets_10 (T : Tournament 10) : ∃ v, SlaterWinner T v ∧ BanksWinner T v :=
  meets_of_checkCert cert10 proof10 check10 T

#print axioms meets_10

end BanksSlater
