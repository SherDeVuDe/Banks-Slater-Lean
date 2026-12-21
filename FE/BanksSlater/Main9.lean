import FE.BanksSlater.Cert9

/-! n = 9: the certificate check, run by compiled evaluation (`native_decide`). -/

open Std.Tactic.BVDecide

namespace BanksSlater

def proof9 : Array LRAT.IntAction :=
  match LRAT.parseLRATProof (include_str "lrat/l9.lrat").toUTF8 with
  | .ok p => p
  | .error _ => #[]

set_option trustEvalAsAxioms true in
theorem check9 : checkCert cert9 proof9 = true := by native_decide

/-- Every tournament on 9 players has a Slater winner that is also a Banks winner. -/
theorem meets_9 (T : Tournament 9) : ∃ v, SlaterWinner T v ∧ BanksWinner T v :=
  meets_of_checkCert cert9 proof9 check9 T

#print axioms meets_9

end BanksSlater
