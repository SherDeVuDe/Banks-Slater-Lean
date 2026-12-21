import FE.BanksSlater.Small
import FE.BanksSlater.Main6
import FE.BanksSlater.Main7
import FE.BanksSlater.Main8
import FE.BanksSlater.Main9
import FE.BanksSlater.Main10
import FE.BanksSlater.Main11
import FE.BanksSlater.Main12
import FE.BanksSlater.Main13
import FE.BanksSlater.Sep14

/-!
# Every tournament on at most 13 players has a Slater winner that is a Banks winner

* n ≤ 5: exhaustive kernel computation (`Small.lean`), no axioms beyond Lean's standard three.
* 6 ≤ n ≤ 13: certificate + LRAT refutation checked by Lean's verified LRAT checker, evaluated by
  compiled code (`native_decide`); each `checkN` adds one axiom recording that evaluation.
-/

namespace BanksSlater

/-- **Theorem.** Every tournament on `n` players, `1 ≤ n ≤ 13`, has a Slater winner that is also a
Banks winner. -/
theorem slater_meets_banks (n : ℕ) (h1 : 1 ≤ n) (h13 : n ≤ 13) (T : Tournament n) :
    ∃ v, SlaterWinner T v ∧ BanksWinner T v := by
  by_cases h5 : n ≤ 5
  · exact meets_le_5 n h1 h5 T
  · have h6 : 6 ≤ n := by omega
    interval_cases n
    · exact meets_6 T
    · exact meets_7 T
    · exact meets_8 T
    · exact meets_9 T
    · exact meets_10 T
    · exact meets_11 T
    · exact meets_12 T
    · exact meets_13 T

/-- Equivalent form: no tournament on 1 to 13 players has disjoint Banks and Slater sets. -/
theorem not_separated_le_13 (n : ℕ) (h1 : 1 ≤ n) (h13 : n ≤ 13) (T : Tournament n) :
    ¬ Separated T := by
  intro hsep
  obtain ⟨v, hs, hb⟩ := slater_meets_banks n h1 h13 T
  exact hsep v hs hb

/-- **The separation index of the Banks and Slater sets is exactly 14**: some tournament on 14
players has disjoint Banks and Slater sets, and no tournament on 1 to 13 players has. -/
theorem banks_slater_separation_index :
    (∃ T : Tournament 14, Separated T) ∧
    ∀ n, 1 ≤ n → n ≤ 13 → ∀ T : Tournament n, ¬ Separated T :=
  ⟨⟨T14, separated14⟩, not_separated_le_13⟩

#print axioms slater_meets_banks
#print axioms banks_slater_separation_index

end BanksSlater
