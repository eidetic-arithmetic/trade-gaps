import GapsThreeFlats
import GapsClassical

namespace Trades

/-- The geometric low-weight dichotomy for every binary parity-moment code. -/
theorem low_weight_geometry : LowWeightGeometry :=
  geometry_of_toggle_steps FlatSet.pair_toggle_step dense_toggle_step

/-- The repeated-block gaps conjecture, for every strength and finite carrier. -/
theorem gaps_conjecture : GapsConjecture :=
  gaps_conjecture_of_geometry low_weight_geometry

theorem uniform_gaps_conjecture (t : Nat) (m : Int) :
    UniformAttainable t m ↔ ∃ j : Nat, j≤t ∧ m=(2:Int)^(t+1)-(2:Int)^j :=
  (uniform_attainable_iff t m).trans (gaps_conjecture t m)

/-- The classical formulation uses only t-subset incidence tests on k-blocks. -/
theorem classical_uniform_gaps (t : Nat) (m : Int) :
    (0<m ∧ m<(2:Int)^(t+1) ∧ ClassicalUniformVolume t m) ↔
      ∃ j : Nat, j≤t ∧ m=(2:Int)^(t+1)-(2:Int)^j :=
  (classical_uniform_iff t m).trans (gaps_conjecture t m)

end Trades
