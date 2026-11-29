import GapsReduction
import GapsReedMuller
namespace Trades

/-- Unlike the preceding reduction, Q is now supplied by an explicit proof
    term. The classical Kasami–Tokura normal-form theorem K remains a named
    hypothesis. This is NOT the unconditional conjecture. -/
theorem gaps_conjecture_of_K (K : KasamiTokuraInput) : GapsConjecture :=
  gaps_conjecture_of_KQ K quadratic_rigidity_by_moments

#print axioms Trades.qparseval
#print axioms Trades.qbinary_fourth
#print axioms Trades.dense_odd_rigidity_local
#print axioms Trades.qcharacter_extension
#print axioms Trades.qaffine_separation
#print axioms Trades.quadratic_rigidity_by_moments
#print axioms Trades.binary_code_minimum
#print axioms Trades.rm_degree_equivalence
#print axioms Trades.rm_submask_twice_mod
#print axioms Trades.gaps_conjecture_of_K
#check (Trades.gaps_conjecture_of_K : Trades.KasamiTokuraInput → Trades.GapsConjecture)
end Trades
