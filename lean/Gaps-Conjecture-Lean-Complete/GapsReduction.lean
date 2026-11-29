import GapsBinary
import GapsWitness
namespace Trades

/-- The original volume-spectrum theorem, conditional on the two named missing
    analytic inputs. The parameters remain explicit in the theorem signature. -/
theorem gaps_conjecture_of_inputs (weight : BinaryWeightLaw)
    (lift : ParityLiftOrQuadratic) : GapsConjecture :=
  gaps_iff_of_exclusion (gaps_exclusion_of_inputs weight lift)

/-- Final reduction using the classical low-weight normal forms and the
    exceptional quadratic rigidity lemma, both still explicit parameters. -/
theorem gaps_conjecture_of_KQ (K : KasamiTokuraInput) (Q : QuadraticRigidityInput) : GapsConjecture :=
  gaps_conjecture_of_inputs (binary_weight_of_K K) (parity_lift_of_KQ K Q)

#print axioms Trades.inc_even_of_walsh
#print axioms Trades.odd_binary_code
#print axioms Trades.flatIndicator_divisible
#print axioms Trades.twoflat_parity_rep
#print axioms Trades.gaps_conjecture_of_KQ
#print Trades.gaps_conjecture_of_KQ
#print axioms Trades.min_mass_trade
#print axioms Trades.peak_trichotomy
#print axioms Trades.mass_twice_volume
#print axioms Trades.trade_odd
#print axioms Trades.first_gap
#print axioms Trades.gaps_strength_at_most_two
#print axioms Trades.split_divisible
#print axioms Trades.split_mass
#print axioms Trades.split_decreases_bound
#print axioms Trades.ambient_bounded_of_inputs
#print axioms Trades.gap_attain
#print axioms Trades.gaps_conjecture_of_inputs
#print Trades.gaps_conjecture_of_inputs
#print Trades.GapsConjecture
end Trades
