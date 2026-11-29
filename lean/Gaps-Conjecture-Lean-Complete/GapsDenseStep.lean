import GapsFlatRestriction

namespace Trades

theorem flat_sum_restrict (r n : Nat) (A : AffineEmbedding r n) (v : Pt n → Int) :
    sum n (fun x => v x*flatIndicator r n A x) = sum r (fun x => v (A.key x)) := by
  rw [← qpush_sum r n A (fun x => v (A.key x))]
  congr 1; funext x
  by_cases hit : ∃ p, A.key p=x
  · obtain ⟨p,rfl⟩ := hit
    rw [qpush_eval,(flat_indicator_one_iff _ _ _ _).mpr ⟨p,rfl⟩,Int.mul_one]
  · rw [qpush_outside _ _ A _ _ hit]
    have z : flatIndicator r n A x=0 := qpush_outside _ _ A _ _ hit
    rw [z,Int.mul_zero]

theorem flat_upper_of_point (n : Nat) (v : Pt n → Int) (B : ∀ x, v x=0 ∨ v x=1)
    (p : Pt n) (z : v p=0) : sum n v < (2:Int)^n := by
  have w := sum_le n (fun x => v x + (if p=x then (1:Int) else 0)) (fun _ => 1) (by
    intro x; by_cases eq : p=x
    · subst x; simp [z]
    · rcases B x with e|e <;> simp [e,eq])
  rw [sum_add,atom_sum,sum_const,Int.mul_one] at w
  omega

/-- A heavier subthreshold toggle of a word dense in an (h+2)-flat
    remains in that same flat. -/
theorem dense_toggle_step : DenseToggleStep := by
  intro n h u A C dense heavier small
  obtain ⟨F,inside,hu⟩ := dense
  let D : Int := 2^h
  let g := fun x => flatIndicator (h+2) n F (A.key x)
  let w := fun x => u (A.key x)
  let M := sum h w
  have wt := toggle_weight n h u A C.1
  rw [flat_sum_restrict] at wt
  change sum n (toggleFlat n h u A) = sum n u+D-2*M at wt
  change 7*D ≤ 4*sum n u at hu
  change _ < 2*D at small
  have low : 3*D < 8*M := by omega
  have high : 2*M<D := by omega
  have gb (x : Pt h) : g x=0 ∨ g x=1 := flatIndicator_binary _ _ F _
  have wb (x : Pt h) : w x=0 ∨ w x=1 := C.1 _
  have closed : AffineClosed h g := by
    intro x y z hx hy hz
    change flatIndicator _ _ F (A.key (plus _ (plus _ x y) z))=1
    rw [A.ternary]
    exact flat_indicator_closed _ _ F _ _ _ hx hy hz
  have le (x : Pt h) : w x ≤ g x := by
    by_cases hit : ∃ p, F.key p=A.key x
    · have e : g x=1 := (flat_indicator_one_iff _ _ F _).mpr hit
      rcases wb x with d|d <;> omega
    · have ew : w x=0 := inside (A.key x) hit
      rcases gb x with d|d <;> omega
  have up := sum_le h _ _ le
  change M≤sum h g at up
  have pos : 0<D := pow_two_pos_gap h
  obtain ⟨y,hy⟩ := qsum_pos_exists h g (by omega)
  obtain ⟨k,B,he⟩ := affine_closed_param h g closed ⟨y,(gb y).resolve_left (by omega)⟩
  have eg (x) : g x=flatIndicator k h B x := by
    have e := (he x).trans (flat_indicator_one_iff _ _ B x).symm
    rcases gb x with q|q <;> rcases flatIndicator_binary _ _ B x with r|r <;> omega
  have cap := (congrArg (sum h) (funext eg)).trans (flat_size k h B)
  have allInside (p : Pt h) : ∃ q, F.key q=A.key p := by
    by_cases hit : ∃ q, F.key q=A.key p
    · exact hit
    · have zp : g p=0 := qpush_outside _ _ F _ _ hit
      have smaller := flat_upper_of_point h g gb p zp
      have kh := power_exponent_le (a:=k) (b:=h) (by omega)
      have dim : k+1=h := by
        by_cases e : k=h
        · subst k; omega
        · by_cases e' : k+1=h
          · exact e'
          · have sz := pow_two_mono_gap (k+2) h (by omega)
            change (2:Int)^(k+2) ≤ D at sz
            simp only [Int.pow_succ] at sz
            omega
      have half : 2*(2:Int)^k=D := by dsimp [D]; rw [← dim,Int.pow_succ,Int.mul_comm]
      let E := B.trans A
      have incl (x : Pt k) : ∃ p, F.key p=E.key x :=
        (flat_indicator_one_iff _ _ F _).mp ((he _).mpr ⟨x,rfl⟩)
      have deg := degree_two_on_subflat F E incl u C.2.2 inside
      have cover (x : Pt h) : w x * flatIndicator k h B x = w x := by
        rw [← eg]; rcases gb x with q|q <;> rcases wb x with v|v <;> have l := le x <;> simp_all
      have eqM := flat_sum_restrict k h B w
      simp only [cover] at eqM
      change M = sum k (fun x => u (E.key x)) at eqM
      let hole := fun x => 1-u (E.key x)
      have bh (x) : hole x=0 ∨ hole x=1 := by dsimp [hole]; rcases C.1 (E.key x) with e|e <;> omega
      have holes : sum k hole = (2:Int)^k-M := by
        change sum k (fun x => 1 + -u (E.key x)) = _
        rw [sum_add,sum_const,Int.mul_one,sum_neg,← eqM]; omega
      have hpos : 0<sum k hole := by omega
      obtain ⟨t,ht⟩ := qsum_pos_exists k hole hpos
      have bd := difference_minimum k 2 hole bh ⟨t,(bh t).resolve_left (by omega)⟩
        (degree_complement_two _ _ deg)
      change (2:Int)^k ≤ 4*sum k hole at bd
      omega
  refine ⟨F,?_,by omega⟩
  intro x out
  have outA : ¬∃ p, A.key p=x := by
    intro ⟨p,ep⟩; rw [← ep] at out; exact out (allInside p)
  have z : flatIndicator h n A x=0 := qpush_outside _ _ A _ _ outA
  simp [toggleFlat,oddTable,inside x out,z]

theorem gaps_conjecture_of_pair_step (p : PairToggleStep) : GapsConjecture :=
  gaps_conjecture_of_toggles p dense_toggle_step

end Trades
