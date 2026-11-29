import GapsMoments

/-! Local rigidity at odd-support density at least 7/4, proved by fourth moments. -/
namespace Trades

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

def peakSign (n h : Nat) (f : Pt n → Int) (s : Pt n) : Int :=
  if W n f s = 0 then 0 else if W n f s = (2:Int)^h then 1 else -1

theorem peakSign_unit (n h : Nat) (f : Pt n → Int) (s : Pt n) :
    peakSign n h f s = 0 ∨ peakSign n h f s = 1 ∨ peakSign n h f s = -1 := by
  unfold peakSign; split
  · omega
  · split <;> omega

theorem peakSign_rep (n h : Nat) (f : Pt n → Int) (H : WalshDivisible n h f)
    (hi : mass n f < 2*(2:Int)^h) : W n f = fun s => (2:Int)^h * peakSign n h f s := by
  funext s
  have hp := pow_two_pos_gap h
  rcases peak_trichotomy n h f H hi s with e|e|e <;>
    simp [peakSign,e,show (2:Int)^h ≠ 0 by omega,show -(2:Int)^h ≠ 0 by omega,
      show -(2:Int)^h ≠ (2:Int)^h by omega]

theorem qmag_mod (a : Int) : mag a % 2 = a % 2 := by unfold mag; split <;> omega

theorem qodd_le_mag (a : Int) : a % 2 ≤ mag a := by unfold mag; split <;> omega

theorem qsq_ge_mag (a : Int) : mag a ≤ a*a := by
  rw [← qsq_mag]
  have hp := qmag_pos a
  by_cases he : mag a=0
  · simp [he]
  · have e := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ mag a) hp
    simpa using e

theorem qmass_sq_bound (n : Nat) (f : Pt n → Int) : mass n f ≤ squareSum n f :=
  sum_le n _ _ (fun x => qsq_ge_mag (f x))

theorem qmass_odd_bound (n : Nat) (f : Pt n → Int) : sum n (oddTable n f) ≤ mass n f :=
  sum_le n _ _ (fun x => qodd_le_mag (f x))

/-- If all entries satisfy 4|a|≤K, the square bound accounts for the odd
    entries individually. It does not presume any multiplicity cap. -/
theorem qpoint_square_bound (a K : Int) (_hk : 0 ≤ K) (ha : 4*mag a ≤ K) :
    4*(a*a) ≤ (K+4)*mag a - K*(a%2) := by
  let v := mag a
  have hv : 0 ≤ v := qmag_pos a
  have hm : v%2=a%2 := qmag_mod a
  have hsq : v*v=a*a := qsq_mag a
  change 4*v ≤ K at ha
  have hmod : a%2=0 ∨ a%2=1 := by omega
  rcases hmod with e|e
  · have non : 0 ≤ 4*v := by omega
    have bd' : 4*(v*v) ≤ K*v := by
      calc
        4*(v*v) = v*(4*v) := by simp [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
        _ ≤ v*K := Int.mul_le_mul_of_nonneg_left ha hv
        _ = K*v := Int.mul_comm _ _
    rw [hsq] at bd'
    change 4*(a*a) ≤ (K+4)*v - K*(a%2)
    rw [e,Int.mul_zero,Int.sub_zero,Int.add_mul]
    omega
  · have hv1 : 1 ≤ v := by omega
    have bd := Int.mul_le_mul_of_nonneg_left ha (by omega : 0 ≤ v-1)
    simp only [Int.sub_mul,Int.one_mul] at bd
    have eq : v*(4*v)=4*(a*a) := by
      rw [← hsq]; simp [Int.mul_left_comm]
    rw [eq] at bd
    change 4*(a*a) ≤ (K+4)*v - K*(a%2)
    rw [e,Int.mul_one,Int.add_mul]
    have ek : v*K=K*v := Int.mul_comm _ _
    omega

/-- The preceding bound summed over the carrier. -/
theorem qglobal_square_bound (n : Nat) (f : Pt n → Int) (K : Int) (hk : 0 ≤ K)
    (H : ∀ x, 4*mag (f x) ≤ K) :
    4*squareSum n f ≤ (K+4)*mass n f - K*sum n (oddTable n f) := by
  have point (x : Pt n) : 4*(f x*f x) ≤ (K+4)*mag (f x) + -(K*oddTable n f x) := by
    have e := qpoint_square_bound (f x) K hk (H x)
    change _ ≤ (K+4)*mag (f x)-K*oddTable n f x at e
    omega
  have bd := sum_le n _ _ point
  rw [sum_scale,sum_add,sum_neg,sum_scale,sum_scale] at bd
  exact bd

/-- A peak table with eight signed characters and a saturated value can be
    made nonnegative by a character twist and global sign. -/
theorem qalign (n : Nat) (F : Pt n → Int) (K : Int) (p : Pt n)
    (hm : mass n F=K) (he : mag (W n F p)=K) :
    ∃ c : Bool, ∀ s, mag (F s) = negIf c (twist n F p s) := by
  let c : Bool := decide (W n F p < 0)
  have hc : negIf c (W n F p)=K := by
    change negIf (decide (W n F p<0)) (W n F p)=K
    by_cases hp : W n F p < 0 <;> simpa [negIf,mag,hp] using he
  let g : Pt n → Int := fun s => mag (F s) - negIf c (twist n F p s)
  have hg (s : Pt n) : 0 ≤ g s := by
    dsimp [g,twist]
    cases c <;> cases dot n p s <;> simp [negIf,mag] <;> split <;> omega
  have hz : sum n g=0 := by
    dsimp [g]
    change sum n (fun s => mag (F s) + -(negIf c (twist n F p s))) = 0
    rw [sum_add,sum_neg,← qneg_sum]
    change mass n F - negIf c (W n F p)=0
    omega
  exact ⟨c,fun s => by have e := qsum_zero_point n g hg hz s; dsimp [g] at e; omega⟩

/-- Twists and global signs preserve fourth moments of the Walsh transform. -/
theorem qfourth_align (n : Nat) (F : Pt n → Int) (p : Pt n) (c : Bool)
    (H : ∀ s, mag (F s)=negIf c (twist n F p s)) :
    fourthSum n (W n (fun s => mag (F s))) = fourthSum n (W n F) := by
  have ef : (fun s => mag (F s)) = fun s => negIf c (twist n F p s) := funext H
  rw [ef]
  have e (x : Pt n) : W n (fun s => negIf c (twist n F p s)) x = negIf c (W n F (plus n p x)) := by
    cases c
    · change W n (twist n F p) x = W n F (plus n p x)
      rw [twist_W,qplus_comm]
    · change W n (fun s => -(twist n F p s)) x = -W n F (plus n p x)
      rw [W_neg,twist_W,qplus_comm]
  unfold fourthSum squareSum
  simp only [e,qsq_negIf]
  exact qsum_translate n p (fun x => (W n F x*W n F x)*(W n F x*W n F x))

theorem qfourth_scale (n : Nat) (F : Pt n → Int) :
    fourthSum n (fun x => 4*F x) = 256*fourthSum n F := by
  unfold fourthSum
  have e (a : Int) : (4*a)*(4*a)=16*(a*a) := by
    change (4*a)*(4*a)=(4*4)*(a*a)
    simp [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  simp only [e,qsq_scale] <;> rfl

/-- The whole analytic calculation on a cube of dimension h+2. This proves
    more than the quadratic normal form needs: only the odd-support density
    is assumed. No classification, enumeration, or rank-count is invoked. -/
theorem dense_odd_rigidity_local (h : Nat) (z : Pt (h+2) → Int)
    (H : WalshDivisible (h+2) h z) (hi : mass (h+2) z < 2*(2:Int)^h)
    (hu : 4*sum (h+2) (oddTable (h+2) z) ≥ 7*(2:Int)^h) :
    8*mass (h+2) z=15*(2:Int)^h := by
  let n := h+2
  let D : Int := 2^h
  let F := peakSign n h z
  let K := mass n F
  let L := mass n z
  let U := sum n (oddTable n z)
  let S := squareSum n z
  have hd : 0 < D := pow_two_pos_gap h
  have hK : 0 ≤ K := mass_nonnegative n F
  have hpow : (2:Int)^n=4*D := by
    dsimp [n,D]; simp only [Int.pow_succ]; omega
  have wrep : W n z = fun s => D*F s := peakSign_rep n h z H hi
  have inv (x : Pt n) : W n F x = 4*z x := by
    have e := inverse n z x
    rw [wrep,W_scale,hpow] at e
    apply qmul_cancel_eq D _ _ hd
    calc
      D * W n F x = (4*D)*z x := e
      _ = D*(4*z x) := by simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  have fsgn (x : Pt n) : F x=0 ∨ F x=1 ∨ F x= -1 := peakSign_unit n h z x
  have Ksq : squareSum n F=K := by
    unfold K squareSum mass
    congr 1; funext x
    rcases fsgn x with e|e|e <;> simp [e,mag]
  have bound (x : Pt n) : 4*mag (z x) ≤ K := by
    have e := W_le n F x
    rw [inv] at e
    change 4*z x ≤ K ∧ -(4*z x) ≤ K at e
    unfold mag; split <;> omega
  have pval := qparseval n F
  rw [funext inv,qsq_scale,hpow,Ksq] at pval
  change 16*S=(4*D)*K at pval
  rw [Int.mul_assoc] at pval
  have HS : 4*S=D*K := by omega
  have gl := qglobal_square_bound n z K hK bound
  change 4*S ≤ (K+4)*L-K*U at gl
  have hi' : L < 2*D := hi
  have hu' : 7*D ≤ 4*U := hu
  have k10 : K ≤ 10 := by
    -- D*K ≤ (K+4)L−KU, L<2D, U≥7D/4.
    have b1 := Int.mul_le_mul_of_nonneg_left (by omega : 4*L ≤ 8*D) (by omega : 0 ≤ K+4)
    have b2 := Int.mul_le_mul_of_nonneg_left hu' hK
    have e1 : 4*((K+4)*L)=(K+4)*(4*L) := by simp [Int.mul_left_comm]
    have e2 : 4*(K*U)=K*(4*U) := by simp [Int.mul_left_comm]
    have e3 : (K+4)*(8*D)=8*(D*K)+32*D := by
      rw [Int.add_mul]; simp [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    have e4 : K*(7*D)=7*(D*K) := by simp [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    rw [← e1,e3] at b1
    rw [e4,← e2] at b2
    have b3 : 3*(D*K) ≤ 32*D := by omega
    by_cases he : K≤10
    · exact he
    · have b4 := Int.mul_le_mul_of_nonneg_left (by omega : 33 ≤ 3*K) (by omega : 0≤D)
      have eq : D*(3*K)=3*(D*K) := by simp [Int.mul_left_comm]
      rw [eq,Int.mul_comm D 33] at b4
      omega
  have max2 (x : Pt n) : mag (z x) ≤ 2 := by have e := bound x; omega
  have sqid (a : Int) (ha : mag a ≤ 2) : a*a=2*mag a-a%2 := by
    have aa : a= -2 ∨ a= -1 ∨ a=0 ∨ a=1 ∨ a=2 := by unfold mag at ha; split at ha <;> omega
    rcases aa with e|e|e|e|e <;> rw [e] <;> decide
  have es : S=2*L-U := by
    change sum n (fun x => z x*z x)=2*sum n (fun x => mag (z x))-sum n (oddTable n z)
    have ep (x : Pt n) : z x*z x=2*mag (z x)+ -(oddTable n z x) := by
      have eq := sqid (z x) (max2 x)
      change _ = 2*mag (z x)-oddTable n z x at eq
      omega
    simp only [ep,sum_add,sum_scale,sum_neg]
    omega
  have k8upper : K≤8 := by
    by_cases e : K≤8
    · exact e
    · have b := Int.mul_le_mul_of_nonneg_left (by omega : 9≤K) (by omega : 0≤D)
      rw [Int.mul_comm D 9] at b
      omega
  have keven : K%2=0 := by
    have e := qsum_mod_two n (fun x => mag (F x)) F (fun x => qmag_mod (F x))
    have eo := inv (origin n)
    rw [qW_origin] at eo
    change K%2=sum n F%2 at e
    omega
  have lowerL : U≤L := qmass_odd_bound n z
  have lowerS : L≤S := qmass_sq_bound n z
  have k8lower : 8≤K := by
    by_cases e : 8≤K
    · exact e
    · have k6 : K≤6 := by omega
      have b := Int.mul_le_mul_of_nonneg_left k6 (by omega : 0≤D)
      rw [Int.mul_comm D 6] at b
      omega
  have k8 : K=8 := by omega
  have ss : S=2*D := by rw [k8] at HS; omega
  have sat : ∃ x, mag (z x)=2 := by
    classical
    by_cases e : ∃ x, mag (z x)=2
    · exact e
    · have u (x : Pt n) : z x*z x=mag (z x) := by
        have h := max2 x
        have hn : mag (z x) ≠ 2 := fun hh => e ⟨x,hh⟩
        have a : z x= -1 ∨ z x=0 ∨ z x=1 := by
          unfold mag at h hn; split at h <;> split at hn <;> omega
        rcases a with r|r|r <;> rw [r] <;> decide
      have ee : S=L := by
        change sum n (fun x => z x*z x)=sum n (fun x => mag (z x))
        simp only [u]
      omega
  obtain ⟨p,hp⟩ := sat
  have peakSat : mag (W n F p)=K := by
    rw [inv,k8]
    unfold mag at hp ⊢
    split at hp <;> split <;> omega
  obtain ⟨c,hc⟩ := qalign n F K p rfl peakSat
  have binary (x : Pt n) : mag (F x)=0 ∨ mag (F x)=1 := by
    rcases fsgn x with e|e|e <;> simp [e,mag]
  have fourth := qbinary_fourth n (fun x => mag (F x)) binary k8
  rw [qfourth_align n F p c hc,funext inv,qfourth_scale,hpow] at fourth
  have fid (x : Pt n) : (z x*z x)*(z x*z x)=7*(z x*z x)-6*mag (z x) := by
    have ha := max2 x
    have aa : z x= -2 ∨ z x= -1 ∨ z x=0 ∨ z x=1 ∨ z x=2 := by unfold mag at ha; split at ha <;> omega
    rcases aa with e|e|e|e|e <;> rw [e] <;> decide
  have fsum : fourthSum n z=7*S-6*L := by
    unfold fourthSum squareSum S L mass
    simp only [fid,Int.sub_eq_add_neg,sum_add,sum_scale,sum_neg,squareSum]
  rw [fsum,ss] at fourth
  change 8*L=15*D
  omega

end Trades
