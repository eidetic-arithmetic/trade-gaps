import GapsQuadratic

/-! Affine transport using only the character pullback definition already
    in the earlier draft. Separation and extension follow from Walsh
    inversion, rather than an additional library of finite linear algebra. -/
namespace Trades
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

theorem qconstant_exact (n : Nat) (s : Pt n) :
    W n (fun _ => 1) s = if s=origin n then (2:Int)^n else 0 := by
  induction n with
  | zero => cases s; rfl
  | succ n ih =>
    obtain ⟨b,s⟩ := s
    rw [W_split]
    cases b
    · by_cases e : s=origin n
      · simp [ih,e,negIf,origin,Int.pow_succ] <;> omega
      · have ne : (false,s) ≠ (false,origin n) := fun eq => e (congrArg Prod.snd eq)
        simp [ih,e,negIf,origin,ne]
    · have ne : (true,s) ≠ (false,origin n) := fun eq => Bool.noConfusion (congrArg Prod.fst eq)
      simp [negIf,origin,ne] <;> omega

theorem qplus_zero_iff (n : Nat) (a b : Pt n) : plus n a b=origin n ↔ a=b := by
  constructor
  · intro h
    have e := congrArg (plus n a) h
    rw [qplus_invol,qplus_origin] at e
    exact e.symm
  · intro h; subst b; exact qplus_self n a

theorem qpush_eval (r n : Nat) (A : AffineEmbedding r n) (g : Pt r → Int) (p : Pt r) :
    marginalTable r n A.key g (A.key p)=g p := by
  classical
  have e (x : Pt r) : (if A.key x=A.key p then g x else 0)=(if p=x then g p else 0) := by
    by_cases h : p=x
    · subst x; simp
    · have hh : A.key x≠A.key p := fun ee => h (A.injective x p ee).symm
      simp [h,hh]
  unfold marginalTable
  simp only [e,atom_sum]

theorem qpush_outside (r n : Nat) (A : AffineEmbedding r n) (g : Pt r → Int) (x : Pt n)
    (hx : ¬ ∃ p, A.key p=x) : marginalTable r n A.key g x=0 := by
  classical
  have e (p : Pt r) : (if A.key p=x then g p else 0)=0 := by
    have hn : A.key p≠x := fun h => hx ⟨p,h⟩
    simp [hn]
  unfold marginalTable
  simp [e,sum_const]

theorem qpush_pull (r n : Nat) (A : AffineEmbedding r n) (g : Pt r → Int)
    (a : Pt n) (u : Pt r) (c : Bool)
    (H : ∀ p, dot n a (A.key p)=(c ^^ dot r u p)) :
    W n (marginalTable r n A.key g) a=negIf c (W r g u) := by
  rw [push_test]
  unfold W
  rw [qneg_sum]
  congr 1; funext p
  rw [H]
  cases c <;> cases dot r u p <;> simp [negIf]

/-- Every character of an embedded affine cube extends to the ambient
    cube, up to a constant sign. If it did not, its nonzero push-forward
    would have every Walsh coefficient zero. -/
theorem qcharacter_extension (r n : Nat) (A : AffineEmbedding r n) (s : Pt r) :
    ∃ (a : Pt n) (c : Bool), ∀ p, dot n a (A.key p)=(c ^^ dot r s p) := by
  let g := twist r (fun _ => 1) s
  let b := marginalTable r n A.key g
  have e0 : b (A.key (origin r)) ≠ 0 := by
    dsimp [b]
    rw [qpush_eval]
    dsimp [g,twist]
    rw [dot_sym_gap r s (origin r),qdot_origin]
    decide
  obtain ⟨a,ha⟩ := W_nonzero n b ⟨_,e0⟩
  obtain ⟨u,c,H⟩ := A.pullback a
  have e := qpush_pull r n A g a u c H
  change W n b a=negIf c (W r g u) at e
  have us : u=s := by
    by_cases h : u=s
    · exact h
    · have e' : W r g u=0 := by
        dsimp [g]
        rw [twist_W,qconstant_exact]
        have hn : plus r u s≠origin r := fun e => h ((qplus_zero_iff r u s).mp e)
        simp [hn]
      rw [e'] at e
      have z : negIf c 0=0 := by cases c <;> decide
      rw [z] at e
      exact False.elim (ha e)
  subst u
  exact ⟨a,c,H⟩

/-- A point outside an affine cube is separated from it by a character
    constant on the cube. This follows from inversion of its indicator. -/
theorem qaffine_separation (r n : Nat) (A : AffineEmbedding r n) (x : Pt n)
    (hx : ¬ ∃ p, A.key p=x) :
    ∃ a : Pt n, (∀ p, dot n a (A.key p)=dot n a (A.key (origin r))) ∧
      dot n a x ≠ dot n a (A.key (origin r)) := by
  classical
  by_cases H : ∃ a : Pt n, (∀ p, dot n a (A.key p)=dot n a (A.key (origin r))) ∧
      dot n a x ≠ dot n a (A.key (origin r))
  · exact H
  · exfalso
    let b := flatIndicator r n A
    have b0 : b x=0 := qpush_outside r n A _ x hx
    have b1 : b (A.key (origin r))=1 := qpush_eval r n A _ _
    have term (a : Pt n) : negIf (dot n x a) (W n b a)=
        negIf (dot n (A.key (origin r)) a) (W n b a) := by
      by_cases z : W n b a=0
      · rw [z]; cases dot n x a <;> cases dot n (A.key (origin r)) a <;> decide
      · obtain ⟨u,c,hu⟩ := A.pullback a
        have ep := qpush_pull r n A (fun _ => 1) a u c hu
        change W n b a=negIf c (W r (fun _ => 1) u) at ep
        have u0 : u=origin r := by
          by_cases e : u=origin r
          · exact e
          · rw [qconstant_exact,if_neg e] at ep
            have ez : negIf c 0=0 := by cases c <;> decide
            rw [ez] at ep
            exact False.elim (z ep)
        subst u
        have same (p : Pt r) : dot n a (A.key p)=dot n a (A.key (origin r)) := by
          simp only [hu,qdot_origin]
        have d : dot n a x=dot n a (A.key (origin r)) := by
          by_cases de : dot n a x=dot n a (A.key (origin r))
          · exact de
          · exact False.elim (H ⟨a,same,de⟩)
        rw [dot_sym_gap n x a,dot_sym_gap n (A.key (origin r)) a,d]
    have ew : W n (W n b) x=W n (W n b) (A.key (origin r)) := congrArg (sum n) (funext term)
    simp only [inverse,b0,b1,Int.mul_zero,Int.mul_one] at ew
    have hp := pow_two_pos_gap n
    omega

/-- Hyperplane lower bound for Walsh-divisible tables, not just trades. -/
theorem qslice_floor (n h : Nat) (f : Pt n → Int) (H : WalshDivisible n h f)
    (s : Pt n) (c : Bool) (hn : ∃ x, slice n f s c x ≠ 0) :
    (2:Int)^h ≤ 2 * mass n (slice n f s c) := by
  obtain ⟨u,hu⟩ := W_nonzero n _ hn
  have eqn : 2*W n (slice n f s c) u=W n f u+negIf c (W n (twist n f s) u) := by
    cases c <;> unfold W <;> rw [← sum_scale] <;> simp only [negIf,Bool.false_eq_true,if_false,if_true]
    · rw [← sum_add]; congr 1; funext x
      cases hs : dot n s x <;> cases ht : dot n u x <;> simp [slice,twist,hs,ht,negIf] <;> omega
    · rw [← sum_neg,← sum_add]; congr 1; funext x
      cases hs : dot n s x <;> cases ht : dot n u x <;> simp [slice,twist,hs,ht,negIf] <;> omega
  rw [twist_W] at eqn
  have hd : (2:Int)^h ∣ 2*W n (slice n f s c) u := by
    rw [eqn]
    apply Int.dvd_add (H u)
    cases c
    · exact H _
    · exact Int.dvd_neg.mpr (H _)
  have bd := W_le n (slice n f s c) u
  by_cases hp : 0 < W n (slice n f s c) u
  · have := Int.le_of_dvd (by omega : 0 < 2*W n (slice n f s c) u) hd
    omega
  · have := Int.le_of_dvd (by omega : 0 < -(2*W n (slice n f s c) u)) (Int.dvd_neg.mpr hd)
    omega

theorem qsupport_dense_flat (r n h : Nat) (A : AffineEmbedding r n) (f : Pt n → Int)
    (H : WalshDivisible n h f) (hi : mass n f < 2*(2:Int)^h)
    (hu : 7*(2:Int)^h ≤ 4*sum n (oddTable n f))
    (inside : ∀ x, (¬ ∃ p, A.key p=x) → oddTable n f x=0) :
    ∀ x, (¬ ∃ p, A.key p=x) → f x=0 := by
  intro x hx
  by_cases hz : f x=0
  · exact hz
  · obtain ⟨s,hs,hne⟩ := qaffine_separation r n A x hx
    let c := dot n s x
    let g := slice n f s c
    have g0 : g x ≠ 0 := by simpa [g,c,slice] using hz
    have lower := qslice_floor n h f H s c ⟨x,g0⟩
    have point (y : Pt n) : oddTable n f y + mag (g y) ≤ mag (f y) := by
      by_cases ht : dot n s y=c
      · have hy : ¬ ∃ p, A.key p=y := by
          intro ⟨p,hp⟩
          rw [← hp,hs] at ht
          exact hne ht.symm
        have he := inside y hy
        simp [he,g,slice,ht]
      · have e := qodd_le_mag (f y)
        simpa [g,slice,ht,mag] using e
    have bd := sum_le n _ _ point
    rw [sum_add] at bd
    change sum n (oddTable n f)+mass n g≤mass n f at bd
    change (2:Int)^h≤2*mass n g at lower
    have pos := pow_two_pos_gap h
    omega

theorem qpush_recover (r n : Nat) (A : AffineEmbedding r n) (f : Pt n → Int)
    (H : ∀ x, (¬ ∃ p, A.key p=x) → f x=0) :
    marginalTable r n A.key (fun p => f (A.key p))=f := by
  classical
  funext x
  by_cases h : ∃ p, A.key p=x
  · obtain ⟨p,hp⟩ := h
    rw [← hp,qpush_eval]
  · rw [qpush_outside r n A _ x h,H x h]

theorem qpush_sum (r n : Nat) (A : AffineEmbedding r n) (g : Pt r → Int) :
    sum n (marginalTable r n A.key g)=sum r g := by
  rw [← qW_origin,push_test]
  simp [qdot_origin,negIf]

theorem qpull_divisible (r n h : Nat) (A : AffineEmbedding r n) (f : Pt n → Int)
    (H : WalshDivisible n h f) (inside : ∀ x, (¬ ∃ p, A.key p=x) → f x=0) :
    WalshDivisible r h (fun p => f (A.key p)) := by
  intro s
  obtain ⟨a,c,hc⟩ := qcharacter_extension r n A s
  have e := qpush_pull r n A (fun p => f (A.key p)) a s c hc
  rw [qpush_recover r n A f inside] at e
  have hd := H a
  rw [e] at hd
  cases c
  · exact hd
  · exact Int.dvd_neg.mp hd

/-- Discharges the old Q obligation by the new fourth-moment argument.
    The proof uses neither polar-rank data nor the binary classification. -/
theorem quadratic_rigidity_by_moments : QuadraticRigidityInput := by
  intro n h f H ho hi qt
  obtain ⟨A,q,_,_,he,hu⟩ := qt
  have inside_odd (x : Pt n) (hx : ¬ ∃ p, A.key p=x) : oddTable n f x=0 := by
    rw [he]
    exact qpush_outside (h+2) n A _ x hx
  have inside := qsupport_dense_flat (h+2) n h A f H hi hu inside_odd
  let g : Pt (h+2) → Int := fun p => f (A.key p)
  have div := qpull_divisible (h+2) n h A f H inside
  have recover : marginalTable (h+2) n A.key g=f := qpush_recover (h+2) n A f inside
  have m := mass_injective (h+2) n A.key g (fun x y _ _ e => A.injective x y e)
  rw [recover] at m
  have oddrecover : marginalTable (h+2) n A.key (oddTable (h+2) g)=oddTable n f :=
    qpush_recover (h+2) n A (oddTable n f) inside_odd
  have eqU := qpush_sum (h+2) n A (oddTable (h+2) g)
  rw [oddrecover] at eqU
  have e := dense_odd_rigidity_local h g div (by rw [← m]; exact hi) (by rw [← eqU]; exact hu)
  rw [m]
  exact e

end Trades
