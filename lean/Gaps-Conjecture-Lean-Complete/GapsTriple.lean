import GapsFlatTranslate

namespace Trades.FlatSet

structure FlatOfSize (h : Nat) (P : Region n) : Prop where
  affine : closed P
  size : card P = (2:Int)^h

theorem standard_flat (A : AffineEmbedding h n) : FlatOfSize h (ofFlat A) :=
  ⟨ofFlat_closed A,ofFlat_card A⟩

theorem flat_even {P : Region n} (p : FlatOfSize h P) : EvenMoments n h (ind P) := by
  obtain ⟨A,e⟩ := param p.affine p.size
  have eq : P = ofFlat A := funext (fun x => propext (e x))
  rw [eq,funext (ofFlat_ind A)]
  exact inc_even_of_walsh n h _ (flatIndicator_divisible h n A)

theorem xor_even {P Q : Region n} (p : EvenMoments n h (ind P)) (q : EvenMoments n h (ind Q)) :
    EvenMoments n h (ind (symDiff P Q)) := by
  have pt (x : Pt n) : ind (symDiff P Q) x % 2 = (ind P x+ind Q x)%2 := by rw [ind_xor]; omega
  have rec (m : Nat) (f g : Pt m → Int) (e : ∀ x, f x%2=g x%2) (s : Pt m) : inc m f s%2=inc m g s%2 := by
    have eq : oddTable m f=oddTable m g := funext e
    rw [← inc_mod2_gap m f,eq,inc_mod2_gap]
  intro s hs
  rw [rec n _ _ pt s,inc_add]
  have ep := p s hs; have eq := q s hs; omega

theorem minimum_region {P : Region n} (C : EvenMoments n h (ind P)) (w : card P=(2:Int)^h) : FlatOfSize h P := by
  have pos := pow_two_pos_gap h
  obtain ⟨p,hp⟩ := witness_of_pos P (by omega)
  have cl := binary_minimum_closed n h _ ⟨binary P,⟨p,ind_true hp⟩,C⟩ w
  exact ⟨fun x y z hx hy hz => (ind_iff _ _).mp (cl x y z (ind_true hx) (ind_true hy) (ind_true hz)),w⟩

theorem small_region {P : Region n} (C : EvenMoments n h (ind P)) (nz : 0<card P)
    (sm : 2*card P < 3*(2:Int)^h) : FlatOfSize h P := by
  obtain ⟨p,hp⟩ := witness_of_pos P nz
  exact minimum_region C (binary_first_gap n h _ ⟨binary P,⟨p,ind_true hp⟩,C⟩ sm)

theorem xor_half_flat {P Q : Region n} (p : FlatOfSize h P) (q : FlatOfSize h Q)
    (half : 2*card (meet P Q)=(2:Int)^h) : FlatOfSize h (symDiff P Q) := by
  apply minimum_region (xor_even (flat_even p) (flat_even q))
  rw [xor_count,p.size,q.size]; omega

def Result (h : Nat) (S : Region n) : Prop :=
  (∃ (P Q : Region n), FlatOfSize h P ∧ FlatOfSize h Q ∧ ∀ x, S x ↔ symDiff P Q x) ∨
  (∃ F : Region n, FlatOfSize (h+2) F ∧ (∀ x, S x → F x) ∧ 7*(2:Int)^h≤4*card S)

theorem result_congr {S T : Region n} (eq : ∀ x, S x ↔ T x) (res : Result h S) : Result h T := by
  rcases res with ⟨P,Q,p,q,e⟩|⟨F,f,sub,w⟩
  · exact Or.inl ⟨P,Q,p,q,fun x => (eq x).symm.trans (e x)⟩
  · exact Or.inr ⟨F,f,fun x ht => sub x ((eq x).mpr ht),by rwa [← card_eq eq]⟩

theorem triple_weight (A B C : Region n) :
    card (symDiff (symDiff A B) C) = card A+card B+card C -
      2*(card (meet A B)+card (meet A C)+card (meet B C)) + 4*card (meet (meet A B) C) := by
  have pt (x : Pt n) : ind (symDiff (symDiff A B) C) x +
      2*(ind (meet A B) x+ind (meet A C) x+ind (meet B C) x) =
      ind A x+ind B x+ind C x+4*ind (meet (meet A B) C) x := by
    by_cases a : A x <;> by_cases b : B x <;> by_cases c : C x <;> simp [symDiff,meet,ind,a,b,c]
  have e := congrArg (sum n) (funext pt)
  simp only [sum_add,sum_scale] at e
  unfold card; omega

theorem dyadic_refine {P : Region n} (cl : closed P) (k h : Nat) (strict : (2:Int)^k*card P < (2:Int)^h) :
    2*((2:Int)^k*card P) ≤ (2:Int)^h := by
  rcases affine_card cl with z|⟨j,eq⟩
  · rw [z,Int.mul_zero,Int.mul_zero]; exact Int.le_of_lt (pow_two_pos_gap h)
  have exp : (2:Int)^k*(2:Int)^j=(2:Int)^(k+j) := by
    clear eq
    induction j with
    | zero => simp
    | succ j ih => simp only [Nat.add_succ,Int.pow_succ]; rw [← Int.mul_assoc,ih]
  rw [eq,exp] at strict ⊢
  have le := power_exponent_le (Int.le_of_lt strict)
  have ne : k+j≠h := by intro q; rw [q] at strict; omega
  have b := pow_two_mono_gap (k+j+1) h (by omega)
  rw [Int.pow_succ] at b; omega

theorem quarter_join {P Q : Region n} (p : FlatOfSize h P) (q : FlatOfSize h Q) (eq : 4*card (meet P Q)=(2:Int)^h)
    {o : Pt n} (po : P o) (qo : Q o) : FlatOfSize (h+2) (join P Q o) := by
  refine ⟨join_closed p.affine q.affine o,?_⟩
  have prod := join_card p.affine q.affine po qo
  rw [p.size,q.size] at prod
  let D : Int := 2^h
  let I := card (meet P Q)
  let F := card (join P Q o)
  change I*F=D*D at prod
  change 4*I=D at eq
  have pos : 0<D := pow_two_pos_gap h
  have e := congrArg (fun v : Int => 4*v) prod
  change 4*(I*F)=4*(D*D) at e
  rw [← Int.mul_assoc,eq,Int.mul_left_comm] at e
  have done := qmul_cancel_eq D F (4*D) pos e
  change F=(2:Int)^(h+2)
  simp only [Int.pow_succ]; change F=D*2*2; omega

theorem quarter_cross_lower {A B C : Region n} (a : FlatOfSize h A) (b : FlatOfSize h B) (c : FlatOfSize h C)
    (ab : 4*card (meet A B)=(2:Int)^h) (ac : 4*card (meet A C)=(2:Int)^h)
    (nz : 0<card (meet (meet A B) C)) : (2:Int)^h ≤ 16*card (meet (meet A B) C) := by
  obtain ⟨o,ho⟩ := witness_of_pos _ nz
  have h1 : meet A B o := ho.1
  have h2 : meet A C o := ⟨ho.1.1,ho.2⟩
  have bd := intersect_size_bound (meet_closed a.affine b.affine) (meet_closed a.affine c.affine) a.affine
    (fun _ e => e.1) (fun _ e => e.1) h1 h2
  have same : card (meet (meet A B) (meet A C))=card (meet (meet A B) C) := by
    apply card_eq; intro x; simp [meet,and_assoc,and_left_comm,and_comm]
  rw [same,a.size] at bd
  let X := card (meet A B)
  let Y := card (meet A C)
  let Z := card (meet (meet A B) C)
  let D : Int := 2^h
  change X*Y≤Z*D at bd
  change 4*X=D at ab
  change 4*Y=D at ac
  have le := Int.mul_le_mul_of_nonneg_left bd (by decide : (0:Int)≤16)
  change 16*(X*Y) ≤ 16*(Z*D) at le
  have e : 16*(X*Y)=(4*X)*(4*Y) := by change (4*4)*(X*Y)=_; ac_rfl
  rw [e,ab,ac,← Int.mul_assoc,Int.mul_comm (16*Z) D] at le
  exact qmul_cancel_le D _ _ (pow_two_pos_gap h) le

end Trades.FlatSet
