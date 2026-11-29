import GapsBinary

/-! Exact Walsh, Parseval and convolution identities for the fourth-moment proof. -/
namespace Trades

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem qsum_nonneg (n : Nat) (g : Pt n → Int) (H : ∀ x, 0 ≤ g x) : 0 ≤ sum n g := by
  have e := sum_le n (fun _ => 0) g H
  simpa [sum_const] using e

theorem qsum_point (n : Nat) (g : Pt n → Int) (H : ∀ x, 0 ≤ g x) (p : Pt n) :
    g p ≤ sum n g := by
  have e := sum_le n (fun x => if p=x then g p else 0) g (by
    intro x; by_cases hx : p=x
    · subst x; simp
    · simp [hx,H x])
  rw [atom_sum] at e
  exact e

theorem qsum_zero_point (n : Nat) (g : Pt n → Int) (H : ∀ x, 0 ≤ g x)
    (hz : sum n g = 0) (p : Pt n) : g p = 0 := by
  have e := qsum_point n g H p
  have hp := H p
  omega

theorem qsum_pos_exists (n : Nat) (g : Pt n → Int) (H : 0 < sum n g) : ∃ x, 0 < g x := by
  classical
  by_cases he : ∃ x, 0 < g x
  · exact he
  · have bd := sum_le n g (fun _ => 0) (by
      intro x; by_cases hp : 0 < g x
      · exact False.elim (he ⟨x,hp⟩)
      · change g x ≤ 0; omega)
    rw [sum_const,Int.mul_zero] at bd
    omega

theorem qsum_two (n : Nat) (g : Pt n → Int) (H : ∀ x, 0 ≤ g x)
    (p q : Pt n) (hne : p ≠ q) (hp : 1 ≤ g p) (hq : 1 ≤ g q) : 2 ≤ sum n g := by
  have e := sum_le n (fun x => (if p=x then (1:Int) else 0) + (if q=x then 1 else 0)) g (by
    intro x
    by_cases ep : p=x
    · subst x; have ne : q ≠ p := fun e => hne e.symm
      simpa [ne] using hp
    · by_cases eq : q=x
      · subst x; simpa [ep] using hq
      · simp [ep,eq,H x])
  rw [sum_add,atom_sum,atom_sum] at e
  omega

theorem qsum_mod_two (n : Nat) (f g : Pt n → Int)
    (H : ∀ x, f x % 2 = g x % 2) : sum n f % 2 = sum n g % 2 := by
  induction n with
  | zero => exact H ()
  | succ n ih =>
    have a := ih (fun x => f (false,x)) (fun x => g (false,x)) (fun x => H (false,x))
    have b := ih (fun x => f (true,x)) (fun x => g (true,x)) (fun x => H (true,x))
    change (sum n (fun x => f (false,x)) + sum n (fun x => f (true,x))) % 2 =
      (sum n (fun x => g (false,x)) + sum n (fun x => g (true,x))) % 2
    omega

theorem qsum_right_scale (n : Nat) (c : Int) (f : Pt n → Int) :
    sum n (fun x => f x*c) = sum n f*c := by
  calc
    sum n (fun x => f x*c) = sum n (fun x => c*f x) := congrArg (sum n) (funext (fun x => Int.mul_comm _ _))
    _ = c*sum n f := sum_scale n c f
    _ = sum n f*c := Int.mul_comm _ _

theorem qmul_cancel_le (d a b : Int) (hd : 0 < d) (H : d*a ≤ d*b) : a ≤ b := by
  by_cases h : a ≤ b
  · exact h
  · have e := Int.mul_pos hd (by omega : 0 < a-b)
    rw [Int.mul_sub] at e
    omega

theorem qmul_cancel_eq (d a b : Int) (hd : 0 < d) (H : d*a = d*b) : a = b := by
  have l := qmul_cancel_le d a b hd (by omega)
  have r := qmul_cancel_le d b a hd (by omega)
  omega

theorem qplus_self (n : Nat) (a : Pt n) : plus n a a = origin n := by
  induction n with
  | zero => cases a; rfl
  | succ n ih => obtain ⟨a,u⟩ := a; cases a <;> simp [plus,origin,ih]

theorem qplus_origin (n : Nat) (a : Pt n) : plus n a (origin n) = a := by
  induction n with
  | zero => cases a; rfl
  | succ n ih => obtain ⟨a,u⟩ := a; cases a <;> simp [plus,origin,ih]

theorem qplus_comm (n : Nat) (a b : Pt n) : plus n a b = plus n b a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,u⟩ := a; obtain ⟨b,v⟩ := b
    cases a <;> cases b <;> simp [plus,ih]

theorem qplus_invol (n : Nat) (a b : Pt n) : plus n a (plus n a b) = b := by
  induction n with
  | zero => cases b; rfl
  | succ n ih =>
    obtain ⟨a,u⟩ := a; obtain ⟨b,v⟩ := b
    cases a <;> cases b <;> simp [plus,ih]

theorem qplus_ne (n : Nat) (a b : Pt n) (hb : b ≠ origin n) : plus n a b ≠ a := by
  intro e
  have ee := congrArg (plus n a) e
  rw [qplus_invol,qplus_self] at ee
  exact hb ee

theorem qsum_translate (n : Nat) (a : Pt n) (f : Pt n → Int) :
    sum n (fun x => f (plus n a x)) = sum n f := by
  induction n with
  | zero => cases a; rfl
  | succ n ih =>
    obtain ⟨b,u⟩ := a
    have l := ih u (fun y => f (false,y))
    have r := ih u (fun y => f (true,y))
    cases b <;> simp [sum,plus] <;> omega

theorem qdot_origin (n : Nat) (x : Pt n) : dot n (origin n) x = false := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨b,x⟩ := x; simp [origin,dot,ih]

theorem qW_origin (n : Nat) (f : Pt n → Int) : W n f (origin n) = sum n f := by
  simp [W,qdot_origin,negIf]

theorem qneg_sum (n : Nat) (b : Bool) (f : Pt n → Int) :
    negIf b (sum n f) = sum n (fun x => negIf b (f x)) := by
  cases b <;> simp [negIf,sum_neg]

theorem qdot_second (n : Nat) (s a b : Pt n) :
    dot n s (plus n a b) = (dot n s a ^^ dot n s b) := by
  rw [dot_sym_gap n s (plus n a b),dot_plus,dot_sym_gap n a s,dot_sym_gap n b s]

def squareSum (n : Nat) (f : Pt n → Int) : Int := sum n (fun x => f x * f x)

def fourthSum (n : Nat) (f : Pt n → Int) : Int := squareSum n (fun x => f x*f x)

theorem qadjoint (n : Nat) (f g : Pt n → Int) :
    sum n (fun a => W n f a * g a) = sum n (fun x => f x * W n g x) := by
  have e (a : Pt n) : W n f a * g a = sum n (fun x => negIf (dot n a x) (f x) * g a) := by
    unfold W; rw [qsum_right_scale]
  have d (x : Pt n) : sum n (fun a => negIf (dot n a x) (f x) * g a) = f x * W n g x := by
    unfold W; rw [← sum_scale]
    congr 1; funext a
    rw [dot_sym_gap n a x]
    cases dot n x a <;> simp [negIf,Int.neg_mul,Int.mul_neg]
  simp only [e]
  rw [sum_comm n n]
  simp only [d]

theorem qparseval (n : Nat) (f : Pt n → Int) : squareSum n (W n f) = (2:Int)^n * squareSum n f := by
  unfold squareSum
  rw [qadjoint]
  simp only [inverse]
  have e (x : Pt n) : f x * ((2:Int)^n * f x) = (2:Int)^n * (f x * f x) := by
    simp [Int.mul_left_comm]
  simp only [e,sum_scale]

theorem qsq_scale (n : Nat) (c : Int) (f : Pt n → Int) :
    squareSum n (fun x => c*f x) = (c*c)*squareSum n f := by
  unfold squareSum
  have e (x : Pt n) : (c*f x)*(c*f x)=(c*c)*(f x*f x) := by
    simp [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  simp only [e,sum_scale]

theorem qmag_negIf (a : Bool) (v : Int) : mag (negIf a v) = mag v := by
  cases a
  · rfl
  · change mag (-v)=mag v
    unfold mag; split <;> split <;> omega

theorem qsq_negIf (a : Bool) (v : Int) : negIf a v * negIf a v = v*v := by
  cases a <;> simp [negIf,Int.neg_mul,Int.mul_neg]

theorem qmag_pos (a : Int) : 0 ≤ mag a := by unfold mag; split <;> omega

theorem qsq_mag (a : Int) : mag a * mag a = a*a := by
  unfold mag; split <;> simp [Int.neg_mul,Int.mul_neg]

def conv (n : Nat) (f g : Pt n → Int) (a : Pt n) : Int :=
  sum n (fun x => f x * g (plus n x a))

theorem qconv_sum (n : Nat) (f g : Pt n → Int) : sum n (conv n f g) = sum n f * sum n g := by
  unfold conv
  rw [sum_comm]
  have e (x : Pt n) : sum n (fun a => f x * g (plus n x a)) = f x * sum n g := by
    rw [sum_scale,qsum_translate]
  simp only [e,qsum_right_scale]

theorem qconv_W (n : Nat) (f g : Pt n → Int) (s : Pt n) :
    W n (conv n f g) s = W n f s * W n g s := by
  unfold W conv
  simp only [qneg_sum]
  rw [sum_comm]
  have e (a x : Pt n) : negIf (dot n s a) (f x * g (plus n x a)) =
      negIf (dot n s x) (f x) * negIf (dot n s (plus n x a)) (g (plus n x a)) := by
    rw [qdot_second]
    cases dot n s x <;> cases dot n s a <;> simp [negIf,Int.neg_mul,Int.mul_neg]
  have tr (y : Pt n) := qsum_translate n y (fun x => negIf (dot n s x) (g x))
  simp only [e,sum_scale,tr,qsum_right_scale]

theorem qbinary_sq (n : Nat) (b : Pt n → Int) (H : ∀ x, b x=0 ∨ b x=1) :
    squareSum n b = sum n b := by
  unfold squareSum
  congr 1; funext x; rcases H x with e|e <;> simp [e]

theorem qconv_origin (n : Nat) (b : Pt n → Int) : conv n b b (origin n) = squareSum n b := by
  simp only [conv,qplus_origin,squareSum]

theorem qconv_binary_nonneg (n : Nat) (b : Pt n → Int) (H : ∀ x, b x=0 ∨ b x=1) (a : Pt n) :
    0 ≤ conv n b b a := by
  apply qsum_nonneg
  intro x; rcases H x with e|e <;> rcases H (plus n x a) with f|f <;> simp [e,f]

theorem qconv_binary_off (n : Nat) (b : Pt n → Int) (H : ∀ x, b x=0 ∨ b x=1)
    (a : Pt n) (ha : a ≠ origin n) (hp : 0 < conv n b b a) : 2 ≤ conv n b b a := by
  obtain ⟨p,ep⟩ := qsum_pos_exists n (fun x => b x*b (plus n x a)) hp
  let q := plus n p a
  have hne : p ≠ q := fun e => qplus_ne n p a ha e.symm
  have inv : plus n q a = p := by
    dsimp [q]; rw [qplus_comm n p a,qplus_comm n (plus n a p) a,qplus_invol]
  have eq : 0 < b q * b (plus n q a) := by
    rw [inv,Int.mul_comm]; exact ep
  exact qsum_two n _ (by
    intro x; rcases H x with e|e <;> rcases H (plus n x a) with f|f <;> simp [e,f]) p q hne (by omega) (by omega)

/-- A binary indicator of eight distinct characters has fourth moment at least 176.
    The identity counts ordered pairs; a nonzero difference occurs at least twice. -/
theorem qbinary_fourth (n : Nat) (b : Pt n → Int) (H : ∀ x, b x=0 ∨ b x=1)
    (hk : sum n b = 8) : (2:Int)^n * 176 ≤ fourthSum n (W n b) := by
  let c := conv n b b
  have hc : sum n c=64 := by dsimp [c]; rw [qconv_sum,hk]; decide
  have h0 : c (origin n)=8 := by dsimp [c]; rw [qconv_origin,qbinary_sq n b H,hk]
  have pt (a : Pt n) : 2*c a + (if origin n=a then (48:Int) else 0) ≤ c a*c a := by
    by_cases h : origin n=a
    · subst a; simp [h0]
    · have hn := qconv_binary_nonneg n b H a
      by_cases hz : c a=0
      · simp [h,hz]
      · have ht : 2 ≤ c a := qconv_binary_off n b H a (fun e => h e.symm) (by change 0 < c a; change 0 ≤ c a at hn; omega)
        have m := Int.mul_le_mul_of_nonneg_left ht (by omega : 0 ≤ c a)
        rw [Int.mul_comm (c a) 2] at m
        simp [h]
        omega
  have e := sum_le n _ _ pt
  rw [sum_add,sum_scale,atom_sum,hc] at e
  change 176 ≤ squareSum n c at e
  have e' := Int.mul_le_mul_of_nonneg_left e (by have p := pow_two_pos_gap n; omega : 0 ≤ (2:Int)^n)
  have pv := qparseval n c
  have wc : W n c = fun x => W n b x * W n b x := funext (qconv_W n b b)
  rw [wc] at pv
  change fourthSum n (W n b) = _ at pv
  omega

end Trades
