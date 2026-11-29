import GapsSplitting

/-! Binary parity moments, affine flat signings and interfaces for the low-weight arguments. -/
namespace Trades

def oddTable (n : Nat) (f : Pt n → Int) : Pt n → Int := fun x => f x % 2

theorem inc_mod2_gap (n : Nat) (f : Pt n → Int) (s : Pt n) :
    inc n (oddTable n f) s % 2 = inc n f s % 2 := by
  induction n with
  | zero => change (f () % 2) % 2 = f () % 2; omega
  | succ n ih =>
    obtain ⟨b,s⟩ := s
    cases b
    · change (inc n (oddTable n (fun x => f (false,x))) s +
        inc n (oddTable n (fun x => f (true,x))) s)%2 = _
      change _ = (inc n (fun x => f (false,x)) s + inc n (fun x => f (true,x)) s)%2
      have e0 := ih (fun x => f (false,x)) s
      have e1 := ih (fun x => f (true,x)) s
      omega
    · exact ih (fun x => f (true,x)) s

theorem WalshDivisible.marginal (n h : Nat) (f : Pt (n+1) → Int)
    (H : WalshDivisible (n+1) h f) :
    WalshDivisible n h (fun x => f (false,x) + f (true,x)) := by
  intro s
  have e := H (false,s)
  rw [W_split] at e
  change (2:Int)^h ∣ W n (fun x => f (false,x)) s + W n (fun x => f (true,x)) s at e
  rw [W_add]
  exact e

theorem WalshDivisible.right (n h : Nat) (f : Pt (n+1) → Int)
    (H : WalshDivisible (n+1) (h+1) f) :
    WalshDivisible n h (fun x => f (true,x)) := by
  intro s
  obtain ⟨a,ha⟩ := H (false,s)
  obtain ⟨b,hb⟩ := H (true,s)
  rw [W_split] at ha hb
  change W n (fun x => f (false,x)) s + W n (fun x => f (true,x)) s = _ at ha
  change W n (fun x => f (false,x)) s + -W n (fun x => f (true,x)) s = _ at hb
  rw [Int.pow_succ,Int.mul_right_comm ((2:Int)^h) 2 a] at ha
  rw [Int.pow_succ,Int.mul_right_comm ((2:Int)^h) 2 b] at hb
  refine ⟨a-b,?_⟩
  rw [Int.mul_sub]
  omega

/-- Divisibility alone, not real-moment vanishing, implies the mod-two code
condition at every order below h. -/
theorem inc_even_of_walsh (n h : Nat) (f : Pt n → Int)
    (H : WalshDivisible n h f) (s : Pt n) (hs : order n s < h) :
    inc n f s % 2 = 0 := by
  induction n generalizing h with
  | zero =>
    cases h with
    | zero => simp [order] at hs
    | succ h =>
      obtain ⟨k,hk⟩ := H ()
      change f () = _ at hk
      change f ()%2=0
      rw [Int.pow_succ,Int.mul_right_comm ((2:Int)^h) 2 k] at hk
      omega
  | succ n ih =>
    obtain ⟨a,s⟩ := s
    cases a with
    | false =>
      have e := ih h (fun x => f (false,x)+f (true,x)) (WalshDivisible.marginal n h f H) s
        (by simpa [order] using hs)
      rw [inc_add] at e
      exact e
    | true =>
      cases h with
      | zero => simp [order] at hs
      | succ h =>
        exact ih h (fun x => f (true,x)) (WalshDivisible.right n h f H) s (by simp [order] at hs; omega)

def BinaryCode (n h : Nat) (u : Pt n → Int) : Prop :=
  (∀ x, u x=0 ∨ u x=1) ∧ (∃ x, u x=1) ∧
  (∀ s, order n s < h → inc n u s % 2 = 0)

theorem odd_binary_code (n h : Nat) (f : Pt n → Int)
    (H : WalshDivisible n h f) (ho : HasOdd n f) :
    BinaryCode n h (oddTable n f) := by
  refine ⟨?_,ho,?_⟩
  · intro x; unfold oddTable; omega
  · intro s hs; rw [inc_mod2_gap]; exact inc_even_of_walsh n h f H s hs

theorem odd_weight_le_mass (n : Nat) (f : Pt n → Int) :
    sum n (oddTable n f) ≤ mass n f := by
  apply sum_le
  intro x; unfold oddTable mag; split <;> omega

theorem odd_weight_eq_mass (n : Nat) (f : Pt n → Int) (H : UnitTable n f) :
    sum n (oddTable n f) = mass n f := by
  unfold mass
  congr 1; funext x
  have e := H x
  change mag (f x) ≤ 1 at e
  unfold oddTable mag at *
  split at e <;> split <;> omega

/-- An injective affine parametrization of an h-flat. Character pullback is
an explicit definition of affinity; it avoids choosing any basis on the image. -/
structure AffineEmbedding (h n : Nat) where
  key : Pt h → Pt n
  injective : ∀ x y, key x = key y → x = y
  pullback : ∀ s : Pt n, ∃ (u : Pt h) (c : Bool), ∀ x,
    dot n s (key x) = (c ^^ dot h u x)

def flatIndicator (h n : Nat) (A : AffineEmbedding h n) : Pt n → Int :=
  marginalTable h n A.key (fun _ => 1)

theorem flatIndicator_binary (h n : Nat) (A : AffineEmbedding h n) (x : Pt n) :
    flatIndicator h n A x = 0 ∨ flatIndicator h n A x = 1 := by
  classical
  by_cases e : ∃ y, A.key y = x
  · obtain ⟨y,hy⟩ := e
    have ep (p : Pt h) : (if A.key p=x then (1:Int) else 0) = (if y=p then 1 else 0) := by
      by_cases he : y=p
      · subst p; simp [hy]
      · have hn : A.key p ≠ x := fun hp => he (A.injective y p (hy.trans hp.symm))
        simp [hn,he]
    right
    unfold flatIndicator marginalTable
    simp only [ep,atom_sum]
  · left
    have ep (p : Pt h) : (if A.key p=x then (1:Int) else 0)=0 := by
      have hn : A.key p ≠ x := fun hp => e ⟨p,hp⟩
      simp [hn]
    unfold flatIndicator marginalTable
    simp [ep,sum_const]

theorem constant_character (h : Nat) (u : Pt h) :
    W h (fun _ => 1) u = 0 ∨ W h (fun _ => 1) u = (2:Int)^h := by
  induction h with
  | zero => right; cases u; rfl
  | succ h ih =>
    obtain ⟨a,u⟩ := u
    rw [W_split]
    cases a with
    | false =>
      change W h (fun _ => 1) u + W h (fun _ => 1) u = 0 ∨ _
      rcases ih u with e|e
      · left; omega
      · right; change W h (fun _ => 1) u + W h (fun _ => 1) u = (2:Int)^(h+1); rw [Int.pow_succ]; omega
    | true => left; change W h (fun _ => 1) u + -W h (fun _ => 1) u = 0; omega

theorem flatIndicator_divisible (h n : Nat) (A : AffineEmbedding h n) :
    WalshDivisible n h (flatIndicator h n A) := by
  intro s
  unfold flatIndicator
  rw [push_test]
  obtain ⟨u,c,he⟩ := A.pullback s
  simp only [he]
  cases c with
  | false =>
    simp only [Bool.false_xor]
    change (2:Int)^h ∣ W h (fun _ => 1) u
    rcases constant_character h u with e|e <;> rw [e] <;> simp
  | true =>
    have e (x : Pt h) : negIf (true ^^ dot h u x) 1 = -negIf (dot h u x) 1 := by
      cases dot h u x <;> decide
    simp only [e,sum_neg]
    change (2:Int)^h ∣ -W h (fun _ => 1) u
    rcases constant_character h u with e|e <;> rw [e] <;> simp

theorem flat_parity_rep (n h : Nat) (f : Pt n → Int) (A : AffineEmbedding h n)
    (E : ∀ x, oddTable n f x=flatIndicator h n A x) :
    ParityRepresentative n h f (flatIndicator h n A) := by
  refine ⟨?_,flatIndicator_divisible h n A,?_⟩
  · intro x; rcases flatIndicator_binary h n A x with e|e <;> simp [e,mag]
  · intro x; have eq := E x
    change f x % 2 = flatIndicator h n A x at eq
    rcases flatIndicator_binary h n A x with e|e <;> rw [e] at eq ⊢ <;> omega

theorem twoflat_parity_rep (n h : Nat) (f : Pt n → Int) (A B : AffineEmbedding h n)
    (E : ∀ x, oddTable n f x=(flatIndicator h n A x-flatIndicator h n B x)%2) :
    ParityRepresentative n h f (fun x => flatIndicator h n A x-flatIndicator h n B x) := by
  refine ⟨?_,?_,E⟩
  · intro x
    rcases flatIndicator_binary h n A x with ea|ea <;>
      rcases flatIndicator_binary h n B x with eb|eb <;> simp [ea,eb,mag]
  · intro s
    change (2:Int)^h ∣ W n (fun x => flatIndicator h n A x + -flatIndicator h n B x) s
    rw [W_add,W_neg]
    exact Int.dvd_add (flatIndicator_divisible h n A s) (Int.dvd_neg.mpr (flatIndicator_divisible h n B s))

/-- Nondegenerate quadratic on a six-dimensional binary subspace. The
full Kasami–Tokura third form needs the ambient (h+2)-flat and polar rank
>=6. The proof obligation below uses that precise geometric alternative.

The predicate describes an affine-coordinate quadratic: a Boolean polynomial
of degree at most two whose polar form is nonsingular on a six-dimensional
embedded subspace. The rank condition is stated via character-style dot tests.
-/
def QBit (r : Nat) (q : Pt r → Bool) (x y : Pt r) : Bool :=
  q (plus r x y) ^^ q x ^^ q y ^^ q (origin r)

def BilinearPolar (r : Nat) (q : Pt r → Bool) : Prop :=
  ∀ x y z, QBit r q (plus r x y) z = (QBit r q x z ^^ QBit r q y z)

def SixNondegenerate (r : Nat) (q : Pt r → Bool) : Prop :=
  ∃ (A : AffineEmbedding 6 r), A.key (origin 6) = origin r ∧
    ∀ u, u ≠ origin 6 → ∃ v, QBit r q (A.key u) (A.key v) = true

def QuadraticType (n h : Nat) (u : Pt n → Int) : Prop :=
  ∃ (A : AffineEmbedding (h+2) n) (q : Pt (h+2) → Bool),
    BilinearPolar (h+2) q ∧ SixNondegenerate (h+2) q ∧
    u = marginalTable (h+2) n A.key (fun x => if q x then 1 else 0) ∧
    4*sum n u ≥ 7*(2:Int)^h

/-- Remaining obligation K. This states the classical binary low-weight theorem
in the precise form needed by the splitting argument, including its known
weight spectrum. No integer-trade conclusion is assumed. -/
def KasamiTokuraInput : Prop :=
  ∀ (n h : Nat) (u : Pt n → Int), BinaryCode n h u → sum n u < 2*(2:Int)^h →
    AllowedMass h (sum n u) ∧
    ((∃ A : AffineEmbedding h n, ∀ x, u x=flatIndicator h n A x) ∨
     (∃ A B : AffineEmbedding h n, ∀ x, u x=(flatIndicator h n A x-flatIndicator h n B x)%2) ∨
     QuadraticType n h u)

/-- Remaining obligation Q. The genuinely new six-dimensional rigidity
argument, Lemma 42.3 of the later Fourier-norm paper. -/
def QuadraticRigidityInput : Prop :=
  ∀ (n h : Nat) (f : Pt n → Int), WalshDivisible n h f → HasOdd n f →
    mass n f < 2*(2:Int)^h → QuadraticType n h (oddTable n f) →
    8*mass n f=15*(2:Int)^h

theorem binary_weight_of_K (K : KasamiTokuraInput) : BinaryWeightLaw := by
  intro n h f H ho hi unit
  have bc := odd_binary_code n h f H ho
  have e := odd_weight_eq_mass n f unit
  have H' : sum n (oddTable n f) < 2*(2:Int)^h := by rw [e]; exact hi
  have w := (K n h (oddTable n f) bc H').1
  rwa [e] at w

theorem parity_lift_of_KQ (K : KasamiTokuraInput) (Q : QuadraticRigidityInput) :
    ParityLiftOrQuadratic := by
  intro n h f H ho hi
  have bc := odd_binary_code n h f H ho
  have bd := odd_weight_le_mass n f
  have sm : sum n (oddTable n f) < 2*(2:Int)^h := by omega
  rcases (K n h (oddTable n f) bc sm).2 with ⟨A,e⟩|⟨A,B,e⟩|quad
  · exact Or.inl ⟨_,flat_parity_rep n h f A e⟩
  · exact Or.inl ⟨_,twoflat_parity_rep n h f A B e⟩
  · exact Or.inr (Q n h f H ho hi quad)
end Trades
