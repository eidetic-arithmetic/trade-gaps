import GapsCore

/-! Multiplicity splitting and induction on the maximum absolute coefficient. -/
namespace Trades

def UnitTable (n : Nat) (f : Pt n → Int) : Prop := ∀ x, mag (f x) ≤ 1

def ParityRepresentative (n h : Nat) (f b : Pt n → Int) : Prop :=
  UnitTable n b ∧ WalshDivisible n h b ∧ ∀ x, f x % 2 = b x % 2

def splitLayer (n : Nat) (f b : Pt n → Int) : Pt (n+1) → Int
  | (false,x) => (f x + b x)/2
  | (true,x) => (f x - b x)/2

theorem split_layer_sum (n h : Nat) (f b : Pt n → Int)
    (H : ParityRepresentative n h f b) (x : Pt n) :
    splitLayer n f b (false,x) + splitLayer n f b (true,x) = f x := by
  have e := H.2.2 x
  change (f x + b x)/2 + (f x - b x)/2 = f x
  omega

theorem split_layer_diff (n h : Nat) (f b : Pt n → Int)
    (H : ParityRepresentative n h f b) (x : Pt n) :
    splitLayer n f b (false,x) - splitLayer n f b (true,x) = b x := by
  have e := H.2.2 x
  change (f x + b x)/2 - (f x - b x)/2 = b x
  omega

theorem split_divisible (n h : Nat) (f b : Pt n → Int)
    (Hf : WalshDivisible n h f) (H : ParityRepresentative n h f b) :
    WalshDivisible (n+1) h (splitLayer n f b) := by
  intro ⟨a,s⟩
  let f0 : Pt n → Int := fun x => splitLayer n f b (false,x)
  let f1 : Pt n → Int := fun x => splitLayer n f b (true,x)
  have ep : (fun x => f0 x + f1 x) = f := funext (split_layer_sum n h f b H)
  have em : (fun x => f0 x + -f1 x) = b := by
    funext x; have e := split_layer_diff n h f b H x
    change splitLayer n f b (false,x) + -splitLayer n f b (true,x) = b x
    omega
  rw [W_split]
  cases a with
  | false =>
    change (2:Int)^h ∣ W n f0 s + W n f1 s
    rw [← W_add,ep]
    exact Hf s
  | true =>
    change (2:Int)^h ∣ W n f0 s + -W n f1 s
    rw [← W_neg,← W_add,em]
    exact H.2.1 s

theorem split_mag_point (z b : Int) (hb : mag b ≤ 1) (he : z%2=b%2) :
    mag ((z+b)/2) + mag ((z-b)/2) = mag z := by
  unfold mag at hb ⊢
  split at hb <;> split <;> split <;> split <;> omega

theorem split_mass (n h : Nat) (f b : Pt n → Int)
    (H : ParityRepresentative n h f b) : mass (n+1) (splitLayer n f b) = mass n f := by
  change sum n (fun x => mag ((f x+b x)/2)) +
    sum n (fun x => mag ((f x-b x)/2)) = sum n (fun x => mag (f x))
  rw [← sum_add]
  congr 1; funext x
  exact split_mag_point (f x) (b x) (H.1 x) (H.2.2 x)

theorem split_odd (n h : Nat) (f b : Pt n → Int)
    (H : ParityRepresentative n h f b) (ho : HasOdd n f) :
    HasOdd (n+1) (splitLayer n f b) := by
  obtain ⟨x,hx⟩ := ho
  have e := split_layer_sum n h f b H x
  by_cases a : splitLayer n f b (false,x)%2 = 1
  · exact ⟨(false,x),a⟩
  · exact ⟨(true,x),by omega⟩

theorem split_decreases_bound (n h k : Nat) (f b : Pt n → Int)
    (H : ParityRepresentative n h f b) (hk : 1 ≤ k)
    (bound : ∀ x, mag (f x) ≤ (k:Int)+1) :
    ∀ x, mag (splitLayer n f b x) ≤ (k:Int) := by
  intro ⟨a,x⟩
  have h1 := H.1 x
  have parity := H.2.2 x
  have h2 := bound x
  cases a <;> simp only [splitLayer] <;> unfold mag at * <;>
    split at h1 <;> split at h2 <;> split <;> omega

/-- The binary low-weight theorem, in the signed unit-table specialization.
    This is an outstanding formalization obligation, not an axiom. -/
def BinaryWeightLaw : Prop :=
  ∀ (n h : Nat) (f : Pt n → Int), WalshDivisible n h f → HasOdd n f →
    mass n f < 2*(2:Int)^h → UnitTable n f → AllowedMass h (mass n f)

/-- The exact remaining geometric and quadratic input to the splitting proof.
    First two Kasami–Tokura forms give the representative. The third forces
    ratio 15/8. This is an outstanding obligation, not an axiom. -/
def ParityLiftOrQuadratic : Prop :=
  ∀ (n h : Nat) (f : Pt n → Int), WalshDivisible n h f → HasOdd n f →
    mass n f < 2*(2:Int)^h →
    (∃ b, ParityRepresentative n h f b) ∨ 8*mass n f = 15*(2:Int)^h

theorem exceptional_allowed (h : Nat) (L : Int) (he : 8*L = 15*(2:Int)^h) :
    AllowedMass h L := by
  have hg : 3 ≤ h := by
    by_cases hh : 3 ≤ h
    · exact hh
    · have casesH : h=0 ∨ h=1 ∨ h=2 := by omega
      rcases casesH with rfl|rfl|rfl
      · change 8*L=15 at he; omega
      · change 8*L=30 at he; omega
      · change 8*L=60 at he; omega
  let j := h-3
  have eqh : h=j+3 := by dsimp [j]; omega
  refine ⟨j,by omega,?_⟩
  rw [eqh] at he ⊢
  simp only [Int.pow_succ] at he ⊢
  omega

/-- Finite bound on all absolute entries. -/
theorem entry_le_mass (n : Nat) (f : Pt n → Int) (x : Pt n) : mag (f x) ≤ mass n f := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    obtain ⟨a,x⟩ := x
    have p := mass_nonnegative n (fun y => f (false,y))
    have q := mass_nonnegative n (fun y => f (true,y))
    change _ ≤ mass n (fun y => f (false,y)) + mass n (fun y => f (true,y))
    cases a
    · have e := ih (fun y => f (false,y)) x; omega
    · have e := ih (fun y => f (true,y)) x; omega

/-- All-rank reduction by induction on the coefficient bound. No finite bound
    on ambient dimension is assumed: the splitting increases it. -/
theorem ambient_bounded_of_inputs (weight : BinaryWeightLaw) (lift : ParityLiftOrQuadratic)
    (h k : Nat) (n : Nat) (f : Pt n → Int) (H : WalshDivisible n h f)
    (ho : HasOdd n f) (hi : mass n f < 2*(2:Int)^h)
    (bound : ∀ x, mag (f x) ≤ (k:Int)) : AllowedMass h (mass n f) := by
  induction k generalizing n with
  | zero =>
    obtain ⟨x,hx⟩ := ho
    have e := bound x
    unfold mag at e; split at e <;> omega
  | succ k ih =>
    classical
    by_cases unit : UnitTable n f
    · exact weight n h f H ho hi unit
    · have hk : 1 ≤ k := by
        by_cases p : 1 ≤ k
        · exact p
        · have p0 : k=0 := by omega
          subst k
          exact False.elim (unit (by intro x; exact bound x))
      rcases lift n h f H ho hi with ⟨b,hb⟩|he
      · let g := splitLayer n f b
        have mg : mass (n+1) g = mass n f := split_mass n h f b hb
        have hg : WalshDivisible (n+1) h g := split_divisible n h f b H hb
        have og : HasOdd (n+1) g := split_odd n h f b hb ho
        have bg : ∀ x, mag (g x) ≤ (k:Int) :=
          split_decreases_bound n h k f b hb hk (by intro x; have e := bound x; omega)
        have hgsmall : mass (n+1) g < 2*(2:Int)^h := by rw [mg]; exact hi
        have result := ih (n+1) g hg og hgsmall bg
        rwa [mg] at result
      · exact exceptional_allowed h (mass n f) he

theorem ambient_of_inputs (weight : BinaryWeightLaw) (lift : ParityLiftOrQuadratic)
    (n h : Nat) (f : Pt n → Int) (H : WalshDivisible n h f)
    (ho : HasOdd n f) (hi : mass n f < 2*(2:Int)^h) : AllowedMass h (mass n f) := by
  apply ambient_bounded_of_inputs weight lift h (mass n f).toNat n f H ho hi
  intro x
  have e := entry_le_mass n f x
  have hp := mass_nonnegative n f
  omega

/-- Explicitly conditional reduction to the original unrestricted theorem.
    It is intentionally NOT an unconditional proof of GapsExclusion. -/
theorem gaps_exclusion_of_inputs (weight : BinaryWeightLaw) (lift : ParityLiftOrQuadratic) :
    GapsExclusion := by
  intro n t f T lo hi
  have nz := nonzero_of_mass n f lo
  have ho := trade_odd n (t+1) f T nz hi
  obtain ⟨j,hj,e⟩ := ambient_of_inputs weight lift n (t+1) f (trade_divisible n (t+1) f T) ho hi
  have v := mass_twice_volume n t f T
  cases j with
  | zero => simp at e; omega
  | succ j =>
    refine ⟨j,by omega,?_⟩
    rw [Int.pow_succ] at e
    omega
end Trades
