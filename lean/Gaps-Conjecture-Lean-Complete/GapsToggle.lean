import GapsDescent

namespace Trades

def toggleFlat (n h : Nat) (u : Pt n → Int) (A : AffineEmbedding h n) : Pt n → Int :=
  oddTable n (fun x => u x+flatIndicator h n A x)

theorem toggle_binary (n h : Nat) (u : Pt n → Int) (A : AffineEmbedding h n) (x : Pt n) :
    toggleFlat n h u A x=0 ∨ toggleFlat n h u A x=1 := by unfold toggleFlat oddTable; omega

theorem toggle_even (n h : Nat) (u : Pt n → Int) (A : AffineEmbedding h n) (C : EvenMoments n h u) :
    EvenMoments n h (toggleFlat n h u A) := by
  intro s hs
  unfold toggleFlat
  rw [inc_mod2_gap,inc_add]
  have a := inc_even_of_walsh n h _ (flatIndicator_divisible h n A) s hs
  have b := C s hs
  omega

theorem toggle_weight (n h : Nat) (u : Pt n → Int) (A : AffineEmbedding h n)
    (bin : ∀ x, u x=0 ∨ u x=1) : sum n (toggleFlat n h u A) =
    sum n u + (2:Int)^h - 2*sum n (fun x => u x*flatIndicator h n A x) := by
  have pt (x) : toggleFlat n h u A x + 2*(u x*flatIndicator h n A x) = u x+flatIndicator h n A x := by
    dsimp only [toggleFlat,oddTable]
    rcases bin x with e|e <;> rcases flatIndicator_binary h n A x with d|d <;> rw [e,d] <;> decide
  have eq := congrArg (sum n) (funext pt)
  rw [sum_add,sum_scale,sum_add,flat_size] at eq
  omega

theorem toggle_invol (n h : Nat) (u : Pt n → Int) (A : AffineEmbedding h n)
    (bin : ∀ x, u x=0 ∨ u x=1) : toggleFlat n h (toggleFlat n h u A) A=u := by
  funext x; dsimp only [toggleFlat,oddTable]
  rcases bin x with e|e <;> omega

def FlatPair (n h : Nat) (u : Pt n → Int) : Prop :=
  ∃ A B : AffineEmbedding h n, ∀ x, u x=(flatIndicator h n A x-flatIndicator h n B x)%2

def DenseFlat (n h : Nat) (u : Pt n → Int) : Prop :=
  ∃ A : AffineEmbedding (h+2) n,
    (∀ x, (¬ ∃ p, A.key p=x) → u x=0) ∧ 7*(2:Int)^h ≤ 4*sum n u

/-- The two upward steps in a weight induction on binary words. -/
def PairToggleStep : Prop := ∀ n h u (A : AffineEmbedding h n),
    BinaryCode n h u → FlatPair n h u → sum n u < sum n (toggleFlat n h u A) →
    sum n (toggleFlat n h u A) < 2*(2:Int)^h →
    FlatPair n h (toggleFlat n h u A) ∨ DenseFlat n h (toggleFlat n h u A)

def DenseToggleStep : Prop := ∀ n h u (A : AffineEmbedding h n),
    BinaryCode n h u → DenseFlat n h u → sum n u < sum n (toggleFlat n h u A) →
    sum n (toggleFlat n h u A) < 2*(2:Int)^h → DenseFlat n h (toggleFlat n h u A)

theorem geometry_of_toggle_steps (pairStep : PairToggleStep) (denseStep : DenseToggleStep) :
    LowWeightGeometry := by
  intro n h u C small
  generalize sizeEq : (sum n u).toNat = k
  induction k using Nat.strongRecOn generalizing u with
  | ind k ih =>
    obtain ⟨A,heavy⟩ := binary_heavy_flat n h u C small
    let v := toggleFlat n h u A
    have w := toggle_weight n h u A C.1
    have dec : sum n v < sum n u := by change sum n (toggleFlat n h u A) < _; omega
    have b := toggle_binary n h u A
    have V : EvenMoments n h v := toggle_even n h u A C.2.2
    have inv : toggleFlat n h v A = u := toggle_invol n h u A C.1
    by_cases non : ∃ x, v x=1
    · have cv : BinaryCode n h v := ⟨b,non,V⟩
      have mn := binary_code_minimum n h v cv
      have pos := pow_two_pos_gap h
      have rec := ih (sum n v).toNat (by omega) v cv (by omega) rfl
      rcases rec with ⟨B,hB⟩|pair|dense
      · right; left
        refine ⟨B,A,fun x => ?_⟩
        have e := congrFun inv x
        change (v x+flatIndicator h n A x)%2 = u x at e
        rw [hB] at e
        omega
      · have step := pairStep n h v A cv pair (by rwa [inv]) (by rwa [inv])
        rw [inv] at step
        exact Or.inr step
      · have step := denseStep n h v A cv dense (by rwa [inv]) (by rwa [inv])
        rw [inv] at step
        exact Or.inr (Or.inr step)
    · left
      refine ⟨A,fun x => ?_⟩
      have e : v x=0 := (b x).resolve_right (fun hx => non ⟨x,hx⟩)
      change (u x+flatIndicator h n A x)%2=0 at e
      rcases C.1 x with a|a <;> rcases flatIndicator_binary h n A x with d|d <;> omega

theorem gaps_conjecture_of_toggles (p : PairToggleStep) (d : DenseToggleStep) : GapsConjecture :=
  gaps_conjecture_of_geometry (geometry_of_toggle_steps p d)

end Trades
