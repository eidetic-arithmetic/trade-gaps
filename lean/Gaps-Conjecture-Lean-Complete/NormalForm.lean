import Cube
namespace Trades

def parity : (n : Nat) → Pt n → Bool
  | 0, _ => false
  | n+1, (b,x) => b ^^ parity n x

def flip (n) (f : Pt n → Int) (x : Pt n) := negIf (parity n x) (f x)

theorem ord_le (n) (s : Pt n) : order n s ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨b,s⟩ := s; have := ih s
    cases b <;> simp [order] <;> omega

theorem marginal (n h) (f : Pt (n+1) → Int) (T : Trade (n+1) h f) :
    Trade n h (fun x => f (false,x) + f (true,x)) := by
  intro s hs; rw [inc_add]; exact T (false,s) (by simpa [order] using hs)

theorem right_slice (n h) (f : Pt (n+1) → Int) (T : Trade (n+1) (h+1) f) :
    Trade n h (fun x => f (true,x)) := by
  intro s hs; exact T (true,s) (by simp [order]; omega)

theorem vanish (n) (f : Pt n → Int) (T : Trade n (n+1) f) : ∀ x, f x = 0 := by
  induction n with
  | zero => exact fun _ => T () (by decide)
  | succ n ih =>
    have L := marginal _ _ f T
    have LL : Trade n (n+1) (fun x => f (false,x) + f (true,x)) :=
      fun s hs => L s (by omega)
    have e := ih _ LL
    have r := ih _ (right_slice _ _ f T)
    intro ⟨b,x⟩; specialize e x; specialize r x; cases b <;> omega

theorem highest (n) (f : Pt n → Int) (T : Trade n n f) :
    ∃ c, ∀ x, flip n f x = c := by
  induction n with
  | zero => exact ⟨f (), fun _ => rfl⟩
  | succ n ih =>
    have e := vanish n _ (marginal _ _ f T)
    obtain ⟨c,hc⟩ := ih _ (right_slice _ _ f T)
    refine ⟨-c, ?_⟩
    intro ⟨b,x⟩; specialize e x; specialize hc x
    cases b <;> cases h : parity n x <;> simp_all [flip,parity,negIf] <;> omega

-- A form on n spins stores its signed coefficients in the same recursive order as the cube.
def Weights : Nat → Type
  | 0 => Unit
  | n+1 => Int × Weights n

def linear : (n : Nat) → Weights n → Pt n → Int
  | 0, _, _ => 0
  | n+1, (v,w), (b,x) => negIf b v + linear n w x

def negateWeights : (n : Nat) → Weights n → Weights n
  | 0, _ => ()
  | n+1, (a,w) => (-a,negateWeights n w)

theorem normal_form (n) (f : Pt n → Int) (T : Trade n (n-1) f) :
    ∃ (c : Int) (w : Weights n), ∀ x, 2 * flip n f x = c + linear n w x := by
  induction n with
  | zero => exact ⟨2*f (), (), fun x => by cases x; simp [flip,parity,linear,negIf]⟩
  | succ n ih =>
    have HH : Trade n n (fun x => f (false,x) + f (true,x)) :=
      marginal _ _ f T
    obtain ⟨v, hv⟩ := highest n _ HH
    have TT : Trade n (n-1) (fun x => f (true,x)) := by
      intro u hu
      apply T (true,u)
      simp [order]; omega
    obtain ⟨c,w,hw⟩ := ih _ TT
    refine ⟨v-c, (v, negateWeights n w), ?_⟩
    · intro ⟨b,x⟩
      specialize hv x; specialize hw x
      have negLin : ∀ (m) (u : Weights m) (y : Pt m),
            linear m (negateWeights m u) y = -linear m u y := by
        intro m; induction m with
        | zero => intros; rfl
        | succ m hi =>
          intro ⟨a,u⟩ ⟨j,y⟩
          cases j <;> simp [negateWeights, linear, negIf, hi] <;> omega
      simp only [linear, negLin]
      cases b <;> cases he : parity n x <;> simp_all [flip,parity,negIf] <;> omega
end Trades
