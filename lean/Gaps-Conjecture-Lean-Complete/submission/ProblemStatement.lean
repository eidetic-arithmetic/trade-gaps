import Std

namespace OMA.S_gaps_conjecture_trades_with_repeated_blocks

abbrev Pt : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Pt n

def sum : (n : Nat) → (Pt n → Int) → Int
  | 0, f => f ()
  | n+1, f => sum n (fun x => f (false,x)) + sum n (fun x => f (true,x))

def inc : (n : Nat) → (Pt n → Int) → Pt n → Int
  | 0, f, _ => f ()
  | n+1, f, (true,s) => inc n (fun x => f (true,x)) s
  | n+1, f, (false,s) => inc n (fun x => f (false,x)) s + inc n (fun x => f (true,x)) s

def order : (n : Nat) → Pt n → Nat
  | 0, _ => 0
  | n+1, (b,s) => (if b then 1 else 0) + order n s

/-- The two signs give disjoint legs with arbitrary block multiplicities. -/
def LegVolume (n : Nat) (f : Pt n → Int) : Int :=
  sum n (fun x => if 0 ≤ f x then f x else 0)

/-- Windowed spectrum of all finite signed trades of strength t. -/
def Problem : Prop :=
  ∀ (t : Nat) (m : Int),
    (0 < m ∧ m < (2 : Int)^(t+1) ∧
      ∃ (n : Nat) (f : Pt n → Int),
        (∀ s, order n s ≤ t → inc n f s = 0) ∧ LegVolume n f = m) ↔
    ∃ j : Nat, j ≤ t ∧ m = (2 : Int)^(t+1) - 2^j

end OMA.S_gaps_conjecture_trades_with_repeated_blocks
