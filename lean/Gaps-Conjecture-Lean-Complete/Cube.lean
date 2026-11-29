import Std
namespace Trades

def Pt : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Pt n

def sum : (n : Nat) → (Pt n → Int) → Int
  | 0, f => f ()
  | n+1, f => sum n (fun x => f (false,x)) + sum n (fun x => f (true,x))

theorem sum_add (n) (f g : Pt n → Int) :
    sum n (fun x => f x + g x) = sum n f + sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; omega

theorem sum_neg (n) (f : Pt n → Int) :
    sum n (fun x => - f x) = - sum n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; omega

theorem sum_le (n) (f g : Pt n → Int) (h : ∀ x, f x ≤ g x) :
    sum n f ≤ sum n g := by
  induction n with
  | zero => exact h ()
  | succ n ih => exact Int.add_le_add (ih _ _ (fun x => h (false,x))) (ih _ _ (fun x => h (true,x)))

def negIf (b : Bool) (a : Int) := if b then -a else a

def dot : (n : Nat) → Pt n → Pt n → Bool
  | 0, _, _ => false
  | n+1, (i,s), (j,x) => (i && j) ^^ dot n s x

def plus : (n : Nat) → Pt n → Pt n → Pt n
  | 0, _, _ => ()
  | n+1, (i,s), (j,u) => (i ^^ j, plus n s u)

theorem dot_plus (n) (a b x : Pt n) :
    dot n (plus n a b) x = (dot n a x ^^ dot n b x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,s⟩ := a; obtain ⟨b,t⟩ := b; obtain ⟨x,y⟩ := x
    simp only [dot, plus, ih]
    cases a <;> cases b <;> cases x <;> cases dot n s y <;> cases dot n t y <;> rfl

def W (n) (f : Pt n → Int) (s : Pt n) := sum n (fun x => negIf (dot n s x) (f x))
def twist (n) (f : Pt n → Int) (s : Pt n) (x : Pt n) := negIf (dot n s x) (f x)

theorem twist_W (n) (f : Pt n → Int) (s u : Pt n) :
    W n (twist n f s) u = W n f (plus n u s) := by
  unfold W
  congr 1; funext x; simp only [twist, dot_plus]
  cases dot n u x <;> cases dot n s x <;> simp [negIf]

theorem W_split (n) (f : Pt (n+1) → Int) (b : Bool) (s : Pt n) :
    W (n+1) f (b,s) = W n (fun x => f (false,x)) s + negIf b (W n (fun x => f (true,x)) s) := by
  cases b
  · simp [W, sum, dot, negIf]
  · have e : ∀ (c : Bool) (v : Int), negIf (true ^^ c) v = -negIf c v := by
      intro c v; cases c <;> simp [negIf]
    unfold W
    simp only [sum, dot, Bool.true_and, Bool.false_xor, e, sum_neg]
    simp [negIf]

theorem W_nonzero (n) (f : Pt n → Int) (h : ∃ x, f x ≠ 0) :
    ∃ s, W n f s ≠ 0 := by
  induction n with
  | zero => exact ⟨(), h.elim (fun _ hx => hx)⟩
  | succ n ih =>
    obtain ⟨⟨b,x⟩, hx⟩ := h
    obtain ⟨s, hs⟩ := ih (fun y => f (b,y)) ⟨x,hx⟩
    by_cases e : W (n+1) f (false,s) ≠ 0
    · exact ⟨_, e⟩
    · refine ⟨(true,s), ?_⟩
      simp [W_split, negIf] at e ⊢
      cases b <;> dsimp at hs <;> omega

-- The incidence test selects the one-slice at marked coordinates.
def inc : (n : Nat) → (Pt n → Int) → Pt n → Int
  | 0, f, _ => f ()
  | n+1, f, (true,s) => inc n (fun x => f (true,x)) s
  | n+1, f, (false,s) => inc n (fun x => f (false,x)) s + inc n (fun x => f (true,x)) s

def order : (n : Nat) → Pt n → Nat
  | 0, _ => 0
  | n+1, (b,s) => (if b then 1 else 0) + order n s

def Trade (n h) (f : Pt n → Int) := ∀ s, order n s < h → inc n f s = 0

theorem inc_add (n) (f g : Pt n → Int) (s : Pt n) :
    inc n (fun x => f x + g x) s = inc n f s + inc n g s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,s⟩ := s
    cases b <;> simp only [inc, ih] <;> omega

theorem W_add (n) (f g : Pt n → Int) (s : Pt n) :
    W n (fun x => f x + g x) s = W n f s + W n g s := by
  unfold W
  rw [← sum_add]
  congr 1; funext x; cases dot n s x <;> simp [negIf, Int.neg_add]

theorem lattice (n h) (f : Pt n → Int) (T : Trade n h f) (s : Pt n) :
    (2:Int)^h ∣ W n f s := by
  induction n generalizing h with
  | zero =>
    cases h with
    | zero => simp
    | succ h =>
      have e := T () (by simp [order])
      change f () = 0 at e
      change _ ∣ f (); simp [e]
  | succ n ih =>
    obtain ⟨b,s⟩ := s
    let f0 := fun x : Pt n => f (false,x)
    let f1 := fun x : Pt n => f (true,x)
    have Tsum : Trade n h (fun x => f0 x + f1 x) := by
      intro u hu; rw [inc_add]; exact T (false,u) (by simpa [order] using hu)
    have S := ih h _ Tsum s
    rw [W_add] at S
    rw [W_split]
    cases b with
    | false => exact S
    | true =>
      cases h with
      | zero => simp
      | succ h =>
        have T1 : Trade n h f1 := fun u hu => T (true,u) (by simp [order]; omega)
        obtain ⟨v,hv⟩ := ih h _ T1 s
        obtain ⟨w,hw⟩ := S
        refine ⟨w-v, ?_⟩
        change W n f0 s + -W n f1 s = _
        rw [Int.mul_sub, Int.pow_succ, Int.mul_right_comm ((2:Int)^h) 2 v, ← hv]
        rw [Int.pow_succ] at hw
        omega

def mag (a : Int) := if a < 0 then -a else a
def mass (n) (f : Pt n → Int) := sum n (fun x => mag (f x))

theorem W_le (n) (f : Pt n → Int) (s : Pt n) :
    W n f s ≤ mass n f ∧ - W n f s ≤ mass n f := by
  constructor
  · apply sum_le; intro x; cases dot n s x <;> simp [negIf,mag] <;> split <;> omega
  · unfold W; rw [← sum_neg]; apply sum_le
    intro x; cases dot n s x <;> simp [negIf,mag] <;> split <;> omega
end Trades
