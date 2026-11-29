import Std

/-! Unrestricted repeated-block gaps conjecture. Jason Gray.
    Self-contained proof source, generated from the accompanying modular project. -/


/- Source module Cube. -/
section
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
end


/- Source module NormalForm. -/
section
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
end


/- Source module Moments. -/
section
namespace Trades

/-- Sum over all signed sums, with a starting value x. -/
def walk : List Int → (Int → Int) → Int → Int
  | [], g, x => g x
  | a::w, g, x => walk w g (x+a) + walk w g (x-a)

def coeffs : (n : Nat) → Weights n → List Int
  | 0, _ => []
  | n+1, (v,w) => v :: coeffs n w

theorem walk_cube (n) (w : Weights n) (g : Int → Int) (x : Int) :
    sum n (fun y => g (x + linear n w y)) = walk (coeffs n w) g x := by
  induction n generalizing x with
  | zero => simp [sum,linear,walk,coeffs]
  | succ n ih =>
    obtain ⟨v,w⟩ := w
    simp [sum,linear,negIf,coeffs,walk,← Int.add_assoc, ih, Int.sub_eq_add_neg]

theorem walk_even (w) (g : Int → Int) (e : ∀ x, g (-x) = g x) (x : Int) :
    walk w g (-x) = walk w g x := by
  induction w generalizing x with
  | nil => exact e x
  | cons a w ih =>
    have h1 : -x+a = -(x-a) := by omega
    have h2 : -x-a = -(x+a) := by omega
    simp only [walk,h1,h2,ih]; omega

def probe (k l x : Int) := k*mag x-l

theorem probe_even (k l x) : probe k l (-x) = probe k l x := by
  have e : mag (-x) = mag x := by unfold mag; split <;> split <;> omega
  simp [probe,e]

def observe (n) (f : Pt n → Int) (k l : Int) :=
  sum n (fun x => probe k l (2*f x))

theorem model_score (n) (f : Pt n → Int) (w : Weights n) (c : Int)
    (rep : ∀ x, 2 * flip n f x = c + linear n w x) (k l) :
    walk (c :: coeffs n w) (probe k l) 0 = 2 * observe n f k l := by
  simp only [walk,Int.zero_add,Int.zero_sub,walk_even _ _ (probe_even k l)]
  rw [← walk_cube]
  have e : (fun y => probe k l (c + linear n w y)) =
      (fun y => probe k l (2 * f y)) := by
    funext y; rw [← rep]; unfold flip negIf
    split
    · have hh : 2*(-f y) = -(2*f y) := by omega
      simp [hh,probe_even]
    · rfl
  rw [e]; unfold observe; omega

theorem step (w) (g : Int → Int) (a x : Int)
    (cv : ∀ z, 2*g z ≤ g (z+a)+g (z-a)) :
    2*walk w g x ≤ walk w g (x+a)+walk w g (x-a) := by
  induction w generalizing x with
  | nil => exact cv x
  | cons b w ih =>
    have h1 := ih (x+b); have h2 := ih (x-b)
    simp only [walk]
    have h3 : x+a+b=x+b+a := by omega
    have h4 : x+a-b=x-b+a := by omega
    have h5 : x-a+b=x+b-a := by omega
    have h6 : x-a-b=x-b-a := by omega
    rw [h3,h4,h5,h6]; omega

theorem probe_conv (k l a z : Int) (hk : 0 ≤ k) :
    2*probe k l z ≤ probe k l (z+a)+probe k l (z-a) := by
  have h : mag z + mag z ≤ mag (z+a) + mag (z-a) := by
    unfold mag; split <;> split <;> split <;> omega
  have := Int.mul_le_mul_of_nonneg_left h hk
  simp only [Int.mul_add] at this
  unfold probe; omega

theorem walk_perm {w v : List Int} (h : w.Perm v) (g : Int → Int) (x : Int) :
    walk w g x = walk v g x := by
  induction h generalizing x with
  | nil => rfl
  | cons a _ ih => simp [walk, ih]
  | swap a b w =>
    simp only [walk]
    have h1 : x+b+a=x+a+b := by omega
    have h2 : x+b-a=x-a+b := by omega
    have h3 : x-b+a=x+a-b := by omega
    have h4 : x-b-a=x-a-b := by omega
    rw [h1,h2,h3,h4]; omega
  | trans _ _ h1 h2 => exact (h1 x).trans (h2 x)

theorem extra (u w : List Int) (k l : Int) (hk : 0 ≤ k)
    (h : 0 ≤ walk w (probe k l) 0) : 0 ≤ walk (u++w) (probe k l) 0 := by
  induction u with
  | nil => exact h
  | cons a u ih =>
    have hh := step (u++w) _ a 0 (fun z => probe_conv k l a z hk)
    simp only [List.cons_append,walk]; omega

theorem small_weights (w : List Int) (hi : walk w (probe 2 5) 0 < 0) :
    ∀ a ∈ w, mag a ≤ 2 := by
  intro a ha
  by_cases h : mag a ≤ 2 <;> try exact h
  have h1 : 0 ≤ walk [a] (probe 2 5) 0 := by
    simp [walk,probe_even,probe]; unfold mag at *; split at * <;> omega
  have pp := List.perm_cons_erase ha
  have eqn := walk_perm (pp.trans (List.perm_append_comm : ([a]++w.erase a).Perm (w.erase a++[a]))) (probe 2 5) 0
  have hh := extra (w.erase a) [a] 2 5 (by decide) h1
  omega

def onesTwos (p q : Nat) : List Int := List.replicate p 1 ++ List.replicate q 2

theorem front_le {p q r s : Nat} (hp : p ≤ r) (hq : q ≤ s)
    (h : 0 ≤ walk (onesTwos p q) (probe 2 5) 0) :
    0 ≤ walk (onesTwos r s) (probe 2 5) 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hq
  have eqn : (onesTwos (p+i) (q+j)).Perm (onesTwos i j ++ onesTwos p q) := by
    apply List.perm_iff_count.mpr
    intro a; simp [onesTwos, List.count_replicate]; split <;> split <;> omega
  rw [walk_perm eqn]; exact extra _ _ _ _ (by decide) h

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem patterns (p q : Nat) (even : p%2=0)
    (lo : 0 < walk (onesTwos p q) (probe 1 2) 0)
    (hi : walk (onesTwos p q) (probe 2 5) 0 < 0) :
    (p=8 ∧ q=0) ∨ (p=4 ∧ q=1) ∨ (p=10 ∧ q=0) := by
  have hb : p < 12 := by
    by_cases h : p < 12 <;> try exact h
    have := front_le (p:=12) (q:=0) (by omega : 12≤p) (Nat.zero_le q) (by decide); omega
  have hc : q < 3 := by
    by_cases h : q < 3 <;> try exact h
    have := front_le (p:=0) (q:=3) (Nat.zero_le p) (by omega : 3≤q) (by decide); omega
  have finiteCheck : ∀ (i : Fin 12) (j : Fin 3), i.val%2=0 →
      0 < walk (onesTwos i.val j.val) (probe 1 2) 0 →
      walk (onesTwos i.val j.val) (probe 2 5) 0 < 0 →
      (i.val=8 ∧ j.val=0) ∨ (i.val=4 ∧ j.val=1) ∨ (i.val=10 ∧ j.val=0) := by decide
  exact finiteCheck ⟨p,hb⟩ ⟨q,hc⟩ even lo hi

end Trades
end


/- Source module Classification. -/
section
namespace Trades

private theorem use_mag (a : Int) (w) (g : Int → Int) (x : Int) :
    walk (a::w) g x = walk (mag a::w) g x := by
  unfold mag
  split
  · have e : x + -a = x-a := by omega
    have d : x - -a = x+a := by omega
    simp only [walk,e,d]; omega
  · rfl

private theorem perm_two (p q) :
    (2 :: onesTwos p q).Perm (onesTwos p (q+1)) := by
  apply List.perm_iff_count.mpr; intro a
  simp [onesTwos,List.count_cons,List.count_replicate]
  split <;> split <;> omega

theorem normalize (w : List Int) (small : ∀ a ∈ w, mag a ≤ 2) :
    ∃ (p q : Nat) (s : Int), 0<s ∧ p+q≤w.length ∧
      w.sum%2 = (p:Int)%2 ∧
      ∀ g x, walk w g x = s*walk (onesTwos p q) g x := by
  induction w with
  | nil => exact ⟨0,0,1,by decide,by decide,by decide,fun _ _ => by simp [onesTwos,walk]⟩
  | cons a w ih =>
    obtain ⟨p,q,s,hs,hl,he,hw⟩ := ih (fun v hv => small v (List.mem_cons_of_mem _ hv))
    have ha := small a (by simp)
    have pos : 0 ≤ mag a := by unfold mag; split <;> omega
    have am : mag a = 0 ∨ mag a = 1 ∨ mag a = 2 := by omega
    have pr : a%2=(mag a)%2 := by unfold mag; split <;> omega
    rcases am with h|h|h
    · refine ⟨p,q,s+s,by omega,by simp; omega,by simp; omega,?_⟩
      intro g x; rw [use_mag,h]; simp [walk,hw,Int.add_mul]
    · refine ⟨p+1,q,s,hs,by simp; omega,by simp; omega,?_⟩
      intro g x; rw [use_mag,h]
      simp [onesTwos,List.replicate_succ,walk,hw,Int.mul_add]
    · refine ⟨p,q+1,s,hs,by simp; omega,by simp; omega,?_⟩
      intro g x; rw [use_mag,h,← walk_perm (perm_two p q) g x]
      simp [walk,hw,Int.mul_add]

def origin : (n : Nat) → Pt n
  | 0 => ()
  | n+1 => (false,origin n)

theorem eval_origin (n) (w : Weights n) : linear n w (origin n) = (coeffs n w).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w; simp [origin,coeffs,linear,negIf,ih]

theorem coeffs_size (n) (w : Weights n) : (coeffs n w).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨v,w⟩ := w; simp [coeffs,ih]

theorem score_formula (n) (f : Pt n → Int) (k l : Int) :
    observe n f k l = k*(2*mass n f) - (2:Int)^n*l := by
  induction n with
  | zero =>
    have e : mag (2*f ())=2*mag (f ()) := by unfold mag; split <;> split <;> omega
    simp [observe,sum,probe,mass,e]
  | succ n ih =>
    change observe n (fun x => f (false,x)) k l + observe n (fun x => f (true,x)) k l =
      k * (2*(mass n (fun x => f (false,x))+ mass n (fun x => f (true,x)))) - 2^(n+1)*l
    simp only [ih,Int.mul_add,Int.pow_succ]
    rw [Int.mul_right_comm ((2:Int)^n) 2 l]; omega

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

/-- The two strict bounds on rho = 2*mass / 2^n and the exact possible values.
The lower bound on dimension in each conclusion is part of the theorem. -/
theorem next_band (n) (f : Pt n → Int) (T : Trade n (n-1) f)
    (lo : (2:Int)^n * 2 < 2*mass n f)
    (hi : 2*(2*mass n f) < (2:Int)^n * 5) :
    (n≥7 ∧ 16*(2*mass n f)=2^n*35) ∨
    (n≥4 ∧ 4*(2*mass n f)=2^n*9) ∨
    (n≥9 ∧ 128*(2*mass n f)=2^n*315) := by
  obtain ⟨c,w,rep⟩ := normal_form n f T
  let v := c::coeffs n w
  have E (k l : Int) : walk v (probe k l) 0 = 2*(k*(2*mass n f)-2^n*l) :=
    (model_score n f w c rep k l).trans (by rw [score_formula])
  have hu : walk v (probe 2 5) 0 < 0 := by rw [E]; omega
  have hd : 0 < walk v (probe 1 2) 0 := by rw [E]; omega
  obtain ⟨p,q,s,hs,hl,he,hw⟩ := normalize v (small_weights v hu)
  have e := rep (origin n)
  rw [eval_origin] at e
  change (c+(coeffs n w).sum)%2 = _ at he
  have pn : p%2=0 := by omega
  have len : v.length = n+1 := by simp [v, coeffs_size]
  rw [hw] at hu hd
  have posl : 0 < walk (onesTwos p q) (probe 1 2) 0 := by
    by_cases h : 0 < walk (onesTwos p q) (probe 1 2) 0
    · exact h
    · have := Int.mul_le_mul_of_nonneg_left (by omega : walk (onesTwos p q) (probe 1 2) 0 ≤ 0) (by omega : 0≤s)
      simp at this; omega
  have negh : walk (onesTwos p q) (probe 2 5) 0 < 0 := by
    by_cases h : walk (onesTwos p q) (probe 2 5) 0 < 0
    · exact h
    · have := Int.mul_nonneg (by omega : 0≤s) (by omega : 0≤walk (onesTwos p q) (probe 2 5) 0)
      omega
  have finish (k l : Int) (hz : walk (onesTwos p q) (probe k l) 0 = 0) :
      k*(2*mass n f)=2^n*l := by
    have h := E k l; rw [hw,hz,Int.mul_zero] at h; omega
  rcases patterns p q pn posl negh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨by omega,finish _ _ (by decide)⟩
  · exact Or.inr (Or.inl ⟨by omega,finish _ _ (by decide)⟩)
  · exact Or.inr (Or.inr ⟨by omega,finish _ _ (by decide)⟩)
end Trades
end


/- Source module Separation. -/
section
namespace Trades

def slice (n) (f : Pt n → Int) (s : Pt n) (c : Bool) (x : Pt n) :=
  if dot n s x == c then f x else 0

private theorem sum_twice (n) (f : Pt n → Int) :
    sum n (fun x => 2 * f x) = 2 * sum n f := by
  have e (a : Int) : 2*a=a+a := by omega
  simp only [e, sum_add]

theorem slice_floor (n h) (f : Pt n → Int) (T : Trade n h f)
    (s : Pt n) (c : Bool) (hn : ∃ x, slice n f s c x ≠ 0) :
    (2:Int)^h ≤ 2 * mass n (slice n f s c) := by
  obtain ⟨u, hu⟩ := W_nonzero n _ hn
  have eqn : 2 * W n (slice n f s c) u = W n f u + negIf c (W n (twist n f s) u) := by
    cases c <;> unfold W <;> rw [← sum_twice] <;> simp only [negIf, Bool.false_eq_true, if_false, if_true]
    · rw [← sum_add]; congr 1; funext x; cases hs : dot n s x <;> cases hu : dot n u x <;> simp [slice,twist,hs,hu,negIf] <;> omega
    · rw [← sum_neg, ← sum_add]; congr 1; funext x; cases hs : dot n s x <;> cases hu : dot n u x <;> simp [slice,twist,hs,hu,negIf] <;> omega
  rw [twist_W] at eqn
  have hd : (2:Int)^h ∣ 2 * W n (slice n f s c) u := by
    rw [eqn]
    apply Int.dvd_add (lattice n h f T u)
    cases c
    · exact lattice n h f T _
    · exact Int.dvd_neg.mpr (lattice n h f T _)
  have bd := W_le n (slice n f s c) u
  by_cases hp : 0 < W n (slice n f s c) u
  · have := Int.le_of_dvd (by omega : 0 < 2 * W n (slice n f s c) u) hd; omega
  · have := Int.le_of_dvd (by omega : 0 < -(2 * W n (slice n f s c) u)) (Int.dvd_neg.mpr hd); omega

def test (n) (s : Pt n) (a : Bool) (x : Pt n) := a ^^ dot n s x

def corr (n) (f : Pt n → Int) (s : Pt n) (a : Bool) :=
  sum n (fun x => negIf (test n s a x) (f x))

theorem corr_eq (n) (f : Pt n → Int) (s : Pt n) (a : Bool) :
    corr n f s a = negIf a (W n f s) := by
  cases a
  · simp [corr, W, test, negIf]
  · have e : ∀ (b : Bool) (v : Int), negIf (true ^^ b) v = -negIf b v := by
      intro b v; cases b <;> simp [negIf]
    simp only [corr, test, e, sum_neg]; rfl

-- The two oriented tests can have different correlations.
theorem two_tests (n h) (f : Pt n → Int) (T : Trade n h f)
    (s u : Pt n) (a b : Bool)
    (diff : ∃ x, f x ≠ 0 ∧ test n s a x ≠ test n u b x) :
    corr n f s a + corr n f u b + (2:Int)^h ≤ 2 * mass n f := by
  let H := slice n f (plus n s u) (!(a ^^ b))
  have eqH (x : Pt n) :
      H x = (if test n s a x != test n u b x then f x else 0) := by
    have bit (i j v w : Bool) : ((v ^^ w) == !(i ^^ j)) = ((i ^^ v) != (j ^^ w)) := by
      cases i <;> cases j <;> cases v <;> cases w <;> rfl
    simp only [H, slice, test, dot_plus, bit]
  have nz : ∃ x, H x ≠ 0 := by
    obtain ⟨x,hx,he⟩ := diff
    exact ⟨x, by simpa [eqH,he] using hx⟩
  have lower := slice_floor n h f T _ _ nz
  change _ ≤ 2 * mass n H at lower
  have bound : corr n f s a + corr n f u b + 2 * mass n H ≤ 2 * mass n f := by
    unfold corr mass
    rw [← sum_twice, ← sum_twice, ← sum_add, ← sum_add]
    apply sum_le; intro x
    rw [eqH]; cases test n s a x <;> cases test n u b x <;> simp [negIf, mag] <;> split <;> omega
  omega
end Trades
end


/- Source module FourTests. -/
section
namespace Trades

/-- A signed sum of four characters of negative pointwise product is bounded by twice the mass. -/
theorem four_tests (n) (f : Pt n → Int) (s u v w : Pt n) (i j k l : Bool)
    (odd : ∀ x, (test n s i x ^^ test n u j x ^^ test n v k x ^^ test n w l x) = true) :
    corr n f s i + corr n f u j + corr n f v k + corr n f w l ≤ 2*mass n f := by
  have bit (a b c d : Bool) (z : Int) (p : (a ^^ b ^^ c ^^ d) = true) :
      negIf a z + negIf b z + negIf c z + negIf d z ≤ mag z + mag z := by
    cases a <;> cases b <;> cases c <;> cases d <;> simp [negIf,mag] at * <;> split <;> omega
  have e : 2*mass n f = mass n f + mass n f := by omega
  rw [e]; unfold corr mass
  simp only [← sum_add]
  exact sum_le _ _ _ (fun x => bit _ _ _ _ _ (odd x))

theorem plane_sign (n) (f : Pt n → Int) (s u v : Pt n) (i j k l : Bool) (D : Int)
    (hs : corr n f s i = 2*D) (hu : corr n f u j = D) (hv : corr n f v k = D)
    (hw : corr n f (plus n (plus n s u) v) l = D)
    (small : 2*mass n f < 5*D) : (i ^^ j ^^ k ^^ l) = false := by
  cases h : (i ^^ j ^^ k ^^ l)
  · rfl
  · have boole (a b c d e g m : Bool) (hh : (a ^^ b ^^ c ^^ d) = true) :
        ((a ^^ e) ^^ (b ^^ g) ^^ (c ^^ m) ^^ (d ^^ ((e ^^ g) ^^ m))) = true := by
        simp_all [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]
    have o (x : Pt n) : (test n s i x ^^ test n u j x ^^ test n v k x ^^
        test n (plus n (plus n s u) v) l x) = true := by
      simp only [test,dot_plus]; exact boole _ _ _ _ _ _ _ h
    have bd := four_tests n f s u v _ i j k l o
    omega
end Trades
end


/- Source module Examples. -/
section
namespace Trades

def lift1 (n) (f : Pt n → Int) : Pt (n+1) → Int
  | (false,x) => f x
  | (true,x) => -f x

theorem inc_neg (n) (f : Pt n → Int) (s : Pt n) :
    inc n (fun x => -f x) s = -inc n f s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,s⟩ := s; cases b <;> simp only [inc,ih] <;> omega

theorem lift_trade (n h) (f : Pt n → Int) (T : Trade n h f) :
    Trade (n+1) (h+1) (lift1 n f) := by
  intro ⟨b,s⟩ hs
  cases b
  · change inc n f s + inc n (fun x => -f x) s = 0
    rw [inc_neg]; omega
  · change inc n (fun x => -f x) s = 0
    rw [inc_neg,T]; simp
    simp [order] at hs; omega

theorem lift_mass (n) (f : Pt n → Int) :
    mass (n+1) (lift1 n f) = 2*mass n f := by
  have e : ∀ z, mag (-z)=mag z := by intro z; unfold mag; split <;> split <;> omega
  change mass n f + sum n (fun x => mag (-f x)) = _
  simp only [e]; change mass n f+mass n f = _; omega

theorem lift_W (n) (f : Pt n → Int) (s : Pt n) :
    W (n+1) (lift1 n f) (true,s) = 2*W n f s := by
  have e (x : Pt n) : negIf (dot n s x) (-f x) = -negIf (dot n s x) (f x) := by
    cases dot n s x <;> simp [negIf]
  rw [W_split]
  change W n f s + -(sum n (fun x => negIf (dot n s x) (-f x))) = _
  simp only [e,sum_neg]; unfold W; omega

def sharp (k : Int) : Pt 3 → Int
  | (false,false,false,()) => k+1
  | (false,false,true,()) => -k
  | (false,true,false,()) => -k
  | (false,true,true,()) => k-1
  | (true,false,false,()) => -1
  | (true,true,true,()) => 1
  | _ => 0

theorem sharp_witness (k : Int) (hk : 1≤k) :
    Trade 3 2 (sharp k) ∧ mass 3 (sharp k) = 4*k+2 ∧
    W 3 (sharp k) (true,true,true,()) = 4*k ∧
    W 3 (sharp k) (false,true,true,()) = 4*k ∧
    (∃ x, sharp k x ≠ 0 ∧ dot 3 (true,true,true,()) x ≠ dot 3 (false,true,true,()) x) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro ⟨a,b,c,u⟩ h; cases u; cases a <;> cases b <;> cases c <;>
      simp [order,inc,sharp] at * <;> omega
  · simp [mass,sum,sharp,mag] <;> repeat' split <;> omega
  · simp [W,sum,sharp,dot,negIf] <;> omega
  · simp [W,sum,sharp,dot,negIf] <;> omega
  · exact ⟨(true,false,false,()),by simp [sharp],by decide⟩

def countSupp (n) (f : Pt n → Int) := sum n (fun x => if f x = 0 then 0 else 1)

theorem lift_support (n) (f : Pt n → Int) :
    countSupp (n+1) (lift1 n f) = 2*countSupp n f := by
  simp [countSupp, sum, lift1]; omega
def fromForm (n) (w : Weights n) (c : Int) (x : Pt n) :=
  negIf (parity n x) ((c + linear n w x)/2)

def w70 := fromForm 7 (1,1,1,1,1,1,1,()) 1
def w9 := fromForm 4 (1,1,1,1,()) 2
def w315 := fromForm 9 (1,1,1,1,1,1,1,1,1,()) 1

set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

private def checkInc (n h : Nat) (f : Pt n → Int) (s : Pt n) : Bool :=
  decide (order n s < h → inc n f s = 0)

private def allBits : (n : Nat) → (Pt n → Bool) → Bool
  | 0, p => p ()
  | n+1, p => allBits n (fun x => p (false,x)) && allBits n (fun x => p (true,x))

private theorem allBits_ok (n) (p : Pt n → Bool) (h : allBits n p = true) :
    ∀ x, p x = true := by
  induction n with
  | zero => intro u; cases u; exact h
  | succ n ih =>
    simp only [allBits, Bool.and_eq_true] at h
    intro ⟨b,x⟩; cases b
    · exact ih _ h.1 x
    · exact ih _ h.2 x

private theorem finiteTrade (n h) (f : Pt n → Int)
    (cert : allBits n (checkInc n h f) = true) : Trade n h f :=
  fun s => of_decide_eq_true (allBits_ok _ _ cert s)

theorem base9 : Trade 4 3 w9 ∧ mass 4 w9=18 ∧ countSupp 4 w9>8 := by
  exact ⟨finiteTrade _ _ _ (by decide), by decide, by decide⟩
theorem base70 : Trade 7 6 w70 ∧ mass 7 w70=140 ∧ countSupp 7 w70>64 := by
  exact ⟨finiteTrade _ _ _ (by decide), by decide, by decide⟩
theorem base315 : Trade 9 8 w315 ∧ mass 9 w315=630 ∧ countSupp 9 w315>256 := by
  exact ⟨finiteTrade _ _ _ (by decide), by decide, by decide⟩
end Trades
end


/- Source module Projection. -/
section
namespace Trades

theorem sum_const (n) (c : Int) : sum n (fun _ => c) = 2^n*c := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum,ih,Int.pow_succ]; rw [Int.mul_right_comm ((2:Int)^n) 2 c]; omega

theorem sum_scale (n) (c : Int) (f : Pt n → Int) :
    sum n (fun x => c*f x) = c * sum n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum,ih,Int.mul_add]

theorem W_neg (n) (f : Pt n → Int) (s : Pt n) :
    W n (fun x => -f x) s = -W n f s := by
  have e (x : Pt n) : negIf (dot n s x) (-f x) = -negIf (dot n s x) (f x) := by
    cases dot n s x <;> simp [negIf]
  simp only [W,e,sum_neg]

theorem inverse (n) (f : Pt n → Int) (x : Pt n) :
    W n (W n f) x = 2^n*f x := by
  induction n with
  | zero => cases x; simp [W,sum,dot,negIf]
  | succ n ih =>
    obtain ⟨b,x⟩ := x
    rw [W_split]
    simp only [W_split,negIf,Bool.false_eq_true,if_false,if_true,W_add,W_neg,ih]
    cases b <;> simp only [if_true, if_false, Bool.false_eq_true,Int.pow_succ] <;>
      rw [Int.mul_right_comm ((2:Int)^n) 2] <;> omega

theorem mag_sum (n) (f : Pt n → Int) : mag (sum n f) ≤ mass n f := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih =>
    have a := ih (fun x => f (false,x)); have b := ih (fun x => f (true,x))
    change mag (sum n (fun x => f (false,x)) + sum n (fun x => f (true,x))) ≤ mass n (fun x => f (false,x)) + mass n (fun x => f (true,x))
    unfold mag at *; split <;> split at a <;> split at b <;> omega

theorem sum_comm (n r) (F : Pt n → Pt r → Int) :
    sum n (fun x => sum r (F x)) = sum r (fun y => sum n (fun x => F x y)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum,ih,sum_add]

instance pointDecEq (n : Nat) : DecidableEq (Pt n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ n ih => letI := ih; exact inferInstanceAs (DecidableEq (Bool × Pt n))

theorem atom_sum (r) (p : Pt r) (c : Int) :
    sum r (fun y => if p=y then c else 0) = c := by
  induction r with
  | zero => cases p; simp [sum]
  | succ r ih =>
    obtain ⟨b,p⟩ := p
    have pair (a b : Bool) (u v : Pt r) : (((a,u) : Pt (r+1)) = (b,v)) ↔ a=b ∧ u=v := by cases a <;> cases b <;> simp [Prod.mk.injEq]
    cases b <;> simp [sum,pair,ih,sum_const]

def marginalTable (n r) (key : Pt n → Pt r) (f : Pt n → Int) (y : Pt r) :=
  sum n (fun x => if key x = y then f x else 0)

theorem contract (n r) (key : Pt n → Pt r) (f : Pt n → Int) :
    mass r (marginalTable n r key f) ≤ mass n f := by
  have h := sum_le r _ _ (fun y => mag_sum n (fun x => if key x=y then f x else 0))
  change _ ≤ _ at h
  have e (a : Int) (b : Prop) [Decidable b] : mag (if b then a else 0) = (if b then mag a else 0) := by
    by_cases hh : b <;> simp [hh,mag]
  simpa only [marginalTable,mass,e,sum_comm r n,atom_sum] using h
end Trades
end


/- Source module Coordinate. -/
section
namespace Trades

private theorem atom_fun (r) (p : Pt r) (v : Pt r → Int) :
    sum r (fun y => if p=y then v y else 0) = v p := by
  have e (y : Pt r) : (if p=y then v y else 0) = (if p=y then v p else 0) := by
    by_cases h : p=y <;> simp [h]
  simp only [e,atom_sum]

theorem push_test (n r) (key : Pt n → Pt r) (f : Pt n → Int) (s : Pt r) :
    W r (marginalTable n r key f) s =
    sum n (fun x => negIf (dot r s (key x)) (f x)) := by
  have shift (b : Bool) (v : Pt n → Int) : negIf b (sum n v) = sum n (fun x => negIf b (v x)) := by
    cases b <;> simp [negIf,sum_neg]
  have select (b : Bool) (p : Prop) [Decidable p] (z : Int) :
      negIf b (if p then z else 0) = (if p then negIf b z else 0) := by
    cases b <;> by_cases h : p <;> simp [negIf,h]
  simp only [W,marginalTable,shift,select,sum_comm r n,atom_fun]

theorem mass_injective (n r) (key : Pt n → Pt r) (f : Pt n → Int)
    (inj : ∀ x y, f x ≠ 0 → f y ≠ 0 → key x=key y → x=y) :
    mass r (marginalTable n r key f) = mass n f := by
  have fiber (y : Pt r) : mag (marginalTable n r key f y) =
      sum n (fun x => if key x=y then mag (f x) else 0) := by
    by_cases h : ∃ x, f x ≠ 0 ∧ key x=y
    · obtain ⟨p,hp,hy⟩ := h
      have e (x : Pt n) : (if key x=y then f x else 0) = (if p=x then f p else 0) := by
        by_cases he : p=x
        · subst x; simp [hy]
        · by_cases hz : f x=0
          · simp [hz,he]
          · have hne : key x≠y := fun hxy => he (inj p x hp hz (hy.trans hxy.symm))
            simp [hne,he]
      have ee (x : Pt n) : (if key x=y then mag (f x) else 0) = (if p=x then mag (f p) else 0) := by
        have d := congrArg mag (e x)
        by_cases a : key x=y <;> by_cases b : p=x <;> simp_all [mag]
      simp only [marginalTable,e,ee,atom_sum]
    · have e (x : Pt n) : key x=y → f x=0 := by
        intro hy; by_cases hh : f x=0
        · exact hh
        · exact False.elim (h ⟨x,hh,hy⟩)
      have el (x : Pt n) : (if key x=y then f x else 0)=0 := by split <;> simp_all
      have er (x : Pt n) : (if key x=y then mag (f x) else 0)=0 := by split <;> simp_all [mag]
      simp only [marginalTable,el,er,sum_const,Int.mul_zero]; rfl
  simp only [mass,fiber,sum_comm r n,atom_sum]

inductive Selection : Nat → Nat → Type where
  | done : Selection 0 0
  | skip : Selection n r → Selection (n+1) r
  | keep : Selection n r → Selection (n+1) (r+1)

def Selection.key : Selection n r → Pt n → Pt r
  | .done, _ => ()
  | .skip s, (_,x) => s.key x
  | .keep s, (b,x) => (b,s.key x)

def Selection.mask : Selection n r → Pt r → Pt n
  | .done, _ => ()
  | .skip s, u => (false,s.mask u)
  | .keep s, (b,u) => (b,s.mask u)

def covers : (n : Nat) → Pt n → Pt n → Bool
  | 0, _, _ => true
  | n+1,(a,u),(b,x) => ((!a)||b) && covers n u x

theorem inc_sum (n) (f : Pt n → Int) (s : Pt n) :
    inc n f s = sum n (fun x => if covers n s x then f x else 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,s⟩ := s; cases b <;> simp [inc,sum,covers,ih,sum_const]

theorem Selection.mask_order (s : Selection n r) (u : Pt r) :
    order n (s.mask u)=order r u := by
  induction s with
  | done => rfl
  | skip a ih => simp [Selection.mask, order, ih]
  | keep a ih => obtain ⟨b,x⟩ := u; simp [Selection.mask, order, ih]

theorem Selection.covers_key (s : Selection n r) (u : Pt r) (x : Pt n) :
    covers r u (s.key x)=covers n (s.mask u) x := by
  induction s with
  | done => rfl
  | skip s ih => obtain ⟨b,x⟩ := x; simp [Selection.key,Selection.mask,covers,ih]
  | keep s ih =>
    obtain ⟨b,x⟩ := x; obtain ⟨a,u⟩ := u; simp [Selection.key,Selection.mask,covers,ih]

theorem compressed_trade (s : Selection n r) (f : Pt n → Int) (T : Trade n h f) :
    Trade r h (marginalTable n r s.key f) := by
  intro u hu; have hm := T (s.mask u) (by simpa [s.mask_order] using hu)
  rw [inc_sum] at hm ⊢
  have move (y : Pt r) : (if covers r u y then marginalTable n r s.key f y else 0) =
      sum n (fun x => if s.key x=y then (if covers r u y then f x else 0) else 0) := by
    cases e : covers r u y <;> simp [marginalTable,sum_const]
  simpa only [move,sum_comm r n,atom_fun,s.covers_key] using (show _ from hm)
end Trades
end


/- Source module Window. -/
section
namespace Trades

def line4 (a : Pt 4) : Pt 2 → Bool
  | (false,false,_) => a.1
  | (false,true,_) => a.2.1
  | (true,false,_) => a.2.2.1
  | (true,true,_) => a.2.2.2.1

def window (a b c : Pt 4) : Pt 4 → Int
  | (false,false,false,false,_) => 2
  | (false,false,_,_,_) => 0
  | (false,true,y) => negIf (line4 a y) 1
  | (true,false,y) => negIf (line4 b y) 1
  | (true,true,y) => negIf (line4 c y) 1

set_option maxRecDepth 100000
set_option maxHeartbeats 24000000

private def quads : List (Pt 4) := [(false,false,false,false,()),
  (false,false,false,true,()),
  (false,false,true,false,()),
  (false,false,true,true,()),
  (false,true,false,false,()),
  (false,true,false,true,()),
  (false,true,true,false,()),
  (false,true,true,true,()),
  (true,false,false,false,()),
  (true,false,false,true,()),
  (true,false,true,false,()),
  (true,false,true,true,()),
  (true,true,false,false,()),
  (true,true,false,true,()),
  (true,true,true,false,()),
  (true,true,true,true,())]
private theorem all_quads (a : Pt 4) : a ∈ quads := by
  obtain ⟨p,q,r,s,u⟩ := a; cases u
  cases p <;> cases q <;> cases r <;> cases s <;> decide

private def pairs : List (Pt 2) :=
  [(false,false,()),(false,true,()),(true,false,()),(true,true,())]

private def coherent (a b c : Pt 4) :=
  pairs.all fun x => pairs.all fun y =>
    (line4 a x ^^ line4 b y) == line4 c (plus 2 x y)

private theorem orient_unit (v : Bool) (d : Int) :
    negIf v (d*negIf v 1) = d := by cases v <;> simp [negIf,Int.mul_neg]

private theorem forced (a b c : Pt 4) (small : mass 4 (W 4 (window a b c)) < 40) :
    coherent a b c = true := by
  let f := W 4 (window a b c)
  have Wf (s : Pt 4) : W 4 f s=16*window a b c s := inverse 4 _ s
  apply List.all_eq_true.mpr; intro x _
  apply List.all_eq_true.mpr; intro y _
  have hs : corr 4 f (false,false,false,false,()) false = 2*16 := by
    rw [corr_eq,Wf]; rfl
  have hu : corr 4 f (false,true,x) (line4 a x) = 16 := by
    rw [corr_eq,Wf]; exact orient_unit _ _
  have hv : corr 4 f (true,false,y) (line4 b y) = 16 := by
    rw [corr_eq,Wf]; exact orient_unit _ _
  let s : Pt 4 := (false,false,false,false,())
  let u : Pt 4 := (false,true,x)
  let v : Pt 4 := (true,false,y)
  have key : plus 4 (plus 4 s u) v = (true,true,plus 2 x y) := by
    obtain ⟨i,j,t⟩ := x; obtain ⟨k,l,z⟩ := y
    cases t; cases z
    cases i <;> cases j <;> cases k <;> cases l <;> rfl
  have hw : corr 4 f (plus 4 (plus 4 s u) v) (line4 c (plus 2 x y)) = 16 := by
    rw [key,corr_eq,Wf]; exact orient_unit _ _
  have eqn := plane_sign 4 f s u v false _ _ _ 16 hs hu hv hw (by change 2*mass 4 (W 4 (window a b c)) < 5*16; omega)
  have bit (i j k : Bool) (hh : (false ^^ i ^^ j ^^ k) = false) : ((i ^^ j) == k) = true := by
    cases i <;> cases j <;> cases k <;> simp_all
  exact bit _ _ _ eqn

private theorem lower_all :
    quads.all (fun a => quads.all (fun b => quads.all (fun c =>
      !(coherent a b c) || decide (44 = mass 4 (W 4 (window a b c)))))) = true := by decide +kernel

theorem window_cost (a b c : Pt 4) : 40 ≤ mass 4 (W 4 (window a b c)) := by
  by_cases h : mass 4 (W 4 (window a b c)) < 40
  · have h1 := List.all_eq_true.mp lower_all a (all_quads a)
    have h2 := List.all_eq_true.mp h1 b (all_quads b)
    have h3 := List.all_eq_true.mp h2 c (all_quads c)
    simp [forced a b c h] at h3; omega
  · omega

theorem window_sharp : ∃ a b c, mass 4 (W 4 (window a b c))=40 := by
  exact ⟨(false,false,false,false,()),(false,false,false,false,()),(false,false,false,true,()),by decide⟩

theorem W_scale (n) (D : Int) (f : Pt n → Int) (s : Pt n) :
    W n (fun x => D*f x) s = D*W n f s := by
  have e (x : Pt n) : negIf (dot n s x) (D*f x) = D*negIf (dot n s x) (f x) := by
    cases dot n s x <;> simp [negIf,Int.mul_neg]
  simp only [W,e,sum_scale]

theorem mass_scale (n) (D : Int) (dpos : 0<D) (f : Pt n → Int) :
    mass n (fun x => D*f x) = D * mass n f := by
  have e (a : Int) : mag (D*a) = D*mag a := by
    by_cases h : a<0
    · simp [mag,h,Int.mul_neg_of_pos_of_neg dpos h,Int.mul_neg]
    · have ha : 0 ≤ a := by omega
      have hn := Int.mul_nonneg (by omega : 0≤D) ha
      simp [mag,h,Int.not_lt.mpr hn]
  simp only [mass,e,sum_scale]

theorem window_bound (n) (f : Pt n → Int) (key : Pt n → Pt 4) (D : Int) (hd : 0<D)
    (a b c : Pt 4)
    (pattern : ∀ s, W 4 (marginalTable n 4 key f) s = D*window a b c s) :
    5*D ≤ 2*mass n f := by
  let g := marginalTable n 4 key f
  have F : W 4 g = fun s => D*window a b c s := funext pattern
  have h : (fun x => (16:Int)*g x) = fun x => D*W 4 (window a b c) x := by
    funext x
    have z := inverse 4 g x
    rw [F,W_scale] at z
    exact z.symm
  have eqn := congrArg (mass 4) h
  rw [mass_scale 4 16 (by decide), mass_scale 4 D hd] at eqn
  have bd := Int.mul_le_mul_of_nonneg_left (window_cost a b c) (by omega : 0≤D)
  have co := contract n 4 key f
  change mass 4 g ≤ _ at co
  omega
end Trades
end


/- Source module GapsCore. -/
section
/-! Integer Walsh divisibility, mass bounds and the first gap. -/
namespace Trades

/-- Exact hypotheses of the ambient integral-transform problem. -/
def WalshDivisible (n h : Nat) (f : Pt n → Int) : Prop :=
  ∀ s, (2:Int)^h ∣ W n f s

def AllowedMass (h : Nat) (L : Int) : Prop :=
  ∃ j : Nat, j ≤ h ∧ L = 2 * (2:Int)^h - (2:Int)^j

def Nonzero (n : Nat) (f : Pt n → Int) : Prop := ∃ x, f x ≠ 0

def HasOdd (n : Nat) (f : Pt n → Int) : Prop := ∃ x, f x % 2 = 1

theorem pow_two_pos_gap (n : Nat) : 0 < (2:Int)^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Int.pow_succ]; omega

def posPart (a : Int) : Int := if 0 ≤ a then a else 0

def volume (n : Nat) (f : Pt n → Int) : Int := sum n (fun x => posPart (f x))

theorem trade_divisible (n h : Nat) (f : Pt n → Int) (T : Trade n h f) :
    WalshDivisible n h f := lattice n h f T

theorem mass_nonnegative (n : Nat) (f : Pt n → Int) : 0 ≤ mass n f := by
  have e := sum_le n (fun _ => 0) (fun x => mag (f x)) (by
    intro x; change 0 ≤ mag (f x); unfold mag; split <;> omega)
  rw [sum_const, Int.mul_zero] at e
  exact e

theorem nonzero_of_mass (n : Nat) (f : Pt n → Int) (hp : 0 < mass n f) : Nonzero n f := by
  classical
  by_cases hn : Nonzero n f
  · exact hn
  · have e : f = fun _ => 0 := by
      funext x
      by_cases hx : f x = 0
      · exact hx
      · exact False.elim (hn ⟨x,hx⟩)
    rw [e] at hp
    simp [mass,mag,sum_const] at hp

theorem min_mass_divisible (n h : Nat) (f : Pt n → Int)
    (H : WalshDivisible n h f) (hn : Nonzero n f) : (2:Int)^h ≤ mass n f := by
  obtain ⟨s,hs⟩ := W_nonzero n f hn
  have bd := W_le n f s
  by_cases p : 0 < W n f s
  · have := Int.le_of_dvd p (H s); omega
  · have := Int.le_of_dvd (by omega : 0 < -W n f s) (Int.dvd_neg.mpr (H s)); omega

theorem min_mass_trade (n h : Nat) (f : Pt n → Int) (T : Trade n h f)
    (hn : Nonzero n f) : (2:Int)^h ≤ mass n f :=
  min_mass_divisible n h f (trade_divisible n h f T) hn

/-- Below twice the minimum, every Walsh coefficient is zero or an oriented peak. -/
theorem peak_trichotomy (n h : Nat) (f : Pt n → Int) (H : WalshDivisible n h f)
    (hi : mass n f < 2 * (2:Int)^h) (s : Pt n) :
    W n f s = 0 ∨ W n f s = (2:Int)^h ∨ W n f s = -(2:Int)^h := by
  let D : Int := 2^h
  have hd : 0 < D := pow_two_pos_gap h
  obtain ⟨k,hk⟩ := H s
  change W n f s = D*k at hk
  have bd := W_le n f s
  change mass n f < 2*D at hi
  have low : -1 ≤ k := by
    by_cases hh : -1 ≤ k
    · exact hh
    · have e := Int.mul_le_mul_of_nonneg_left (by omega : k ≤ -2) (by omega : 0 ≤ D)
      have e' : D * (-2) = -2*D := by omega
      rw [e'] at e
      omega
  have high : k ≤ 1 := by
    by_cases hh : k ≤ 1
    · exact hh
    · have e := Int.mul_le_mul_of_nonneg_left (by omega : 2 ≤ k) (by omega : 0 ≤ D)
      have e' : D * 2 = 2*D := by omega
      rw [e'] at e
      omega
  have e : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases e with e|e|e <;> simp [e] at hk <;> omega

theorem origin_order (n : Nat) : order n (origin n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [origin,order,ih]

theorem origin_inc (n : Nat) (f : Pt n → Int) : inc n f (origin n) = sum n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp [origin,inc,sum,ih]

theorem trade_sum_zero (n h : Nat) (f : Pt n → Int) (T : Trade n (h+1) f) :
    sum n f = 0 := by
  have e := T (origin n) (by rw [origin_order]; omega)
  rwa [origin_inc] at e

theorem mass_twice_volume (n h : Nat) (f : Pt n → Int) (T : Trade n (h+1) f) :
    mass n f = 2 * volume n f := by
  have e (x : Pt n) : mag (f x) + f x = 2 * posPart (f x) := by
    unfold mag posPart; split <;> split <;> omega
  have he : sum n (fun x => mag (f x) + f x) =
      sum n (fun x => 2 * posPart (f x)) := congrArg (sum n) (funext e)
  rw [sum_add,sum_scale,trade_sum_zero n h f T,Int.add_zero] at he
  exact he

theorem inc_scale_gap (n : Nat) (c : Int) (f : Pt n → Int) (s : Pt n) :
    inc n (fun x => c*f x) s = c * inc n f s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,u⟩ := s
    cases b <;> simp [inc,ih,Int.mul_add]

/-- A nonzero trade below twice minimum cannot have all even multiplicities. -/
theorem trade_odd (n h : Nat) (f : Pt n → Int) (T : Trade n h f)
    (hn : Nonzero n f) (hi : mass n f < 2*(2:Int)^h) : HasOdd n f := by
  classical
  by_cases H : HasOdd n f
  · exact H
  · exfalso
    let g : Pt n → Int := fun x => f x / 2
    have rep (x : Pt n) : f x = 2*g x := by
      have he : f x % 2 ≠ 1 := fun e => H ⟨x,e⟩
      dsimp [g]; omega
    have E : f = fun x => 2*g x := funext rep
    have Tg : Trade n h g := by
      intro s hs
      have e := T s hs
      rw [E,inc_scale_gap] at e
      omega
    have ng : Nonzero n g := by
      obtain ⟨x,hx⟩ := hn
      exact ⟨x,by intro hh; have ee := rep x; omega⟩
    have lo := min_mass_trade n h g Tg ng
    rw [E,mass_scale n 2 (by decide)] at hi
    omega

theorem dot_sym_gap (n : Nat) (x y : Pt n) : dot n x y = dot n y x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,x⟩ := x; obtain ⟨b,y⟩ := y
    simp only [dot,ih x y,Bool.and_comm]

/-- Short proof of the first gap, using the previously checked two-test lemma.
    This works for arbitrary ambient dimension and arbitrary integral multiplicities. -/
theorem first_gap (n h : Nat) (f : Pt n → Int) (T : Trade n h f)
    (hn : Nonzero n f) (hi : 2*mass n f < 3*(2:Int)^h) :
    mass n f = (2:Int)^h := by
  let D : Int := 2^h
  have hd : 0 < D := pow_two_pos_gap h
  have hi' : mass n f < 2*(2:Int)^h := by change 2*mass n f < 3*D at hi; change mass n f < 2*D; omega
  have H := trade_divisible n h f T
  obtain ⟨s,hs⟩ := W_nonzero n f hn
  let a : Bool := decide (W n f s < 0)
  have peak (u : Pt n) (hu : W n f u ≠ 0) :
      corr n f u (decide (W n f u < 0)) = D := by
    rcases peak_trichotomy n h f H hi' u with e|e|e
    · exact False.elim (hu e)
    · rw [corr_eq,e]
      change negIf (decide (D < 0)) D = D
      simp [negIf,show ¬ D < 0 by omega]
    · rw [corr_eq,e]
      change negIf (decide (-D < 0)) (-D) = D
      simp [negIf,show -D < 0 by omega]
  have cs : corr n f s a = D := peak s hs
  have agree (u : Pt n) (hu : W n f u ≠ 0) (x : Pt n) (hx : f x ≠ 0) :
      test n s a x = test n u (decide (W n f u < 0)) x := by
    by_cases e : test n s a x = test n u (decide (W n f u < 0)) x
    · exact e
    · have bd := two_tests n h f T s u a (decide (W n f u < 0)) ⟨x,hx,e⟩
      rw [cs,peak u hu] at bd
      change 2*mass n f < 3*D at hi
      change D+D+D ≤ _ at bd
      omega
  have sign_correct (x : Pt n) : negIf (test n s a x) (f x) = mag (f x) := by
    by_cases hx : f x = 0
    · simp [hx,negIf,mag]
    let b := test n s a x
    have point (u : Pt n) : 0 ≤ negIf b (negIf (dot n x u) (W n f u)) := by
      by_cases hu : W n f u = 0
      · simp [hu,negIf]
      have eq := agree u hu x hx
      change b = _ at eq
      rw [dot_sym_gap n x u,eq]
      rcases peak_trichotomy n h f H hi' u with e|e|e
      · exact False.elim (hu e)
      · rw [e]
        change 0 ≤ negIf (test n u (decide (D < 0)) x) (negIf (dot n u x) D)
        cases q : dot n u x <;> simp [test,q,negIf,show ¬ D < 0 by omega] <;> omega
      · rw [e]
        change 0 ≤ negIf (test n u (decide (-D < 0)) x) (negIf (dot n u x) (-D))
        cases q : dot n u x <;> simp [test,q,negIf,show -D < 0 by omega] <;> omega
    have nonneg := sum_le n (fun _ => 0) _ point
    rw [sum_const,Int.mul_zero] at nonneg
    have inv := inverse n f x
    have pp : 0 < (2:Int)^n := pow_two_pos_gap n
    cases hb : b with
    | false =>
      simp only [hb,negIf,if_false,Bool.false_eq_true] at nonneg
      change 0 ≤ W n (W n f) x at nonneg
      rw [inv] at nonneg
      have fx : 0 ≤ f x := by
        by_cases hh : 0 ≤ f x
        · exact hh
        · have := Int.mul_neg_of_pos_of_neg pp (by omega : f x < 0)
          omega
      change negIf b (f x) = mag (f x)
      simp [hb,negIf,mag,Int.not_lt.mpr fx]
    | true =>
      simp only [hb,negIf,if_true] at nonneg
      -- The outer sign negates the complete inverse sum.
      have ng : 0 ≤ - W n (W n f) x := by
        change 0 ≤ sum n (fun u => -negIf (dot n x u) (W n f u)) at nonneg
        rw [sum_neg] at nonneg
        exact nonneg
      rw [inv] at ng
      have fx : f x ≤ 0 := by
        by_cases hh : f x ≤ 0
        · exact hh
        · have := Int.mul_pos pp (by omega : 0 < f x)
          omega
      change negIf b (f x) = mag (f x)
      unfold mag; simp [hb,negIf]; split <;> omega
  have cc : corr n f s a = mass n f := by
    unfold corr mass
    congr 1; funext x; exact sign_correct x
  change mass n f = D
  omega

/-- Exact original exclusion statement, in a doubled-mass convention.
    This is a proposition, NOT a claimed proved theorem. -/
def GapsExclusion : Prop :=
  ∀ (n t : Nat) (f : Pt n → Int), Trade n (t+1) f →
    0 < mass n f → mass n f < 2*(2:Int)^(t+1) →
    ∃ j : Nat, j ≤ t ∧ volume n f = (2:Int)^(t+1) - (2:Int)^j

/-- Complete exclusion through t=2, with no carrier-size restriction. -/
theorem gaps_strength_at_most_two (n t : Nat) (f : Pt n → Int)
    (T : Trade n (t+1) f) (ht : t ≤ 2) (lo : 0 < mass n f)
    (hi : mass n f < 2*(2:Int)^(t+1)) :
    ∃ j : Nat, j ≤ t ∧ volume n f = (2:Int)^(t+1)-(2:Int)^j := by
  have nz := nonzero_of_mass n f lo
  have mn := min_mass_trade n (t+1) f T nz
  have e := mass_twice_volume n t f T
  have ts : t=0 ∨ t=1 ∨ t=2 := by omega
  rcases ts with rfl|rfl|rfl
  · refine ⟨0,by decide,?_⟩
    change 2 ≤ mass n f at mn
    change mass n f < 4 at hi
    change volume n f = 1
    omega
  · have v : volume n f = 2 ∨ volume n f = 3 := by
      change 4 ≤ mass n f at mn
      change mass n f < 8 at hi
      omega
    rcases v with v|v
    · exact ⟨1,by decide,by simpa using v⟩
    · exact ⟨0,by decide,by simpa using v⟩
  · have not5 : volume n f ≠ 5 := by
      intro hv
      have eq := first_gap n 3 f T nz (by change 2*mass n f < 3*8; omega)
      change mass n f = 8 at eq
      omega
    have v : volume n f = 4 ∨ volume n f = 6 ∨ volume n f = 7 := by
      change 8 ≤ mass n f at mn
      change mass n f < 16 at hi
      omega
    rcases v with v|v|v
    · exact ⟨2,by decide,by simpa using v⟩
    · exact ⟨1,by decide,by simpa using v⟩
    · exact ⟨0,by decide,by simpa using v⟩
end Trades
end


/- Source module GapsSplitting. -/
section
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
end


/- Source module GapsBinary. -/
section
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
end


/- Source module GapsWitness. -/
section
/-! Uniform explicit constructions: two parity cubes with a common origin,
followed by j shared free bits. No finite enumeration of strengths. -/
namespace Trades

def padZero (n : Nat) (f : Pt n → Int) : Pt (n+1) → Int
  | (false,x) => f x
  | (true,_) => 0

theorem inc_zero_gap (n : Nat) (s : Pt n) : inc n (fun _ => 0) s = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨b,s⟩ := s; cases b <;> simp [inc,ih]

theorem pad_trade_gap (n h : Nat) (f : Pt n → Int) (T : Trade n h f) :
    Trade (n+1) h (padZero n f) := by
  intro ⟨b,s⟩ hs
  cases b with
  | false =>
    change inc n f s + inc n (fun _ => 0) s = 0
    rw [inc_zero_gap,Int.add_zero]
    exact T s (by simpa [order] using hs)
  | true => exact inc_zero_gap n s

theorem pad_mass_gap (n : Nat) (f : Pt n → Int) : mass (n+1) (padZero n f) = mass n f := by
  change mass n f + sum n (fun _ => mag 0) = mass n f
  simp [mag,sum_const]

def pairDim : Nat → Nat
  | 0 => 0
  | k+1 => pairDim k+2

def cubeA : (k : Nat) → Pt (pairDim k) → Int
  | 0, _ => 1
  | k+1, x => lift1 (pairDim k+1) (padZero (pairDim k) (cubeA k)) x

def cubeB : (k : Nat) → Pt (pairDim k) → Int
  | 0, _ => 1
  | k+1, x => padZero (pairDim k+1) (lift1 (pairDim k) (cubeB k)) x

theorem cubeA_trade (k : Nat) : Trade (pairDim k) k (cubeA k) := by
  induction k with
  | zero => intro s hs; omega
  | succ k ih => exact lift_trade (pairDim k+1) k _ (pad_trade_gap (pairDim k) k _ ih)

theorem cubeB_trade (k : Nat) : Trade (pairDim k) k (cubeB k) := by
  induction k with
  | zero => intro s hs; omega
  | succ k ih => exact pad_trade_gap (pairDim k+1) (k+1) _ (lift_trade (pairDim k) k _ ih)

theorem cubeA_mass (k : Nat) : mass (pairDim k) (cubeA k) = (2:Int)^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    change mass (pairDim k+2) (lift1 (pairDim k+1) (padZero (pairDim k) (cubeA k))) = _
    rw [lift_mass,pad_mass_gap,ih,Int.pow_succ]; omega

theorem cubeB_mass (k : Nat) : mass (pairDim k) (cubeB k) = (2:Int)^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    change mass (pairDim k+2) (padZero (pairDim k+1) (lift1 (pairDim k) (cubeB k))) = _
    rw [pad_mass_gap,lift_mass,ih,Int.pow_succ]; omega

theorem cubeA_origin (k : Nat) : cubeA k (origin (pairDim k))=1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem cubeB_origin (k : Nat) : cubeB k (origin (pairDim k))=1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem cube_intersection (k : Nat) (x : Pt (pairDim k))
    (ha : cubeA k x ≠ 0) (hb : cubeB k x ≠ 0) : x=origin (pairDim k) := by
  induction k with
  | zero => cases x; rfl
  | succ k ih =>
    obtain ⟨a,b,x⟩ := x
    cases a <;> cases b <;> simp [cubeA,cubeB,pairDim,padZero,lift1,origin] at ha hb ⊢
    rw [ih x ha hb]

def cubeDiff (k : Nat) : Pt (pairDim k) → Int := fun x => cubeA k x - cubeB k x

theorem cubeDiff_trade (k : Nat) : Trade (pairDim k) k (cubeDiff k) := by
  intro s hs
  change inc (pairDim k) (fun x => cubeA k x + -cubeB k x) s = 0
  rw [inc_add,inc_neg,cubeA_trade k s hs,cubeB_trade k s hs]
  omega

theorem cubeDiff_mass (k : Nat) : mass (pairDim k) (cubeDiff k) = 2*(2:Int)^k-2 := by
  have point (x : Pt (pairDim k)) :
      mag (cubeDiff k x) + (if origin (pairDim k)=x then 2 else 0) =
        mag (cubeA k x) + mag (cubeB k x) := by
    by_cases h : origin (pairDim k)=x
    · subst x; simp [cubeDiff,cubeA_origin,cubeB_origin,mag]
    · by_cases ha : cubeA k x = 0
      · simp [cubeDiff,h,ha,mag] <;> split <;> split <;> omega
      · have hb : cubeB k x = 0 := by
          by_cases hb : cubeB k x = 0
          · exact hb
          · exact False.elim (h (cube_intersection k x ha hb).symm)
        simp [cubeDiff,h,hb,mag]
  have e : sum (pairDim k) (fun x => mag (cubeDiff k x) + (if origin (pairDim k)=x then 2 else 0)) =
      sum (pairDim k) (fun x => mag (cubeA k x)+mag (cubeB k x)) := congrArg (sum (pairDim k)) (funext point)
  rw [sum_add,sum_add,atom_sum] at e
  change mass (pairDim k) (cubeDiff k) + 2 = mass (pairDim k) (cubeA k) + mass (pairDim k) (cubeB k) at e
  rw [cubeA_mass,cubeB_mass] at e
  omega

theorem every_gap_mass (k j : Nat) : ∃ (n : Nat) (f : Pt n → Int),
    Trade n (k+j) f ∧ mass n f = 2*(2:Int)^(k+j) - 2*(2:Int)^j := by
  induction j with
  | zero => exact ⟨pairDim k,cubeDiff k,cubeDiff_trade k,by simpa using cubeDiff_mass k⟩
  | succ j ih =>
    obtain ⟨n,f,T,hm⟩ := ih
    refine ⟨n+1,lift1 n f,lift_trade n (k+j) f T,?_⟩
    rw [lift_mass,hm,Nat.add_succ,Int.pow_succ,Int.pow_succ]
    omega

theorem pow_two_mono_gap (j t : Nat) (hj : j≤t) : (2:Int)^j ≤ (2:Int)^t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
  have hp := pow_two_pos_gap j
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.add_succ,Int.pow_succ]; omega

theorem gap_attain (t j : Nat) (hj : j≤t) : ∃ (n : Nat) (f : Pt n → Int),
    Trade n (t+1) f ∧ 0 < mass n f ∧ mass n f < 2*(2:Int)^(t+1) ∧
    volume n f = (2:Int)^(t+1)-(2:Int)^j := by
  let k := t+1-j
  have hk : k+j=t+1 := by dsimp [k]; omega
  obtain ⟨n,f,T,hm⟩ := every_gap_mass k j
  rw [hk] at T hm
  have hv := mass_twice_volume n t f T
  have hp := pow_two_pos_gap j
  have hmono := pow_two_mono_gap j t hj
  refine ⟨n,f,T,?_,?_,?_⟩
  · rw [Int.pow_succ] at hm; omega
  · omega
  · omega

def Attainable (t : Nat) (m : Int) : Prop := ∃ (n : Nat) (f : Pt n → Int),
    Trade n (t+1) f ∧ 0 < mass n f ∧ mass n f < 2*(2:Int)^(t+1) ∧ volume n f=m

def GapsConjecture : Prop := ∀ (t : Nat) (m : Int), Attainable t m ↔
  ∃ j : Nat, j≤t ∧ m=(2:Int)^(t+1)-(2:Int)^j

theorem gaps_iff_of_exclusion (exclude : GapsExclusion) : GapsConjecture := by
  intro t m; constructor
  · intro ⟨n,f,T,lo,hi,e⟩
    obtain ⟨j,hj,eq⟩ := exclude n t f T lo hi
    exact ⟨j,hj,e.symm.trans eq⟩
  · intro ⟨j,hj,e⟩
    obtain ⟨n,f,T,lo,hi,eq⟩ := gap_attain t j hj
    exact ⟨n,f,T,lo,hi,eq.trans e.symm⟩
end Trades
end


/- Source module GapsReduction. -/
section
namespace Trades

/-- The original volume-spectrum theorem, conditional on the two named missing
    analytic inputs. The parameters remain explicit in the theorem signature. -/
theorem gaps_conjecture_of_inputs (weight : BinaryWeightLaw)
    (lift : ParityLiftOrQuadratic) : GapsConjecture :=
  gaps_iff_of_exclusion (gaps_exclusion_of_inputs weight lift)

/-- Final reduction using the classical low-weight normal forms and the
    exceptional quadratic rigidity lemma, both still explicit parameters. -/
theorem gaps_conjecture_of_KQ (K : KasamiTokuraInput) (Q : QuadraticRigidityInput) : GapsConjecture :=
  gaps_conjecture_of_inputs (binary_weight_of_K K) (parity_lift_of_KQ K Q)

end Trades
end


/- Source module GapsMoments. -/
section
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
end


/- Source module GapsQuadratic. -/
section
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
end


/- Source module GapsAffine. -/
section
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
end


/- Source module GapsReedMuller. -/
section
/-! Minimum weight and the algebraic normal form of binary parity-moment codes. -/
namespace Trades

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem binary_code_minimum (n h : Nat) (u : Pt n → Int) (C : BinaryCode n h u) :
    (2:Int)^h ≤ sum n u := by
  induction n generalizing h with
  | zero =>
    obtain ⟨p,hp⟩ := C.2.1
    cases p
    have e : u ()=1 := hp
    cases h with
    | zero => change 1 ≤ u (); omega
    | succ h =>
      have ee := C.2.2 () (by simp [order])
      change u ()%2=0 at ee
      omega
  | succ n ih =>
    cases h with
    | zero =>
      obtain ⟨p,hp⟩ := C.2.1
      have e := qsum_point (n+1) u (by intro x; rcases C.1 x with q|q <;> omega) p
      change 1 ≤ sum (n+1) u
      omega
    | succ h =>
      let l : Pt n → Int := fun x => u (false,x)
      let r : Pt n → Int := fun x => u (true,x)
      let v := oddTable n (fun x => l x+r x)
      have vb (x : Pt n) : v x=0 ∨ v x=1 := by change (l x+r x)%2=0 ∨ (l x+r x)%2=1; omega
      have lb (x : Pt n) : l x=0 ∨ l x=1 := C.1 (false,x)
      have rb (x : Pt n) : r x=0 ∨ r x=1 := C.1 (true,x)
      have vpar (s : Pt n) (hs : order n s<h+1) : inc n v s%2=0 := by
        change inc n (oddTable n (fun x => l x+r x)) s%2=0
        rw [inc_mod2_gap,inc_add]
        exact C.2.2 (false,s) (by simpa [order] using hs)
      have total : sum (n+1) u = sum n l+sum n r := rfl
      classical
      by_cases non : ∃ x, v x=1
      · have e := ih (h+1) v ⟨vb,non,vpar⟩
        have le := sum_le n v (fun x => l x+r x) (by
          intro x; change (l x+r x)%2 ≤ l x+r x
          rcases lb x with q|q <;> rcases rb x with p|p <;> omega)
        rw [sum_add] at le
        omega
      · have equal (x : Pt n) : l x=r x := by
          have not1 : v x≠1 := fun e => non ⟨x,e⟩
          change (l x+r x)%2≠1 at not1
          rcases lb x with q|q <;> rcases rb x with p|p <;> omega
        have rn : ∃ x, r x=1 := by
          obtain ⟨⟨b,x⟩,hx⟩ := C.2.1
          refine ⟨x,?_⟩
          cases b
          · change l x=1 at hx; rw [← equal x]; exact hx
          · exact hx
        have rpar (s : Pt n) (hs : order n s<h) : inc n r s%2=0 := by
          exact C.2.2 (true,s) (by simp [order]; omega)
        have e := ih h r ⟨rb,rn,rpar⟩
        have eql : sum n l=sum n r := congrArg (sum n) (funext equal)
        rw [Int.pow_succ]
        omega

/-- Coordinate complementation, which preserves algebraic degree. -/
def rmComplement : (n : Nat) → Pt n → Pt n
  | 0, _ => ()
  | n+1, (b,x) => (!b,rmComplement n x)

theorem rm_complement_twice (n : Nat) (x : Pt n) : rmComplement n (rmComplement n x)=x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih => obtain ⟨b,x⟩ := x; cases b <;> simp [rmComplement,ih]

theorem rm_complement_order (n : Nat) (x : Pt n) : order n x+order n (rmComplement n x)=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,x⟩ := x
    have e := ih x
    cases b <;> simp [order,rmComplement] <;> omega

/-- Unreduced zeta sum over submasks. Modulo 2, this is the coefficient
    in the Boolean algebraic normal form (the subset transform is its own
    inverse in characteristic two). -/
def rmSubmaskSum : (n : Nat) → (Pt n → Int) → Pt n → Int
  | 0, f, _ => f ()
  | n+1, f, (false,s) => rmSubmaskSum n (fun x => f (false,x)) s
  | n+1, f, (true,s) => rmSubmaskSum n (fun x => f (false,x)) s + rmSubmaskSum n (fun x => f (true,x)) s

theorem rm_submask_inc_complement (n : Nat) (u : Pt n → Int) (s : Pt n) :
    rmSubmaskSum n (fun x => u (rmComplement n x)) s = inc n u (rmComplement n s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,s⟩ := s
    cases b
    · change rmSubmaskSum n (fun x => u (true,rmComplement n x)) s = inc n (fun x => u (true,x)) (rmComplement n s)
      exact ih (fun x => u (true,x)) s
    · change rmSubmaskSum n (fun x => u (true,rmComplement n x)) s + rmSubmaskSum n (fun x => u (false,rmComplement n x)) s =
        inc n (fun x => u (false,x)) (rmComplement n s)+inc n (fun x => u (true,x)) (rmComplement n s)
      rw [ih (fun x => u (true,x)) s,ih (fun x => u (false,x)) s]
      omega

def rmCoeff (n : Nat) (u : Pt n → Int) (s : Pt n) : Int := rmSubmaskSum n u s%2

theorem rm_degree_equivalence (n h : Nat) (u : Pt n → Int) :
    (∀ s, order n s<h → inc n u s%2=0) ↔
    (∀ s, n<order n s+h → rmCoeff n (fun x => u (rmComplement n x)) s=0) := by
  constructor
  · intro H s hs
    unfold rmCoeff
    rw [rm_submask_inc_complement]
    have e := rm_complement_order n s
    exact H _ (by omega)
  · intro H s hs
    have e := rm_complement_order n s
    have p := H (rmComplement n s) (by omega)
    unfold rmCoeff at p
    rw [rm_submask_inc_complement,rm_complement_twice] at p
    exact p

/-- The subset transform, applied twice, recovers the original function
    modulo two. This identifies rmCoeff with ordinary ANF coefficients. -/
theorem rm_submask_add (n : Nat) (f g : Pt n → Int) (s : Pt n) :
    rmSubmaskSum n (fun x => f x+g x) s=rmSubmaskSum n f s+rmSubmaskSum n g s := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨b,s⟩ := s; cases b <;> simp only [rmSubmaskSum,ih] <;> omega

theorem rm_submask_twice_mod (n : Nat) (f : Pt n → Int) (s : Pt n) :
    rmSubmaskSum n (rmSubmaskSum n f) s%2=f s%2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,s⟩ := s
    cases b
    · exact ih (fun x => f (false,x)) s
    · change (rmSubmaskSum n (rmSubmaskSum n (fun x => f (false,x))) s +
          rmSubmaskSum n (fun x => rmSubmaskSum n (fun y => f (false,y)) x + rmSubmaskSum n (fun y => f (true,y)) x) s)%2=f (true,s)%2
      rw [rm_submask_add]
      have e := ih (fun x => f (false,x)) s
      have d := ih (fun x => f (true,x)) s
      omega

end Trades
end


/- Source module GapsGeometry. -/
section
namespace Trades

/-- A subset of the binary cube, given by its indicator, is affine-closed
    when it contains the ternary sums of its points. The empty set is allowed. -/
def AffineClosed (n : Nat) (b : Pt n → Int) : Prop :=
  ∀ x y z, b x = 1 → b y = 1 → b z = 1 → b (plus n (plus n x y) z) = 1

theorem affine_closed_size (n : Nat) (b : Pt n → Int)
    (binary : ∀ x, b x=0 ∨ b x=1) (closed : AffineClosed n b) :
    sum n b = 0 ∨ ∃ j : Nat, sum n b = (2:Int)^j := by
  induction n with
  | zero =>
    rcases binary () with e|e
    · exact Or.inl e
    · exact Or.inr ⟨0,e⟩
  | succ n ih =>
    let l := fun x : Pt n => b (false,x)
    let r := fun x : Pt n => b (true,x)
    have lclosed : AffineClosed n l := fun x y z hx hy hz =>
      closed (false,x) (false,y) (false,z) hx hy hz
    have rclosed : AffineClosed n r := fun x y z hx hy hz =>
      closed (true,x) (true,y) (true,z) hx hy hz
    have ls := ih l (fun x => binary (false,x)) lclosed
    have rs := ih r (fun x => binary (true,x)) rclosed
    change sum n l + sum n r = 0 ∨ ∃ j : Nat, sum n l + sum n r = (2:Int)^j
    rcases ls with zl|⟨j,ej⟩
    · simpa [zl] using rs
    rcases rs with zr|⟨k,ek⟩
    · exact Or.inr ⟨j,by rw [zr,Int.add_zero,ej]⟩
    obtain ⟨p,hp⟩ := qsum_pos_exists n l (by rw [ej]; exact pow_two_pos_gap j)
    obtain ⟨q,hq⟩ := qsum_pos_exists n r (by rw [ek]; exact pow_two_pos_gap k)
    have pl : l p=1 := (binary (false,p)).resolve_left (by change l p≠0; omega)
    have qr : r q=1 := (binary (true,q)).resolve_left (by change r q≠0; omega)
    let a := plus n p q
    have trans (x : Pt n) : l x = r (plus n a x) := by
      have fw : l x=1 → r (plus n a x)=1 := closed (false,p) (true,q) (false,x) pl qr
      have bw : r (plus n a x)=1 → l x=1 := by
        intro h
        have u : l (plus n a (plus n a x))=1 := closed (false,p) (true,q) (true,plus n a x) pl qr h
        rwa [qplus_invol] at u
      rcases binary (false,x) with e|e <;> rcases binary (true,plus n a x) with d|d
      all_goals change l x = _ at e; change r (plus n a x) = _ at d; omega
    have eq : sum n l = sum n r := (congrArg (sum n) (funext trans)).trans (qsum_translate n a r)
    exact Or.inr ⟨j+1,by rw [← eq,ej,Int.pow_succ]; omega⟩

theorem flat_indicator_one_iff (r n : Nat) (A : AffineEmbedding r n) (x : Pt n) :
    flatIndicator r n A x = 1 ↔ ∃ p, A.key p=x := by
  constructor
  · intro h
    by_cases hx : ∃ p, A.key p=x
    · exact hx
    · have ez : flatIndicator r n A x=0 := qpush_outside r n A _ x hx
      omega
  · intro ⟨p,hp⟩
    subst x
    exact qpush_eval r n A (fun _ => 1) p

theorem flat_indicator_closed (r n : Nat) (A : AffineEmbedding r n) :
    AffineClosed n (flatIndicator r n A) := by
  intro x y z hx hy hz
  obtain ⟨p,rfl⟩ := (flat_indicator_one_iff r n A x).mp hx
  obtain ⟨q,rfl⟩ := (flat_indicator_one_iff r n A y).mp hy
  obtain ⟨v,rfl⟩ := (flat_indicator_one_iff r n A z).mp hz
  apply (flat_indicator_one_iff r n A _).mpr
  apply Classical.byContradiction
  intro out
  obtain ⟨s,const,ne⟩ := qaffine_separation r n A _ out
  apply ne
  rw [qdot_second,qdot_second,const p,const q,const v]
  cases dot n s (A.key (origin r)) <;> rfl

theorem flat_size (r n : Nat) (A : AffineEmbedding r n) :
    sum n (flatIndicator r n A) = (2:Int)^r := by
  unfold flatIndicator
  rw [qpush_sum,sum_const,Int.mul_one]

theorem power_exponent_le {a b : Nat} (hle : (2:Int)^a ≤ (2:Int)^b) : a ≤ b := by
  by_cases e : a≤b
  · exact e
  · have q := pow_two_mono_gap (b+1) a (by omega)
    rw [Int.pow_succ] at q
    have p := pow_two_pos_gap b
    omega

/-- The weight of a subthreshold symmetric difference follows from affine
    closure of its intersection, including the exponent bound. -/
theorem twoflat_weight (n h : Nat) (A B : AffineEmbedding h n) (u : Pt n → Int)
    (E : ∀ x, u x = (flatIndicator h n A x - flatIndicator h n B x)%2)
    (lo : (2:Int)^h ≤ sum n u) (hi : sum n u < 2*(2:Int)^h) : AllowedMass h (sum n u) := by
  let a := flatIndicator h n A
  let b := flatIndicator h n B
  let c : Pt n → Int := fun x => a x*b x
  have ba := flatIndicator_binary h n A
  have bb := flatIndicator_binary h n B
  have bc (x : Pt n) : c x=0 ∨ c x=1 := by
    change flatIndicator h n A x * flatIndicator h n B x = 0 ∨ _ = 1
    rcases ba x with e|e <;> rcases bb x with d|d <;> simp [e,d,c,a,b]
  have one (x : Pt n) : c x=1 ↔ a x=1 ∧ b x=1 := by
    rcases ba x with e|e <;> rcases bb x with d|d <;> simp [c,a,b,e,d]
  have cc : AffineClosed n c := by
    intro x y z hx hy hz
    exact (one _).mpr ⟨flat_indicator_closed h n A x y z ((one _).mp hx).1 ((one _).mp hy).1 ((one _).mp hz).1,
      flat_indicator_closed h n B x y z ((one _).mp hx).2 ((one _).mp hy).2 ((one _).mp hz).2⟩
  have pt (x : Pt n) : u x + 2*c x = a x+b x := by
    rw [E]
    rcases ba x with e|e <;> rcases bb x with d|d <;> simp [c,a,b,e,d]
  have tot := congrArg (sum n) (funext pt)
  rw [sum_add,sum_scale,sum_add,flat_size h n A,flat_size h n B] at tot
  rcases affine_closed_size n c bc cc with z|⟨k,hk⟩
  · omega
  · rw [hk] at tot
    have ep : (2:Int)^(k+1) = 2*(2:Int)^k := by rw [Int.pow_succ,Int.mul_comm]
    exact ⟨k+1,power_exponent_le (by omega),by omega⟩

/-- A sufficient geometric lemma solely about binary Reed–Muller words.
    The third alternative only specifies a containing flat and a weight floor. -/
def LowWeightGeometry : Prop :=
  ∀ (n h : Nat) (u : Pt n → Int), BinaryCode n h u → sum n u < 2*(2:Int)^h →
    (∃ A : AffineEmbedding h n, ∀ x, u x=flatIndicator h n A x) ∨
    (∃ A B : AffineEmbedding h n, ∀ x, u x=(flatIndicator h n A x-flatIndicator h n B x)%2) ∨
    (∃ A : AffineEmbedding (h+2) n,
      (∀ x, (¬ ∃ p, A.key p=x) → u x=0) ∧ 7*(2:Int)^h ≤ 4*sum n u)

theorem geometry_of_K (K : KasamiTokuraInput) : LowWeightGeometry := by
  intro n h u bc hi
  rcases (K n h u bc hi).2 with a|b|⟨A,q,_,_,e,hu⟩
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  · refine Or.inr (Or.inr ⟨A,?_,hu⟩)
    intro x hx
    rw [e]
    exact qpush_outside _ _ A _ x hx

theorem dense_flat_rigidity (n h : Nat) (A : AffineEmbedding (h+2) n) (f : Pt n → Int)
    (H : WalshDivisible n h f) (hi : mass n f < 2*(2:Int)^h)
    (insideOdd : ∀ x, (¬ ∃ p, A.key p=x) → oddTable n f x=0)
    (hu : 7*(2:Int)^h ≤ 4*sum n (oddTable n f)) : 8*mass n f=15*(2:Int)^h := by
  have inside := qsupport_dense_flat (h+2) n h A f H hi hu insideOdd
  let g := fun p => f (A.key p)
  have div := qpull_divisible _ _ _ A f H inside
  have m := mass_injective _ _ A.key g (fun x y _ _ e => A.injective x y e)
  rw [qpush_recover _ _ A f inside] at m
  have eqU := qpush_sum _ _ A (oddTable _ g)
  have oddrecover := qpush_recover _ _ A (oddTable n f) insideOdd
  rw [show marginalTable _ _ A.key (oddTable _ g)=oddTable n f from oddrecover] at eqU
  rw [m]
  exact dense_odd_rigidity_local h g div (by rw [← m]; exact hi) (by rw [← eqU]; exact hu)

theorem gaps_conjecture_of_geometry (geo : LowWeightGeometry) : GapsConjecture := by
  apply gaps_conjecture_of_inputs
  · intro n h f H ho hi unit
    have eq := odd_weight_eq_mass n f unit
    have bc := odd_binary_code n h f H ho
    have sm : sum n (oddTable n f) < 2*(2:Int)^h := by omega
    rcases geo n h _ bc sm with ⟨A,ea⟩|⟨A,B,eb⟩|⟨A,inside,hu⟩
    · have e := (congrArg (sum n) (funext ea)).trans (flat_size h n A)
      exact ⟨h,Nat.le_refl _,by omega⟩
    · rw [← eq]
      exact twoflat_weight n h A B _ eb (binary_code_minimum n h _ bc) sm
    · exact exceptional_allowed h _ (dense_flat_rigidity n h A f H hi inside hu)
  · intro n h f H ho hi
    have bc := odd_binary_code n h f H ho
    have bd := odd_weight_le_mass n f
    rcases geo n h _ bc (by omega) with ⟨A,e⟩|⟨A,B,e⟩|⟨A,inside,hu⟩
    · exact Or.inl ⟨_,flat_parity_rep n h f A e⟩
    · exact Or.inl ⟨_,twoflat_parity_rep n h f A B e⟩
    · exact Or.inr (dense_flat_rigidity n h A f H hi inside hu)

end Trades
end


/- Source module GapsBinaryMinimum. -/
section
namespace Trades

def EvenMoments (n h : Nat) (f : Pt n → Int) : Prop :=
  ∀ s, order n s < h → inc n f s % 2 = 0

theorem even_marginal_gap (n h : Nat) (f : Pt (n+1) → Int) (H : EvenMoments (n+1) h f) :
    EvenMoments n h (fun x => f (false,x)+f (true,x)) := by
  intro s hs
  rw [inc_add]
  exact H (false,s) (by simpa [order] using hs)

theorem even_right_gap (n h : Nat) (f : Pt (n+1) → Int) (H : EvenMoments (n+1) (h+1) f) :
    EvenMoments n h (fun x => f (true,x)) :=
  fun s hs => H (true,s) (by simp [order]; omega)

theorem even_left_gap (n h : Nat) (f : Pt (n+1) → Int) (H : EvenMoments (n+1) (h+1) f) :
    EvenMoments n h (fun x => f (false,x)) := by
  intro s hs
  have e := even_marginal_gap n (h+1) f H s (by omega)
  rw [inc_add] at e
  have r := even_right_gap n h f H s hs
  omega

/-- A directional difference lowers Boolean polynomial degree by one. The
    incidence formulation also covers strengths beyond the dimension. -/
theorem even_difference_gap (n h : Nat) (u : Pt n → Int) (a : Pt n) (C : EvenMoments n h u) :
    EvenMoments n (h+1) (fun x => u x + u (plus n a x)) := by
  induction n generalizing h with
  | zero =>
    intro s _
    change (u () + u ()) % 2 = 0
    omega
  | succ n ih =>
    obtain ⟨b,a⟩ := a
    let l := fun x : Pt n => u (false,x)
    let r := fun x : Pt n => u (true,x)
    let lt := fun x => l (plus n a x)
    let rt := fun x => r (plus n a x)
    have marg := even_marginal_gap n h u C
    intro ⟨i,s⟩ hs
    cases i with
    | false =>
      have es := ih h (fun x => l x+r x) a marg s (by simpa [order] using hs)
      have ef : (fun x => (l x+r x) + (l (plus n a x)+r (plus n a x))) =
          (fun x => (l x+r x)+(lt x+rt x)) := rfl
      rw [ef,inc_add,inc_add,inc_add] at es
      cases b
      · change (inc n (fun x => l x+lt x) s + inc n (fun x => r x+rt x) s)%2=0
        rw [inc_add,inc_add]; omega
      · change (inc n (fun x => l x+rt x) s + inc n (fun x => r x+lt x) s)%2=0
        rw [inc_add,inc_add]; omega
    | true =>
      have hs' : order n s < h := by simp [order] at hs; omega
      cases h with
      | zero => omega
      | succ h =>
        cases b
        · exact ih h r a (even_right_gap n h u C) s hs'
        · have el := ih h l a (even_left_gap n h u C) s hs'
          have em := marg s hs'
          change inc n (fun x => l x+lt x) s%2=0 at el
          change inc n (fun x => l x+r x) s%2=0 at em
          change inc n (fun x => r x+lt x) s%2=0
          rw [inc_add] at el em ⊢
          omega

/-- At minimum weight, any translation meeting the support stabilizes it. -/
theorem binary_minimum_closed (n h : Nat) (u : Pt n → Int) (C : BinaryCode n h u)
    (weight : sum n u = (2:Int)^h) : AffineClosed n u := by
  intro p q z hp hq hz
  let a := plus n p q
  let tr := fun x => u (plus n a x)
  have ap : plus n a p = q := by
    change plus n (plus n p q) p = q
    rw [qplus_comm n (plus n p q) p,qplus_invol]
  have tp : tr p=1 := by change u (plus n a p)=1; rwa [ap]
  let d := oddTable n (fun x => u x+tr x)
  have db (x : Pt n) : d x=0 ∨ d x=1 := by
    change (u x+tr x)%2=0 ∨ (u x+tr x)%2=1
    omega
  have parity : EvenMoments n (h+1) d := by
    intro s hs
    rw [show d = oddTable n (fun x => u x+tr x) from rfl,inc_mod2_gap]
    exact even_difference_gap n h u a C.2.2 s hs
  have diff (x : Pt n) : d x + 2*(u x*tr x) = u x+tr x := by
    change (u x+tr x)%2 + 2*(u x*tr x) = u x+tr x
    rcases C.1 x with e|e <;> rcases C.1 (plus n a x) with f|f
    all_goals change tr x=_ at f; rw [e,f] <;> decide
  have sc := congrArg (sum n) (funext diff)
  rw [sum_add,sum_scale,sum_add,qsum_translate n a u,weight] at sc
  have ov := qsum_point n (fun x => u x*tr x) (by
    intro x; rcases C.1 x with e|e <;> rcases C.1 (plus n a x) with f|f
    all_goals change tr x=_ at f; simp [e,f]) p
  simp [hp,tp] at ov
  have dz : d z=0 := by
    rcases db z with e|e
    · exact e
    · have mn := binary_code_minimum n (h+1) d ⟨db,⟨z,e⟩,parity⟩
      rw [Int.pow_succ] at mn
      omega
  change (u z + tr z)%2=0 at dz
  rcases C.1 (plus n a z) with e|e
  · change tr z=0 at e
    omega
  · exact e

def affineSlice (r n : Nat) (A : AffineEmbedding r n) (b : Bool) : AffineEmbedding r (n+1) where
  key x := (b,A.key x)
  injective x y e := A.injective x y (congrArg Prod.snd e)
  pullback := by
    intro ⟨i,s⟩
    obtain ⟨u,c,h⟩ := A.pullback s
    refine ⟨u,(i && b) ^^ c,?_⟩
    intro x
    simp [dot,h,Bool.xor_assoc]

def affineDouble (r n : Nat) (A : AffineEmbedding r n) (a : Pt n) : AffineEmbedding (r+1) (n+1) where
  key
    | (false,x) => (false,A.key x)
    | (true,x) => (true,plus n a (A.key x))
  injective := by
    intro ⟨i,x⟩ ⟨j,y⟩ e
    cases i <;> cases j
    · exact congrArg (fun v => (false,v)) (A.injective _ _ (congrArg Prod.snd e))
    · exact Bool.noConfusion (congrArg Prod.fst e)
    · exact Bool.noConfusion (congrArg Prod.fst e)
    · have h := congrArg (plus n a) (congrArg Prod.snd e)
      change plus n a (plus n a (A.key x)) = plus n a (plus n a (A.key y)) at h
      simp only [qplus_invol] at h
      exact congrArg (fun v => (true,v)) (A.injective _ _ h)
  pullback := by
    intro ⟨i,s⟩
    obtain ⟨u,c,h⟩ := A.pullback s
    refine ⟨(i ^^ dot n s a,u),c,?_⟩
    intro ⟨j,x⟩
    cases j <;> simp only [dot,qdot_second,h]
    all_goals cases i <;> cases c <;> cases dot n s a <;> cases dot r u x <;> rfl

private theorem image_slice_iff (r n : Nat) (A : AffineEmbedding r n) (b i : Bool) (x : Pt n) :
    (∃ p, (affineSlice r n A b).key p = (i,x)) ↔ b=i ∧ ∃ p, A.key p=x := by
  constructor
  · intro ⟨p,h⟩
    exact ⟨congrArg Prod.fst h,⟨p,congrArg Prod.snd h⟩⟩
  · intro ⟨e,p,h⟩
    exact ⟨p,by cases e; cases h; rfl⟩

private theorem image_double_iff (r n : Nat) (A : AffineEmbedding r n) (a : Pt n) (i : Bool) (x : Pt n) :
    (∃ p, (affineDouble r n A a).key p = (i,x)) ↔
      ∃ p, A.key p = (if i then plus n a x else x) := by
  constructor
  · intro ⟨⟨b,p⟩,e⟩
    refine ⟨p,?_⟩
    cases b <;> cases i
    · exact congrArg Prod.snd e
    · exact Bool.noConfusion (congrArg Prod.fst e)
    · exact Bool.noConfusion (congrArg Prod.fst e)
    · have hh : plus n a (A.key p)=x := congrArg Prod.snd e
      rw [← hh,qplus_invol]; rfl
  · intro ⟨p,e⟩
    refine ⟨(i,p),?_⟩
    cases i
    · exact congrArg (fun v => (false,v)) e
    · change A.key p = plus n a x at e
      apply congrArg (fun v => (true,v))
      change plus n a (A.key p)=x
      rw [e,qplus_invol]

theorem affine_closed_param (n : Nat) (b : Pt n → Int)
    (closed : AffineClosed n b) (nonempty : ∃ x, b x=1) :
    ∃ (j : Nat) (A : AffineEmbedding j n), ∀ x, b x=1 ↔ ∃ p, A.key p=x := by
  induction n with
  | zero =>
    let A : AffineEmbedding 0 0 := ⟨id,fun _ _ e => e,fun _ => ⟨(),false,fun _ => rfl⟩⟩
    obtain ⟨p,e⟩ := nonempty
    cases p
    exact ⟨0,A,fun x => ⟨fun _ => ⟨x,rfl⟩, fun _ => e⟩⟩
  | succ n ih =>
    have cl (i : Bool) : AffineClosed n (fun x => b (i,x)) := by
      intro x y z hx hy hz
      cases i
      · exact closed (false,x) (false,y) (false,z) hx hy hz
      · exact closed (true,x) (true,y) (true,z) hx hy hz
    by_cases left : ∃ p, b (false,p)=1
    · obtain ⟨j,A,hA⟩ := ih _ (cl false) left
      by_cases right : ∃ q, b (true,q)=1
      · obtain ⟨p,hp⟩ := left
        obtain ⟨q,hq⟩ := right
        let a := plus n p q
        refine ⟨j+1,affineDouble j n A a,?_⟩
        intro ⟨i,x⟩
        rw [image_double_iff,← hA]
        cases i
        · rfl
        · change b (true,x) = 1 ↔ b (false,plus n a x)=1
          constructor
          · exact closed (false,p) (true,q) (true,x) hp hq
          · intro hx
            have hh : b (true,plus n a (plus n a x))=1 := closed (false,p) (true,q) (false,plus n a x) hp hq hx
            rwa [qplus_invol] at hh
      · refine ⟨j,affineSlice j n A false,?_⟩
        intro ⟨i,x⟩
        rw [image_slice_iff,← hA]
        cases i <;> simp [show b (true,x)≠1 from fun e => right ⟨x,e⟩]
    · have right : ∃ x, b (true,x)=1 := by
        obtain ⟨⟨i,x⟩,hx⟩ := nonempty
        cases i
        · exact False.elim (left ⟨x,hx⟩)
        · exact ⟨x,hx⟩
      obtain ⟨j,A,hA⟩ := ih _ (cl true) right
      refine ⟨j,affineSlice j n A true,?_⟩
      intro ⟨i,x⟩
      rw [image_slice_iff,← hA]
      cases i <;> simp [show b (false,x)≠1 from fun e => left ⟨x,e⟩]

/-- The entire minimum-word part of the binary low-weight classification. -/
theorem binary_minimum_flat (n h : Nat) (u : Pt n → Int) (C : BinaryCode n h u)
    (weight : sum n u = (2:Int)^h) :
    ∃ A : AffineEmbedding h n, ∀ x, u x=flatIndicator h n A x := by
  obtain ⟨k,A,e⟩ := affine_closed_param n u (binary_minimum_closed n h u C weight) C.2.1
  have eq (x : Pt n) : u x = flatIndicator k n A x := by
    have equiv := (e x).trans (flat_indicator_one_iff k n A x).symm
    rcases C.1 x with p|p <;> rcases flatIndicator_binary k n A x with q|q <;> omega
  have size := (congrArg (sum n) (funext eq)).trans (flat_size k n A)
  have kh := power_exponent_le (a:=k) (b:=h) (by omega)
  have hk := power_exponent_le (a:=h) (b:=k) (by omega)
  have e' : k=h := by omega
  subst k
  exact ⟨A,eq⟩

end Trades
end


/- Source module GapsBinaryGap. -/
section
namespace Trades

private theorem binary_slice_overlap (n h : Nat) (u v : Pt n → Int)
    (cu : BinaryCode n h u) (cv : BinaryCode n (h+1) v)
    (wu : sum n u = (2:Int)^h) (wv : sum n v = (2:Int)^(h+1))
    (small : (2:Int)^h < 2 * sum n (fun x => u x*v x)) :
    sum n (fun x => u x*v x) = (2:Int)^h := by
  let b := fun x => u x*v x
  have binary (x) : b x=0 ∨ b x=1 := by
    rcases cu.1 x with e|e <;> rcases cv.1 x with d|d <;> simp [b,e,d]
  have one (x) : b x=1 ↔ u x=1 ∧ v x=1 := by
    rcases cu.1 x with e|e <;> rcases cv.1 x with d|d <;> simp [b,e,d]
  have closed : AffineClosed n b := by
    intro x y z hx hy hz
    exact (one _).mpr ⟨binary_minimum_closed n h u cu wu x y z ((one _).mp hx).1 ((one _).mp hy).1 ((one _).mp hz).1,
      binary_minimum_closed n (h+1) v cv wv x y z ((one _).mp hx).2 ((one _).mp hy).2 ((one _).mp hz).2⟩
  have le := sum_le n b u (by
    intro x; rcases cu.1 x with e|e <;> rcases cv.1 x with d|d <;> simp [b,e,d])
  change (2:Int)^h < 2*sum n b at small
  change sum n b = (2:Int)^h
  have pos := pow_two_pos_gap h
  rcases affine_closed_size n b binary closed with e|⟨k,ek⟩
  · omega
  · have kh := power_exponent_le (a:=k) (b:=h) (by omega)
    by_cases eq : k=h
    · rwa [eq] at ek
    · have mono := pow_two_mono_gap (k+1) h (by omega)
      rw [Int.pow_succ] at mono
      omega

/-- No binary codeword has weight strictly between the minimum and 3/2 of it. -/
theorem binary_first_gap (n h : Nat) (u : Pt n → Int) (C : BinaryCode n h u)
    (small : 2*sum n u < 3*(2:Int)^h) : sum n u = (2:Int)^h := by
  induction n generalizing h with
  | zero =>
    obtain ⟨p,hp⟩ := C.2.1
    cases p
    change u ()=1 at hp
    have mn := binary_code_minimum 0 h u C
    change (2:Int)^h ≤ u () at mn
    change u () = (2:Int)^h
    have pos := pow_two_pos_gap h
    omega
  | succ n ih =>
    cases h with
    | zero =>
      have mn := binary_code_minimum _ 0 _ C
      change 1 ≤ sum (n+1) u at mn
      change 2*sum (n+1) u < 3 at small
      change sum (n+1) u = 1
      omega
    | succ h =>
      let l := fun x : Pt n => u (false,x)
      let r := fun x : Pt n => u (true,x)
      let v := oddTable n (fun x => l x+r x)
      have bl (x) : l x=0 ∨ l x=1 := C.1 (false,x)
      have br (x) : r x=0 ∨ r x=1 := C.1 (true,x)
      have bv (x) : v x=0 ∨ v x=1 := by change (l x+r x)%2=0 ∨ (l x+r x)%2=1; omega
      have vm : EvenMoments n (h+1) v := by
        intro s hs
        change inc n (oddTable n (fun x => l x+r x)) s%2=0
        rw [inc_mod2_gap]
        exact even_marginal_gap n (h+1) u C.2.2 s hs
      have total : sum (n+1) u = sum n l + sum n r := rfl
      have vle := sum_le n v (fun x => l x+r x) (by
        intro x; change (l x+r x)%2 ≤ l x+r x
        rcases bl x with e|e <;> rcases br x with d|d <;> omega)
      rw [sum_add] at vle
      by_cases nz : ∃ x, v x=1
      · have cv : BinaryCode n (h+1) v := ⟨bv,nz,vm⟩
        have wv := ih (h+1) v cv (by omega)
        have ar (x) : l x + r x + 2*(l x*v x) = v x + 2*l x := by
          change l x+r x+2*(l x*((l x+r x)%2))=(l x+r x)%2+2*l x
          rcases bl x with e|e <;> rcases br x with d|d <;> rw [e,d] <;> decide
        have al (x) : l x + r x + 2*(r x*v x) = v x + 2*r x := by
          change l x+r x+2*(r x*((l x+r x)%2))=(l x+r x)%2+2*r x
          rcases bl x with e|e <;> rcases br x with d|d <;> rw [e,d] <;> decide
        have er := congrArg (sum n) (funext ar)
        have el := congrArg (sum n) (funext al)
        simp only [sum_add,sum_scale] at er el
        have force (f : Pt n → Int) (bin : ∀ x, f x=0 ∨ f x=1)
            (mom : EvenMoments n h f) (sf : 2*sum n f < 3*(2:Int)^h)
            (form : sum n l+sum n r+2*sum n (fun x => f x*v x) = sum n v+2*sum n f) :
            sum (n+1) u = (2:Int)^(h+1) := by
          by_cases nf : ∃ x, f x=1
          · have cf : BinaryCode n h f := ⟨bin,nf,mom⟩
            have wf := ih h f cf sf
            have e := binary_slice_overlap n h f v cf cv wf wv (by rw [Int.pow_succ] at wv small; omega)
            omega
          · have zero (x) : f x=0 := (bin x).resolve_right (fun he => nf ⟨x,he⟩)
            have zeroSum : sum n f=0 := by rw [funext zero,sum_const,Int.mul_zero]
            have prod : sum n (fun x => f x*v x)=0 := by simp [zero,sum_const]
            omega
        by_cases s : 2*sum n l < 3*(2:Int)^h
        · exact force l bl (even_left_gap n h u C.2.2) s er
        · exact force r br (even_right_gap n h u C.2.2) (by rw [Int.pow_succ] at small; omega) el
      · have eq (x) : l x=r x := by
          have z : v x≠1 := fun e => nz ⟨x,e⟩
          change (l x+r x)%2≠1 at z
          rcases bl x with e|e <;> rcases br x with d|d <;> omega
        have nr : ∃ x, r x=1 := by
          obtain ⟨⟨i,x⟩,hx⟩ := C.2.1
          refine ⟨x,?_⟩
          cases i
          · exact (eq x).symm.trans hx
          · exact hx
        have sumEq := congrArg (sum n) (funext eq)
        rw [Int.pow_succ] at small ⊢
        have e := ih h r ⟨br,nr,even_right_gap n h u C.2.2⟩ (by omega)
        omega

end Trades
end


/- Source module GapsFiber. -/
section
namespace Trades

/-- A choice of r of the n coordinates, retaining their relative order. -/
inductive AxisProjection : Nat → Nat → Type
  | nil : AxisProjection 0 0
  | keep : AxisProjection n r → AxisProjection (n+1) (r+1)
  | drop : AxisProjection n r → AxisProjection (n+1) r

namespace AxisProjection

def key : AxisProjection n r → Pt n → Pt r
  | .nil, _ => ()
  | .keep p, (b,x) => (b,key p x)
  | .drop p, (_,x) => key p x

def embedTest : AxisProjection n r → Pt r → Pt n
  | .nil, _ => ()
  | .keep p, (b,x) => (b,embedTest p x)
  | .drop p, x => (false,embedTest p x)

def push : AxisProjection n r → (Pt n → Int) → Pt r → Int
  | .nil, u, _ => u ()
  | .keep p, u, (b,x) => push p (fun y => u (b,y)) x
  | .drop p, u, x => push p (fun y => u (false,y)) x + push p (fun y => u (true,y)) x

theorem key_plus (p : AxisProjection n r) (x y : Pt n) :
    p.key (plus n x y) = plus r (p.key x) (p.key y) := by
  induction p with
  | nil => rfl
  | keep p ih => obtain ⟨a,x⟩ := x; obtain ⟨b,y⟩ := y; simp [key,plus,ih]
  | drop p ih => obtain ⟨a,x⟩ := x; obtain ⟨b,y⟩ := y; exact ih x y

theorem push_inc (p : AxisProjection n r) (u : Pt n → Int) (s : Pt r) :
    inc r (p.push u) s = inc n u (p.embedTest s) := by
  induction p with
  | nil => rfl
  | keep p ih =>
    obtain ⟨b,s⟩ := s
    cases b <;> simp [inc,push,embedTest,ih]
  | drop p ih =>
    simp only [push,embedTest,inc,inc_add,ih]

theorem embed_order (p : AxisProjection n r) (s : Pt r) :
    order n (p.embedTest s) = order r s := by
  induction p with
  | nil => rfl
  | keep p ih => obtain ⟨b,s⟩ := s; simp [embedTest,order,ih]
  | drop p ih => simp [embedTest,order,ih]

theorem push_even (p : AxisProjection n r) (u : Pt n → Int) (C : EvenMoments n h u) :
    EvenMoments r h (p.push u) := by
  intro s hs
  rw [push_inc]
  exact C _ (by rwa [embed_order])

theorem push_total (p : AxisProjection n r) (u : Pt n → Int) :
    sum r (p.push u) = sum n u := by
  induction p with
  | nil => rfl
  | keep p ih => simp [sum,push,ih]
  | drop p ih => simp [push,sum_add,ih,sum]

theorem push_fiber (p : AxisProjection n r) (u : Pt n → Int) (x : Pt r) :
    p.push u x = sum n (fun y => if p.key y=x then u y else 0) := by
  induction p with
  | nil => cases x; simp [push,key,sum]
  | @keep n r p ih =>
    obtain ⟨b,x⟩ := x
    have pair (c d : Bool) (v w : Pt r) : (((c,v) : Pt (r+1))=(d,w)) ↔ c=d ∧ v=w :=
      ⟨fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩, fun ⟨e,f⟩ => by cases e; cases f; rfl⟩
    cases b <;> simp [push,sum,key,pair,ih,sum_const]
  | drop p ih => simp [push,ih,sum,key]

theorem axes_of_mask (n : Nat) (s : Pt n) :
    ∃ (p : AxisProjection n (order n s)) (a : Pt (order n s)),
      ∀ u : Pt n → Int, p.push u a = inc n u s := by
  induction n with
  | zero => exact ⟨.nil,(),fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨b,s⟩ := s
    obtain ⟨p,a,H⟩ := ih s
    cases b
    · have size : order (n+1) (false,s)=order n s := by simp [order]
      rw [size]
      exact ⟨.drop p,a,fun u => by simp [push,inc,H]⟩
    · have size : order (n+1) (true,s)=order n s+1 := by simp [order,Nat.add_comm]
      rw [size]
      exact ⟨.keep p,(true,a),fun u => H (fun x => u (true,x))⟩

end AxisProjection

theorem high_even_zero (n : Nat) (v : Pt n → Int) (H : EvenMoments n (n+1) v) (x : Pt n) :
    v x%2=0 := by
  by_cases e : v x%2=1
  · have b (y : Pt n) : oddTable n v y=0 ∨ oddTable n v y=1 := by unfold oddTable; omega
    have C : BinaryCode n (n+1) (oddTable n v) :=
      ⟨b,⟨x,e⟩,fun s hs => (inc_mod2_gap n v s).trans (H s hs)⟩
    have mn := binary_code_minimum _ _ _ C
    have mx := sum_le n (oddTable n v) (fun _ => 1) (by intro y; change v y%2≤1; omega)
    rw [sum_const,Int.mul_one] at mx
    rw [Int.pow_succ] at mn
    have pos := pow_two_pos_gap n
    omega
  · omega

theorem full_even_constant (n : Nat) (v : Pt n → Int) (C : EvenMoments n n v) (x y : Pt n) :
    v x%2=v y%2 := by
  let a := plus n x y
  have h := high_even_zero n _ (even_difference_gap n n v a C) x
  change (v x + v (plus n (plus n x y) x))%2=0 at h
  rw [qplus_comm n (plus n x y) x,qplus_invol] at h
  omega

theorem exists_odd_projection (n h : Nat) (u : Pt n → Int) (C : BinaryCode n h u)
    (small : sum n u < 2*(2:Int)^h) :
    ∃ p : AxisProjection n h, ∀ x, p.push u x%2=1 := by
  classical
  have witness : ∃ s, order n s=h ∧ inc n u s%2=1 := by
    apply Classical.byContradiction
    intro no
    have high : BinaryCode n (h+1) u := by
      refine ⟨C.1,C.2.1,?_⟩
      intro s hs
      by_cases lt : order n s < h
      · exact C.2.2 s lt
      · have ne : inc n u s%2≠1 := fun e => no ⟨s,by omega,e⟩
        omega
    have mn := binary_code_minimum _ _ _ high
    rw [Int.pow_succ] at mn
    omega
  obtain ⟨s,hs,odd⟩ := witness
  subst h
  obtain ⟨p,a,ha⟩ := AxisProjection.axes_of_mask n s
  refine ⟨p,fun x => ?_⟩
  rw [full_even_constant _ _ (p.push_even u C.2.2) x a,ha u]
  exact odd

/-- A coordinate position in the ambient cube. -/
inductive Axis : Nat → Type
  | head : Axis (n+1)
  | tail : Axis n → Axis (n+1)

def Axis.bit : Axis n → Pt n → Bool
  | .head, (b,_) => b
  | .tail i, (_,x) => i.bit x

def Axis.insert : Axis n → Pt n → Pt n
  | .head, (_,x) => (true,x)
  | .tail i, (b,x) => (b,i.insert x)

theorem Axis.bit_plus (i : Axis n) (x y : Pt n) : i.bit (plus n x y)=(i.bit x ^^ i.bit y) := by
  induction i with
  | head => obtain ⟨b,x⟩ := x; obtain ⟨c,y⟩ := y; rfl
  | tail i ih => obtain ⟨b,x⟩ := x; obtain ⟨c,y⟩ := y; exact ih x y

theorem axis_ext (n : Nat) (x y : Pt n) (H : ∀ i : Axis n, i.bit x=i.bit y) : x=y := by
  induction n with
  | zero => cases x; cases y; rfl
  | succ n ih =>
    obtain ⟨b,x⟩ := x; obtain ⟨c,y⟩ := y
    exact Prod.ext (H .head) (ih x y (fun i => H (.tail i)))

def Axis.mask (i : Axis n) (u : Pt n → Int) (x : Pt n) : Int := if i.bit x then u x else 0

theorem Axis.mask_inc (i : Axis n) (u : Pt n → Int) (s : Pt n) :
    inc n (i.mask u) s=inc n u (i.insert s) := by
  induction i with
  | head =>
    obtain ⟨b,s⟩ := s
    cases b <;> simp [mask,bit,insert,inc,inc_zero_gap]
  | tail i ih =>
    obtain ⟨b,s⟩ := s
    cases b <;> simp [insert,inc,mask,bit] <;> first
      | exact ih _ _
      | exact congrArg (fun z => z + _) (ih (fun x => u (false,x)) s) |>.trans (congrArg (fun z => _ + z) (ih (fun x => u (true,x)) s))

theorem Axis.insert_order (i : Axis n) (s : Pt n) : order n (i.insert s) ≤ order n s + 1 := by
  induction i with
  | head => obtain ⟨b,s⟩ := s; cases b <;> simp [insert,order] <;> omega
  | tail i ih => obtain ⟨b,s⟩ := s; have h := ih s; simp [insert,order]; omega

theorem Axis.mask_even (i : Axis n) (u : Pt n → Int) (H : EvenMoments n (h+1) u) :
    EvenMoments n h (i.mask u) := by
  intro s hs
  rw [i.mask_inc]
  have ho := i.insert_order s
  exact H _ (by omega)

end Trades
end


/- Source module GapsDescent. -/
section
namespace Trades

private def bitParity (v : Int) : Bool := decide (v%2=1)

private theorem parity_xor (a b c d : Int) (e : (a+b+c+d)%2=0) :
    bitParity d = (bitParity a ^^ bitParity b ^^ bitParity c) := by
  by_cases p : a%2=1 <;> by_cases q : b%2=1 <;> by_cases r : c%2=1
  all_goals simp [bitParity,p,q,r] <;> omega

private theorem degree_one_parity (n : Nat) (f : Pt (n+1) → Int) (C : EvenMoments (n+1) n f)
    (x y z : Pt (n+1)) : bitParity (f (plus _ (plus _ x y) z)) =
      (bitParity (f x) ^^ bitParity (f y) ^^ bitParity (f z)) := by
  let a := plus (n+1) x y
  have tr := even_difference_gap _ _ f a C
  have e := full_even_constant _ _ tr x z
  change (f x + f (plus _ a x))%2=(f z+f (plus _ a z))%2 at e
  have ax : plus _ a x=y := by
    dsimp [a]; rw [qplus_comm _ (plus _ x y) x,qplus_invol]
  rw [ax] at e
  apply parity_xor
  change (f x+f y+f z+f (plus _ a z))%2=0
  omega

private theorem fiber_bit_affine (p : AxisProjection n h) (i : Axis n) (u : Pt n → Int)
    (C : EvenMoments n h u) (x y z : Pt h) :
    bitParity (p.push (i.mask u) (plus _ (plus _ x y) z)) =
      (bitParity (p.push (i.mask u) x) ^^ bitParity (p.push (i.mask u) y) ^^ bitParity (p.push (i.mask u) z)) := by
  cases h with
  | zero => cases x; cases y; cases z; simp only [plus]; cases bitParity (p.push (i.mask u) ()) <;> rfl
  | succ h => exact degree_one_parity _ _ (p.push_even _ (i.mask_even u C)) x y z

private def matchesFiber (p : AxisProjection n h) (u : Pt n → Int) (y : Pt n) : Prop :=
  ∀ i : Axis n, i.bit y=bitParity (p.push (i.mask u) (p.key y))

private noncomputable def graphTable (p : AxisProjection n h) (u : Pt n → Int) (y : Pt n) : Int :=
  @ite Int (matchesFiber p u y) (Classical.propDecidable _) 1 0

private theorem graph_one (p : AxisProjection n h) (u : Pt n → Int) (y : Pt n) :
    graphTable p u y=1 ↔ matchesFiber p u y := by
  classical
  by_cases e : matchesFiber p u y <;> simp [graphTable,e]

private theorem graph_binary (p : AxisProjection n h) (u : Pt n → Int) (y : Pt n) :
    graphTable p u y=0 ∨ graphTable p u y=1 := by
  classical
  by_cases e : matchesFiber p u y <;> simp [graphTable,e]

private theorem graph_closed (p : AxisProjection n h) (u : Pt n → Int) (C : EvenMoments n h u) :
    AffineClosed n (graphTable p u) := by
  intro x y z hx hy hz
  apply (graph_one _ _ _).mpr
  intro i
  rw [i.bit_plus,i.bit_plus,p.key_plus,p.key_plus,fiber_bit_affine p i u C,
    (graph_one _ _ _).mp hx i,(graph_one _ _ _).mp hy i,(graph_one _ _ _).mp hz i]

private theorem graph_injective (p : AxisProjection n h) (u : Pt n → Int) (x y : Pt n)
    (hx : graphTable p u x=1) (hy : graphTable p u y=1) (eq : p.key x=p.key y) : x=y := by
  apply axis_ext
  intro i
  rw [(graph_one _ _ _).mp hx i,(graph_one _ _ _).mp hy i,eq]

private theorem fiber_nonneg (p : AxisProjection n h) (v : Pt n → Int) (nn : ∀ x, 0≤v x) (s : Pt h) :
    0≤p.push v s := by
  rw [p.push_fiber]
  apply qsum_nonneg
  intro x; split <;> simp [nn]

private theorem positive_fiber (p : AxisProjection n h) (u : Pt n → Int)
    (bin : ∀ y, u y=0 ∨ u y=1) (s : Pt h) (pos : 0<p.push u s) :
    ∃ y, p.key y=s ∧ u y=1 := by
  rw [p.push_fiber] at pos
  obtain ⟨y,hy⟩ := qsum_pos_exists _ _ pos
  refine ⟨y,?_⟩
  by_cases e : p.key y=s
  · simp [e] at hy
    exact ⟨e,(bin y).resolve_left (by omega)⟩
  · simp [e] at hy

private theorem unit_fiber_unique (p : AxisProjection n h) (u : Pt n → Int)
    (bin : ∀ y, u y=0 ∨ u y=1) (s : Pt h) (one : p.push u s=1)
    (x y : Pt n) (ex : p.key x=s) (ey : p.key y=s) (hx : u x=1) (hy : u y=1) : x=y := by
  by_cases eq : x=y
  · exact eq
  · have t := qsum_two n (fun z => if p.key z=s then u z else 0)
        (by intro z; rcases bin z with e|e <;> simp [e] <;> split <;> decide)
        x y eq (by simp [ex,hx]) (by simp [ey,hy])
    rw [← p.push_fiber,one] at t
    omega

private theorem unit_fiber_matches (p : AxisProjection n h) (u : Pt n → Int) (bin : ∀ y, u y=0 ∨ u y=1)
    (s : Pt h) (one : p.push u s=1) (y : Pt n) (ky : p.key y=s) (uy : u y=1) :
    graphTable p u y=1 := by
  apply (graph_one p u y).mpr
  intro i
  rw [ky,p.push_fiber]
  have ev (z : Pt n) : (if p.key z=s then i.mask u z else 0) =
      (if y=z then (if i.bit y then (1:Int) else 0) else 0) := by
    by_cases e : y=z
    · subst z; simp [ky,Axis.mask,uy]
    · by_cases kz : p.key z=s
      · have uz : u z=0 := (bin z).resolve_right (fun h => e (unit_fiber_unique p u bin s one y z ky kz uy h))
        simp [e,kz,Axis.mask,uz]
      · simp [e,kz]
  simp only [ev,atom_sum]
  cases i.bit y <;> decide

private theorem graph_fiber_upper (p : AxisProjection n h) (u : Pt n → Int) (s : Pt h) :
    p.push (graphTable p u) s≤1 := by
  classical
  by_cases pos : 0<p.push (graphTable p u) s
  · obtain ⟨y,ky,gy⟩ := positive_fiber p _ (graph_binary p u) s pos
    rw [p.push_fiber]
    have eq (z : Pt n) : (if p.key z=s then graphTable p u z else 0) = (if y=z then (1:Int) else 0) := by
      by_cases e : y=z
      · subst z; simp [ky,gy]
      · by_cases kz : p.key z=s
        · have gz := (graph_binary p u z).resolve_right (fun h => e (graph_injective p u y z gy h (ky.trans kz.symm)))
          simp [gz,e]
        · simp [e,kz]
    simp only [eq,atom_sum]; decide
  · omega

/-- Every binary codeword below twice its minimum meets an h-flat in
    strictly more than half of that flat. -/
theorem binary_heavy_flat (n h : Nat) (u : Pt n → Int) (C : BinaryCode n h u)
    (small : sum n u < 2*(2:Int)^h) :
    ∃ A : AffineEmbedding h n, (2:Int)^h < 2 * sum n (fun x => u x*flatIndicator h n A x) := by
  obtain ⟨p,odd⟩ := exists_odd_projection n h u C small
  let g := graphTable p u
  let v := fun x => u x*g x
  have bv (x : Pt n) : v x=0 ∨ v x=1 := by
    rcases C.1 x with e|e <;> rcases graph_binary p u x with d|d <;> simp [v,g,e,d]
  have perFiber (s : Pt h) : 3 ≤ p.push u s + 2*p.push v s := by
    have nn := fiber_nonneg p u (by intro x; rcases C.1 x with e|e <;> omega) s
    have vv := fiber_nonneg p v (by intro x; rcases bv x with e|e <;> omega) s
    have parity := odd s
    by_cases one : p.push u s=1
    · obtain ⟨y,ky,uy⟩ := positive_fiber p u C.1 s (by omega)
      have gy : g y=1 := unit_fiber_matches p u C.1 s one y ky uy
      have pointed := qsum_point n (fun z => if p.key z=s then v z else 0) (by
        intro x; rcases bv x with e|e <;> simp [e] <;> split <;> decide) y
      rw [← p.push_fiber,if_pos ky,show v y=1 by simp [v,uy,gy]] at pointed
      omega
    · omega
  have e := sum_le h (fun _ => 3) _ perFiber
  rw [sum_const,sum_add,sum_scale,p.push_total,p.push_total] at e
  have maxGraph := sum_le h _ (fun _ => 1) (graph_fiber_upper p u)
  rw [p.push_total,sum_const,Int.mul_one] at maxGraph
  have le : sum n v ≤ sum n g := by
    apply sum_le
    intro x
    rcases C.1 x with d|d <;> rcases graph_binary p u x with f|f <;> simp [v,g,d,f]
  have pos := pow_two_pos_gap h
  have heavy : (2:Int)^h < 2*sum n v := by omega
  obtain ⟨y,hy⟩ := qsum_pos_exists n g (by omega)
  obtain ⟨j,A,setEq⟩ := affine_closed_param n g (graph_closed p u C.2.2)
    ⟨y,(graph_binary p u y).resolve_left (by change g y≠0; omega)⟩
  have eg (x : Pt n) : g x = flatIndicator j n A x := by
    have iff' := (setEq x).trans (flat_indicator_one_iff j n A x).symm
    have b := graph_binary p u x
    change g x=0 ∨ g x=1 at b
    rcases flatIndicator_binary j n A x with z|z <;> omega
  have count := (congrArg (sum n) (funext eg)).trans (flat_size j n A)
  change sum n g ≤ (2:Int)^h at maxGraph
  have jh := power_exponent_le (a:=j) (b:=h) (by omega)
  have eq : j=h := by
    by_cases he : j=h
    · exact he
    · have mono := pow_two_mono_gap (j+1) h (by omega)
      rw [Int.pow_succ] at mono
      omega
  subst j
  exact ⟨A,by change (2:Int)^h < 2*sum n (fun x => u x*g x) at heavy; simpa only [eg] using heavy⟩

end Trades
end


/- Source module GapsToggle. -/
section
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
end


/- Source module GapsFlatRestriction. -/
section
namespace Trades

theorem qplus_assoc (n : Nat) (a b c : Pt n) :
    plus n (plus n a b) c = plus n a (plus n b c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨i,a⟩ := a; obtain ⟨j,b⟩ := b; obtain ⟨k,c⟩ := c
    simp [plus,ih,Bool.xor_assoc]

theorem qdot_ext (n : Nat) (x y : Pt n) (H : ∀ s, dot n s x=dot n s y) : x=y := by
  induction n with
  | zero => cases x; cases y; rfl
  | succ n ih =>
    obtain ⟨b,x⟩ := x; obtain ⟨c,y⟩ := y
    apply Prod.ext
    · have e := H (true,origin n)
      simpa [dot,qdot_origin] using e
    · exact ih x y (fun s => by simpa [dot] using H (false,s))

theorem AffineEmbedding.ternary (A : AffineEmbedding k n) (x y z : Pt k) :
    A.key (plus k (plus k x y) z) = plus n (plus n (A.key x) (A.key y)) (A.key z) := by
  apply qdot_ext
  intro s
  obtain ⟨u,c,e⟩ := A.pullback s
  simp only [qdot_second,e]
  cases c <;> cases dot k u x <;> cases dot k u y <;> cases dot k u z <;> rfl

def AffineEmbedding.trans (B : AffineEmbedding k r) (A : AffineEmbedding r n) : AffineEmbedding k n where
  key x := A.key (B.key x)
  injective x y e := B.injective x y (A.injective _ _ e)
  pullback := by
    intro s
    obtain ⟨u,c,hu⟩ := A.pullback s
    obtain ⟨v,d,hv⟩ := B.pullback u
    exact ⟨v,c ^^ d,fun x => by rw [hu,hv,Bool.xor_assoc]⟩

def bitDiff (n : Nat) (v : Pt n → Int) (a : Pt n) : Pt n → Int :=
  oddTable n (fun x => v x+v (plus n a x))

theorem bitDiff_binary (n : Nat) (v : Pt n → Int) (a x : Pt n) :
    bitDiff n v a x=0 ∨ bitDiff n v a x=1 := by dsimp [bitDiff,oddTable]; omega

theorem bitDiff_even (n h : Nat) (v : Pt n → Int) (a : Pt n) (C : EvenMoments n h v) :
    EvenMoments n (h+1) (bitDiff n v a) :=
  fun s hs => (inc_mod2_gap _ _ _).trans (even_difference_gap _ _ _ a C s hs)

theorem bitDiff_restrict (B : AffineEmbedding k n) (v : Pt n → Int) (a : Pt k) :
    bitDiff k (fun x => v (B.key x)) a =
    fun x => bitDiff n v (plus n (B.key a) (B.key (origin k))) (B.key x) := by
  funext x
  dsimp [bitDiff,oddTable]
  have t := B.ternary a (origin k) x
  rw [qplus_origin] at t
  rw [t]

/-- Vanishing of all iterated differences of order d+1. -/
def DifferenceDegree (n : Nat) : Nat → (Pt n → Int) → Prop
  | 0, v => ∀ x y, v x%2 = v y%2
  | d+1, v => ∀ a, DifferenceDegree n d (bitDiff n v a)

theorem difference_minimum (n d : Nat) (v : Pt n → Int) (B : ∀ x, v x=0 ∨ v x=1)
    (non : ∃ x, v x=1) (deg : DifferenceDegree n d v) : (2:Int)^n ≤ (2:Int)^d * sum n v := by
  induction d generalizing v with
  | zero =>
    obtain ⟨p,hp⟩ := non
    have one (x) : v x=1 := by
      have e := deg x p; rcases B x with e'|e' <;> omega
    rw [funext one,sum_const]
    simp
  | succ d ih =>
    by_cases allOne : ∀ x, v x=1
    · rw [funext allOne,sum_const,Int.mul_one,Int.mul_comm]
      have pos := pow_two_pos_gap (d+1)
      have e := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ (2:Int)^(d+1)) (Int.le_of_lt (pow_two_pos_gap n))
      simpa using e
    · have nz : ∃ x, v x=0 := by
        apply Classical.byContradiction
        intro no
        exact allOne (fun x => (B x).resolve_left (fun e => no ⟨x,e⟩))
      obtain ⟨p,hp⟩ := non; obtain ⟨q,hq⟩ := nz
      let a := plus n q p
      have aq : plus n a q=p := by dsimp [a]; rw [qplus_comm n (plus n q p) q,qplus_invol]
      have dn : bitDiff n v a q=1 := by simp [bitDiff,oddTable,aq,hq,hp]
      have minimum := ih (bitDiff n v a) (bitDiff_binary n v a) ⟨q,dn⟩ (deg a)
      have pt (x) : bitDiff n v a x ≤ v x+v (plus n a x) := by
        dsimp [bitDiff,oddTable]
        rcases B x with e|e <;> rcases B (plus n a x) with f|f <;> omega
      have w := sum_le n _ _ pt
      rw [sum_add,qsum_translate] at w
      have le := Int.mul_le_mul_of_nonneg_left w (Int.le_of_lt (pow_two_pos_gap d))
      rw [Int.mul_add] at le
      rw [Int.pow_succ,Int.mul_right_comm]
      omega

theorem degree_complement_two (n : Nat) (v : Pt n → Int) (H : DifferenceDegree n 2 v) :
    DifferenceDegree n 2 (fun x => 1-v x) := by
  intro a
  have eq : bitDiff n (fun x => 1-v x) a = bitDiff n v a := by
    funext x; dsimp [bitDiff,oddTable]; omega
  rw [eq]
  exact H a

/-- Any affine restriction to a subflat of a supported binary word on an
    (h+2)-flat has degree at most two. This uses only the minimum bound. -/
theorem degree_two_on_subflat (F : AffineEmbedding (h+2) n) (B : AffineEmbedding k n)
    (contained : ∀ x, ∃ q, F.key q=B.key x) (u : Pt n → Int)
    (mom : EvenMoments n h u) (inside : ∀ y, (¬ ∃ q, F.key q=y) → u y=0) :
    DifferenceDegree k 2 (fun x => u (B.key x)) := by
  let direction := fun a : Pt k => plus n (B.key a) (B.key (origin k))
  have stays (a : Pt k) (y : Pt n) (out : ¬ ∃ p, F.key p=y) :
      ¬ ∃ p, F.key p=plus n (direction a) y := by
    intro ⟨p,ep⟩
    obtain ⟨q,eq⟩ := contained a
    obtain ⟨r,er⟩ := contained (origin k)
    apply out
    refine ⟨plus _ (plus _ q r) p,?_⟩
    rw [F.ternary,eq,er,ep]
    exact qplus_invol _ _ _
  have step (v : Pt n → Int) (a : Pt k) (hv : ∀ y, (¬ ∃ q, F.key q=y) → v y=0) :
      ∀ y, (¬ ∃ q, F.key q=y) → bitDiff n v (direction a) y=0 := by
    intro y out
    simp [bitDiff,oddTable,hv y out,hv _ (stays a y out)]
  intro a b x y
  rw [bitDiff_restrict,bitDiff_restrict]
  let v1 := bitDiff n u (direction a)
  let v2 := bitDiff n v1 (direction b)
  let c := plus k x y
  let v3 := bitDiff n v2 (direction c)
  have ev3 := bitDiff_even n (h+2) v2 (direction c) (bitDiff_even n (h+1) v1 (direction b)
    (bitDiff_even n h u (direction a) mom))
  have in3 := step v2 c (step v1 b (step u a inside))
  have zero (p : Pt n) : v3 p=0 := by
    rcases bitDiff_binary n v2 (direction c) p with e|e
    · exact e
    · have mn := binary_code_minimum n (h+3) v3 ⟨bitDiff_binary n v2 _,⟨p,e⟩,ev3⟩
      have up := sum_le n v3 (flatIndicator (h+2) n F) (by
        intro z; by_cases hz : ∃ q, F.key q=z
        · rw [(flat_indicator_one_iff _ _ _ _).mpr hz]
          rcases bitDiff_binary n v2 (direction c) z with ee|ee <;> change v3 z=_ at ee <;> omega
        · have iz : v3 z=0 := in3 z hz
          rw [iz]; rcases flatIndicator_binary _ _ F z with ee|ee <;> omega)
      rw [flat_size] at up
      rw [Int.pow_succ] at mn
      have pos := pow_two_pos_gap (h+2)
      omega
  have atx := zero (B.key x)
  have inv : plus k c x=y := by dsimp [c]; rw [qplus_comm k (plus k x y) x,qplus_invol]
  have loc := congrFun (bitDiff_restrict B v2 c) x
  change bitDiff k (fun x => v2 (B.key x)) c x = v3 (B.key x) at loc
  rw [atx] at loc
  dsimp [bitDiff,oddTable] at loc
  rw [inv] at loc
  change v2 (B.key x)%2=v2 (B.key y)%2
  omega

end Trades
end


/- Source module GapsDenseStep. -/
section
namespace Trades

theorem flat_sum_restrict (r n : Nat) (A : AffineEmbedding r n) (v : Pt n → Int) :
    sum n (fun x => v x*flatIndicator r n A x) = sum r (fun x => v (A.key x)) := by
  rw [← qpush_sum r n A (fun x => v (A.key x))]
  congr 1; funext x
  by_cases hit : ∃ p, A.key p=x
  · obtain ⟨p,rfl⟩ := hit
    rw [qpush_eval,(flat_indicator_one_iff _ _ _ _).mpr ⟨p,rfl⟩,Int.mul_one]
  · rw [qpush_outside _ _ A _ _ hit]
    have z : flatIndicator r n A x=0 := qpush_outside _ _ A _ _ hit
    rw [z,Int.mul_zero]

theorem flat_upper_of_point (n : Nat) (v : Pt n → Int) (B : ∀ x, v x=0 ∨ v x=1)
    (p : Pt n) (z : v p=0) : sum n v < (2:Int)^n := by
  have w := sum_le n (fun x => v x + (if p=x then (1:Int) else 0)) (fun _ => 1) (by
    intro x; by_cases eq : p=x
    · subst x; simp [z]
    · rcases B x with e|e <;> simp [e,eq])
  rw [sum_add,atom_sum,sum_const,Int.mul_one] at w
  omega

/-- A heavier subthreshold toggle of a word dense in an (h+2)-flat
    remains in that same flat. -/
theorem dense_toggle_step : DenseToggleStep := by
  intro n h u A C dense heavier small
  obtain ⟨F,inside,hu⟩ := dense
  let D : Int := 2^h
  let g := fun x => flatIndicator (h+2) n F (A.key x)
  let w := fun x => u (A.key x)
  let M := sum h w
  have wt := toggle_weight n h u A C.1
  rw [flat_sum_restrict] at wt
  change sum n (toggleFlat n h u A) = sum n u+D-2*M at wt
  change 7*D ≤ 4*sum n u at hu
  change _ < 2*D at small
  have low : 3*D < 8*M := by omega
  have high : 2*M<D := by omega
  have gb (x : Pt h) : g x=0 ∨ g x=1 := flatIndicator_binary _ _ F _
  have wb (x : Pt h) : w x=0 ∨ w x=1 := C.1 _
  have closed : AffineClosed h g := by
    intro x y z hx hy hz
    change flatIndicator _ _ F (A.key (plus _ (plus _ x y) z))=1
    rw [A.ternary]
    exact flat_indicator_closed _ _ F _ _ _ hx hy hz
  have le (x : Pt h) : w x ≤ g x := by
    by_cases hit : ∃ p, F.key p=A.key x
    · have e : g x=1 := (flat_indicator_one_iff _ _ F _).mpr hit
      rcases wb x with d|d <;> omega
    · have ew : w x=0 := inside (A.key x) hit
      rcases gb x with d|d <;> omega
  have up := sum_le h _ _ le
  change M≤sum h g at up
  have pos : 0<D := pow_two_pos_gap h
  obtain ⟨y,hy⟩ := qsum_pos_exists h g (by omega)
  obtain ⟨k,B,he⟩ := affine_closed_param h g closed ⟨y,(gb y).resolve_left (by omega)⟩
  have eg (x) : g x=flatIndicator k h B x := by
    have e := (he x).trans (flat_indicator_one_iff _ _ B x).symm
    rcases gb x with q|q <;> rcases flatIndicator_binary _ _ B x with r|r <;> omega
  have cap := (congrArg (sum h) (funext eg)).trans (flat_size k h B)
  have allInside (p : Pt h) : ∃ q, F.key q=A.key p := by
    by_cases hit : ∃ q, F.key q=A.key p
    · exact hit
    · have zp : g p=0 := qpush_outside _ _ F _ _ hit
      have smaller := flat_upper_of_point h g gb p zp
      have kh := power_exponent_le (a:=k) (b:=h) (by omega)
      have dim : k+1=h := by
        by_cases e : k=h
        · subst k; omega
        · by_cases e' : k+1=h
          · exact e'
          · have sz := pow_two_mono_gap (k+2) h (by omega)
            change (2:Int)^(k+2) ≤ D at sz
            simp only [Int.pow_succ] at sz
            omega
      have half : 2*(2:Int)^k=D := by dsimp [D]; rw [← dim,Int.pow_succ,Int.mul_comm]
      let E := B.trans A
      have incl (x : Pt k) : ∃ p, F.key p=E.key x :=
        (flat_indicator_one_iff _ _ F _).mp ((he _).mpr ⟨x,rfl⟩)
      have deg := degree_two_on_subflat F E incl u C.2.2 inside
      have cover (x : Pt h) : w x * flatIndicator k h B x = w x := by
        rw [← eg]; rcases gb x with q|q <;> rcases wb x with v|v <;> have l := le x <;> simp_all
      have eqM := flat_sum_restrict k h B w
      simp only [cover] at eqM
      change M = sum k (fun x => u (E.key x)) at eqM
      let hole := fun x => 1-u (E.key x)
      have bh (x) : hole x=0 ∨ hole x=1 := by dsimp [hole]; rcases C.1 (E.key x) with e|e <;> omega
      have holes : sum k hole = (2:Int)^k-M := by
        change sum k (fun x => 1 + -u (E.key x)) = _
        rw [sum_add,sum_const,Int.mul_one,sum_neg,← eqM]; omega
      have hpos : 0<sum k hole := by omega
      obtain ⟨t,ht⟩ := qsum_pos_exists k hole hpos
      have bd := difference_minimum k 2 hole bh ⟨t,(bh t).resolve_left (by omega)⟩
        (degree_complement_two _ _ deg)
      change (2:Int)^k ≤ 4*sum k hole at bd
      omega
  refine ⟨F,?_,by omega⟩
  intro x out
  have outA : ¬∃ p, A.key p=x := by
    intro ⟨p,ep⟩; rw [← ep] at out; exact out (allInside p)
  have z : flatIndicator h n A x=0 := qpush_outside _ _ A _ _ outA
  simp [toggleFlat,oddTable,inside x out,z]

theorem gaps_conjecture_of_pair_step (p : PairToggleStep) : GapsConjecture :=
  gaps_conjecture_of_toggles p dense_toggle_step

end Trades
end


/- Source module GapsFlatSets. -/
section
namespace Trades
namespace FlatSet

abbrev Region (n : Nat) := Pt n → Prop
noncomputable def ind (P : Region n) (x : Pt n) : Int := @ite Int (P x) (Classical.propDecidable _) 1 0
noncomputable def card (P : Region n) : Int := sum n (ind P)
def meet (P Q : Region n) : Region n := fun x => P x ∧ Q x
def symDiff (P Q : Region n) : Region n := fun x => (P x ∧ ¬Q x) ∨ (Q x ∧ ¬P x)
def shift (a : Pt n) (P : Region n) : Region n := fun x => P (plus n a x)
def closed (P : Region n) := ∀ x y z, P x → P y → P z → P (plus n (plus n x y) z)
def dir (P : Region n) : Region n := fun a => ∀ x, P x ↔ P (plus n a x)
def join (P Q : Region n) (o : Pt n) : Region n := fun x => ∃ a b, P a ∧ Q b ∧ x=plus n (plus n a o) b
def ofFlat (A : AffineEmbedding r n) : Region n := fun x => ∃ p, A.key p=x

theorem ind_true {P : Region n} {x} (h : P x) : ind P x=1 := by simp [ind,h]
theorem ind_false {P : Region n} {x} (h : ¬P x) : ind P x=0 := by simp [ind,h]
theorem binary (P : Region n) (x : Pt n) : ind P x=0 ∨ ind P x=1 := by
  by_cases h : P x <;> simp [ind,h]
theorem ind_iff (P : Region n) (x : Pt n) : ind P x=1 ↔ P x := by
  by_cases h : P x <;> simp [ind,h]
theorem ofFlat_ind (A : AffineEmbedding r n) (x : Pt n) : ind (ofFlat A) x=flatIndicator r n A x := by
  have eq := (ind_iff (ofFlat A) x).trans (flat_indicator_one_iff r n A x).symm
  rcases binary (ofFlat A) x with e|e <;> rcases flatIndicator_binary r n A x with f|f <;> omega
theorem ofFlat_card (A : AffineEmbedding r n) : card (ofFlat A)=(2:Int)^r := by
  unfold card; rw [funext (ofFlat_ind A),flat_size]
theorem ofFlat_closed (A : AffineEmbedding r n) : closed (ofFlat A) := by
  rintro _ _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ ⟨z,rfl⟩
  exact ⟨_,A.ternary x y z⟩
theorem meet_closed {P Q : Region n} (p : closed P) (q : closed Q) : closed (meet P Q) :=
  fun x y z hx hy hz => ⟨p x y z hx.1 hy.1 hz.1,q x y z hx.2 hy.2 hz.2⟩
theorem card_eq {P Q : Region n} (eq : ∀ x, P x ↔ Q x) : card P=card Q := by
  have h : P=Q := funext (fun x => propext (eq x))
  rw [h]
theorem card_le {P Q : Region n} (sub : ∀ x, P x → Q x) : card P≤card Q := by
  apply sum_le; intro x; by_cases h : P x
  · rw [ind_true h,ind_true (sub x h)]; decide
  · rw [ind_false h]; rcases binary Q x with e|e <;> omega
theorem ind_nonneg (P : Region n) (x : Pt n) : 0≤ind P x := by rcases binary P x with e|e <;> omega
theorem card_nonneg (P : Region n) : 0≤card P := qsum_nonneg n _ (ind_nonneg P)
theorem witness_of_pos (P : Region n) (e : 0<card P) : ∃ x, P x := by
  obtain ⟨x,h⟩ := qsum_pos_exists n _ e
  exact ⟨x,(ind_iff P x).mp ((binary P x).resolve_left (by omega))⟩
theorem card_pos {P : Region n} {p : Pt n} (hp : P p) : 0<card P := by
  have h := qsum_point n _ (ind_nonneg P) p
  rw [ind_true hp] at h; exact Int.lt_of_lt_of_le (by decide : (0:Int)<1) h
theorem affine_card {P : Region n} (H : closed P) : card P=0 ∨ ∃ k : Nat, card P=(2:Int)^k := by
  apply affine_closed_size n (ind P) (binary P)
  intro x y z hx hy hz
  exact ind_true (H x y z ((ind_iff P _).mp hx) ((ind_iff P _).mp hy) ((ind_iff P _).mp hz))
theorem param {P : Region n} (cl : closed P) (sz : card P=(2:Int)^k) :
    ∃ A : AffineEmbedding k n, ∀ x, P x ↔ ofFlat A x := by
  have pos := pow_two_pos_gap k
  obtain ⟨p,hp⟩ := witness_of_pos P (by omega)
  have C : AffineClosed n (ind P) := fun x y z hx hy hz => ind_true
    (cl x y z ((ind_iff P _).mp hx) ((ind_iff P _).mp hy) ((ind_iff P _).mp hz))
  obtain ⟨j,A,rep⟩ := affine_closed_param n (ind P) C ⟨p,ind_true hp⟩
  have eq (x) : P x ↔ ofFlat A x := (ind_iff P x).symm.trans (rep x)
  have e := (card_eq eq).trans (ofFlat_card A)
  have jk := power_exponent_le (a:=j) (b:=k) (by omega)
  have kj := power_exponent_le (a:=k) (b:=j) (by omega)
  have : j=k := by omega
  subst j
  exact ⟨A,eq⟩
theorem ind_meet (P Q : Region n) (x : Pt n) : ind (meet P Q) x = ind P x * ind Q x := by
  by_cases p : P x <;> by_cases q : Q x <;> simp [meet,ind,p,q]
theorem ind_xor (P Q : Region n) (x : Pt n) : ind (symDiff P Q) x = (ind P x - ind Q x)%2 := by
  by_cases p : P x <;> by_cases q : Q x <;> simp [symDiff,ind,p,q]
theorem xor_count (P Q : Region n) : card (symDiff P Q) = card P+card Q-2*card (meet P Q) := by
  have pt (x : Pt n) : ind (symDiff P Q) x+2*ind (meet P Q) x=ind P x+ind Q x := by
    by_cases p : P x <;> by_cases q : Q x <;> simp [meet,symDiff,ind,p,q]
  have eq := congrArg (sum n) (funext pt)
  rw [sum_add,sum_scale,sum_add] at eq
  unfold card; omega
theorem card_shift (a : Pt n) (P : Region n) : card (shift a P)=card P := by
  exact qsum_translate n a (ind P)
theorem qplus_shuffle (a b c d : Pt n) : plus n (plus n a b) (plus n c d) = plus n (plus n a c) (plus n b d) := by
  rw [qplus_assoc,qplus_assoc,qplus_comm n b (plus n c d),qplus_assoc,qplus_comm n d b]
theorem qplus_cancel4 (a b c : Pt n) : plus n (plus n a b) (plus n a c)=plus n b c := by
  rw [qplus_shuffle,qplus_self,qplus_comm n (origin n),qplus_origin]
theorem shift_closed (a : Pt n) {P : Region n} (cl : closed P) : closed (shift a P) := by
  intro x y z hx hy hz
  have e := cl (plus n a x) (plus n a y) (plus n a z) hx hy hz
  rw [qplus_cancel4,qplus_comm n (plus n x y) (plus n a z),qplus_assoc,qplus_comm n z (plus n x y)] at e
  exact e
theorem period_of_pair {P : Region n} (cl : closed P) {x y : Pt n} (hx : P x) (hy : P y) :
    dir P (plus n x y) := by
  intro z
  constructor
  · exact cl x y z hx hy
  · intro h; have e := cl x y _ hx hy h; rwa [qplus_invol] at e
theorem translate_to_point {P : Region n} (cl : closed P) {p : Pt n} (hp : P p) :
    ∀ x, dir P x ↔ shift p P x := by
  intro x
  constructor
  · intro e; rw [shift,qplus_comm]; exact (e p).mp hp
  · intro h
    have d := period_of_pair cl hp h
    change dir P (plus n p (plus n p x)) at d
    rwa [qplus_invol] at d
theorem translate_meet_card {P Q : Region n} (cp : closed P) (cq : closed Q)
    {a : Pt n} (p : Pt n) (hp : P p) (hq : Q (plus n a p)) :
    card (meet P (shift a Q)) = card (meet (dir P) (dir Q)) := by
  have eq (x : Pt n) : shift p (meet P (shift a Q)) x ↔ meet (dir P) (dir Q) x := by
    change (P (plus n p x) ∧ Q (plus n a (plus n p x))) ↔ _
    rw [← qplus_assoc]
    exact and_congr (translate_to_point cp hp x).symm (translate_to_point cq hq x).symm
  rw [← card_shift p (meet P (shift a Q)),card_eq eq]
theorem common_card {P Q : Region n} (cp : closed P) (cq : closed Q) {x : Pt n} (xp : P x) (xq : Q x) :
    card (meet P Q)=card (meet (dir P) (dir Q)) := by
  have z : shift (origin n) Q=Q := by funext y; unfold shift; rw [qplus_comm,qplus_origin]
  have h := translate_meet_card cp cq (a:=origin n) x xp (by rw [qplus_comm,qplus_origin]; exact xq)
  rwa [z] at h
theorem meet_comm (P Q : Region n) : card (meet P Q)=card (meet Q P) :=
  card_eq (fun _ => and_comm)
theorem dir_origin (P : Region n) : dir P (origin n) := by
  intro x; rw [qplus_comm,qplus_origin]
theorem dir_add {P : Region n} {a b : Pt n} (ha : dir P a) (hb : dir P b) : dir P (plus n a b) := by
  intro z; rw [qplus_assoc]; exact (hb z).trans (ha _)
theorem dir_meet (P Q : Region n) : ∀ x, meet (dir P) (dir Q) x → dir (meet P Q) x :=
  fun _ h y => and_congr (h.1 y) (h.2 y)
theorem dir_meet_eq {P Q : Region n} (cp : closed P) (cq : closed Q) {o : Pt n} (po : P o) (qo : Q o) (x : Pt n) :
    dir (meet P Q) x ↔ meet (dir P) (dir Q) x := by
  rw [translate_to_point (meet_closed cp cq) (show meet P Q o from ⟨po,qo⟩) x]
  exact and_congr (translate_to_point cp po x).symm (translate_to_point cq qo x).symm
end FlatSet
end Trades
end


/- Source module GapsFlatJoin. -/
section
namespace Trades.FlatSet

theorem sum_over_shifts (P Q : Region n) :
    sum n (fun a => card (meet P (shift a Q))) = card P * card Q := by
  have term (a : Pt n) : card (meet P (shift a Q)) = conv n (ind P) (ind Q) a := by
    unfold card conv
    congr 1; funext x; rw [ind_meet]
    change _ * ind Q (plus n a x)=_
    rw [qplus_comm n a x]
  rw [funext term,qconv_sum]; rfl

theorem join_closed {P Q : Region n} (cp : closed P) (cq : closed Q) (o : Pt n) : closed (join P Q o) := by
  rintro _ _ _ ⟨a,b,pa,qb,rfl⟩ ⟨c,d,pc,qd,rfl⟩ ⟨e,f,pe,qf,rfl⟩
  refine ⟨plus _ (plus _ a c) e,plus _ (plus _ b d) f,cp _ _ _ pa pc pe,cq _ _ _ qb qd qf,?_⟩
  have perm (x y z w : Pt n) : plus n (plus n (plus n x o) y) (plus n (plus n z o) w) =
      plus n (plus n x z) (plus n y w) := by
    rw [qplus_shuffle (plus n x o) y (plus n z o) w,qplus_shuffle x o z o,qplus_self,qplus_origin]
  rw [perm,qplus_shuffle (plus n a c) (plus n b d) (plus n e o) f,qplus_assoc n (plus n a c) e o]

theorem join_contains {P Q : Region n} {o : Pt n} (po : P o) (qo : Q o) :
    (∀ x, P x → join P Q o x) ∧ (∀ x, Q x → join P Q o x) := by
  constructor
  · intro x hx; exact ⟨x,o,hx,qo,by rw [qplus_assoc,qplus_self,qplus_origin]⟩
  · intro x hx; exact ⟨o,x,po,hx,by rw [qplus_self,qplus_comm,qplus_origin]⟩

theorem join_card {P Q : Region n} (cp : closed P) (cq : closed Q) {o : Pt n} (po : P o) (qo : Q o) :
    card (meet P Q)*card (join P Q o)=card P*card Q := by
  let J := join P Q o
  let I := card (meet P Q)
  have term (a : Pt n) : card (meet P (shift a Q)) = I*ind J (plus n o a) := by
    by_cases hit : ∃ p, P p ∧ Q (plus n a p)
    · obtain ⟨p,hp,hq⟩ := hit
      have j : J (plus n o a) := by
        refine ⟨p,plus n a p,hp,hq,?_⟩
        rw [qplus_comm n a p,qplus_cancel4,qplus_comm n o a]
      rw [ind_true j,Int.mul_one]
      exact (translate_meet_card cp cq p hp hq).trans (common_card cp cq po qo).symm
    · have zero (p : Pt n) : ind (meet P (shift a Q)) p=0 := ind_false (fun e => hit ⟨p,e⟩)
      have out : ¬J (plus n o a) := by
        rintro ⟨p,q,hp,hq,eq⟩
        have v := congrArg (plus n o) eq
        rw [qplus_invol,qplus_comm n p o,← qplus_assoc,qplus_invol] at v
        apply hit; refine ⟨p,hp,?_⟩
        rw [v,qplus_comm n (plus n p q) p,qplus_invol]; exact hq
      rw [ind_false out,Int.mul_zero]
      unfold card; rw [funext zero,sum_const,Int.mul_zero]
  have s := sum_over_shifts P Q
  rw [funext term,sum_scale,qsum_translate n o (ind J)] at s
  exact s

theorem intersect_size_bound {P Q F : Region n} (cp : closed P) (cq : closed Q) (cf : closed F)
    (pf : ∀ x, P x → F x) (qf : ∀ x, Q x → F x) {o : Pt n} (po : P o) (qo : Q o) :
    card P*card Q ≤ card (meet P Q)*card F := by
  rw [← join_card cp cq po qo]
  apply Int.mul_le_mul_of_nonneg_left _ (card_nonneg _)
  apply card_le
  rintro _ ⟨a,b,ha,hb,rfl⟩
  exact cf a o b (pf _ ha) (pf _ po) (qf _ hb)

theorem dir_card {P : Region n} (cp : closed P) {p : Pt n} (hp : P p) : card (dir P)=card P :=
  (card_eq (translate_to_point cp hp)).trans (card_shift p P)

theorem subset_of_same_card {P Q : Region n} (sub : ∀ x, P x → Q x) (eq : card P=card Q) :
    ∀ x, Q x → P x := by
  intro x hx
  by_cases h : P x
  · exact h
  · have bound := sum_le n (fun y => ind P y+(if x=y then (1:Int) else 0)) (ind Q) (by
      intro y; by_cases e : x=y
      · subst y; simp [ind_true hx,ind_false h]
      · by_cases py : P y
        · simp [e,ind_true py,ind_true (sub y py)]
        · simp [e,ind_false py,ind_nonneg])
    rw [sum_add,atom_sum] at bound
    change card P+1≤card Q at bound
    omega

/-- For affine subsets, an overlap larger than half forces inclusion. -/
theorem large_overlap {P Q : Region n} (cp : closed P) (cq : closed Q)
    (h : card P < 2*card (meet P Q)) : ∀ x, P x → Q x := by
  have pp := card_nonneg P
  have le := card_le (P:=meet P Q) (Q:=P) (fun _ e => e.1)
  have eq : card (meet P Q)=card P := by
    rcases affine_card cp with z|⟨j,ej⟩
    · omega
    rcases affine_card (meet_closed cp cq) with z|⟨k,ek⟩
    · omega
    have kj := power_exponent_le (a:=k) (b:=j) (by omega)
    by_cases p : k=j
    · rw [ek,ej,p]
    · have o := pow_two_mono_gap (k+1) j (by omega)
      rw [Int.pow_succ] at o
      omega
  intro x hx
  exact (subset_of_same_card (P:=meet P Q) (Q:=P) (fun _ e => e.1) eq x hx).2

end Trades.FlatSet
end


/- Source module GapsFlatTranslate. -/
section
namespace Trades.FlatSet

theorem dir_of_sub {P Q : Region n} (_cp : closed P) (cq : closed Q) (sub : ∀ x, P x → Q x)
    {p : Pt n} (hp : P p) {a : Pt n} (ha : dir P a) : dir Q a :=
  (period_of_pair cq (sub p hp) (sub (plus n a p) ((ha p).mp hp))) |> fun e => by
    rw [qplus_comm n a p,qplus_invol] at e; exact e

theorem coset_inclusion {P Q : Region n} (cp : closed P) {o : Pt n} (p : P o) (q : Q o)
    (sub : ∀ a, dir P a → dir Q a) {x : Pt n} (px : P x) : Q x := by
  have d := sub _ (period_of_pair cp p px)
  have y := (d o).mp q
  rwa [qplus_comm n (plus n o x) o,qplus_invol] at y

theorem coset_card_le {P Q : Region n} (cp : closed P) (cq : closed Q) (p : P a) (q : Q b)
    (sub : ∀ a, dir P a → dir Q a) : card P≤card Q := by
  rw [← dir_card cp p,← dir_card cq q]
  exact card_le sub

def sheets (P : Region n) (a : Pt n) : Region n := fun x => P x ∨ shift a P x
theorem disjoint_shift {P : Region n} (cp : closed P) {a : Pt n} (outside : ¬dir P a) {x : Pt n} (px : P x) :
    ¬shift a P x := by
  intro h
  have d := period_of_pair cp px h
  change dir P (plus n x (plus n a x)) at d
  rw [qplus_comm n a x,qplus_invol] at d
  exact outside d

private theorem shift3 {a x y z : Pt n} (i j k : Bool) :
    let t (b : Bool) (v : Pt n) := if b then plus n a v else v
    plus n (plus n (t i x) (t j y)) (t k z) = t (i ^^ j ^^ k) (plus n (plus n x y) z) := by
  induction n with
  | zero => cases i <;> cases j <;> cases k <;> rfl
  | succ n ih =>
    obtain ⟨b,a⟩ := a; obtain ⟨c,x⟩ := x; obtain ⟨d,y⟩ := y; obtain ⟨e,z⟩ := z
    have tail := @ih a x y z
    cases i <;> cases j <;> cases k <;> simp [plus] at tail ⊢
    all_goals cases b <;> cases c <;> cases d <;> cases e <;> simp [tail]

theorem sheets_closed {P : Region n} (cp : closed P) (a : Pt n) : closed (sheets P a) := by
  let t (b : Bool) (x : Pt n) := if b then plus n a x else x
  have repr (x) (px : sheets P a x) : ∃ (b : Bool) (y : Pt n), P y ∧ t b y=x := by
    rcases px with h|h
    · exact ⟨false,x,h,rfl⟩
    · exact ⟨true,plus n a x,h,qplus_invol _ _ _⟩
  intro x y z hx hy hz
  obtain ⟨i,x,px,rfl⟩ := repr x hx
  obtain ⟨j,y,py,rfl⟩ := repr y hy
  obtain ⟨k,z,pz,rfl⟩ := repr z hz
  have eq := shift3 (a:=a) (x:=x) (y:=y) (z:=z) i j k
  change plus n (plus n (t i x) (t j y)) (t k z) = t (i ^^ j ^^ k) (plus n (plus n x y) z) at eq
  rw [eq]
  have p := cp x y z px py pz
  cases (i ^^ j ^^ k)
  · exact Or.inl p
  · right; change P (plus n a (plus n a _)); rwa [qplus_invol]

theorem sheets_sum {P : Region n} (cp : closed P) {a : Pt n} (out : ¬dir P a) :
    card (sheets P a)=2*card P := by
  have e (x) : ind (sheets P a) x = ind P x+ind (shift a P) x := by
    by_cases p : P x
    · have q := disjoint_shift cp out p; simp [ind,sheets,p,q]
    · by_cases q : shift a P x <;> simp [ind,sheets,p,q]
  have s := congrArg (sum n) (funext e)
  rw [sum_add] at s
  change card (sheets P a)=card P+card (shift a P) at s
  rw [card_shift] at s; omega

theorem sheets_inter {P Q : Region n} (cp : closed P) {a : Pt n} (out : ¬dir P a) (per : dir Q a) :
    card (meet Q (sheets P a))=2*card (meet Q P) := by
  have eq (x) : meet Q (sheets P a) x ↔ sheets (meet Q P) a x := by
    change (Q x ∧ (P x ∨ P (plus n a x))) ↔ (Q x ∧ P x) ∨ (Q (plus n a x) ∧ P (plus n a x))
    rw [← per x,and_or_left]
  have pt (x) : ind (sheets (meet Q P) a) x = ind (meet Q P) x+ind (shift a (meet Q P)) x := by
    by_cases h : meet Q P x
    · have d : ¬shift a (meet Q P) x := fun e => disjoint_shift cp out h.2 e.2
      simp [ind,sheets,h,d]
    · by_cases d : shift a (meet Q P) x <;> simp [ind,sheets,h,d]
  have s := congrArg (sum n) (funext pt)
  rw [sum_add] at s
  change card (sheets (meet Q P) a)=card (meet Q P)+card (shift a (meet Q P)) at s
  rw [card_eq eq, s,card_shift]; omega

end Trades.FlatSet
end


/- Source module GapsTriple. -/
section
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
end


/- Source module GapsTripleQuarter. -/
section
namespace Trades.FlatSet

/-- Two quarter intersections meet at A. If the triple crosses the span
    of A and B, exchange two parallel half-flats to obtain a pair. -/
theorem triple_quarters (A B C : Region n) (a : FlatOfSize h A) (b : FlatOfSize h B) (c : FlatOfSize h C)
    (ab : 4*card (meet A B)=(2:Int)^h) (ac : 4*card (meet A C)=(2:Int)^h)
    (bc : 4*card (meet B C)≤(2:Int)^h)
    (big : 3*(2:Int)^h < 2*card (symDiff (symDiff A B) C))
    (small : card (symDiff (symDiff A B) C)<2*(2:Int)^h) : Result h (symDiff (symDiff A B) C) := by
  let D : Int := 2^h
  let J := meet A B
  let V := symDiff A B
  let S := symDiff V C
  let T := card (meet B C)
  let Z := card (meet J C)
  have pos : 0<D := pow_two_pos_gap h
  have eq := triple_weight A B C
  rw [a.size,b.size,c.size] at eq
  change card S = D+D+D-2*(card J+card (meet A C)+T)+4*Z at eq
  change 4*card J=D at ab
  change 4*card (meet A C)=D at ac
  change 4*T≤D at bc
  change 3*D<2*card S at big
  change card S<2*D at small
  have znn : 0≤Z := card_nonneg _
  have tpos : 2*Z<T := by omega
  have denseSize : 7*D≤4*card S := by
    by_cases ts : 4*T<D
    · have ds := dyadic_refine (meet_closed b.affine c.affine) 2 h ts
      change 2*(4*T)≤D at ds; omega
    · have nz : 0<Z := by omega
      have ds := quarter_cross_lower a b c ab ac nz
      change D≤16*Z at ds; omega
  obtain ⟨o,oj⟩ := witness_of_pos J (by omega)
  let F := join A B o
  have ff : FlatOfSize (h+2) F := quarter_join a b ab oj.1 oj.2
  have incF := join_contains (P:=A) (Q:=B) oj.1 oj.2
  have vf (x) : V x → F x := by rintro (l|r); exact incF.1 x l.1; exact incF.2 x r.1
  by_cases cIn : ∀ x, C x → F x
  · right
    refine ⟨F,ff,?_,denseSize⟩
    rintro x (v|c)
    · exact vf x v.1
    · exact cIn x c.1
  let H := meet C F
  have ch : closed H := meet_closed c.affine ff.affine
  let M := card (meet V C)
  have vsize := xor_count A B
  rw [a.size,b.size] at vsize
  change card V = D+D-2*card J at vsize
  have ssize := xor_count V C
  rw [c.size] at ssize
  change card S=card V+D-2*M at ssize
  have mlo : D<4*M := by omega
  have mhi : 2*M<D := by omega
  have mle : M≤card H := card_le (fun x (hx : meet V C x) => (show H x from ⟨hx.2,vf x hx.1⟩))
  have hsmall : card H<D := by
    have sub : ∀ x, H x → C x := fun _ e => e.1
    have le := card_le sub
    rw [c.size] at le
    by_cases equal : card H=D
    · have same := subset_of_same_card sub (equal.trans c.size.symm)
      exact False.elim (cIn (fun x hx => (same x hx).2))
    · omega
  have hhalf : 2*card H=D := by
    have bound := dyadic_refine ch 0 h (by simpa [D] using hsmall)
    change 2*(1*card H)≤D at bound
    by_cases eqh : 2*card H=D
    · exact eqh
    · have cut := dyadic_refine ch 1 h (by change 2*card H<D; omega)
      change 2*(2*card H)≤D at cut
      omega
  have jc : closed J := meet_closed a.affine b.affine
  have jb (x) : J x → B x := fun hx => hx.2
  have ja (x) : J x → A x := fun hx => hx.1
  have outsidePeriod : ∃ s, dir J s ∧ ¬dir C s := by
    apply Classical.byContradiction
    intro no
    have dc (s) (ds : dir J s) : dir C s := Classical.byContradiction (fun ne => no ⟨s,ds,ne⟩)
    obtain ⟨v,bcv⟩ := witness_of_pos (meet B C) (by change 0<T; omega)
    have sub (s) (ds : dir J s) : dir (meet B C) s :=
      dir_meet B C s ⟨dir_of_sub jc b.affine jb oj ds,dc s ds⟩
    have bound := coset_card_le jc (meet_closed b.affine c.affine) oj bcv sub
    change card J≤T at bound
    have zpos : 0<Z := by omega
    obtain ⟨v,jcv⟩ := witness_of_pos (meet J C) zpos
    have allC {x} (hx : J x) : C x := coset_inclusion jc jcv.1 jcv.2 dc hx
    have le : card J≤Z := card_le (fun x (hx : J x) => (show meet J C x from ⟨hx,allC hx⟩))
    omega
  obtain ⟨s,period,notC⟩ := outsidePeriod
  have pA := dir_of_sub jc a.affine ja oj period
  have pB := dir_of_sub jc b.affine jb oj period
  have pV : dir V s := by
    intro x; change ((_ ∧ ¬_) ∨ (_ ∧ ¬_)) ↔ ((_ ∧ ¬_) ∨ (_ ∧ ¬_))
    rw [← pA x,← pB x]
  have notH : ¬dir H s := by
    intro ph
    obtain ⟨y,hy⟩ := witness_of_pos H (by omega)
    exact notC (dir_of_sub ch c.affine (fun _ (e : H _) => e.1) hy ph)
  let K := sheets H s
  have ksize := sheets_sum ch notH
  change card K=2*card H at ksize
  have kflat : FlatOfSize h K := ⟨sheets_closed ch s,by omega⟩
  have ck : card (meet C K)=card H := by
    apply card_eq; intro x
    constructor
    · rintro ⟨cx,hx|sh⟩
      · exact hx
      · exact False.elim (disjoint_shift c.affine notC cx sh.1)
    · intro hx; exact ⟨hx.1,Or.inl hx⟩
  have ckFlat := xor_half_flat c kflat (by rw [ck]; exact hhalf)
  have vk := sheets_inter ch notH pV
  change card (meet V K)=2*card (meet V H) at vk
  have vh : card (meet V H)=M := by
    apply card_eq; intro x
    exact ⟨fun e => ⟨e.1,e.2.1⟩,fun e => ⟨e.1,e.2,vf _ e.1⟩⟩
  rw [vh] at vk
  have vkw := xor_count V K
  rw [vk,kflat.size] at vkw
  change card (symDiff V K) = card V+D-2*(2*M) at vkw
  have vkFlat := small_region (xor_even (xor_even (flat_even a) (flat_even b)) (flat_even kflat))
    (by omega : 0<card (symDiff V K)) (by change 2*card (symDiff V K)<3*D; omega)
  left
  refine ⟨symDiff V K,symDiff C K,vkFlat,ckFlat,?_⟩
  intro x
  change symDiff V C x ↔ _
  by_cases v : V x <;> by_cases c : C x <;> by_cases k : K x <;> simp [symDiff,v,c,k]

end Trades.FlatSet
end


/- Source module GapsThreeFlats. -/
section
namespace Trades.FlatSet

theorem triple_switch (A B C : Region n) : symDiff (symDiff A B) C=symDiff (symDiff B A) C := by
  funext x; apply propext
  by_cases a : A x <;> by_cases b : B x <;> by_cases c : C x <;> simp [symDiff,a,b,c]

theorem triple_rotate (A B C : Region n) : symDiff (symDiff A B) C=symDiff (symDiff B C) A := by
  funext x; apply propext
  by_cases a : A x <;> by_cases b : B x <;> by_cases c : C x <;> simp [symDiff,a,b,c]

theorem large_pair_result {A B C : Region n} (a : FlatOfSize h A) (b : FlatOfSize h B) (c : FlatOfSize h C)
    (big : 3*(2:Int)^h<2*card (symDiff (symDiff A B) C))
    (large : (2:Int)^h≤2*card (meet A B)) : Result h (symDiff (symDiff A B) C) := by
  by_cases eq : 2*card (meet A B)=(2:Int)^h
  · exact Or.inl ⟨symDiff A B,C,xor_half_flat a b eq,c,fun _ => Iff.rfl⟩
  · have ab := large_overlap a.affine b.affine (by rw [a.size]; omega)
    have ba := large_overlap b.affine a.affine (by rw [b.size,meet_comm B A]; omega)
    have e (x) : symDiff (symDiff A B) C x ↔ C x := by
      have same : A x ↔ B x := ⟨ab x,ba x⟩
      simp [symDiff,same]
    rw [card_eq e,c.size] at big
    have pos := pow_two_pos_gap h
    omega

theorem triple_result (A B C : Region n) (a : FlatOfSize h A) (b : FlatOfSize h B) (c : FlatOfSize h C)
    (big : 3*(2:Int)^h<2*card (symDiff (symDiff A B) C))
    (small : card (symDiff (symDiff A B) C)<2*(2:Int)^h) : Result h (symDiff (symDiff A B) C) := by
  let D : Int := 2^h
  let X := card (meet A B)
  let Y := card (meet A C)
  let Z := card (meet B C)
  let S := symDiff (symDiff A B) C
  have xy : S=symDiff (symDiff A C) B := (triple_switch A B C).trans (triple_rotate B A C)
  have yz : S=symDiff (symDiff B C) A := triple_rotate A B C
  have yx : S=symDiff (symDiff B A) C := triple_switch A B C
  have zy : S=symDiff (symDiff C A) B := xy.trans (triple_switch A C B)
  change 3*D<2*card S at big; change card S<2*D at small; change Result h S
  by_cases lx : D≤2*X
  · exact large_pair_result a b c big lx
  by_cases ly : D≤2*Y
  · rw [xy] at big ⊢; exact large_pair_result a c b big ly
  by_cases lz : D≤2*Z
  · rw [yz] at big ⊢; exact large_pair_result b c a big lz
  have dx : 4*X≤D := by have e := dyadic_refine (meet_closed a.affine b.affine) 1 h (by change 2*X<D; omega); change 2*(2*X)≤D at e; omega
  have dy : 4*Y≤D := by have e := dyadic_refine (meet_closed a.affine c.affine) 1 h (by change 2*Y<D; omega); change 2*(2*Y)≤D at e; omega
  have dz : 4*Z≤D := by have e := dyadic_refine (meet_closed b.affine c.affine) 1 h (by change 2*Z<D; omega); change 2*(2*Z)≤D at e; omega
  have px : 4*X=D ∨ 8*X≤D := by
    by_cases e : 4*X=D
    · exact Or.inl e
    · have l := dyadic_refine (meet_closed a.affine b.affine) 2 h (by change 4*X<D; omega)
      change 2*(4*X)≤D at l; omega
  have py : 4*Y=D ∨ 8*Y≤D := by
    by_cases e : 4*Y=D
    · exact Or.inl e
    · have l := dyadic_refine (meet_closed a.affine c.affine) 2 h (by change 4*Y<D; omega)
      change 2*(4*Y)≤D at l; omega
  have pz : 4*Z=D ∨ 8*Z≤D := by
    by_cases e : 4*Z=D
    · exact Or.inl e
    · have l := dyadic_refine (meet_closed b.affine c.affine) 2 h (by change 4*Z<D; omega)
      change 2*(4*Z)≤D at l; omega
  have wt := triple_weight A B C
  rw [a.size,b.size,c.size] at wt
  change card S=D+D+D-2*(X+Y+Z)+4*card (meet (meet A B) C) at wt
  have non := card_nonneg (meet (meet A B) C)
  have two : (4*X=D ∧ 4*Y=D) ∨ (4*X=D ∧ 4*Z=D) ∨ (4*Y=D ∧ 4*Z=D) := by omega
  rcases two with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · exact triple_quarters A B C a b c p q dz big small
  · rw [yx] at big small ⊢
    exact triple_quarters B A C b a c (by rw [meet_comm B A]; exact p) q dy big small
  · rw [zy] at big small ⊢
    exact triple_quarters C A B c a b (by rw [meet_comm C A]; exact p) (by rw [meet_comm C B]; exact q) dx big small

theorem pair_toggle_step : PairToggleStep := by
  intro n h u G code pair heavier small
  let v := toggleFlat n h u G
  by_cases light : 2*sum n u<3*(2:Int)^h
  · have w := binary_first_gap n h u code light
    obtain ⟨P,p⟩ := binary_minimum_flat n h u code w
    left; refine ⟨P,G,fun x => ?_⟩
    change (u x+flatIndicator h n G x)%2=_
    rw [p]; omega
  obtain ⟨P,Q,pair⟩ := pair
  let A := ofFlat P
  let B := ofFlat Q
  let C := ofFlat G
  let S := symDiff (symDiff A B) C
  have eu (x) : u x=ind (symDiff A B) x := by
    rw [pair,ind_xor,ofFlat_ind,ofFlat_ind]
  have ev (x) : v x=ind S x := by
    change (u x+flatIndicator h n G x)%2=ind (symDiff (symDiff A B) C) x
    rw [ind_xor,eu,ofFlat_ind]; omega
  have wv : sum n v=card S := congrArg (sum n) (funext ev)
  change sum n u<sum n v at heavier
  change sum n v<_ at small
  have res : Result h S := triple_result A B C (standard_flat P) (standard_flat Q) (standard_flat G) (by change 3*(2:Int)^h < 2*card S; omega) (by change card S < 2*(2:Int)^h; omega)
  rcases res with ⟨X,Y,fx,fy,rep⟩|⟨F,f,sub,floor⟩
  · obtain ⟨X',ex⟩ := param fx.affine fx.size
    obtain ⟨Y',ey⟩ := param fy.affine fy.size
    have eX : X=ofFlat X' := funext (fun x => propext (ex x))
    have eY : Y=ofFlat Y' := funext (fun x => propext (ey x))
    have es : S=symDiff X Y := funext (fun x => propext (rep x))
    left; refine ⟨X',Y',fun x => ?_⟩
    change v x=_
    rw [ev,es,eX,eY,ind_xor,ofFlat_ind,ofFlat_ind]
  · obtain ⟨F',ef⟩ := param f.affine f.size
    right; refine ⟨F',?_,by change _≤4*sum n v; omega⟩
    intro x out
    have outside : ¬ S x := fun sx => out ((ef x).mp (sub x sx))
    change v x=0; rw [ev,ind_false outside]

end Trades.FlatSet
end


/- Source module GapsUniform. -/
section
namespace Trades

/-- Replace each point by a pair, using exactly one member of each pair. -/
def uniformize : (n : Nat) → (Pt n → Int) → Pt (pairDim n) → Int
  | 0, f, _ => f ()
  | n+1, f, (false,true,x) => uniformize n (fun y => f (false,y)) x
  | n+1, f, (true,false,x) => uniformize n (fun y => f (true,y)) x
  | _+1, _, _ => 0

theorem uniformize_order (n : Nat) (f : Pt n → Int) (x : Pt (pairDim n))
    (hx : uniformize n f x ≠ 0) : order (pairDim n) x = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,b,x⟩ := x
    cases a <;> cases b <;> simp [uniformize] at hx
    all_goals simp [pairDim,order,ih _ x hx,Nat.add_comm]

theorem uniformize_volume (n : Nat) (f : Pt n → Int) :
    volume (pairDim n) (uniformize n f) = volume n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (sum _ (fun _ => posPart 0) + volume _ (uniformize n (fun y => f (false,y)))) +
      (volume _ (uniformize n (fun y => f (true,y))) + sum _ (fun _ => posPart 0)) = _
    rw [ih,ih]
    simp [posPart,sum_const,volume,sum]

theorem uniformize_add (n : Nat) (f g : Pt n → Int) (x : Pt (pairDim n)) :
    uniformize n (fun y => f y+g y) x = uniformize n f x + uniformize n g x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,b,x⟩ := x
    cases a <;> cases b <;> simp [uniformize,ih]

theorem uniformize_trade (n h : Nat) (f : Pt n → Int) (T : Trade n h f) :
    Trade (pairDim n) h (uniformize n f) := by
  induction n generalizing h with
  | zero => exact T
  | succ n ih =>
    let l := fun y : Pt n => f (false,y)
    let r := fun y : Pt n => f (true,y)
    have both : Trade n h (fun y => l y+r y) := by
      intro s hs
      rw [inc_add]
      exact T (false,s) (by simpa [order] using hs)
    intro ⟨a,b,s⟩ hs
    cases a <;> cases b
    · have e := ih h _ both s (by simpa [pairDim,order] using hs)
      rw [show uniformize n (fun y => l y+r y) = (fun x => uniformize n l x + uniformize n r x) from funext (uniformize_add n l r),inc_add] at e
      simpa [pairDim,inc,uniformize,inc_zero_gap,l,r] using e
    all_goals cases h with
    | zero => omega
    | succ h =>
      have right : Trade n h r := fun s hs => T (true,s) (by simp [order]; omega)
      have left : Trade n h l := by
        intro s hs
        have e := both s (by omega)
        rw [inc_add] at e
        have er := right s hs
        omega
      first
      | simpa [pairDim,inc,uniformize,inc_zero_gap,l,r] using
          (ih h l left s (by simp [pairDim,order] at hs; omega))
      | simpa [pairDim,inc,uniformize,inc_zero_gap,l,r] using
          (ih h r right s (by simp [pairDim,order] at hs; omega))
      | exact inc_zero_gap _ _

/-- All nonzero blocks have a common size. The carrier and block size vary. -/
def UniformAttainable (t : Nat) (m : Int) : Prop :=
  ∃ (n k : Nat) (f : Pt n → Int), Trade n (t+1) f ∧
    (∀ x, f x ≠ 0 → order n x = k) ∧
    0 < mass n f ∧ mass n f < 2*(2:Int)^(t+1) ∧ volume n f = m

theorem uniform_attainable_iff (t : Nat) (m : Int) :
    UniformAttainable t m ↔ Attainable t m := by
  constructor
  · intro ⟨n,_,f,T,_,lo,hi,e⟩
    exact ⟨n,f,T,lo,hi,e⟩
  · intro ⟨n,f,T,lo,hi,e⟩
    have Tu := uniformize_trade n (t+1) f T
    have v := uniformize_volume n f
    have orig := mass_twice_volume n t f T
    have newMass := mass_twice_volume (pairDim n) t _ Tu
    exact ⟨pairDim n,n,uniformize n f,Tu,uniformize_order n f,by omega,by omega,v.trans e⟩

end Trades
end


/- Source module GapsClassical. -/
section
namespace Trades

/-- Sum of the values at the one-element extensions of a test subset. -/
def extensionSum : (n : Nat) → (Pt n → Int) → Pt n → Int
  | 0, _, _ => 0
  | n+1, F, (false,s) => F (true,s) + extensionSum n (fun x => F (false,x)) s
  | n+1, F, (true,s) => extensionSum n (fun x => F (true,x)) s

private theorem extension_add (n : Nat) (f g : Pt n → Int) (s : Pt n) :
    extensionSum n (fun x => f x+g x) s=extensionSum n f s+extensionSum n g s := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨b,s⟩ := s; cases b <;> simp [extensionSum,ih] <;> omega

private theorem extension_zero (n : Nat) (F : Pt n → Int) (s : Pt n)
    (H : ∀ x, order n x=order n s+1 → F x=0) : extensionSum n F s=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,s⟩ := s; cases b
    · change F (true,s) + extensionSum n (fun x => F (false,x)) s=0
      rw [H (true,s) (by simp [order,Nat.add_comm]),ih _ s (fun x e => H (false,x) (by simpa [order] using e))]
      decide
    · exact ih _ s (fun x e => H (true,x) (by simp [order]; omega))

/-- Each k-block containing s is counted k−|s| times. -/
theorem uniform_extension_count (n : Nat) (k : Int) (f : Pt n → Int)
    (U : ∀ x, f x≠0 → (order n x : Int)=k) (s : Pt n) :
    extensionSum n (inc n f) s=(k-(order n s : Int))*inc n f s := by
  induction n generalizing k with
  | zero =>
    cases s
    change 0=(k-0)*f ()
    by_cases e : f ()=0
    · simp [e]
    · have h : (0:Int)=k := U () e; simp [← h]
  | succ n ih =>
    let l := fun x : Pt n => f (false,x)
    let r := fun x : Pt n => f (true,x)
    have wl (x : Pt n) (hx : l x≠0) : (order n x : Int)=k := by simpa [order] using U (false,x) hx
    have wr (x : Pt n) (hx : r x≠0) : (order n x : Int)=k-1 := by
      have e := U (true,x) hx; simp [order] at e; omega
    obtain ⟨b,s⟩ := s
    have L := ih k l wl s
    have R := ih (k-1) r wr s
    cases b
    · change inc n r s+extensionSum n (fun x => inc n l x+inc n r x) s = _
      rw [extension_add,L,R]
      change _=(k-(order (n+1) (false,s):Int))*(inc n l s + inc n r s)
      simp only [order,Bool.false_eq_true,if_false,Nat.zero_add,Int.mul_add,Int.sub_mul,Int.one_mul]
      omega
    · change extensionSum n (inc n r) s=(k-(order (n+1) (true,s):Int))*inc n r s
      rw [R]; congr 1; simp [order]; omega

/-- For uniform blocks of size at least t, tests of exactly t elements imply
    every test of smaller order, by downward double-counting over the integers. -/
theorem exact_uniform_trade_iff (n k t : Nat) (f : Pt n → Int) (tk : t≤k)
    (U : ∀ x, f x≠0 → order n x=k) :
    (∀ s, order n s=t → inc n f s=0) ↔ Trade n (t+1) f := by
  constructor
  · intro H
    have down (d : Nat) : ∀ s, order n s+d=t → inc n f s=0 := by
      induction d with
      | zero => exact H
      | succ d ih =>
        intro s eq
        have count := uniform_extension_count n (k:Int) f (fun x hx => by rw [U x hx]) s
        have zero := extension_zero n (inc n f) s (fun x hx => ih x (by omega))
        rw [zero] at count
        have nz : (k:Int)-(order n s : Int) ≠ 0 := by omega
        exact (Int.mul_eq_zero.mp count.symm).resolve_left nz
    intro s hs
    exact down (t-order n s) s (by omega)
  · intro T s hs; exact T s (by omega)

def ClassicalUniformVolume (t : Nat) (m : Int) : Prop :=
  ∃ (n k : Nat) (f : Pt n → Int), t≤k ∧ (∀ x, f x≠0 → order n x=k) ∧
    (∀ s, order n s=t → inc n f s=0) ∧ volume n f=m

/-- Compares the classical exact-t tests with the original windowed target. -/
theorem classical_uniform_iff (t : Nat) (m : Int) :
    (0<m ∧ m<(2:Int)^(t+1) ∧ ClassicalUniformVolume t m) ↔ Attainable t m := by
  constructor
  · intro ⟨lo,hi,n,k,f,tk,U,T,e⟩
    have tr := (exact_uniform_trade_iff n k t f tk U).mp T
    have massEq := mass_twice_volume n t f tr
    exact ⟨n,f,tr,by omega,by omega,e⟩
  · intro ⟨n,f,T,lo,hi,e⟩
    have massEq := mass_twice_volume n t f T
    have odd := trade_odd n (t+1) f T (nonzero_of_mass n f lo) hi
    have code := odd_binary_code n (t+1) f (trade_divisible n (t+1) f T) odd
    have mn := binary_code_minimum n (t+1) _ code
    have bd := sum_le n (oddTable n f) (fun _ => 1) (by intro x; change f x%2≤1; omega)
    rw [sum_const,Int.mul_one] at bd
    have dim := power_exponent_le (a:=t+1) (b:=n) (Int.le_trans mn bd)
    have tu := uniformize_trade n (t+1) f T
    exact ⟨by omega,by omega,pairDim n,n,uniformize n f,by omega,uniformize_order n f,
      fun s hs => tu s (by omega),(uniformize_volume n f).trans e⟩
end Trades
end


/- Source module GapsComplete. -/
section
namespace Trades

/-- The geometric low-weight dichotomy for every binary parity-moment code. -/
theorem low_weight_geometry : LowWeightGeometry :=
  geometry_of_toggle_steps FlatSet.pair_toggle_step dense_toggle_step

/-- The repeated-block gaps conjecture, for every strength and finite carrier. -/
theorem gaps_conjecture : GapsConjecture :=
  gaps_conjecture_of_geometry low_weight_geometry

theorem uniform_gaps_conjecture (t : Nat) (m : Int) :
    UniformAttainable t m ↔ ∃ j : Nat, j≤t ∧ m=(2:Int)^(t+1)-(2:Int)^j :=
  (uniform_attainable_iff t m).trans (gaps_conjecture t m)

/-- The classical formulation uses only t-subset incidence tests on k-blocks. -/
theorem classical_uniform_gaps (t : Nat) (m : Int) :
    (0<m ∧ m<(2:Int)^(t+1) ∧ ClassicalUniformVolume t m) ↔
      ∃ j : Nat, j≤t ∧ m=(2:Int)^(t+1)-(2:Int)^j :=
  (classical_uniform_iff t m).trans (gaps_conjecture t m)

end Trades
end

#check (Trades.gaps_conjecture : Trades.GapsConjecture)
#print axioms Trades.gaps_conjecture
#print axioms Trades.classical_uniform_gaps
