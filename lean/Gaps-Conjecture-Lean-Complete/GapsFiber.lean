import GapsBinaryGap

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
