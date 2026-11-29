import GapsAffine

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
