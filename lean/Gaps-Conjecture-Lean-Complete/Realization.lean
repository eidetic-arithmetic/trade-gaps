import Examples
namespace Trades

private theorem inc_zero (n) (s : Pt n) : inc n (fun _ => 0) s = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => obtain ⟨b,s⟩ := s; cases b <;> simp [inc,ih]

private theorem pure_trade (n) (f : Pt n → Int) (c : Int) (rep : ∀ x, flip n f x=c) : Trade n n f := by
  induction n generalizing c with
  | zero => intro u hu; simp [order] at hu
  | succ n ih =>
    have cancel : (fun x : Pt n => f (false,x)+f (true,x)) = fun _ => 0 := by
      funext x; have e := rep (false,x); have d := rep (true,x)
      cases p : parity n x <;> simp_all [flip,parity,negIf] <;> omega
    have right (x : Pt n) : flip n (fun y => f (true,y)) x = -c := by
      have e := rep (true,x); cases p : parity n x <;> simp_all [flip,parity,negIf] <;> omega
    intro ⟨b,u⟩ hu; cases b
    · change inc n _ u + inc n _ u = 0
      rw [← inc_add,cancel,inc_zero]
    · apply ih _ _ right; simp [order] at hu; omega

private theorem lin_neg (n) (w : Weights n) (x : Pt n) :
    linear n (negateWeights n w) x = -linear n w x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w; obtain ⟨b,x⟩ := x; cases b <;> simp [negateWeights,linear,ih,negIf] <;> omega

theorem normal_converse (n) (f : Pt n → Int) (c : Int) (w : Weights n)
    (rep : ∀ x, 2*flip n f x=c+linear n w x) : Trade n (n-1) f := by
  induction n generalizing c with
  | zero => intro _ h; simp [order] at h
  | succ n ih =>
    obtain ⟨v,w⟩ := w
    have marg (x : Pt n) : flip n (fun y => f (false,y)+f (true,y)) x=v := by
      have e := rep (false,x); have d := rep (true,x)
      cases p : parity n x <;> simp_all [flip,parity,linear,negIf] <;> omega
    have right (x : Pt n) :
        2*flip n (fun y => f (true,y)) x = (v-c)+linear n (negateWeights n w) x := by
      have d := rep (true,x)
      rw [lin_neg]; cases p : parity n x <;> simp_all [flip,parity,linear,negIf] <;> omega
    intro ⟨b,u⟩ hu; cases b
    · change inc n _ u + inc n _ u = 0
      rw [← inc_add]; apply pure_trade n _ v marg
      simpa [order] using hu
    · apply ih _ _ _ right; simp [order] at hu; omega

theorem all_even (n) (w : Weights n) (x : Pt n) :
    linear n w x % 2 = (coeffs n w).sum % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,w⟩ := w; obtain ⟨b,x⟩ := x
    have := ih w x; cases b <;> simp [linear,negIf,coeffs] <;> omega

theorem realization (n) (w : Weights n) (c : Int) (even : (c+(coeffs n w).sum)%2=0) :
    Trade n (n-1) (fromForm n w c) := by
  apply normal_converse _ _ c w
  intro x
  have := all_even n w x
  cases h : parity n x <;> simp [flip,fromForm,negIf,h] <;> omega
end Trades
