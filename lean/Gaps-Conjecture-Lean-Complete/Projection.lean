import Examples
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
