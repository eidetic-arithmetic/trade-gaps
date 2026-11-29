import Coordinate
import Window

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
