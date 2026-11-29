import Moments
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
