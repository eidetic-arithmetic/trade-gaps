import GapsWitness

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
