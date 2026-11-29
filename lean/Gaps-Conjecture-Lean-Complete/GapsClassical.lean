import GapsUniform
import GapsReedMuller
import GapsGeometry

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
