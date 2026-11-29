import Classification
import FourTests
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
