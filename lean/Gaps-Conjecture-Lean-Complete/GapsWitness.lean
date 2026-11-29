import GapsCore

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
