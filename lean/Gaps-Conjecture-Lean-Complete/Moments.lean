import NormalForm
namespace Trades

/-- Sum over all signed sums, with a starting value x. -/
def walk : List Int → (Int → Int) → Int → Int
  | [], g, x => g x
  | a::w, g, x => walk w g (x+a) + walk w g (x-a)

def coeffs : (n : Nat) → Weights n → List Int
  | 0, _ => []
  | n+1, (v,w) => v :: coeffs n w

theorem walk_cube (n) (w : Weights n) (g : Int → Int) (x : Int) :
    sum n (fun y => g (x + linear n w y)) = walk (coeffs n w) g x := by
  induction n generalizing x with
  | zero => simp [sum,linear,walk,coeffs]
  | succ n ih =>
    obtain ⟨v,w⟩ := w
    simp [sum,linear,negIf,coeffs,walk,← Int.add_assoc, ih, Int.sub_eq_add_neg]

theorem walk_even (w) (g : Int → Int) (e : ∀ x, g (-x) = g x) (x : Int) :
    walk w g (-x) = walk w g x := by
  induction w generalizing x with
  | nil => exact e x
  | cons a w ih =>
    have h1 : -x+a = -(x-a) := by omega
    have h2 : -x-a = -(x+a) := by omega
    simp only [walk,h1,h2,ih]; omega

def probe (k l x : Int) := k*mag x-l

theorem probe_even (k l x) : probe k l (-x) = probe k l x := by
  have e : mag (-x) = mag x := by unfold mag; split <;> split <;> omega
  simp [probe,e]

def observe (n) (f : Pt n → Int) (k l : Int) :=
  sum n (fun x => probe k l (2*f x))

theorem model_score (n) (f : Pt n → Int) (w : Weights n) (c : Int)
    (rep : ∀ x, 2 * flip n f x = c + linear n w x) (k l) :
    walk (c :: coeffs n w) (probe k l) 0 = 2 * observe n f k l := by
  simp only [walk,Int.zero_add,Int.zero_sub,walk_even _ _ (probe_even k l)]
  rw [← walk_cube]
  have e : (fun y => probe k l (c + linear n w y)) =
      (fun y => probe k l (2 * f y)) := by
    funext y; rw [← rep]; unfold flip negIf
    split
    · have hh : 2*(-f y) = -(2*f y) := by omega
      simp [hh,probe_even]
    · rfl
  rw [e]; unfold observe; omega

theorem step (w) (g : Int → Int) (a x : Int)
    (cv : ∀ z, 2*g z ≤ g (z+a)+g (z-a)) :
    2*walk w g x ≤ walk w g (x+a)+walk w g (x-a) := by
  induction w generalizing x with
  | nil => exact cv x
  | cons b w ih =>
    have h1 := ih (x+b); have h2 := ih (x-b)
    simp only [walk]
    have h3 : x+a+b=x+b+a := by omega
    have h4 : x+a-b=x-b+a := by omega
    have h5 : x-a+b=x+b-a := by omega
    have h6 : x-a-b=x-b-a := by omega
    rw [h3,h4,h5,h6]; omega

theorem probe_conv (k l a z : Int) (hk : 0 ≤ k) :
    2*probe k l z ≤ probe k l (z+a)+probe k l (z-a) := by
  have h : mag z + mag z ≤ mag (z+a) + mag (z-a) := by
    unfold mag; split <;> split <;> split <;> omega
  have := Int.mul_le_mul_of_nonneg_left h hk
  simp only [Int.mul_add] at this
  unfold probe; omega

theorem walk_perm {w v : List Int} (h : w.Perm v) (g : Int → Int) (x : Int) :
    walk w g x = walk v g x := by
  induction h generalizing x with
  | nil => rfl
  | cons a _ ih => simp [walk, ih]
  | swap a b w =>
    simp only [walk]
    have h1 : x+b+a=x+a+b := by omega
    have h2 : x+b-a=x-a+b := by omega
    have h3 : x-b+a=x+a-b := by omega
    have h4 : x-b-a=x-a-b := by omega
    rw [h1,h2,h3,h4]; omega
  | trans _ _ h1 h2 => exact (h1 x).trans (h2 x)

theorem extra (u w : List Int) (k l : Int) (hk : 0 ≤ k)
    (h : 0 ≤ walk w (probe k l) 0) : 0 ≤ walk (u++w) (probe k l) 0 := by
  induction u with
  | nil => exact h
  | cons a u ih =>
    have hh := step (u++w) _ a 0 (fun z => probe_conv k l a z hk)
    simp only [List.cons_append,walk]; omega

theorem small_weights (w : List Int) (hi : walk w (probe 2 5) 0 < 0) :
    ∀ a ∈ w, mag a ≤ 2 := by
  intro a ha
  by_cases h : mag a ≤ 2 <;> try exact h
  have h1 : 0 ≤ walk [a] (probe 2 5) 0 := by
    simp [walk,probe_even,probe]; unfold mag at *; split at * <;> omega
  have pp := List.perm_cons_erase ha
  have eqn := walk_perm (pp.trans (List.perm_append_comm : ([a]++w.erase a).Perm (w.erase a++[a]))) (probe 2 5) 0
  have hh := extra (w.erase a) [a] 2 5 (by decide) h1
  omega

def onesTwos (p q : Nat) : List Int := List.replicate p 1 ++ List.replicate q 2

theorem front_le {p q r s : Nat} (hp : p ≤ r) (hq : q ≤ s)
    (h : 0 ≤ walk (onesTwos p q) (probe 2 5) 0) :
    0 ≤ walk (onesTwos r s) (probe 2 5) 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hq
  have eqn : (onesTwos (p+i) (q+j)).Perm (onesTwos i j ++ onesTwos p q) := by
    apply List.perm_iff_count.mpr
    intro a; simp [onesTwos, List.count_replicate]; split <;> split <;> omega
  rw [walk_perm eqn]; exact extra _ _ _ _ (by decide) h

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem patterns (p q : Nat) (even : p%2=0)
    (lo : 0 < walk (onesTwos p q) (probe 1 2) 0)
    (hi : walk (onesTwos p q) (probe 2 5) 0 < 0) :
    (p=8 ∧ q=0) ∨ (p=4 ∧ q=1) ∨ (p=10 ∧ q=0) := by
  have hb : p < 12 := by
    by_cases h : p < 12 <;> try exact h
    have := front_le (p:=12) (q:=0) (by omega : 12≤p) (Nat.zero_le q) (by decide); omega
  have hc : q < 3 := by
    by_cases h : q < 3 <;> try exact h
    have := front_le (p:=0) (q:=3) (Nat.zero_le p) (by omega : 3≤q) (by decide); omega
  have finiteCheck : ∀ (i : Fin 12) (j : Fin 3), i.val%2=0 →
      0 < walk (onesTwos i.val j.val) (probe 1 2) 0 →
      walk (onesTwos i.val j.val) (probe 2 5) 0 < 0 →
      (i.val=8 ∧ j.val=0) ∨ (i.val=4 ∧ j.val=1) ∨ (i.val=10 ∧ j.val=0) := by decide
  exact finiteCheck ⟨p,hb⟩ ⟨q,hc⟩ even lo hi

end Trades
