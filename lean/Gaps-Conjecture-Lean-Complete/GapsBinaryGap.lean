import GapsBinaryMinimum

namespace Trades

private theorem binary_slice_overlap (n h : Nat) (u v : Pt n → Int)
    (cu : BinaryCode n h u) (cv : BinaryCode n (h+1) v)
    (wu : sum n u = (2:Int)^h) (wv : sum n v = (2:Int)^(h+1))
    (small : (2:Int)^h < 2 * sum n (fun x => u x*v x)) :
    sum n (fun x => u x*v x) = (2:Int)^h := by
  let b := fun x => u x*v x
  have binary (x) : b x=0 ∨ b x=1 := by
    rcases cu.1 x with e|e <;> rcases cv.1 x with d|d <;> simp [b,e,d]
  have one (x) : b x=1 ↔ u x=1 ∧ v x=1 := by
    rcases cu.1 x with e|e <;> rcases cv.1 x with d|d <;> simp [b,e,d]
  have closed : AffineClosed n b := by
    intro x y z hx hy hz
    exact (one _).mpr ⟨binary_minimum_closed n h u cu wu x y z ((one _).mp hx).1 ((one _).mp hy).1 ((one _).mp hz).1,
      binary_minimum_closed n (h+1) v cv wv x y z ((one _).mp hx).2 ((one _).mp hy).2 ((one _).mp hz).2⟩
  have le := sum_le n b u (by
    intro x; rcases cu.1 x with e|e <;> rcases cv.1 x with d|d <;> simp [b,e,d])
  change (2:Int)^h < 2*sum n b at small
  change sum n b = (2:Int)^h
  have pos := pow_two_pos_gap h
  rcases affine_closed_size n b binary closed with e|⟨k,ek⟩
  · omega
  · have kh := power_exponent_le (a:=k) (b:=h) (by omega)
    by_cases eq : k=h
    · rwa [eq] at ek
    · have mono := pow_two_mono_gap (k+1) h (by omega)
      rw [Int.pow_succ] at mono
      omega

/-- No binary codeword has weight strictly between the minimum and 3/2 of it. -/
theorem binary_first_gap (n h : Nat) (u : Pt n → Int) (C : BinaryCode n h u)
    (small : 2*sum n u < 3*(2:Int)^h) : sum n u = (2:Int)^h := by
  induction n generalizing h with
  | zero =>
    obtain ⟨p,hp⟩ := C.2.1
    cases p
    change u ()=1 at hp
    have mn := binary_code_minimum 0 h u C
    change (2:Int)^h ≤ u () at mn
    change u () = (2:Int)^h
    have pos := pow_two_pos_gap h
    omega
  | succ n ih =>
    cases h with
    | zero =>
      have mn := binary_code_minimum _ 0 _ C
      change 1 ≤ sum (n+1) u at mn
      change 2*sum (n+1) u < 3 at small
      change sum (n+1) u = 1
      omega
    | succ h =>
      let l := fun x : Pt n => u (false,x)
      let r := fun x : Pt n => u (true,x)
      let v := oddTable n (fun x => l x+r x)
      have bl (x) : l x=0 ∨ l x=1 := C.1 (false,x)
      have br (x) : r x=0 ∨ r x=1 := C.1 (true,x)
      have bv (x) : v x=0 ∨ v x=1 := by change (l x+r x)%2=0 ∨ (l x+r x)%2=1; omega
      have vm : EvenMoments n (h+1) v := by
        intro s hs
        change inc n (oddTable n (fun x => l x+r x)) s%2=0
        rw [inc_mod2_gap]
        exact even_marginal_gap n (h+1) u C.2.2 s hs
      have total : sum (n+1) u = sum n l + sum n r := rfl
      have vle := sum_le n v (fun x => l x+r x) (by
        intro x; change (l x+r x)%2 ≤ l x+r x
        rcases bl x with e|e <;> rcases br x with d|d <;> omega)
      rw [sum_add] at vle
      by_cases nz : ∃ x, v x=1
      · have cv : BinaryCode n (h+1) v := ⟨bv,nz,vm⟩
        have wv := ih (h+1) v cv (by omega)
        have ar (x) : l x + r x + 2*(l x*v x) = v x + 2*l x := by
          change l x+r x+2*(l x*((l x+r x)%2))=(l x+r x)%2+2*l x
          rcases bl x with e|e <;> rcases br x with d|d <;> rw [e,d] <;> decide
        have al (x) : l x + r x + 2*(r x*v x) = v x + 2*r x := by
          change l x+r x+2*(r x*((l x+r x)%2))=(l x+r x)%2+2*r x
          rcases bl x with e|e <;> rcases br x with d|d <;> rw [e,d] <;> decide
        have er := congrArg (sum n) (funext ar)
        have el := congrArg (sum n) (funext al)
        simp only [sum_add,sum_scale] at er el
        have force (f : Pt n → Int) (bin : ∀ x, f x=0 ∨ f x=1)
            (mom : EvenMoments n h f) (sf : 2*sum n f < 3*(2:Int)^h)
            (form : sum n l+sum n r+2*sum n (fun x => f x*v x) = sum n v+2*sum n f) :
            sum (n+1) u = (2:Int)^(h+1) := by
          by_cases nf : ∃ x, f x=1
          · have cf : BinaryCode n h f := ⟨bin,nf,mom⟩
            have wf := ih h f cf sf
            have e := binary_slice_overlap n h f v cf cv wf wv (by rw [Int.pow_succ] at wv small; omega)
            omega
          · have zero (x) : f x=0 := (bin x).resolve_right (fun he => nf ⟨x,he⟩)
            have zeroSum : sum n f=0 := by rw [funext zero,sum_const,Int.mul_zero]
            have prod : sum n (fun x => f x*v x)=0 := by simp [zero,sum_const]
            omega
        by_cases s : 2*sum n l < 3*(2:Int)^h
        · exact force l bl (even_left_gap n h u C.2.2) s er
        · exact force r br (even_right_gap n h u C.2.2) (by rw [Int.pow_succ] at small; omega) el
      · have eq (x) : l x=r x := by
          have z : v x≠1 := fun e => nz ⟨x,e⟩
          change (l x+r x)%2≠1 at z
          rcases bl x with e|e <;> rcases br x with d|d <;> omega
        have nr : ∃ x, r x=1 := by
          obtain ⟨⟨i,x⟩,hx⟩ := C.2.1
          refine ⟨x,?_⟩
          cases i
          · exact (eq x).symm.trans hx
          · exact hx
        have sumEq := congrArg (sum n) (funext eq)
        rw [Int.pow_succ] at small ⊢
        have e := ih h r ⟨br,nr,even_right_gap n h u C.2.2⟩ (by omega)
        omega

end Trades
