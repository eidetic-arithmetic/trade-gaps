import Cube
namespace Trades

def slice (n) (f : Pt n → Int) (s : Pt n) (c : Bool) (x : Pt n) :=
  if dot n s x == c then f x else 0

private theorem sum_twice (n) (f : Pt n → Int) :
    sum n (fun x => 2 * f x) = 2 * sum n f := by
  have e (a : Int) : 2*a=a+a := by omega
  simp only [e, sum_add]

theorem slice_floor (n h) (f : Pt n → Int) (T : Trade n h f)
    (s : Pt n) (c : Bool) (hn : ∃ x, slice n f s c x ≠ 0) :
    (2:Int)^h ≤ 2 * mass n (slice n f s c) := by
  obtain ⟨u, hu⟩ := W_nonzero n _ hn
  have eqn : 2 * W n (slice n f s c) u = W n f u + negIf c (W n (twist n f s) u) := by
    cases c <;> unfold W <;> rw [← sum_twice] <;> simp only [negIf, Bool.false_eq_true, if_false, if_true]
    · rw [← sum_add]; congr 1; funext x; cases hs : dot n s x <;> cases hu : dot n u x <;> simp [slice,twist,hs,hu,negIf] <;> omega
    · rw [← sum_neg, ← sum_add]; congr 1; funext x; cases hs : dot n s x <;> cases hu : dot n u x <;> simp [slice,twist,hs,hu,negIf] <;> omega
  rw [twist_W] at eqn
  have hd : (2:Int)^h ∣ 2 * W n (slice n f s c) u := by
    rw [eqn]
    apply Int.dvd_add (lattice n h f T u)
    cases c
    · exact lattice n h f T _
    · exact Int.dvd_neg.mpr (lattice n h f T _)
  have bd := W_le n (slice n f s c) u
  by_cases hp : 0 < W n (slice n f s c) u
  · have := Int.le_of_dvd (by omega : 0 < 2 * W n (slice n f s c) u) hd; omega
  · have := Int.le_of_dvd (by omega : 0 < -(2 * W n (slice n f s c) u)) (Int.dvd_neg.mpr hd); omega

def test (n) (s : Pt n) (a : Bool) (x : Pt n) := a ^^ dot n s x

def corr (n) (f : Pt n → Int) (s : Pt n) (a : Bool) :=
  sum n (fun x => negIf (test n s a x) (f x))

theorem corr_eq (n) (f : Pt n → Int) (s : Pt n) (a : Bool) :
    corr n f s a = negIf a (W n f s) := by
  cases a
  · simp [corr, W, test, negIf]
  · have e : ∀ (b : Bool) (v : Int), negIf (true ^^ b) v = -negIf b v := by
      intro b v; cases b <;> simp [negIf]
    simp only [corr, test, e, sum_neg]; rfl

-- The two oriented tests can have different correlations.
theorem two_tests (n h) (f : Pt n → Int) (T : Trade n h f)
    (s u : Pt n) (a b : Bool)
    (diff : ∃ x, f x ≠ 0 ∧ test n s a x ≠ test n u b x) :
    corr n f s a + corr n f u b + (2:Int)^h ≤ 2 * mass n f := by
  let H := slice n f (plus n s u) (!(a ^^ b))
  have eqH (x : Pt n) :
      H x = (if test n s a x != test n u b x then f x else 0) := by
    have bit (i j v w : Bool) : ((v ^^ w) == !(i ^^ j)) = ((i ^^ v) != (j ^^ w)) := by
      cases i <;> cases j <;> cases v <;> cases w <;> rfl
    simp only [H, slice, test, dot_plus, bit]
  have nz : ∃ x, H x ≠ 0 := by
    obtain ⟨x,hx,he⟩ := diff
    exact ⟨x, by simpa [eqH,he] using hx⟩
  have lower := slice_floor n h f T _ _ nz
  change _ ≤ 2 * mass n H at lower
  have bound : corr n f s a + corr n f u b + 2 * mass n H ≤ 2 * mass n f := by
    unfold corr mass
    rw [← sum_twice, ← sum_twice, ← sum_add, ← sum_add]
    apply sum_le; intro x
    rw [eqH]; cases test n s a x <;> cases test n u b x <;> simp [negIf, mag] <;> split <;> omega
  omega
end Trades
