import Separation
namespace Trades

/-- A signed sum of four characters of negative pointwise product is bounded by twice the mass. -/
theorem four_tests (n) (f : Pt n → Int) (s u v w : Pt n) (i j k l : Bool)
    (odd : ∀ x, (test n s i x ^^ test n u j x ^^ test n v k x ^^ test n w l x) = true) :
    corr n f s i + corr n f u j + corr n f v k + corr n f w l ≤ 2*mass n f := by
  have bit (a b c d : Bool) (z : Int) (p : (a ^^ b ^^ c ^^ d) = true) :
      negIf a z + negIf b z + negIf c z + negIf d z ≤ mag z + mag z := by
    cases a <;> cases b <;> cases c <;> cases d <;> simp [negIf,mag] at * <;> split <;> omega
  have e : 2*mass n f = mass n f + mass n f := by omega
  rw [e]; unfold corr mass
  simp only [← sum_add]
  exact sum_le _ _ _ (fun x => bit _ _ _ _ _ (odd x))

theorem plane_sign (n) (f : Pt n → Int) (s u v : Pt n) (i j k l : Bool) (D : Int)
    (hs : corr n f s i = 2*D) (hu : corr n f u j = D) (hv : corr n f v k = D)
    (hw : corr n f (plus n (plus n s u) v) l = D)
    (small : 2*mass n f < 5*D) : (i ^^ j ^^ k ^^ l) = false := by
  cases h : (i ^^ j ^^ k ^^ l)
  · rfl
  · have boole (a b c d e g m : Bool) (hh : (a ^^ b ^^ c ^^ d) = true) :
        ((a ^^ e) ^^ (b ^^ g) ^^ (c ^^ m) ^^ (d ^^ ((e ^^ g) ^^ m))) = true := by
        simp_all [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]
    have o (x : Pt n) : (test n s i x ^^ test n u j x ^^ test n v k x ^^
        test n (plus n (plus n s u) v) l x) = true := by
      simp only [test,dot_plus]; exact boole _ _ _ _ _ _ _ h
    have bd := four_tests n f s u v _ i j k l o
    omega
end Trades
