import Projection
namespace Trades

private theorem atom_fun (r) (p : Pt r) (v : Pt r → Int) :
    sum r (fun y => if p=y then v y else 0) = v p := by
  have e (y : Pt r) : (if p=y then v y else 0) = (if p=y then v p else 0) := by
    by_cases h : p=y <;> simp [h]
  simp only [e,atom_sum]

theorem push_test (n r) (key : Pt n → Pt r) (f : Pt n → Int) (s : Pt r) :
    W r (marginalTable n r key f) s =
    sum n (fun x => negIf (dot r s (key x)) (f x)) := by
  have shift (b : Bool) (v : Pt n → Int) : negIf b (sum n v) = sum n (fun x => negIf b (v x)) := by
    cases b <;> simp [negIf,sum_neg]
  have select (b : Bool) (p : Prop) [Decidable p] (z : Int) :
      negIf b (if p then z else 0) = (if p then negIf b z else 0) := by
    cases b <;> by_cases h : p <;> simp [negIf,h]
  simp only [W,marginalTable,shift,select,sum_comm r n,atom_fun]

theorem mass_injective (n r) (key : Pt n → Pt r) (f : Pt n → Int)
    (inj : ∀ x y, f x ≠ 0 → f y ≠ 0 → key x=key y → x=y) :
    mass r (marginalTable n r key f) = mass n f := by
  have fiber (y : Pt r) : mag (marginalTable n r key f y) =
      sum n (fun x => if key x=y then mag (f x) else 0) := by
    by_cases h : ∃ x, f x ≠ 0 ∧ key x=y
    · obtain ⟨p,hp,hy⟩ := h
      have e (x : Pt n) : (if key x=y then f x else 0) = (if p=x then f p else 0) := by
        by_cases he : p=x
        · subst x; simp [hy]
        · by_cases hz : f x=0
          · simp [hz,he]
          · have hne : key x≠y := fun hxy => he (inj p x hp hz (hy.trans hxy.symm))
            simp [hne,he]
      have ee (x : Pt n) : (if key x=y then mag (f x) else 0) = (if p=x then mag (f p) else 0) := by
        have d := congrArg mag (e x)
        by_cases a : key x=y <;> by_cases b : p=x <;> simp_all [mag]
      simp only [marginalTable,e,ee,atom_sum]
    · have e (x : Pt n) : key x=y → f x=0 := by
        intro hy; by_cases hh : f x=0
        · exact hh
        · exact False.elim (h ⟨x,hh,hy⟩)
      have el (x : Pt n) : (if key x=y then f x else 0)=0 := by split <;> simp_all
      have er (x : Pt n) : (if key x=y then mag (f x) else 0)=0 := by split <;> simp_all [mag]
      simp only [marginalTable,el,er,sum_const,Int.mul_zero]; rfl
  simp only [mass,fiber,sum_comm r n,atom_sum]

inductive Selection : Nat → Nat → Type where
  | done : Selection 0 0
  | skip : Selection n r → Selection (n+1) r
  | keep : Selection n r → Selection (n+1) (r+1)

def Selection.key : Selection n r → Pt n → Pt r
  | .done, _ => ()
  | .skip s, (_,x) => s.key x
  | .keep s, (b,x) => (b,s.key x)

def Selection.mask : Selection n r → Pt r → Pt n
  | .done, _ => ()
  | .skip s, u => (false,s.mask u)
  | .keep s, (b,u) => (b,s.mask u)

def covers : (n : Nat) → Pt n → Pt n → Bool
  | 0, _, _ => true
  | n+1,(a,u),(b,x) => ((!a)||b) && covers n u x

theorem inc_sum (n) (f : Pt n → Int) (s : Pt n) :
    inc n f s = sum n (fun x => if covers n s x then f x else 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,s⟩ := s; cases b <;> simp [inc,sum,covers,ih,sum_const]

theorem Selection.mask_order (s : Selection n r) (u : Pt r) :
    order n (s.mask u)=order r u := by
  induction s with
  | done => rfl
  | skip a ih => simp [Selection.mask, order, ih]
  | keep a ih => obtain ⟨b,x⟩ := u; simp [Selection.mask, order, ih]

theorem Selection.covers_key (s : Selection n r) (u : Pt r) (x : Pt n) :
    covers r u (s.key x)=covers n (s.mask u) x := by
  induction s with
  | done => rfl
  | skip s ih => obtain ⟨b,x⟩ := x; simp [Selection.key,Selection.mask,covers,ih]
  | keep s ih =>
    obtain ⟨b,x⟩ := x; obtain ⟨a,u⟩ := u; simp [Selection.key,Selection.mask,covers,ih]

theorem compressed_trade (s : Selection n r) (f : Pt n → Int) (T : Trade n h f) :
    Trade r h (marginalTable n r s.key f) := by
  intro u hu; have hm := T (s.mask u) (by simpa [s.mask_order] using hu)
  rw [inc_sum] at hm ⊢
  have move (y : Pt r) : (if covers r u y then marginalTable n r s.key f y else 0) =
      sum n (fun x => if s.key x=y then (if covers r u y then f x else 0) else 0) := by
    cases e : covers r u y <;> simp [marginalTable,sum_const]
  simpa only [move,sum_comm r n,atom_fun,s.covers_key] using (show _ from hm)
end Trades
