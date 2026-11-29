import GapsGeometry

namespace Trades

def EvenMoments (n h : Nat) (f : Pt n → Int) : Prop :=
  ∀ s, order n s < h → inc n f s % 2 = 0

theorem even_marginal_gap (n h : Nat) (f : Pt (n+1) → Int) (H : EvenMoments (n+1) h f) :
    EvenMoments n h (fun x => f (false,x)+f (true,x)) := by
  intro s hs
  rw [inc_add]
  exact H (false,s) (by simpa [order] using hs)

theorem even_right_gap (n h : Nat) (f : Pt (n+1) → Int) (H : EvenMoments (n+1) (h+1) f) :
    EvenMoments n h (fun x => f (true,x)) :=
  fun s hs => H (true,s) (by simp [order]; omega)

theorem even_left_gap (n h : Nat) (f : Pt (n+1) → Int) (H : EvenMoments (n+1) (h+1) f) :
    EvenMoments n h (fun x => f (false,x)) := by
  intro s hs
  have e := even_marginal_gap n (h+1) f H s (by omega)
  rw [inc_add] at e
  have r := even_right_gap n h f H s hs
  omega

/-- A directional difference lowers Boolean polynomial degree by one. The
    incidence formulation also covers strengths beyond the dimension. -/
theorem even_difference_gap (n h : Nat) (u : Pt n → Int) (a : Pt n) (C : EvenMoments n h u) :
    EvenMoments n (h+1) (fun x => u x + u (plus n a x)) := by
  induction n generalizing h with
  | zero =>
    intro s _
    change (u () + u ()) % 2 = 0
    omega
  | succ n ih =>
    obtain ⟨b,a⟩ := a
    let l := fun x : Pt n => u (false,x)
    let r := fun x : Pt n => u (true,x)
    let lt := fun x => l (plus n a x)
    let rt := fun x => r (plus n a x)
    have marg := even_marginal_gap n h u C
    intro ⟨i,s⟩ hs
    cases i with
    | false =>
      have es := ih h (fun x => l x+r x) a marg s (by simpa [order] using hs)
      have ef : (fun x => (l x+r x) + (l (plus n a x)+r (plus n a x))) =
          (fun x => (l x+r x)+(lt x+rt x)) := rfl
      rw [ef,inc_add,inc_add,inc_add] at es
      cases b
      · change (inc n (fun x => l x+lt x) s + inc n (fun x => r x+rt x) s)%2=0
        rw [inc_add,inc_add]; omega
      · change (inc n (fun x => l x+rt x) s + inc n (fun x => r x+lt x) s)%2=0
        rw [inc_add,inc_add]; omega
    | true =>
      have hs' : order n s < h := by simp [order] at hs; omega
      cases h with
      | zero => omega
      | succ h =>
        cases b
        · exact ih h r a (even_right_gap n h u C) s hs'
        · have el := ih h l a (even_left_gap n h u C) s hs'
          have em := marg s hs'
          change inc n (fun x => l x+lt x) s%2=0 at el
          change inc n (fun x => l x+r x) s%2=0 at em
          change inc n (fun x => r x+lt x) s%2=0
          rw [inc_add] at el em ⊢
          omega

/-- At minimum weight, any translation meeting the support stabilizes it. -/
theorem binary_minimum_closed (n h : Nat) (u : Pt n → Int) (C : BinaryCode n h u)
    (weight : sum n u = (2:Int)^h) : AffineClosed n u := by
  intro p q z hp hq hz
  let a := plus n p q
  let tr := fun x => u (plus n a x)
  have ap : plus n a p = q := by
    change plus n (plus n p q) p = q
    rw [qplus_comm n (plus n p q) p,qplus_invol]
  have tp : tr p=1 := by change u (plus n a p)=1; rwa [ap]
  let d := oddTable n (fun x => u x+tr x)
  have db (x : Pt n) : d x=0 ∨ d x=1 := by
    change (u x+tr x)%2=0 ∨ (u x+tr x)%2=1
    omega
  have parity : EvenMoments n (h+1) d := by
    intro s hs
    rw [show d = oddTable n (fun x => u x+tr x) from rfl,inc_mod2_gap]
    exact even_difference_gap n h u a C.2.2 s hs
  have diff (x : Pt n) : d x + 2*(u x*tr x) = u x+tr x := by
    change (u x+tr x)%2 + 2*(u x*tr x) = u x+tr x
    rcases C.1 x with e|e <;> rcases C.1 (plus n a x) with f|f
    all_goals change tr x=_ at f; rw [e,f] <;> decide
  have sc := congrArg (sum n) (funext diff)
  rw [sum_add,sum_scale,sum_add,qsum_translate n a u,weight] at sc
  have ov := qsum_point n (fun x => u x*tr x) (by
    intro x; rcases C.1 x with e|e <;> rcases C.1 (plus n a x) with f|f
    all_goals change tr x=_ at f; simp [e,f]) p
  simp [hp,tp] at ov
  have dz : d z=0 := by
    rcases db z with e|e
    · exact e
    · have mn := binary_code_minimum n (h+1) d ⟨db,⟨z,e⟩,parity⟩
      rw [Int.pow_succ] at mn
      omega
  change (u z + tr z)%2=0 at dz
  rcases C.1 (plus n a z) with e|e
  · change tr z=0 at e
    omega
  · exact e

def affineSlice (r n : Nat) (A : AffineEmbedding r n) (b : Bool) : AffineEmbedding r (n+1) where
  key x := (b,A.key x)
  injective x y e := A.injective x y (congrArg Prod.snd e)
  pullback := by
    intro ⟨i,s⟩
    obtain ⟨u,c,h⟩ := A.pullback s
    refine ⟨u,(i && b) ^^ c,?_⟩
    intro x
    simp [dot,h,Bool.xor_assoc]

def affineDouble (r n : Nat) (A : AffineEmbedding r n) (a : Pt n) : AffineEmbedding (r+1) (n+1) where
  key
    | (false,x) => (false,A.key x)
    | (true,x) => (true,plus n a (A.key x))
  injective := by
    intro ⟨i,x⟩ ⟨j,y⟩ e
    cases i <;> cases j
    · exact congrArg (fun v => (false,v)) (A.injective _ _ (congrArg Prod.snd e))
    · exact Bool.noConfusion (congrArg Prod.fst e)
    · exact Bool.noConfusion (congrArg Prod.fst e)
    · have h := congrArg (plus n a) (congrArg Prod.snd e)
      change plus n a (plus n a (A.key x)) = plus n a (plus n a (A.key y)) at h
      simp only [qplus_invol] at h
      exact congrArg (fun v => (true,v)) (A.injective _ _ h)
  pullback := by
    intro ⟨i,s⟩
    obtain ⟨u,c,h⟩ := A.pullback s
    refine ⟨(i ^^ dot n s a,u),c,?_⟩
    intro ⟨j,x⟩
    cases j <;> simp only [dot,qdot_second,h]
    all_goals cases i <;> cases c <;> cases dot n s a <;> cases dot r u x <;> rfl

private theorem image_slice_iff (r n : Nat) (A : AffineEmbedding r n) (b i : Bool) (x : Pt n) :
    (∃ p, (affineSlice r n A b).key p = (i,x)) ↔ b=i ∧ ∃ p, A.key p=x := by
  constructor
  · intro ⟨p,h⟩
    exact ⟨congrArg Prod.fst h,⟨p,congrArg Prod.snd h⟩⟩
  · intro ⟨e,p,h⟩
    exact ⟨p,by cases e; cases h; rfl⟩

private theorem image_double_iff (r n : Nat) (A : AffineEmbedding r n) (a : Pt n) (i : Bool) (x : Pt n) :
    (∃ p, (affineDouble r n A a).key p = (i,x)) ↔
      ∃ p, A.key p = (if i then plus n a x else x) := by
  constructor
  · intro ⟨⟨b,p⟩,e⟩
    refine ⟨p,?_⟩
    cases b <;> cases i
    · exact congrArg Prod.snd e
    · exact Bool.noConfusion (congrArg Prod.fst e)
    · exact Bool.noConfusion (congrArg Prod.fst e)
    · have hh : plus n a (A.key p)=x := congrArg Prod.snd e
      rw [← hh,qplus_invol]; rfl
  · intro ⟨p,e⟩
    refine ⟨(i,p),?_⟩
    cases i
    · exact congrArg (fun v => (false,v)) e
    · change A.key p = plus n a x at e
      apply congrArg (fun v => (true,v))
      change plus n a (A.key p)=x
      rw [e,qplus_invol]

theorem affine_closed_param (n : Nat) (b : Pt n → Int)
    (closed : AffineClosed n b) (nonempty : ∃ x, b x=1) :
    ∃ (j : Nat) (A : AffineEmbedding j n), ∀ x, b x=1 ↔ ∃ p, A.key p=x := by
  induction n with
  | zero =>
    let A : AffineEmbedding 0 0 := ⟨id,fun _ _ e => e,fun _ => ⟨(),false,fun _ => rfl⟩⟩
    obtain ⟨p,e⟩ := nonempty
    cases p
    exact ⟨0,A,fun x => ⟨fun _ => ⟨x,rfl⟩, fun _ => e⟩⟩
  | succ n ih =>
    have cl (i : Bool) : AffineClosed n (fun x => b (i,x)) := by
      intro x y z hx hy hz
      cases i
      · exact closed (false,x) (false,y) (false,z) hx hy hz
      · exact closed (true,x) (true,y) (true,z) hx hy hz
    by_cases left : ∃ p, b (false,p)=1
    · obtain ⟨j,A,hA⟩ := ih _ (cl false) left
      by_cases right : ∃ q, b (true,q)=1
      · obtain ⟨p,hp⟩ := left
        obtain ⟨q,hq⟩ := right
        let a := plus n p q
        refine ⟨j+1,affineDouble j n A a,?_⟩
        intro ⟨i,x⟩
        rw [image_double_iff,← hA]
        cases i
        · rfl
        · change b (true,x) = 1 ↔ b (false,plus n a x)=1
          constructor
          · exact closed (false,p) (true,q) (true,x) hp hq
          · intro hx
            have hh : b (true,plus n a (plus n a x))=1 := closed (false,p) (true,q) (false,plus n a x) hp hq hx
            rwa [qplus_invol] at hh
      · refine ⟨j,affineSlice j n A false,?_⟩
        intro ⟨i,x⟩
        rw [image_slice_iff,← hA]
        cases i <;> simp [show b (true,x)≠1 from fun e => right ⟨x,e⟩]
    · have right : ∃ x, b (true,x)=1 := by
        obtain ⟨⟨i,x⟩,hx⟩ := nonempty
        cases i
        · exact False.elim (left ⟨x,hx⟩)
        · exact ⟨x,hx⟩
      obtain ⟨j,A,hA⟩ := ih _ (cl true) right
      refine ⟨j,affineSlice j n A true,?_⟩
      intro ⟨i,x⟩
      rw [image_slice_iff,← hA]
      cases i <;> simp [show b (false,x)≠1 from fun e => left ⟨x,e⟩]

/-- The entire minimum-word part of the binary low-weight classification. -/
theorem binary_minimum_flat (n h : Nat) (u : Pt n → Int) (C : BinaryCode n h u)
    (weight : sum n u = (2:Int)^h) :
    ∃ A : AffineEmbedding h n, ∀ x, u x=flatIndicator h n A x := by
  obtain ⟨k,A,e⟩ := affine_closed_param n u (binary_minimum_closed n h u C weight) C.2.1
  have eq (x : Pt n) : u x = flatIndicator k n A x := by
    have equiv := (e x).trans (flat_indicator_one_iff k n A x).symm
    rcases C.1 x with p|p <;> rcases flatIndicator_binary k n A x with q|q <;> omega
  have size := (congrArg (sum n) (funext eq)).trans (flat_size k n A)
  have kh := power_exponent_le (a:=k) (b:=h) (by omega)
  have hk := power_exponent_le (a:=h) (b:=k) (by omega)
  have e' : k=h := by omega
  subst k
  exact ⟨A,eq⟩

end Trades
