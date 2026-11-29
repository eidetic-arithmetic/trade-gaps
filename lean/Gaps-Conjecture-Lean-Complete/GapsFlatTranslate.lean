import GapsFlatJoin

namespace Trades.FlatSet

theorem dir_of_sub {P Q : Region n} (_cp : closed P) (cq : closed Q) (sub : ∀ x, P x → Q x)
    {p : Pt n} (hp : P p) {a : Pt n} (ha : dir P a) : dir Q a :=
  (period_of_pair cq (sub p hp) (sub (plus n a p) ((ha p).mp hp))) |> fun e => by
    rw [qplus_comm n a p,qplus_invol] at e; exact e

theorem coset_inclusion {P Q : Region n} (cp : closed P) {o : Pt n} (p : P o) (q : Q o)
    (sub : ∀ a, dir P a → dir Q a) {x : Pt n} (px : P x) : Q x := by
  have d := sub _ (period_of_pair cp p px)
  have y := (d o).mp q
  rwa [qplus_comm n (plus n o x) o,qplus_invol] at y

theorem coset_card_le {P Q : Region n} (cp : closed P) (cq : closed Q) (p : P a) (q : Q b)
    (sub : ∀ a, dir P a → dir Q a) : card P≤card Q := by
  rw [← dir_card cp p,← dir_card cq q]
  exact card_le sub

def sheets (P : Region n) (a : Pt n) : Region n := fun x => P x ∨ shift a P x
theorem disjoint_shift {P : Region n} (cp : closed P) {a : Pt n} (outside : ¬dir P a) {x : Pt n} (px : P x) :
    ¬shift a P x := by
  intro h
  have d := period_of_pair cp px h
  change dir P (plus n x (plus n a x)) at d
  rw [qplus_comm n a x,qplus_invol] at d
  exact outside d

private theorem shift3 {a x y z : Pt n} (i j k : Bool) :
    let t (b : Bool) (v : Pt n) := if b then plus n a v else v
    plus n (plus n (t i x) (t j y)) (t k z) = t (i ^^ j ^^ k) (plus n (plus n x y) z) := by
  induction n with
  | zero => cases i <;> cases j <;> cases k <;> rfl
  | succ n ih =>
    obtain ⟨b,a⟩ := a; obtain ⟨c,x⟩ := x; obtain ⟨d,y⟩ := y; obtain ⟨e,z⟩ := z
    have tail := @ih a x y z
    cases i <;> cases j <;> cases k <;> simp [plus] at tail ⊢
    all_goals cases b <;> cases c <;> cases d <;> cases e <;> simp [tail]

theorem sheets_closed {P : Region n} (cp : closed P) (a : Pt n) : closed (sheets P a) := by
  let t (b : Bool) (x : Pt n) := if b then plus n a x else x
  have repr (x) (px : sheets P a x) : ∃ (b : Bool) (y : Pt n), P y ∧ t b y=x := by
    rcases px with h|h
    · exact ⟨false,x,h,rfl⟩
    · exact ⟨true,plus n a x,h,qplus_invol _ _ _⟩
  intro x y z hx hy hz
  obtain ⟨i,x,px,rfl⟩ := repr x hx
  obtain ⟨j,y,py,rfl⟩ := repr y hy
  obtain ⟨k,z,pz,rfl⟩ := repr z hz
  have eq := shift3 (a:=a) (x:=x) (y:=y) (z:=z) i j k
  change plus n (plus n (t i x) (t j y)) (t k z) = t (i ^^ j ^^ k) (plus n (plus n x y) z) at eq
  rw [eq]
  have p := cp x y z px py pz
  cases (i ^^ j ^^ k)
  · exact Or.inl p
  · right; change P (plus n a (plus n a _)); rwa [qplus_invol]

theorem sheets_sum {P : Region n} (cp : closed P) {a : Pt n} (out : ¬dir P a) :
    card (sheets P a)=2*card P := by
  have e (x) : ind (sheets P a) x = ind P x+ind (shift a P) x := by
    by_cases p : P x
    · have q := disjoint_shift cp out p; simp [ind,sheets,p,q]
    · by_cases q : shift a P x <;> simp [ind,sheets,p,q]
  have s := congrArg (sum n) (funext e)
  rw [sum_add] at s
  change card (sheets P a)=card P+card (shift a P) at s
  rw [card_shift] at s; omega

theorem sheets_inter {P Q : Region n} (cp : closed P) {a : Pt n} (out : ¬dir P a) (per : dir Q a) :
    card (meet Q (sheets P a))=2*card (meet Q P) := by
  have eq (x) : meet Q (sheets P a) x ↔ sheets (meet Q P) a x := by
    change (Q x ∧ (P x ∨ P (plus n a x))) ↔ (Q x ∧ P x) ∨ (Q (plus n a x) ∧ P (plus n a x))
    rw [← per x,and_or_left]
  have pt (x) : ind (sheets (meet Q P) a) x = ind (meet Q P) x+ind (shift a (meet Q P)) x := by
    by_cases h : meet Q P x
    · have d : ¬shift a (meet Q P) x := fun e => disjoint_shift cp out h.2 e.2
      simp [ind,sheets,h,d]
    · by_cases d : shift a (meet Q P) x <;> simp [ind,sheets,h,d]
  have s := congrArg (sum n) (funext pt)
  rw [sum_add] at s
  change card (sheets (meet Q P) a)=card (meet Q P)+card (shift a (meet Q P)) at s
  rw [card_eq eq, s,card_shift]; omega

end Trades.FlatSet
