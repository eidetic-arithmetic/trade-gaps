import GapsDenseStep

namespace Trades
namespace FlatSet

abbrev Region (n : Nat) := Pt n → Prop
noncomputable def ind (P : Region n) (x : Pt n) : Int := @ite Int (P x) (Classical.propDecidable _) 1 0
noncomputable def card (P : Region n) : Int := sum n (ind P)
def meet (P Q : Region n) : Region n := fun x => P x ∧ Q x
def symDiff (P Q : Region n) : Region n := fun x => (P x ∧ ¬Q x) ∨ (Q x ∧ ¬P x)
def shift (a : Pt n) (P : Region n) : Region n := fun x => P (plus n a x)
def closed (P : Region n) := ∀ x y z, P x → P y → P z → P (plus n (plus n x y) z)
def dir (P : Region n) : Region n := fun a => ∀ x, P x ↔ P (plus n a x)
def join (P Q : Region n) (o : Pt n) : Region n := fun x => ∃ a b, P a ∧ Q b ∧ x=plus n (plus n a o) b
def ofFlat (A : AffineEmbedding r n) : Region n := fun x => ∃ p, A.key p=x

theorem ind_true {P : Region n} {x} (h : P x) : ind P x=1 := by simp [ind,h]
theorem ind_false {P : Region n} {x} (h : ¬P x) : ind P x=0 := by simp [ind,h]
theorem binary (P : Region n) (x : Pt n) : ind P x=0 ∨ ind P x=1 := by
  by_cases h : P x <;> simp [ind,h]
theorem ind_iff (P : Region n) (x : Pt n) : ind P x=1 ↔ P x := by
  by_cases h : P x <;> simp [ind,h]
theorem ofFlat_ind (A : AffineEmbedding r n) (x : Pt n) : ind (ofFlat A) x=flatIndicator r n A x := by
  have eq := (ind_iff (ofFlat A) x).trans (flat_indicator_one_iff r n A x).symm
  rcases binary (ofFlat A) x with e|e <;> rcases flatIndicator_binary r n A x with f|f <;> omega
theorem ofFlat_card (A : AffineEmbedding r n) : card (ofFlat A)=(2:Int)^r := by
  unfold card; rw [funext (ofFlat_ind A),flat_size]
theorem ofFlat_closed (A : AffineEmbedding r n) : closed (ofFlat A) := by
  rintro _ _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ ⟨z,rfl⟩
  exact ⟨_,A.ternary x y z⟩
theorem meet_closed {P Q : Region n} (p : closed P) (q : closed Q) : closed (meet P Q) :=
  fun x y z hx hy hz => ⟨p x y z hx.1 hy.1 hz.1,q x y z hx.2 hy.2 hz.2⟩
theorem card_eq {P Q : Region n} (eq : ∀ x, P x ↔ Q x) : card P=card Q := by
  have h : P=Q := funext (fun x => propext (eq x))
  rw [h]
theorem card_le {P Q : Region n} (sub : ∀ x, P x → Q x) : card P≤card Q := by
  apply sum_le; intro x; by_cases h : P x
  · rw [ind_true h,ind_true (sub x h)]; decide
  · rw [ind_false h]; rcases binary Q x with e|e <;> omega
theorem ind_nonneg (P : Region n) (x : Pt n) : 0≤ind P x := by rcases binary P x with e|e <;> omega
theorem card_nonneg (P : Region n) : 0≤card P := qsum_nonneg n _ (ind_nonneg P)
theorem witness_of_pos (P : Region n) (e : 0<card P) : ∃ x, P x := by
  obtain ⟨x,h⟩ := qsum_pos_exists n _ e
  exact ⟨x,(ind_iff P x).mp ((binary P x).resolve_left (by omega))⟩
theorem card_pos {P : Region n} {p : Pt n} (hp : P p) : 0<card P := by
  have h := qsum_point n _ (ind_nonneg P) p
  rw [ind_true hp] at h; exact Int.lt_of_lt_of_le (by decide : (0:Int)<1) h
theorem affine_card {P : Region n} (H : closed P) : card P=0 ∨ ∃ k : Nat, card P=(2:Int)^k := by
  apply affine_closed_size n (ind P) (binary P)
  intro x y z hx hy hz
  exact ind_true (H x y z ((ind_iff P _).mp hx) ((ind_iff P _).mp hy) ((ind_iff P _).mp hz))
theorem param {P : Region n} (cl : closed P) (sz : card P=(2:Int)^k) :
    ∃ A : AffineEmbedding k n, ∀ x, P x ↔ ofFlat A x := by
  have pos := pow_two_pos_gap k
  obtain ⟨p,hp⟩ := witness_of_pos P (by omega)
  have C : AffineClosed n (ind P) := fun x y z hx hy hz => ind_true
    (cl x y z ((ind_iff P _).mp hx) ((ind_iff P _).mp hy) ((ind_iff P _).mp hz))
  obtain ⟨j,A,rep⟩ := affine_closed_param n (ind P) C ⟨p,ind_true hp⟩
  have eq (x) : P x ↔ ofFlat A x := (ind_iff P x).symm.trans (rep x)
  have e := (card_eq eq).trans (ofFlat_card A)
  have jk := power_exponent_le (a:=j) (b:=k) (by omega)
  have kj := power_exponent_le (a:=k) (b:=j) (by omega)
  have : j=k := by omega
  subst j
  exact ⟨A,eq⟩
theorem ind_meet (P Q : Region n) (x : Pt n) : ind (meet P Q) x = ind P x * ind Q x := by
  by_cases p : P x <;> by_cases q : Q x <;> simp [meet,ind,p,q]
theorem ind_xor (P Q : Region n) (x : Pt n) : ind (symDiff P Q) x = (ind P x - ind Q x)%2 := by
  by_cases p : P x <;> by_cases q : Q x <;> simp [symDiff,ind,p,q]
theorem xor_count (P Q : Region n) : card (symDiff P Q) = card P+card Q-2*card (meet P Q) := by
  have pt (x : Pt n) : ind (symDiff P Q) x+2*ind (meet P Q) x=ind P x+ind Q x := by
    by_cases p : P x <;> by_cases q : Q x <;> simp [meet,symDiff,ind,p,q]
  have eq := congrArg (sum n) (funext pt)
  rw [sum_add,sum_scale,sum_add] at eq
  unfold card; omega
theorem card_shift (a : Pt n) (P : Region n) : card (shift a P)=card P := by
  exact qsum_translate n a (ind P)
theorem qplus_shuffle (a b c d : Pt n) : plus n (plus n a b) (plus n c d) = plus n (plus n a c) (plus n b d) := by
  rw [qplus_assoc,qplus_assoc,qplus_comm n b (plus n c d),qplus_assoc,qplus_comm n d b]
theorem qplus_cancel4 (a b c : Pt n) : plus n (plus n a b) (plus n a c)=plus n b c := by
  rw [qplus_shuffle,qplus_self,qplus_comm n (origin n),qplus_origin]
theorem shift_closed (a : Pt n) {P : Region n} (cl : closed P) : closed (shift a P) := by
  intro x y z hx hy hz
  have e := cl (plus n a x) (plus n a y) (plus n a z) hx hy hz
  rw [qplus_cancel4,qplus_comm n (plus n x y) (plus n a z),qplus_assoc,qplus_comm n z (plus n x y)] at e
  exact e
theorem period_of_pair {P : Region n} (cl : closed P) {x y : Pt n} (hx : P x) (hy : P y) :
    dir P (plus n x y) := by
  intro z
  constructor
  · exact cl x y z hx hy
  · intro h; have e := cl x y _ hx hy h; rwa [qplus_invol] at e
theorem translate_to_point {P : Region n} (cl : closed P) {p : Pt n} (hp : P p) :
    ∀ x, dir P x ↔ shift p P x := by
  intro x
  constructor
  · intro e; rw [shift,qplus_comm]; exact (e p).mp hp
  · intro h
    have d := period_of_pair cl hp h
    change dir P (plus n p (plus n p x)) at d
    rwa [qplus_invol] at d
theorem translate_meet_card {P Q : Region n} (cp : closed P) (cq : closed Q)
    {a : Pt n} (p : Pt n) (hp : P p) (hq : Q (plus n a p)) :
    card (meet P (shift a Q)) = card (meet (dir P) (dir Q)) := by
  have eq (x : Pt n) : shift p (meet P (shift a Q)) x ↔ meet (dir P) (dir Q) x := by
    change (P (plus n p x) ∧ Q (plus n a (plus n p x))) ↔ _
    rw [← qplus_assoc]
    exact and_congr (translate_to_point cp hp x).symm (translate_to_point cq hq x).symm
  rw [← card_shift p (meet P (shift a Q)),card_eq eq]
theorem common_card {P Q : Region n} (cp : closed P) (cq : closed Q) {x : Pt n} (xp : P x) (xq : Q x) :
    card (meet P Q)=card (meet (dir P) (dir Q)) := by
  have z : shift (origin n) Q=Q := by funext y; unfold shift; rw [qplus_comm,qplus_origin]
  have h := translate_meet_card cp cq (a:=origin n) x xp (by rw [qplus_comm,qplus_origin]; exact xq)
  rwa [z] at h
theorem meet_comm (P Q : Region n) : card (meet P Q)=card (meet Q P) :=
  card_eq (fun _ => and_comm)
theorem dir_origin (P : Region n) : dir P (origin n) := by
  intro x; rw [qplus_comm,qplus_origin]
theorem dir_add {P : Region n} {a b : Pt n} (ha : dir P a) (hb : dir P b) : dir P (plus n a b) := by
  intro z; rw [qplus_assoc]; exact (hb z).trans (ha _)
theorem dir_meet (P Q : Region n) : ∀ x, meet (dir P) (dir Q) x → dir (meet P Q) x :=
  fun _ h y => and_congr (h.1 y) (h.2 y)
theorem dir_meet_eq {P Q : Region n} (cp : closed P) (cq : closed Q) {o : Pt n} (po : P o) (qo : Q o) (x : Pt n) :
    dir (meet P Q) x ↔ meet (dir P) (dir Q) x := by
  rw [translate_to_point (meet_closed cp cq) (show meet P Q o from ⟨po,qo⟩) x]
  exact and_congr (translate_to_point cp po x).symm (translate_to_point cq qo x).symm
end FlatSet
end Trades
