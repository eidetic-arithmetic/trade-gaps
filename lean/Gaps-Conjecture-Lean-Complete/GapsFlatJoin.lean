import GapsFlatSets

namespace Trades.FlatSet

theorem sum_over_shifts (P Q : Region n) :
    sum n (fun a => card (meet P (shift a Q))) = card P * card Q := by
  have term (a : Pt n) : card (meet P (shift a Q)) = conv n (ind P) (ind Q) a := by
    unfold card conv
    congr 1; funext x; rw [ind_meet]
    change _ * ind Q (plus n a x)=_
    rw [qplus_comm n a x]
  rw [funext term,qconv_sum]; rfl

theorem join_closed {P Q : Region n} (cp : closed P) (cq : closed Q) (o : Pt n) : closed (join P Q o) := by
  rintro _ _ _ ⟨a,b,pa,qb,rfl⟩ ⟨c,d,pc,qd,rfl⟩ ⟨e,f,pe,qf,rfl⟩
  refine ⟨plus _ (plus _ a c) e,plus _ (plus _ b d) f,cp _ _ _ pa pc pe,cq _ _ _ qb qd qf,?_⟩
  have perm (x y z w : Pt n) : plus n (plus n (plus n x o) y) (plus n (plus n z o) w) =
      plus n (plus n x z) (plus n y w) := by
    rw [qplus_shuffle (plus n x o) y (plus n z o) w,qplus_shuffle x o z o,qplus_self,qplus_origin]
  rw [perm,qplus_shuffle (plus n a c) (plus n b d) (plus n e o) f,qplus_assoc n (plus n a c) e o]

theorem join_contains {P Q : Region n} {o : Pt n} (po : P o) (qo : Q o) :
    (∀ x, P x → join P Q o x) ∧ (∀ x, Q x → join P Q o x) := by
  constructor
  · intro x hx; exact ⟨x,o,hx,qo,by rw [qplus_assoc,qplus_self,qplus_origin]⟩
  · intro x hx; exact ⟨o,x,po,hx,by rw [qplus_self,qplus_comm,qplus_origin]⟩

theorem join_card {P Q : Region n} (cp : closed P) (cq : closed Q) {o : Pt n} (po : P o) (qo : Q o) :
    card (meet P Q)*card (join P Q o)=card P*card Q := by
  let J := join P Q o
  let I := card (meet P Q)
  have term (a : Pt n) : card (meet P (shift a Q)) = I*ind J (plus n o a) := by
    by_cases hit : ∃ p, P p ∧ Q (plus n a p)
    · obtain ⟨p,hp,hq⟩ := hit
      have j : J (plus n o a) := by
        refine ⟨p,plus n a p,hp,hq,?_⟩
        rw [qplus_comm n a p,qplus_cancel4,qplus_comm n o a]
      rw [ind_true j,Int.mul_one]
      exact (translate_meet_card cp cq p hp hq).trans (common_card cp cq po qo).symm
    · have zero (p : Pt n) : ind (meet P (shift a Q)) p=0 := ind_false (fun e => hit ⟨p,e⟩)
      have out : ¬J (plus n o a) := by
        rintro ⟨p,q,hp,hq,eq⟩
        have v := congrArg (plus n o) eq
        rw [qplus_invol,qplus_comm n p o,← qplus_assoc,qplus_invol] at v
        apply hit; refine ⟨p,hp,?_⟩
        rw [v,qplus_comm n (plus n p q) p,qplus_invol]; exact hq
      rw [ind_false out,Int.mul_zero]
      unfold card; rw [funext zero,sum_const,Int.mul_zero]
  have s := sum_over_shifts P Q
  rw [funext term,sum_scale,qsum_translate n o (ind J)] at s
  exact s

theorem intersect_size_bound {P Q F : Region n} (cp : closed P) (cq : closed Q) (cf : closed F)
    (pf : ∀ x, P x → F x) (qf : ∀ x, Q x → F x) {o : Pt n} (po : P o) (qo : Q o) :
    card P*card Q ≤ card (meet P Q)*card F := by
  rw [← join_card cp cq po qo]
  apply Int.mul_le_mul_of_nonneg_left _ (card_nonneg _)
  apply card_le
  rintro _ ⟨a,b,ha,hb,rfl⟩
  exact cf a o b (pf _ ha) (pf _ po) (qf _ hb)

theorem dir_card {P : Region n} (cp : closed P) {p : Pt n} (hp : P p) : card (dir P)=card P :=
  (card_eq (translate_to_point cp hp)).trans (card_shift p P)

theorem subset_of_same_card {P Q : Region n} (sub : ∀ x, P x → Q x) (eq : card P=card Q) :
    ∀ x, Q x → P x := by
  intro x hx
  by_cases h : P x
  · exact h
  · have bound := sum_le n (fun y => ind P y+(if x=y then (1:Int) else 0)) (ind Q) (by
      intro y; by_cases e : x=y
      · subst y; simp [ind_true hx,ind_false h]
      · by_cases py : P y
        · simp [e,ind_true py,ind_true (sub y py)]
        · simp [e,ind_false py,ind_nonneg])
    rw [sum_add,atom_sum] at bound
    change card P+1≤card Q at bound
    omega

/-- For affine subsets, an overlap larger than half forces inclusion. -/
theorem large_overlap {P Q : Region n} (cp : closed P) (cq : closed Q)
    (h : card P < 2*card (meet P Q)) : ∀ x, P x → Q x := by
  have pp := card_nonneg P
  have le := card_le (P:=meet P Q) (Q:=P) (fun _ e => e.1)
  have eq : card (meet P Q)=card P := by
    rcases affine_card cp with z|⟨j,ej⟩
    · omega
    rcases affine_card (meet_closed cp cq) with z|⟨k,ek⟩
    · omega
    have kj := power_exponent_le (a:=k) (b:=j) (by omega)
    by_cases p : k=j
    · rw [ek,ej,p]
    · have o := pow_two_mono_gap (k+1) j (by omega)
      rw [Int.pow_succ] at o
      omega
  intro x hx
  exact (subset_of_same_card (P:=meet P Q) (Q:=P) (fun _ e => e.1) eq x hx).2

end Trades.FlatSet
