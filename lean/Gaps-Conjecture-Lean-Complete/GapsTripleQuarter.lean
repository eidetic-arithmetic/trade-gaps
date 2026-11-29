import GapsTriple

namespace Trades.FlatSet

/-- Two quarter intersections meet at A. If the triple crosses the span
    of A and B, exchange two parallel half-flats to obtain a pair. -/
theorem triple_quarters (A B C : Region n) (a : FlatOfSize h A) (b : FlatOfSize h B) (c : FlatOfSize h C)
    (ab : 4*card (meet A B)=(2:Int)^h) (ac : 4*card (meet A C)=(2:Int)^h)
    (bc : 4*card (meet B C)≤(2:Int)^h)
    (big : 3*(2:Int)^h < 2*card (symDiff (symDiff A B) C))
    (small : card (symDiff (symDiff A B) C)<2*(2:Int)^h) : Result h (symDiff (symDiff A B) C) := by
  let D : Int := 2^h
  let J := meet A B
  let V := symDiff A B
  let S := symDiff V C
  let T := card (meet B C)
  let Z := card (meet J C)
  have pos : 0<D := pow_two_pos_gap h
  have eq := triple_weight A B C
  rw [a.size,b.size,c.size] at eq
  change card S = D+D+D-2*(card J+card (meet A C)+T)+4*Z at eq
  change 4*card J=D at ab
  change 4*card (meet A C)=D at ac
  change 4*T≤D at bc
  change 3*D<2*card S at big
  change card S<2*D at small
  have znn : 0≤Z := card_nonneg _
  have tpos : 2*Z<T := by omega
  have denseSize : 7*D≤4*card S := by
    by_cases ts : 4*T<D
    · have ds := dyadic_refine (meet_closed b.affine c.affine) 2 h ts
      change 2*(4*T)≤D at ds; omega
    · have nz : 0<Z := by omega
      have ds := quarter_cross_lower a b c ab ac nz
      change D≤16*Z at ds; omega
  obtain ⟨o,oj⟩ := witness_of_pos J (by omega)
  let F := join A B o
  have ff : FlatOfSize (h+2) F := quarter_join a b ab oj.1 oj.2
  have incF := join_contains (P:=A) (Q:=B) oj.1 oj.2
  have vf (x) : V x → F x := by rintro (l|r); exact incF.1 x l.1; exact incF.2 x r.1
  by_cases cIn : ∀ x, C x → F x
  · right
    refine ⟨F,ff,?_,denseSize⟩
    rintro x (v|c)
    · exact vf x v.1
    · exact cIn x c.1
  let H := meet C F
  have ch : closed H := meet_closed c.affine ff.affine
  let M := card (meet V C)
  have vsize := xor_count A B
  rw [a.size,b.size] at vsize
  change card V = D+D-2*card J at vsize
  have ssize := xor_count V C
  rw [c.size] at ssize
  change card S=card V+D-2*M at ssize
  have mlo : D<4*M := by omega
  have mhi : 2*M<D := by omega
  have mle : M≤card H := card_le (fun x (hx : meet V C x) => (show H x from ⟨hx.2,vf x hx.1⟩))
  have hsmall : card H<D := by
    have sub : ∀ x, H x → C x := fun _ e => e.1
    have le := card_le sub
    rw [c.size] at le
    by_cases equal : card H=D
    · have same := subset_of_same_card sub (equal.trans c.size.symm)
      exact False.elim (cIn (fun x hx => (same x hx).2))
    · omega
  have hhalf : 2*card H=D := by
    have bound := dyadic_refine ch 0 h (by simpa [D] using hsmall)
    change 2*(1*card H)≤D at bound
    by_cases eqh : 2*card H=D
    · exact eqh
    · have cut := dyadic_refine ch 1 h (by change 2*card H<D; omega)
      change 2*(2*card H)≤D at cut
      omega
  have jc : closed J := meet_closed a.affine b.affine
  have jb (x) : J x → B x := fun hx => hx.2
  have ja (x) : J x → A x := fun hx => hx.1
  have outsidePeriod : ∃ s, dir J s ∧ ¬dir C s := by
    apply Classical.byContradiction
    intro no
    have dc (s) (ds : dir J s) : dir C s := Classical.byContradiction (fun ne => no ⟨s,ds,ne⟩)
    obtain ⟨v,bcv⟩ := witness_of_pos (meet B C) (by change 0<T; omega)
    have sub (s) (ds : dir J s) : dir (meet B C) s :=
      dir_meet B C s ⟨dir_of_sub jc b.affine jb oj ds,dc s ds⟩
    have bound := coset_card_le jc (meet_closed b.affine c.affine) oj bcv sub
    change card J≤T at bound
    have zpos : 0<Z := by omega
    obtain ⟨v,jcv⟩ := witness_of_pos (meet J C) zpos
    have allC {x} (hx : J x) : C x := coset_inclusion jc jcv.1 jcv.2 dc hx
    have le : card J≤Z := card_le (fun x (hx : J x) => (show meet J C x from ⟨hx,allC hx⟩))
    omega
  obtain ⟨s,period,notC⟩ := outsidePeriod
  have pA := dir_of_sub jc a.affine ja oj period
  have pB := dir_of_sub jc b.affine jb oj period
  have pV : dir V s := by
    intro x; change ((_ ∧ ¬_) ∨ (_ ∧ ¬_)) ↔ ((_ ∧ ¬_) ∨ (_ ∧ ¬_))
    rw [← pA x,← pB x]
  have notH : ¬dir H s := by
    intro ph
    obtain ⟨y,hy⟩ := witness_of_pos H (by omega)
    exact notC (dir_of_sub ch c.affine (fun _ (e : H _) => e.1) hy ph)
  let K := sheets H s
  have ksize := sheets_sum ch notH
  change card K=2*card H at ksize
  have kflat : FlatOfSize h K := ⟨sheets_closed ch s,by omega⟩
  have ck : card (meet C K)=card H := by
    apply card_eq; intro x
    constructor
    · rintro ⟨cx,hx|sh⟩
      · exact hx
      · exact False.elim (disjoint_shift c.affine notC cx sh.1)
    · intro hx; exact ⟨hx.1,Or.inl hx⟩
  have ckFlat := xor_half_flat c kflat (by rw [ck]; exact hhalf)
  have vk := sheets_inter ch notH pV
  change card (meet V K)=2*card (meet V H) at vk
  have vh : card (meet V H)=M := by
    apply card_eq; intro x
    exact ⟨fun e => ⟨e.1,e.2.1⟩,fun e => ⟨e.1,e.2,vf _ e.1⟩⟩
  rw [vh] at vk
  have vkw := xor_count V K
  rw [vk,kflat.size] at vkw
  change card (symDiff V K) = card V+D-2*(2*M) at vkw
  have vkFlat := small_region (xor_even (xor_even (flat_even a) (flat_even b)) (flat_even kflat))
    (by omega : 0<card (symDiff V K)) (by change 2*card (symDiff V K)<3*D; omega)
  left
  refine ⟨symDiff V K,symDiff C K,vkFlat,ckFlat,?_⟩
  intro x
  change symDiff V C x ↔ _
  by_cases v : V x <;> by_cases c : C x <;> by_cases k : K x <;> simp [symDiff,v,c,k]

end Trades.FlatSet
