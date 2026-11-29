import GapsTripleQuarter

namespace Trades.FlatSet

theorem triple_switch (A B C : Region n) : symDiff (symDiff A B) C=symDiff (symDiff B A) C := by
  funext x; apply propext
  by_cases a : A x <;> by_cases b : B x <;> by_cases c : C x <;> simp [symDiff,a,b,c]

theorem triple_rotate (A B C : Region n) : symDiff (symDiff A B) C=symDiff (symDiff B C) A := by
  funext x; apply propext
  by_cases a : A x <;> by_cases b : B x <;> by_cases c : C x <;> simp [symDiff,a,b,c]

theorem large_pair_result {A B C : Region n} (a : FlatOfSize h A) (b : FlatOfSize h B) (c : FlatOfSize h C)
    (big : 3*(2:Int)^h<2*card (symDiff (symDiff A B) C))
    (large : (2:Int)^h≤2*card (meet A B)) : Result h (symDiff (symDiff A B) C) := by
  by_cases eq : 2*card (meet A B)=(2:Int)^h
  · exact Or.inl ⟨symDiff A B,C,xor_half_flat a b eq,c,fun _ => Iff.rfl⟩
  · have ab := large_overlap a.affine b.affine (by rw [a.size]; omega)
    have ba := large_overlap b.affine a.affine (by rw [b.size,meet_comm B A]; omega)
    have e (x) : symDiff (symDiff A B) C x ↔ C x := by
      have same : A x ↔ B x := ⟨ab x,ba x⟩
      simp [symDiff,same]
    rw [card_eq e,c.size] at big
    have pos := pow_two_pos_gap h
    omega

theorem triple_result (A B C : Region n) (a : FlatOfSize h A) (b : FlatOfSize h B) (c : FlatOfSize h C)
    (big : 3*(2:Int)^h<2*card (symDiff (symDiff A B) C))
    (small : card (symDiff (symDiff A B) C)<2*(2:Int)^h) : Result h (symDiff (symDiff A B) C) := by
  let D : Int := 2^h
  let X := card (meet A B)
  let Y := card (meet A C)
  let Z := card (meet B C)
  let S := symDiff (symDiff A B) C
  have xy : S=symDiff (symDiff A C) B := (triple_switch A B C).trans (triple_rotate B A C)
  have yz : S=symDiff (symDiff B C) A := triple_rotate A B C
  have yx : S=symDiff (symDiff B A) C := triple_switch A B C
  have zy : S=symDiff (symDiff C A) B := xy.trans (triple_switch A C B)
  change 3*D<2*card S at big; change card S<2*D at small; change Result h S
  by_cases lx : D≤2*X
  · exact large_pair_result a b c big lx
  by_cases ly : D≤2*Y
  · rw [xy] at big ⊢; exact large_pair_result a c b big ly
  by_cases lz : D≤2*Z
  · rw [yz] at big ⊢; exact large_pair_result b c a big lz
  have dx : 4*X≤D := by have e := dyadic_refine (meet_closed a.affine b.affine) 1 h (by change 2*X<D; omega); change 2*(2*X)≤D at e; omega
  have dy : 4*Y≤D := by have e := dyadic_refine (meet_closed a.affine c.affine) 1 h (by change 2*Y<D; omega); change 2*(2*Y)≤D at e; omega
  have dz : 4*Z≤D := by have e := dyadic_refine (meet_closed b.affine c.affine) 1 h (by change 2*Z<D; omega); change 2*(2*Z)≤D at e; omega
  have px : 4*X=D ∨ 8*X≤D := by
    by_cases e : 4*X=D
    · exact Or.inl e
    · have l := dyadic_refine (meet_closed a.affine b.affine) 2 h (by change 4*X<D; omega)
      change 2*(4*X)≤D at l; omega
  have py : 4*Y=D ∨ 8*Y≤D := by
    by_cases e : 4*Y=D
    · exact Or.inl e
    · have l := dyadic_refine (meet_closed a.affine c.affine) 2 h (by change 4*Y<D; omega)
      change 2*(4*Y)≤D at l; omega
  have pz : 4*Z=D ∨ 8*Z≤D := by
    by_cases e : 4*Z=D
    · exact Or.inl e
    · have l := dyadic_refine (meet_closed b.affine c.affine) 2 h (by change 4*Z<D; omega)
      change 2*(4*Z)≤D at l; omega
  have wt := triple_weight A B C
  rw [a.size,b.size,c.size] at wt
  change card S=D+D+D-2*(X+Y+Z)+4*card (meet (meet A B) C) at wt
  have non := card_nonneg (meet (meet A B) C)
  have two : (4*X=D ∧ 4*Y=D) ∨ (4*X=D ∧ 4*Z=D) ∨ (4*Y=D ∧ 4*Z=D) := by omega
  rcases two with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · exact triple_quarters A B C a b c p q dz big small
  · rw [yx] at big small ⊢
    exact triple_quarters B A C b a c (by rw [meet_comm B A]; exact p) q dy big small
  · rw [zy] at big small ⊢
    exact triple_quarters C A B c a b (by rw [meet_comm C A]; exact p) (by rw [meet_comm C B]; exact q) dx big small

theorem pair_toggle_step : PairToggleStep := by
  intro n h u G code pair heavier small
  let v := toggleFlat n h u G
  by_cases light : 2*sum n u<3*(2:Int)^h
  · have w := binary_first_gap n h u code light
    obtain ⟨P,p⟩ := binary_minimum_flat n h u code w
    left; refine ⟨P,G,fun x => ?_⟩
    change (u x+flatIndicator h n G x)%2=_
    rw [p]; omega
  obtain ⟨P,Q,pair⟩ := pair
  let A := ofFlat P
  let B := ofFlat Q
  let C := ofFlat G
  let S := symDiff (symDiff A B) C
  have eu (x) : u x=ind (symDiff A B) x := by
    rw [pair,ind_xor,ofFlat_ind,ofFlat_ind]
  have ev (x) : v x=ind S x := by
    change (u x+flatIndicator h n G x)%2=ind (symDiff (symDiff A B) C) x
    rw [ind_xor,eu,ofFlat_ind]; omega
  have wv : sum n v=card S := congrArg (sum n) (funext ev)
  change sum n u<sum n v at heavier
  change sum n v<_ at small
  have res : Result h S := triple_result A B C (standard_flat P) (standard_flat Q) (standard_flat G) (by change 3*(2:Int)^h < 2*card S; omega) (by change card S < 2*(2:Int)^h; omega)
  rcases res with ⟨X,Y,fx,fy,rep⟩|⟨F,f,sub,floor⟩
  · obtain ⟨X',ex⟩ := param fx.affine fx.size
    obtain ⟨Y',ey⟩ := param fy.affine fy.size
    have eX : X=ofFlat X' := funext (fun x => propext (ex x))
    have eY : Y=ofFlat Y' := funext (fun x => propext (ey x))
    have es : S=symDiff X Y := funext (fun x => propext (rep x))
    left; refine ⟨X',Y',fun x => ?_⟩
    change v x=_
    rw [ev,es,eX,eY,ind_xor,ofFlat_ind,ofFlat_ind]
  · obtain ⟨F',ef⟩ := param f.affine f.size
    right; refine ⟨F',?_,by change _≤4*sum n v; omega⟩
    intro x out
    have outside : ¬ S x := fun sx => out ((ef x).mp (sub x sx))
    change v x=0; rw [ev,ind_false outside]

end Trades.FlatSet
