import Binomial
namespace Trades
private theorem small3 (w : List Int) (hi : walk w (probe 1 3) 0 < 0) :
    ∀ a ∈ w, mag a ≤ 2 := by
  intro a ha
  by_cases h : mag a ≤ 2
  · exact h
  · have h1 : 0 ≤ walk [a] (probe 1 3) 0 := by
      simp [walk,probe_even,probe]; unfold mag at *; split at * <;> omega
    have pp := List.perm_cons_erase ha
    have eqn := walk_perm (pp.trans (List.perm_append_comm : ([a]++w.erase a).Perm (w.erase a++[a]))) (probe 1 3) 0
    have hh := extra (w.erase a) [a] 1 3 (by decide) h1
    omega

private theorem front3 {p q r s : Nat} (hp : p ≤ r) (hq : q ≤ s)
    (h : 0 ≤ walk (onesTwos p q) (probe 1 3) 0) :
    0 ≤ walk (onesTwos r s) (probe 1 3) 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hq
  have e : (onesTwos (p+i) (q+j)).Perm (onesTwos i j ++ onesTwos p q) := by
    apply List.perm_iff_count.mpr
    intro a; simp [onesTwos, List.count_replicate]; split <;> split <;> omega
  rw [walk_perm e]; exact extra _ _ _ _ (by decide) h

-- (ones,twos,numerator,denominator).
def upperRows : List (Nat × Nat × Int × Int) :=
  [(6,1,5,2),(2,2,5,2),(12,0,693,256),(14,0,3003,1024),(8,1,175,64),
   (10,1,189,64),(4,2,11,4),(6,2,95,32)]

private def certifiedRow (p q : Nat) : Bool :=
  upperRows.any fun (a,b,k,l) => a==p && b==q && decide (fast p q l k = 0)

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem upper_patterns (p q : Nat) (ev : p%2=0) (lo : 0 ≤ walk (onesTwos p q) (probe 2 5) 0)
    (hi : walk (onesTwos p q) (probe 1 3) 0 < 0) : certifiedRow p q = true := by
  have hb : p < 16 := by
    by_cases h : p<16
    · exact h
    · have := front3 (p:=16) (q:=0) (by omega : 16≤p) (Nat.zero_le q) (by rw [fast_eq]; decide +kernel); omega
  have hc : q < 3 := by
    by_cases h : q<3
    · exact h
    · have := front3 (p:=0) (q:=3) (Nat.zero_le p) (by omega : 3≤q) (by rw [fast_eq]; decide +kernel); omega
  have finiteCheck : ∀ (i : Fin 16) (j : Fin 3), i.val%2=0 →
      0 ≤ fast i.val j.val 2 5 →
      fast i.val j.val 1 3 < 0 →
      certifiedRow i.val j.val = true := by decide +kernel
  rw [fast_eq] at lo hi
  exact finiteCheck ⟨p,hb⟩ ⟨q,hc⟩ ev lo hi

theorem upper_band (n) (f : Pt n → Int) (T : Trade n (n-1) f)
    (lo : (2:Int)^n *5 ≤ 2*(2*mass n f)) (hi : 2*mass n f < (2:Int)^n*3) :
    ∃ (p q : Nat) (k l : Int), (p,q,k,l) ∈ upperRows ∧ p+q≤n+1 ∧
      l*(2*mass n f)=2^n*k := by
  obtain ⟨c,w,rep⟩ := normal_form n f T
  let v := c::coeffs n w
  have E (k l : Int) : walk v (probe k l) 0 = 2*(k*(2*mass n f)-2^n*l) :=
    (model_score n f w c rep k l).trans (by rw [score_formula])
  have hu : walk v (probe 1 3) 0 < 0 := by rw [E]; omega
  have hd : 0 ≤ walk v (probe 2 5) 0 := by rw [E]; omega
  obtain ⟨p,q,s,hs,hl,he,hw⟩ := normalize v (small3 v hu)
  have e := rep (origin n); rw [eval_origin] at e
  change (c+(coeffs n w).sum)%2 = _ at he
  have pn : p%2=0 := by omega
  have len : v.length = n+1 := by simp [v,coeffs_size]
  rw [hw] at hu hd
  have nonneg : 0 ≤ walk (onesTwos p q) (probe 2 5) 0 := by
    by_cases h : 0≤walk (onesTwos p q) (probe 2 5) 0
    · exact h
    · have := Int.mul_neg_of_pos_of_neg hs (by omega : walk (onesTwos p q) (probe 2 5) 0 < 0); omega
  have neg : walk (onesTwos p q) (probe 1 3) 0 < 0 := by
    by_cases h : walk (onesTwos p q) (probe 1 3) 0 < 0
    · exact h
    · have := Int.mul_nonneg (by omega : 0≤s) (by omega : 0≤walk (onesTwos p q) (probe 1 3) 0); omega
  obtain ⟨⟨a,b,k,l⟩,hm,h⟩ := List.any_eq_true.mp (upper_patterns p q pn nonneg neg)
  simp at h
  obtain ⟨⟨rfl,rfl⟩,hz⟩ := h
  have eqn := E l k; rw [hw,fast_eq,hz,Int.mul_zero] at eqn
  exact ⟨_,_,_,_,hm,by omega,by omega⟩
end Trades
