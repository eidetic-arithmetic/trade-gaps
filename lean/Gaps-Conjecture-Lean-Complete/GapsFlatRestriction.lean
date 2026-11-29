import GapsToggle

namespace Trades

theorem qplus_assoc (n : Nat) (a b c : Pt n) :
    plus n (plus n a b) c = plus n a (plus n b c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨i,a⟩ := a; obtain ⟨j,b⟩ := b; obtain ⟨k,c⟩ := c
    simp [plus,ih,Bool.xor_assoc]

theorem qdot_ext (n : Nat) (x y : Pt n) (H : ∀ s, dot n s x=dot n s y) : x=y := by
  induction n with
  | zero => cases x; cases y; rfl
  | succ n ih =>
    obtain ⟨b,x⟩ := x; obtain ⟨c,y⟩ := y
    apply Prod.ext
    · have e := H (true,origin n)
      simpa [dot,qdot_origin] using e
    · exact ih x y (fun s => by simpa [dot] using H (false,s))

theorem AffineEmbedding.ternary (A : AffineEmbedding k n) (x y z : Pt k) :
    A.key (plus k (plus k x y) z) = plus n (plus n (A.key x) (A.key y)) (A.key z) := by
  apply qdot_ext
  intro s
  obtain ⟨u,c,e⟩ := A.pullback s
  simp only [qdot_second,e]
  cases c <;> cases dot k u x <;> cases dot k u y <;> cases dot k u z <;> rfl

def AffineEmbedding.trans (B : AffineEmbedding k r) (A : AffineEmbedding r n) : AffineEmbedding k n where
  key x := A.key (B.key x)
  injective x y e := B.injective x y (A.injective _ _ e)
  pullback := by
    intro s
    obtain ⟨u,c,hu⟩ := A.pullback s
    obtain ⟨v,d,hv⟩ := B.pullback u
    exact ⟨v,c ^^ d,fun x => by rw [hu,hv,Bool.xor_assoc]⟩

def bitDiff (n : Nat) (v : Pt n → Int) (a : Pt n) : Pt n → Int :=
  oddTable n (fun x => v x+v (plus n a x))

theorem bitDiff_binary (n : Nat) (v : Pt n → Int) (a x : Pt n) :
    bitDiff n v a x=0 ∨ bitDiff n v a x=1 := by dsimp [bitDiff,oddTable]; omega

theorem bitDiff_even (n h : Nat) (v : Pt n → Int) (a : Pt n) (C : EvenMoments n h v) :
    EvenMoments n (h+1) (bitDiff n v a) :=
  fun s hs => (inc_mod2_gap _ _ _).trans (even_difference_gap _ _ _ a C s hs)

theorem bitDiff_restrict (B : AffineEmbedding k n) (v : Pt n → Int) (a : Pt k) :
    bitDiff k (fun x => v (B.key x)) a =
    fun x => bitDiff n v (plus n (B.key a) (B.key (origin k))) (B.key x) := by
  funext x
  dsimp [bitDiff,oddTable]
  have t := B.ternary a (origin k) x
  rw [qplus_origin] at t
  rw [t]

/-- Vanishing of all iterated differences of order d+1. -/
def DifferenceDegree (n : Nat) : Nat → (Pt n → Int) → Prop
  | 0, v => ∀ x y, v x%2 = v y%2
  | d+1, v => ∀ a, DifferenceDegree n d (bitDiff n v a)

theorem difference_minimum (n d : Nat) (v : Pt n → Int) (B : ∀ x, v x=0 ∨ v x=1)
    (non : ∃ x, v x=1) (deg : DifferenceDegree n d v) : (2:Int)^n ≤ (2:Int)^d * sum n v := by
  induction d generalizing v with
  | zero =>
    obtain ⟨p,hp⟩ := non
    have one (x) : v x=1 := by
      have e := deg x p; rcases B x with e'|e' <;> omega
    rw [funext one,sum_const]
    simp
  | succ d ih =>
    by_cases allOne : ∀ x, v x=1
    · rw [funext allOne,sum_const,Int.mul_one,Int.mul_comm]
      have pos := pow_two_pos_gap (d+1)
      have e := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ (2:Int)^(d+1)) (Int.le_of_lt (pow_two_pos_gap n))
      simpa using e
    · have nz : ∃ x, v x=0 := by
        apply Classical.byContradiction
        intro no
        exact allOne (fun x => (B x).resolve_left (fun e => no ⟨x,e⟩))
      obtain ⟨p,hp⟩ := non; obtain ⟨q,hq⟩ := nz
      let a := plus n q p
      have aq : plus n a q=p := by dsimp [a]; rw [qplus_comm n (plus n q p) q,qplus_invol]
      have dn : bitDiff n v a q=1 := by simp [bitDiff,oddTable,aq,hq,hp]
      have minimum := ih (bitDiff n v a) (bitDiff_binary n v a) ⟨q,dn⟩ (deg a)
      have pt (x) : bitDiff n v a x ≤ v x+v (plus n a x) := by
        dsimp [bitDiff,oddTable]
        rcases B x with e|e <;> rcases B (plus n a x) with f|f <;> omega
      have w := sum_le n _ _ pt
      rw [sum_add,qsum_translate] at w
      have le := Int.mul_le_mul_of_nonneg_left w (Int.le_of_lt (pow_two_pos_gap d))
      rw [Int.mul_add] at le
      rw [Int.pow_succ,Int.mul_right_comm]
      omega

theorem degree_complement_two (n : Nat) (v : Pt n → Int) (H : DifferenceDegree n 2 v) :
    DifferenceDegree n 2 (fun x => 1-v x) := by
  intro a
  have eq : bitDiff n (fun x => 1-v x) a = bitDiff n v a := by
    funext x; dsimp [bitDiff,oddTable]; omega
  rw [eq]
  exact H a

/-- Any affine restriction to a subflat of a supported binary word on an
    (h+2)-flat has degree at most two. This uses only the minimum bound. -/
theorem degree_two_on_subflat (F : AffineEmbedding (h+2) n) (B : AffineEmbedding k n)
    (contained : ∀ x, ∃ q, F.key q=B.key x) (u : Pt n → Int)
    (mom : EvenMoments n h u) (inside : ∀ y, (¬ ∃ q, F.key q=y) → u y=0) :
    DifferenceDegree k 2 (fun x => u (B.key x)) := by
  let direction := fun a : Pt k => plus n (B.key a) (B.key (origin k))
  have stays (a : Pt k) (y : Pt n) (out : ¬ ∃ p, F.key p=y) :
      ¬ ∃ p, F.key p=plus n (direction a) y := by
    intro ⟨p,ep⟩
    obtain ⟨q,eq⟩ := contained a
    obtain ⟨r,er⟩ := contained (origin k)
    apply out
    refine ⟨plus _ (plus _ q r) p,?_⟩
    rw [F.ternary,eq,er,ep]
    exact qplus_invol _ _ _
  have step (v : Pt n → Int) (a : Pt k) (hv : ∀ y, (¬ ∃ q, F.key q=y) → v y=0) :
      ∀ y, (¬ ∃ q, F.key q=y) → bitDiff n v (direction a) y=0 := by
    intro y out
    simp [bitDiff,oddTable,hv y out,hv _ (stays a y out)]
  intro a b x y
  rw [bitDiff_restrict,bitDiff_restrict]
  let v1 := bitDiff n u (direction a)
  let v2 := bitDiff n v1 (direction b)
  let c := plus k x y
  let v3 := bitDiff n v2 (direction c)
  have ev3 := bitDiff_even n (h+2) v2 (direction c) (bitDiff_even n (h+1) v1 (direction b)
    (bitDiff_even n h u (direction a) mom))
  have in3 := step v2 c (step v1 b (step u a inside))
  have zero (p : Pt n) : v3 p=0 := by
    rcases bitDiff_binary n v2 (direction c) p with e|e
    · exact e
    · have mn := binary_code_minimum n (h+3) v3 ⟨bitDiff_binary n v2 _,⟨p,e⟩,ev3⟩
      have up := sum_le n v3 (flatIndicator (h+2) n F) (by
        intro z; by_cases hz : ∃ q, F.key q=z
        · rw [(flat_indicator_one_iff _ _ _ _).mpr hz]
          rcases bitDiff_binary n v2 (direction c) z with ee|ee <;> change v3 z=_ at ee <;> omega
        · have iz : v3 z=0 := in3 z hz
          rw [iz]; rcases flatIndicator_binary _ _ F z with ee|ee <;> omega)
      rw [flat_size] at up
      rw [Int.pow_succ] at mn
      have pos := pow_two_pos_gap (h+2)
      omega
  have atx := zero (B.key x)
  have inv : plus k c x=y := by dsimp [c]; rw [qplus_comm k (plus k x y) x,qplus_invol]
  have loc := congrFun (bitDiff_restrict B v2 c) x
  change bitDiff k (fun x => v2 (B.key x)) c x = v3 (B.key x) at loc
  rw [atx] at loc
  dsimp [bitDiff,oddTable] at loc
  rw [inv] at loc
  change v2 (B.key x)%2=v2 (B.key y)%2
  omega

end Trades
