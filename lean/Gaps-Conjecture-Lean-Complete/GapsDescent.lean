import GapsFiber

namespace Trades

private def bitParity (v : Int) : Bool := decide (v%2=1)

private theorem parity_xor (a b c d : Int) (e : (a+b+c+d)%2=0) :
    bitParity d = (bitParity a ^^ bitParity b ^^ bitParity c) := by
  by_cases p : a%2=1 <;> by_cases q : b%2=1 <;> by_cases r : c%2=1
  all_goals simp [bitParity,p,q,r] <;> omega

private theorem degree_one_parity (n : Nat) (f : Pt (n+1) → Int) (C : EvenMoments (n+1) n f)
    (x y z : Pt (n+1)) : bitParity (f (plus _ (plus _ x y) z)) =
      (bitParity (f x) ^^ bitParity (f y) ^^ bitParity (f z)) := by
  let a := plus (n+1) x y
  have tr := even_difference_gap _ _ f a C
  have e := full_even_constant _ _ tr x z
  change (f x + f (plus _ a x))%2=(f z+f (plus _ a z))%2 at e
  have ax : plus _ a x=y := by
    dsimp [a]; rw [qplus_comm _ (plus _ x y) x,qplus_invol]
  rw [ax] at e
  apply parity_xor
  change (f x+f y+f z+f (plus _ a z))%2=0
  omega

private theorem fiber_bit_affine (p : AxisProjection n h) (i : Axis n) (u : Pt n → Int)
    (C : EvenMoments n h u) (x y z : Pt h) :
    bitParity (p.push (i.mask u) (plus _ (plus _ x y) z)) =
      (bitParity (p.push (i.mask u) x) ^^ bitParity (p.push (i.mask u) y) ^^ bitParity (p.push (i.mask u) z)) := by
  cases h with
  | zero => cases x; cases y; cases z; simp only [plus]; cases bitParity (p.push (i.mask u) ()) <;> rfl
  | succ h => exact degree_one_parity _ _ (p.push_even _ (i.mask_even u C)) x y z

private def matchesFiber (p : AxisProjection n h) (u : Pt n → Int) (y : Pt n) : Prop :=
  ∀ i : Axis n, i.bit y=bitParity (p.push (i.mask u) (p.key y))

private noncomputable def graphTable (p : AxisProjection n h) (u : Pt n → Int) (y : Pt n) : Int :=
  @ite Int (matchesFiber p u y) (Classical.propDecidable _) 1 0

private theorem graph_one (p : AxisProjection n h) (u : Pt n → Int) (y : Pt n) :
    graphTable p u y=1 ↔ matchesFiber p u y := by
  classical
  by_cases e : matchesFiber p u y <;> simp [graphTable,e]

private theorem graph_binary (p : AxisProjection n h) (u : Pt n → Int) (y : Pt n) :
    graphTable p u y=0 ∨ graphTable p u y=1 := by
  classical
  by_cases e : matchesFiber p u y <;> simp [graphTable,e]

private theorem graph_closed (p : AxisProjection n h) (u : Pt n → Int) (C : EvenMoments n h u) :
    AffineClosed n (graphTable p u) := by
  intro x y z hx hy hz
  apply (graph_one _ _ _).mpr
  intro i
  rw [i.bit_plus,i.bit_plus,p.key_plus,p.key_plus,fiber_bit_affine p i u C,
    (graph_one _ _ _).mp hx i,(graph_one _ _ _).mp hy i,(graph_one _ _ _).mp hz i]

private theorem graph_injective (p : AxisProjection n h) (u : Pt n → Int) (x y : Pt n)
    (hx : graphTable p u x=1) (hy : graphTable p u y=1) (eq : p.key x=p.key y) : x=y := by
  apply axis_ext
  intro i
  rw [(graph_one _ _ _).mp hx i,(graph_one _ _ _).mp hy i,eq]

private theorem fiber_nonneg (p : AxisProjection n h) (v : Pt n → Int) (nn : ∀ x, 0≤v x) (s : Pt h) :
    0≤p.push v s := by
  rw [p.push_fiber]
  apply qsum_nonneg
  intro x; split <;> simp [nn]

private theorem positive_fiber (p : AxisProjection n h) (u : Pt n → Int)
    (bin : ∀ y, u y=0 ∨ u y=1) (s : Pt h) (pos : 0<p.push u s) :
    ∃ y, p.key y=s ∧ u y=1 := by
  rw [p.push_fiber] at pos
  obtain ⟨y,hy⟩ := qsum_pos_exists _ _ pos
  refine ⟨y,?_⟩
  by_cases e : p.key y=s
  · simp [e] at hy
    exact ⟨e,(bin y).resolve_left (by omega)⟩
  · simp [e] at hy

private theorem unit_fiber_unique (p : AxisProjection n h) (u : Pt n → Int)
    (bin : ∀ y, u y=0 ∨ u y=1) (s : Pt h) (one : p.push u s=1)
    (x y : Pt n) (ex : p.key x=s) (ey : p.key y=s) (hx : u x=1) (hy : u y=1) : x=y := by
  by_cases eq : x=y
  · exact eq
  · have t := qsum_two n (fun z => if p.key z=s then u z else 0)
        (by intro z; rcases bin z with e|e <;> simp [e] <;> split <;> decide)
        x y eq (by simp [ex,hx]) (by simp [ey,hy])
    rw [← p.push_fiber,one] at t
    omega

private theorem unit_fiber_matches (p : AxisProjection n h) (u : Pt n → Int) (bin : ∀ y, u y=0 ∨ u y=1)
    (s : Pt h) (one : p.push u s=1) (y : Pt n) (ky : p.key y=s) (uy : u y=1) :
    graphTable p u y=1 := by
  apply (graph_one p u y).mpr
  intro i
  rw [ky,p.push_fiber]
  have ev (z : Pt n) : (if p.key z=s then i.mask u z else 0) =
      (if y=z then (if i.bit y then (1:Int) else 0) else 0) := by
    by_cases e : y=z
    · subst z; simp [ky,Axis.mask,uy]
    · by_cases kz : p.key z=s
      · have uz : u z=0 := (bin z).resolve_right (fun h => e (unit_fiber_unique p u bin s one y z ky kz uy h))
        simp [e,kz,Axis.mask,uz]
      · simp [e,kz]
  simp only [ev,atom_sum]
  cases i.bit y <;> decide

private theorem graph_fiber_upper (p : AxisProjection n h) (u : Pt n → Int) (s : Pt h) :
    p.push (graphTable p u) s≤1 := by
  classical
  by_cases pos : 0<p.push (graphTable p u) s
  · obtain ⟨y,ky,gy⟩ := positive_fiber p _ (graph_binary p u) s pos
    rw [p.push_fiber]
    have eq (z : Pt n) : (if p.key z=s then graphTable p u z else 0) = (if y=z then (1:Int) else 0) := by
      by_cases e : y=z
      · subst z; simp [ky,gy]
      · by_cases kz : p.key z=s
        · have gz := (graph_binary p u z).resolve_right (fun h => e (graph_injective p u y z gy h (ky.trans kz.symm)))
          simp [gz,e]
        · simp [e,kz]
    simp only [eq,atom_sum]; decide
  · omega

/-- Every binary codeword below twice its minimum meets an h-flat in
    strictly more than half of that flat. -/
theorem binary_heavy_flat (n h : Nat) (u : Pt n → Int) (C : BinaryCode n h u)
    (small : sum n u < 2*(2:Int)^h) :
    ∃ A : AffineEmbedding h n, (2:Int)^h < 2 * sum n (fun x => u x*flatIndicator h n A x) := by
  obtain ⟨p,odd⟩ := exists_odd_projection n h u C small
  let g := graphTable p u
  let v := fun x => u x*g x
  have bv (x : Pt n) : v x=0 ∨ v x=1 := by
    rcases C.1 x with e|e <;> rcases graph_binary p u x with d|d <;> simp [v,g,e,d]
  have perFiber (s : Pt h) : 3 ≤ p.push u s + 2*p.push v s := by
    have nn := fiber_nonneg p u (by intro x; rcases C.1 x with e|e <;> omega) s
    have vv := fiber_nonneg p v (by intro x; rcases bv x with e|e <;> omega) s
    have parity := odd s
    by_cases one : p.push u s=1
    · obtain ⟨y,ky,uy⟩ := positive_fiber p u C.1 s (by omega)
      have gy : g y=1 := unit_fiber_matches p u C.1 s one y ky uy
      have pointed := qsum_point n (fun z => if p.key z=s then v z else 0) (by
        intro x; rcases bv x with e|e <;> simp [e] <;> split <;> decide) y
      rw [← p.push_fiber,if_pos ky,show v y=1 by simp [v,uy,gy]] at pointed
      omega
    · omega
  have e := sum_le h (fun _ => 3) _ perFiber
  rw [sum_const,sum_add,sum_scale,p.push_total,p.push_total] at e
  have maxGraph := sum_le h _ (fun _ => 1) (graph_fiber_upper p u)
  rw [p.push_total,sum_const,Int.mul_one] at maxGraph
  have le : sum n v ≤ sum n g := by
    apply sum_le
    intro x
    rcases C.1 x with d|d <;> rcases graph_binary p u x with f|f <;> simp [v,g,d,f]
  have pos := pow_two_pos_gap h
  have heavy : (2:Int)^h < 2*sum n v := by omega
  obtain ⟨y,hy⟩ := qsum_pos_exists n g (by omega)
  obtain ⟨j,A,setEq⟩ := affine_closed_param n g (graph_closed p u C.2.2)
    ⟨y,(graph_binary p u y).resolve_left (by change g y≠0; omega)⟩
  have eg (x : Pt n) : g x = flatIndicator j n A x := by
    have iff' := (setEq x).trans (flat_indicator_one_iff j n A x).symm
    have b := graph_binary p u x
    change g x=0 ∨ g x=1 at b
    rcases flatIndicator_binary j n A x with z|z <;> omega
  have count := (congrArg (sum n) (funext eg)).trans (flat_size j n A)
  change sum n g ≤ (2:Int)^h at maxGraph
  have jh := power_exponent_le (a:=j) (b:=h) (by omega)
  have eq : j=h := by
    by_cases he : j=h
    · exact he
    · have mono := pow_two_mono_gap (j+1) h (by omega)
      rw [Int.pow_succ] at mono
      omega
  subst j
  exact ⟨A,by change (2:Int)^h < 2*sum n (fun x => u x*g x) at heavy; simpa only [eg] using heavy⟩

end Trades
