import GapsReduction
import GapsReedMuller

namespace Trades

/-- A subset of the binary cube, given by its indicator, is affine-closed
    when it contains the ternary sums of its points. The empty set is allowed. -/
def AffineClosed (n : Nat) (b : Pt n → Int) : Prop :=
  ∀ x y z, b x = 1 → b y = 1 → b z = 1 → b (plus n (plus n x y) z) = 1

theorem affine_closed_size (n : Nat) (b : Pt n → Int)
    (binary : ∀ x, b x=0 ∨ b x=1) (closed : AffineClosed n b) :
    sum n b = 0 ∨ ∃ j : Nat, sum n b = (2:Int)^j := by
  induction n with
  | zero =>
    rcases binary () with e|e
    · exact Or.inl e
    · exact Or.inr ⟨0,e⟩
  | succ n ih =>
    let l := fun x : Pt n => b (false,x)
    let r := fun x : Pt n => b (true,x)
    have lclosed : AffineClosed n l := fun x y z hx hy hz =>
      closed (false,x) (false,y) (false,z) hx hy hz
    have rclosed : AffineClosed n r := fun x y z hx hy hz =>
      closed (true,x) (true,y) (true,z) hx hy hz
    have ls := ih l (fun x => binary (false,x)) lclosed
    have rs := ih r (fun x => binary (true,x)) rclosed
    change sum n l + sum n r = 0 ∨ ∃ j : Nat, sum n l + sum n r = (2:Int)^j
    rcases ls with zl|⟨j,ej⟩
    · simpa [zl] using rs
    rcases rs with zr|⟨k,ek⟩
    · exact Or.inr ⟨j,by rw [zr,Int.add_zero,ej]⟩
    obtain ⟨p,hp⟩ := qsum_pos_exists n l (by rw [ej]; exact pow_two_pos_gap j)
    obtain ⟨q,hq⟩ := qsum_pos_exists n r (by rw [ek]; exact pow_two_pos_gap k)
    have pl : l p=1 := (binary (false,p)).resolve_left (by change l p≠0; omega)
    have qr : r q=1 := (binary (true,q)).resolve_left (by change r q≠0; omega)
    let a := plus n p q
    have trans (x : Pt n) : l x = r (plus n a x) := by
      have fw : l x=1 → r (plus n a x)=1 := closed (false,p) (true,q) (false,x) pl qr
      have bw : r (plus n a x)=1 → l x=1 := by
        intro h
        have u : l (plus n a (plus n a x))=1 := closed (false,p) (true,q) (true,plus n a x) pl qr h
        rwa [qplus_invol] at u
      rcases binary (false,x) with e|e <;> rcases binary (true,plus n a x) with d|d
      all_goals change l x = _ at e; change r (plus n a x) = _ at d; omega
    have eq : sum n l = sum n r := (congrArg (sum n) (funext trans)).trans (qsum_translate n a r)
    exact Or.inr ⟨j+1,by rw [← eq,ej,Int.pow_succ]; omega⟩

theorem flat_indicator_one_iff (r n : Nat) (A : AffineEmbedding r n) (x : Pt n) :
    flatIndicator r n A x = 1 ↔ ∃ p, A.key p=x := by
  constructor
  · intro h
    by_cases hx : ∃ p, A.key p=x
    · exact hx
    · have ez : flatIndicator r n A x=0 := qpush_outside r n A _ x hx
      omega
  · intro ⟨p,hp⟩
    subst x
    exact qpush_eval r n A (fun _ => 1) p

theorem flat_indicator_closed (r n : Nat) (A : AffineEmbedding r n) :
    AffineClosed n (flatIndicator r n A) := by
  intro x y z hx hy hz
  obtain ⟨p,rfl⟩ := (flat_indicator_one_iff r n A x).mp hx
  obtain ⟨q,rfl⟩ := (flat_indicator_one_iff r n A y).mp hy
  obtain ⟨v,rfl⟩ := (flat_indicator_one_iff r n A z).mp hz
  apply (flat_indicator_one_iff r n A _).mpr
  apply Classical.byContradiction
  intro out
  obtain ⟨s,const,ne⟩ := qaffine_separation r n A _ out
  apply ne
  rw [qdot_second,qdot_second,const p,const q,const v]
  cases dot n s (A.key (origin r)) <;> rfl

theorem flat_size (r n : Nat) (A : AffineEmbedding r n) :
    sum n (flatIndicator r n A) = (2:Int)^r := by
  unfold flatIndicator
  rw [qpush_sum,sum_const,Int.mul_one]

theorem power_exponent_le {a b : Nat} (hle : (2:Int)^a ≤ (2:Int)^b) : a ≤ b := by
  by_cases e : a≤b
  · exact e
  · have q := pow_two_mono_gap (b+1) a (by omega)
    rw [Int.pow_succ] at q
    have p := pow_two_pos_gap b
    omega

/-- The weight of a subthreshold symmetric difference follows from affine
    closure of its intersection, including the exponent bound. -/
theorem twoflat_weight (n h : Nat) (A B : AffineEmbedding h n) (u : Pt n → Int)
    (E : ∀ x, u x = (flatIndicator h n A x - flatIndicator h n B x)%2)
    (lo : (2:Int)^h ≤ sum n u) (hi : sum n u < 2*(2:Int)^h) : AllowedMass h (sum n u) := by
  let a := flatIndicator h n A
  let b := flatIndicator h n B
  let c : Pt n → Int := fun x => a x*b x
  have ba := flatIndicator_binary h n A
  have bb := flatIndicator_binary h n B
  have bc (x : Pt n) : c x=0 ∨ c x=1 := by
    change flatIndicator h n A x * flatIndicator h n B x = 0 ∨ _ = 1
    rcases ba x with e|e <;> rcases bb x with d|d <;> simp [e,d,c,a,b]
  have one (x : Pt n) : c x=1 ↔ a x=1 ∧ b x=1 := by
    rcases ba x with e|e <;> rcases bb x with d|d <;> simp [c,a,b,e,d]
  have cc : AffineClosed n c := by
    intro x y z hx hy hz
    exact (one _).mpr ⟨flat_indicator_closed h n A x y z ((one _).mp hx).1 ((one _).mp hy).1 ((one _).mp hz).1,
      flat_indicator_closed h n B x y z ((one _).mp hx).2 ((one _).mp hy).2 ((one _).mp hz).2⟩
  have pt (x : Pt n) : u x + 2*c x = a x+b x := by
    rw [E]
    rcases ba x with e|e <;> rcases bb x with d|d <;> simp [c,a,b,e,d]
  have tot := congrArg (sum n) (funext pt)
  rw [sum_add,sum_scale,sum_add,flat_size h n A,flat_size h n B] at tot
  rcases affine_closed_size n c bc cc with z|⟨k,hk⟩
  · omega
  · rw [hk] at tot
    have ep : (2:Int)^(k+1) = 2*(2:Int)^k := by rw [Int.pow_succ,Int.mul_comm]
    exact ⟨k+1,power_exponent_le (by omega),by omega⟩

/-- A sufficient geometric lemma solely about binary Reed–Muller words.
    The third alternative only specifies a containing flat and a weight floor. -/
def LowWeightGeometry : Prop :=
  ∀ (n h : Nat) (u : Pt n → Int), BinaryCode n h u → sum n u < 2*(2:Int)^h →
    (∃ A : AffineEmbedding h n, ∀ x, u x=flatIndicator h n A x) ∨
    (∃ A B : AffineEmbedding h n, ∀ x, u x=(flatIndicator h n A x-flatIndicator h n B x)%2) ∨
    (∃ A : AffineEmbedding (h+2) n,
      (∀ x, (¬ ∃ p, A.key p=x) → u x=0) ∧ 7*(2:Int)^h ≤ 4*sum n u)

theorem geometry_of_K (K : KasamiTokuraInput) : LowWeightGeometry := by
  intro n h u bc hi
  rcases (K n h u bc hi).2 with a|b|⟨A,q,_,_,e,hu⟩
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  · refine Or.inr (Or.inr ⟨A,?_,hu⟩)
    intro x hx
    rw [e]
    exact qpush_outside _ _ A _ x hx

theorem dense_flat_rigidity (n h : Nat) (A : AffineEmbedding (h+2) n) (f : Pt n → Int)
    (H : WalshDivisible n h f) (hi : mass n f < 2*(2:Int)^h)
    (insideOdd : ∀ x, (¬ ∃ p, A.key p=x) → oddTable n f x=0)
    (hu : 7*(2:Int)^h ≤ 4*sum n (oddTable n f)) : 8*mass n f=15*(2:Int)^h := by
  have inside := qsupport_dense_flat (h+2) n h A f H hi hu insideOdd
  let g := fun p => f (A.key p)
  have div := qpull_divisible _ _ _ A f H inside
  have m := mass_injective _ _ A.key g (fun x y _ _ e => A.injective x y e)
  rw [qpush_recover _ _ A f inside] at m
  have eqU := qpush_sum _ _ A (oddTable _ g)
  have oddrecover := qpush_recover _ _ A (oddTable n f) insideOdd
  rw [show marginalTable _ _ A.key (oddTable _ g)=oddTable n f from oddrecover] at eqU
  rw [m]
  exact dense_odd_rigidity_local h g div (by rw [← m]; exact hi) (by rw [← eqU]; exact hu)

theorem gaps_conjecture_of_geometry (geo : LowWeightGeometry) : GapsConjecture := by
  apply gaps_conjecture_of_inputs
  · intro n h f H ho hi unit
    have eq := odd_weight_eq_mass n f unit
    have bc := odd_binary_code n h f H ho
    have sm : sum n (oddTable n f) < 2*(2:Int)^h := by omega
    rcases geo n h _ bc sm with ⟨A,ea⟩|⟨A,B,eb⟩|⟨A,inside,hu⟩
    · have e := (congrArg (sum n) (funext ea)).trans (flat_size h n A)
      exact ⟨h,Nat.le_refl _,by omega⟩
    · rw [← eq]
      exact twoflat_weight n h A B _ eb (binary_code_minimum n h _ bc) sm
    · exact exceptional_allowed h _ (dense_flat_rigidity n h A f H hi inside hu)
  · intro n h f H ho hi
    have bc := odd_binary_code n h f H ho
    have bd := odd_weight_le_mass n f
    rcases geo n h _ bc (by omega) with ⟨A,e⟩|⟨A,B,e⟩|⟨A,inside,hu⟩
    · exact Or.inl ⟨_,flat_parity_rep n h f A e⟩
    · exact Or.inl ⟨_,twoflat_parity_rep n h f A B e⟩
    · exact Or.inr (dense_flat_rigidity n h A f H hi inside hu)

end Trades
