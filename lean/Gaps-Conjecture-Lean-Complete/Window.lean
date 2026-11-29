import Projection
namespace Trades

def line4 (a : Pt 4) : Pt 2 → Bool
  | (false,false,_) => a.1
  | (false,true,_) => a.2.1
  | (true,false,_) => a.2.2.1
  | (true,true,_) => a.2.2.2.1

def window (a b c : Pt 4) : Pt 4 → Int
  | (false,false,false,false,_) => 2
  | (false,false,_,_,_) => 0
  | (false,true,y) => negIf (line4 a y) 1
  | (true,false,y) => negIf (line4 b y) 1
  | (true,true,y) => negIf (line4 c y) 1

set_option maxRecDepth 100000
set_option maxHeartbeats 24000000

private def quads : List (Pt 4) := [(false,false,false,false,()),
  (false,false,false,true,()),
  (false,false,true,false,()),
  (false,false,true,true,()),
  (false,true,false,false,()),
  (false,true,false,true,()),
  (false,true,true,false,()),
  (false,true,true,true,()),
  (true,false,false,false,()),
  (true,false,false,true,()),
  (true,false,true,false,()),
  (true,false,true,true,()),
  (true,true,false,false,()),
  (true,true,false,true,()),
  (true,true,true,false,()),
  (true,true,true,true,())]
private theorem all_quads (a : Pt 4) : a ∈ quads := by
  obtain ⟨p,q,r,s,u⟩ := a; cases u
  cases p <;> cases q <;> cases r <;> cases s <;> decide

private def pairs : List (Pt 2) :=
  [(false,false,()),(false,true,()),(true,false,()),(true,true,())]

private def coherent (a b c : Pt 4) :=
  pairs.all fun x => pairs.all fun y =>
    (line4 a x ^^ line4 b y) == line4 c (plus 2 x y)

private theorem orient_unit (v : Bool) (d : Int) :
    negIf v (d*negIf v 1) = d := by cases v <;> simp [negIf,Int.mul_neg]

private theorem forced (a b c : Pt 4) (small : mass 4 (W 4 (window a b c)) < 40) :
    coherent a b c = true := by
  let f := W 4 (window a b c)
  have Wf (s : Pt 4) : W 4 f s=16*window a b c s := inverse 4 _ s
  apply List.all_eq_true.mpr; intro x _
  apply List.all_eq_true.mpr; intro y _
  have hs : corr 4 f (false,false,false,false,()) false = 2*16 := by
    rw [corr_eq,Wf]; rfl
  have hu : corr 4 f (false,true,x) (line4 a x) = 16 := by
    rw [corr_eq,Wf]; exact orient_unit _ _
  have hv : corr 4 f (true,false,y) (line4 b y) = 16 := by
    rw [corr_eq,Wf]; exact orient_unit _ _
  let s : Pt 4 := (false,false,false,false,())
  let u : Pt 4 := (false,true,x)
  let v : Pt 4 := (true,false,y)
  have key : plus 4 (plus 4 s u) v = (true,true,plus 2 x y) := by
    obtain ⟨i,j,t⟩ := x; obtain ⟨k,l,z⟩ := y
    cases t; cases z
    cases i <;> cases j <;> cases k <;> cases l <;> rfl
  have hw : corr 4 f (plus 4 (plus 4 s u) v) (line4 c (plus 2 x y)) = 16 := by
    rw [key,corr_eq,Wf]; exact orient_unit _ _
  have eqn := plane_sign 4 f s u v false _ _ _ 16 hs hu hv hw (by change 2*mass 4 (W 4 (window a b c)) < 5*16; omega)
  have bit (i j k : Bool) (hh : (false ^^ i ^^ j ^^ k) = false) : ((i ^^ j) == k) = true := by
    cases i <;> cases j <;> cases k <;> simp_all
  exact bit _ _ _ eqn

private theorem lower_all :
    quads.all (fun a => quads.all (fun b => quads.all (fun c =>
      !(coherent a b c) || decide (44 = mass 4 (W 4 (window a b c)))))) = true := by decide +kernel

theorem window_cost (a b c : Pt 4) : 40 ≤ mass 4 (W 4 (window a b c)) := by
  by_cases h : mass 4 (W 4 (window a b c)) < 40
  · have h1 := List.all_eq_true.mp lower_all a (all_quads a)
    have h2 := List.all_eq_true.mp h1 b (all_quads b)
    have h3 := List.all_eq_true.mp h2 c (all_quads c)
    simp [forced a b c h] at h3; omega
  · omega

theorem window_sharp : ∃ a b c, mass 4 (W 4 (window a b c))=40 := by
  exact ⟨(false,false,false,false,()),(false,false,false,false,()),(false,false,false,true,()),by decide⟩

theorem W_scale (n) (D : Int) (f : Pt n → Int) (s : Pt n) :
    W n (fun x => D*f x) s = D*W n f s := by
  have e (x : Pt n) : negIf (dot n s x) (D*f x) = D*negIf (dot n s x) (f x) := by
    cases dot n s x <;> simp [negIf,Int.mul_neg]
  simp only [W,e,sum_scale]

theorem mass_scale (n) (D : Int) (dpos : 0<D) (f : Pt n → Int) :
    mass n (fun x => D*f x) = D * mass n f := by
  have e (a : Int) : mag (D*a) = D*mag a := by
    by_cases h : a<0
    · simp [mag,h,Int.mul_neg_of_pos_of_neg dpos h,Int.mul_neg]
    · have ha : 0 ≤ a := by omega
      have hn := Int.mul_nonneg (by omega : 0≤D) ha
      simp [mag,h,Int.not_lt.mpr hn]
  simp only [mass,e,sum_scale]

theorem window_bound (n) (f : Pt n → Int) (key : Pt n → Pt 4) (D : Int) (hd : 0<D)
    (a b c : Pt 4)
    (pattern : ∀ s, W 4 (marginalTable n 4 key f) s = D*window a b c s) :
    5*D ≤ 2*mass n f := by
  let g := marginalTable n 4 key f
  have F : W 4 g = fun s => D*window a b c s := funext pattern
  have h : (fun x => (16:Int)*g x) = fun x => D*W 4 (window a b c) x := by
    funext x
    have z := inverse 4 g x
    rw [F,W_scale] at z
    exact z.symm
  have eqn := congrArg (mass 4) h
  rw [mass_scale 4 16 (by decide), mass_scale 4 D hd] at eqn
  have bd := Int.mul_le_mul_of_nonneg_left (window_cost a b c) (by omega : 0≤D)
  have co := contract n 4 key f
  change mass 4 g ≤ _ at co
  omega
end Trades
