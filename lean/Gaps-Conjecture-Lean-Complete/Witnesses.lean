import Realization
import Binomial
namespace Trades

def pack : (l : List Int) → Weights l.length
  | [] => ()
  | v::l => (v,pack l)

theorem pack_coeffs (l : List Int) : coeffs l.length (pack l) = l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [pack,coeffs,ih]

def occupied (a : Int) : Int := if a=0 then 0 else 1

theorem even_score (n) (f : Pt n → Int) (c) (w : Weights n)
    (rep : ∀ x, 2*flip n f x=c+linear n w x)
    (g : Int → Int) (even : ∀ x, g (-x)=g x) :
    walk (c::coeffs n w) g 0 = 2*sum n (fun x => g (2*f x)) := by
  simp only [walk,Int.zero_add,Int.zero_sub,walk_even _ _ even]
  rw [← walk_cube]
  have e : (fun y => g (c+linear n w y)) = (fun y => g (2*f y)) := by
    funext y; rw [← rep]; unfold flip negIf; split
    · have hh : 2*(-f y) = -(2*f y) := by omega
      rw [hh,even]
    · rfl
  rw [e]; omega

private def fastG (p q : Nat) (g : Int → Int) :=
  weighted (pascal p) (-(p:Int)) 2 (fun x =>
    weighted (pascal q) (x-(q:Int)*2) 4 g)

private theorem fastG_eq (p q : Nat) (g : Int → Int) :
    walk (onesTwos p q) g 0 = fastG p q g := by
  unfold onesTwos fastG
  rw [repeated]
  simp only [Int.mul_one,Int.zero_sub]
  have e (z : Int) : walk (List.replicate q 2) g z =
      weighted (pascal q) (z-(q:Int)*2) 4 g := by simpa [walk] using repeated q 2 [] g z
  simp only [e]; rfl

/-- A witness criterion with exact signed-sum checks for volume and support. -/
theorem construct (p q : Nat) (k l : Int) (d : Nat)
    (len : (onesTwos p q).length=d)
    (even : (1+(onesTwos p q).sum)%2=0)
    (value : fast (p+1) q l k = 0)
    (density : (2:Int)^d < fastG (p+1) q occupied) :
    ∃ f : Pt d → Int, Trade d (d-1) f ∧
       l*(2*mass d f)=2^d*k ∧ (2:Int)^d < 2*countSupp d f := by
  subst d
  let w := pack (onesTwos p q)
  let n := (onesTwos p q).length
  let f := fromForm n w 1
  have ev : (1+(coeffs n w).sum)%2=0 := by simpa only [n,w,pack_coeffs] using even
  have rep (x : Pt n) : 2*flip n f x=1+linear n w x := by
    have ep := all_even n w x
    cases h : parity n x <;> simp [f,flip,fromForm,negIf,h] <;> omega
  have keys : (1::coeffs n w) = onesTwos (p+1) q := by simp [n,w,pack_coeffs,onesTwos,List.replicate_succ]
  have m := model_score n f w 1 rep l k
  rw [keys,fast_eq,value,score_formula] at m
  have z := even_score n f 1 w rep occupied (by intro x; simp [occupied])
  rw [keys,fastG_eq] at z
  have e (x : Pt n) : occupied (2*f x) = (if f x=0 then 0 else 1) := by
    unfold occupied; split <;> split <;> omega
  simp only [e] at z
  refine ⟨f,realization n w 1 ev, ?_, ?_⟩
  · change l*(2*mass n f)=2^n*k
    omega
  · change (2:Int)^n < 2*sum n (fun x => if f x=0 then 0 else 1)
    change (2:Int)^n < _ at density
    omega

theorem attain_8_0 : ∃ f : Pt 7 → Int, Trade 7 (7-1) f ∧
    16*(2*mass 7 f)=2^7*35 ∧ (2:Int)^7<2*countSupp 7 f :=
  construct 7 0 35 16 7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem attain_4_1 : ∃ f : Pt 4 → Int, Trade 4 (4-1) f ∧
    4*(2*mass 4 f)=2^4*9 ∧ (2:Int)^4<2*countSupp 4 f :=
  construct 3 1 9 4 4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem attain_10_0 : ∃ f : Pt 9 → Int, Trade 9 (9-1) f ∧
    128*(2*mass 9 f)=2^9*315 ∧ (2:Int)^9<2*countSupp 9 f :=
  construct 9 0 315 128 9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem attain_2_2 : ∃ f : Pt 3 → Int, Trade 3 (3-1) f ∧
    2*(2*mass 3 f)=2^3*5 ∧ (2:Int)^3<2*countSupp 3 f :=
  construct 1 2 5 2 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem attain_6_1 : ∃ f : Pt 6 → Int, Trade 6 (6-1) f ∧
    2*(2*mass 6 f)=2^6*5 ∧ (2:Int)^6<2*countSupp 6 f :=
  construct 5 1 5 2 6 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem attain_12_0 : ∃ f : Pt 11 → Int, Trade 11 (11-1) f ∧
    256*(2*mass 11 f)=2^11*693 ∧ (2:Int)^11<2*countSupp 11 f :=
  construct 11 0 693 256 11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem attain_8_1 : ∃ f : Pt 8 → Int, Trade 8 (8-1) f ∧
    64*(2*mass 8 f)=2^8*175 ∧ (2:Int)^8<2*countSupp 8 f :=
  construct 7 1 175 64 8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem attain_4_2 : ∃ f : Pt 5 → Int, Trade 5 (5-1) f ∧
    4*(2*mass 5 f)=2^5*11 ∧ (2:Int)^5<2*countSupp 5 f :=
  construct 3 2 11 4 5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem attain_14_0 : ∃ f : Pt 13 → Int, Trade 13 (13-1) f ∧
    1024*(2*mass 13 f)=2^13*3003 ∧ (2:Int)^13<2*countSupp 13 f :=
  construct 13 0 3003 1024 13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem attain_10_1 : ∃ f : Pt 10 → Int, Trade 10 (10-1) f ∧
    64*(2*mass 10 f)=2^10*189 ∧ (2:Int)^10<2*countSupp 10 f :=
  construct 9 1 189 64 10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem attain_6_2 : ∃ f : Pt 7 → Int, Trade 7 (7-1) f ∧
    32*(2*mass 7 f)=2^7*95 ∧ (2:Int)^7<2*countSupp 7 f :=
  construct 5 2 95 32 7 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end Trades
