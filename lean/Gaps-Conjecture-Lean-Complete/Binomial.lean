import Classification
namespace Trades

-- Pascal rows collect equal outcomes before the next sign is appended.
def advance (carry : Int) : List Int → List Int
  | [] => [carry]
  | v::vs => (carry+v)::advance v vs

def pascal : Nat → List Int
  | 0 => [1]
  | n+1 => advance 0 (pascal n)

def weighted : List Int → Int → Int → (Int → Int) → Int
  | [], _, _, _ => 0
  | a::w, x, d, g => a*g x + weighted w (x+d) d g

private theorem advance_eval (w : List Int) (v x d : Int) (g : Int → Int) :
    weighted (advance v w) x d g =
    v*g x + weighted w x d g + weighted w (x+d) d g := by
  induction w generalizing x v with
  | nil => simp [advance,weighted]
  | cons a w ih =>
    simp only [advance,weighted,ih,Int.add_mul]; omega

theorem repeated (n : Nat) (a : Int) (w : List Int) (g : Int → Int) (x : Int) :
    walk (List.replicate n a ++ w) g x =
    weighted (pascal n) (x-n*a) (a+a) (fun z => walk w g z) := by
  induction n generalizing x with
  | zero => simp [pascal,weighted]
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, walk, ih,pascal,advance_eval,
      Int.natCast_succ,Int.add_mul,Int.one_mul,Int.zero_mul]
    have e1 : x-(↑n*a+a) = x-a-↑n*a := by omega
    have e2 : x-a-↑n*a+(a+a)=x+a-↑n*a := by omega
    rw [e1,e2]; omega

def fast (p q : Nat) (k l : Int) :=
  weighted (pascal p) (-(p:Int)) 2 (fun x =>
    weighted (pascal q) (x-(q:Int)*2) 4 (probe k l))

theorem fast_eq (p q : Nat) (k l : Int) :
    walk (onesTwos p q) (probe k l) 0 = fast p q k l := by
  unfold onesTwos fast
  rw [repeated]
  simp only [Int.mul_one, Int.zero_sub]
  have e (z : Int) : walk (List.replicate q 2) (probe k l) z =
      weighted (pascal q) (z-(q:Int)*2) 4 (probe k l) := by
    have ee := repeated q 2 [] (probe k l) z
    simpa [walk] using ee
  simp only [e]; rfl
end Trades
