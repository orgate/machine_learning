import Std
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace Portfolio

def bit (n i : Nat) : Bool := (n / (2 ^ i)) % 2 == 1
def parity (n k : Nat) : Bool := (List.range k).foldl (fun a i => Bool.xor a (bit n i)) false
def dot (x y k : Nat) : Bool := (List.range k).foldl (fun a i => Bool.xor a (bit x i && bit y i)) false
def xorN (x y k : Nat) : Nat := (List.range k).foldl (fun a i => a + if Bool.xor (bit x i) (bit y i) then 2^i else 0) 0
def unionN (x y k : Nat) : Nat := (List.range k).foldl (fun a i => a + if bit x i || bit y i then 2^i else 0) 0
def weight (x k : Nat) : Nat := (List.range k).foldl (fun a i => a + if bit x i then 1 else 0) 0
def masks (k : Nat) : List Nat := List.range (2^k)
-- 3/4. Binary sumsets and a concrete graphic star, also a rank-two core.
def reach (k : Nat) (pairs : List (Nat × Nat)) : List Nat :=
  pairs.foldl (fun old p => old.flatMap (fun x => [x, xorN x p.1 k, xorN x p.2 k])) [0]
def starPairs : List (Nat × Nat) := [(1,2),(1,4),(1,8)]
def starReach : List Nat := reach 4 starPairs
def dist (x y k : Nat) : Nat := weight (xorN x y k) k
def radius (k : Nat) (xs : List Nat) : Nat := (masks k).foldl (fun a h => max a (xs.foldl (fun b x => min b (dist h x k)) k)) 0

theorem star_missing : ((masks 4).filter (fun h => !starReach.contains h)) = [15] := by decide +kernel
theorem star_radius : radius 4 starReach = 1 := by decide +kernel
theorem star_repairs : (List.range 4).all (fun i => (masks 4).all (fun h => starReach.contains h || starReach.contains (xorN h (2^i) 4))) = true := by decide +kernel

-- Rank-two canonical functional, verified on the strict star instance.
def qStar (l : Nat) : Bool := starPairs.foldl (fun q p => Bool.xor q (dot l p.1 4 && dot l p.2 4)) false
def hStarFormula (l : Nat) : Bool := Bool.xor (Bool.xor (Bool.xor (qStar l) (dot l 1 4 && dot l 14 4)) (dot l 1 4)) (dot l 14 4)
theorem rankTwoFormulaStar : (masks 4).all (fun l => hStarFormula l == dot l 15 4) = true := by decide +kernel

-- Universal logical core of the proposed missing-coset/repair bridge.
-- If translation takes every missing point out of the hole set, one shift suffices.
theorem holeRepair {V : Type} (H : V → Prop) (shift : V → V)
    (hshift : ∀ x, H x → ¬ H (shift x)) (x : V) : ¬ H x ∨ ¬ H (shift x) := by
  classical
  by_cases hx : H x
  · exact Or.inr (hshift x hx)
  · exact Or.inl hx
#print axioms star_missing
#print axioms star_radius
#print axioms star_repairs
#print axioms rankTwoFormulaStar
#print axioms holeRepair
end Portfolio
