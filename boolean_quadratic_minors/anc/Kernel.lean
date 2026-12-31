import Std

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace FlagshipII

def bit (n i : Nat) : Bool := (n / (2 ^ i)) % 2 == 1
def parity (n k : Nat) : Bool := (List.range k).foldl (fun a i => Bool.xor a (bit n i)) false
def dot (x y k : Nat) : Bool := (List.range k).foldl (fun a i => Bool.xor a (bit x i && bit y i)) false
def xorN (x y k : Nat) : Nat := (List.range k).foldl (fun a i => a + if Bool.xor (bit x i) (bit y i) then 2^i else 0) 0
def unionN (x y k : Nat) : Nat := (List.range k).foldl (fun a i => a + if bit x i || bit y i then 2^i else 0) 0
def weight (x k : Nat) : Nat := (List.range k).foldl (fun a i => a + if bit x i then 1 else 0) 0
def masks (k : Nat) : List Nat := List.range (2^k)
def evalMon (x s k : Nat) : Bool := (List.range k).all (fun i => !bit s i || bit x i)
def evalPoly (x k : Nat) (ss : List Nat) : Bool := ss.foldl (fun a s => Bool.xor a (evalMon x s k)) false

-- 1. Complementary minors: Boolean deletion mechanism, not compound truncation.
theorem selectorDeletion (rest x residual : Bool) :
    Bool.xor (rest && !residual) (rest && !(Bool.xor residual (!x))) = (rest && !x) := by
  cases rest <;> cases x <;> cases residual <;> decide

-- Order-one obstruction: four actual embedded inverses of one C.
def sharpC : List Nat := [7,13,8,12]
def sharpCases : List (Nat × Nat × List Nat) :=
  [(0,0,[0,0,0,0]),(9,0,[1,0,0,8]),(15,9,[14,9,8,4]),(15,15,[15,9,8,12])]
def checkInverse (j d : Nat) (m : List Nat) : Bool :=
  (List.range 4).all (fun i => (List.range 4).all (fun k =>
    let row := if bit j i then (List.range 4).foldl (fun a t =>
      a + if bit j t && Bool.xor (bit (sharpC[i]?.getD 0) t) (i == t && bit d i) then 2^t else 0) 0 else 0
    let col := (List.range 4).foldl (fun a t => a + if bit (m[t]?.getD 0) k then 2^t else 0) 0
    (!bit j i && !(bit (m[i]?.getD 0) k) || bit j i) &&
    (!bit j k && !(bit (m[i]?.getD 0) k) || bit j k) &&
    (dot row col 4 == (bit j i && i == k))))
theorem sharp_inverses : sharpCases.all (fun c => checkInverse c.1 c.2.1 c.2.2) = true := by decide +kernel
theorem sharp_first_order_cancels : (List.range 4).all (fun i =>
    sharpCases.foldl (fun a c => xorN a (c.2.2[i]?.getD 0) 4) 0 == 0) = true := by decide +kernel
theorem sharp_selector_does_not_cancel : sharpCases.foldl (fun a c => Bool.xor a (dot (c.2.2[0]?.getD 0) c.2.1 4)) false = true := by decide +kernel

-- 2. M10: exact semantic identity and a separating linear functional.
def m10 : List Nat := [546,69,138,276,552,81,162,324,648,273]
def evenSupport (rows : List Nat) (x : Nat) : Bool :=
  (List.range rows.length).all (fun i => !bit x i || !dot x (rows[i]?.getD 0) rows.length)
def m10P (x : Nat) : Bool := evalPoly x 10 [521,14,38]
def rotate10 (s k : Nat) : Nat := ((s * 2^k) % 1024) + (s / 2^(10-k))
def canonical10 (s : Nat) : Nat := (List.range 10).foldl (fun a k => min a (rotate10 s k)) s
def lambda10 (s : Nat) : Bool := [7,13,23,29,35,37,39,43,49,51,57,77,83,89,101,105,147,165].contains (canonical10 s)
def lambdaTimesQ (t i : Nat) : Bool := (List.range 10).foldl (fun a j =>
  if bit (m10[i]?.getD 0) j then Bool.xor a (lambda10 (unionN (unionN t (2^i) 10) (2^j) 10)) else a) false

theorem m10_semantic : (masks 10).all (fun x => !evenSupport m10 x || !m10P x) = true := by decide +kernel
theorem m10_points : ((masks 10).filter (evenSupport m10)).length = 108 := by decide +kernel
theorem m10_separator : (List.range 10).all (fun i => ((masks 10).filter (fun t => decide (weight t 10 <= 2))).all (fun t => !lambdaTimesQ t i)) = true := by decide +kernel
theorem m10_separatesP : Bool.xor (Bool.xor (lambda10 521) (lambda10 14)) (lambda10 38) = true := by decide +kernel

#print axioms selectorDeletion
#print axioms sharp_inverses
#print axioms sharp_first_order_cancels
#print axioms sharp_selector_does_not_cancel
#print axioms m10_semantic
#print axioms m10_points
#print axioms m10_separator
#print axioms m10_separatesP
end FlagshipII
