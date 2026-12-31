import Fibres
namespace FlagshipII
variable {U V : Type}
def paritySum (l : List U) (f : U → Bool) : Bool :=
  match l with
  | [] => false
  | a::as => f a ^^ paritySum as f

theorem parity_scale (l : List U) (f : U → Bool) (a : Bool) :
    paritySum l (fun i => a && f i) = (a && paritySum l f) := by
  cases a
  · induction l with
    | nil => rfl
    | cons i t ih => simp [paritySum] at ih ⊢; exact ih
  · simp

theorem factor_product (l : List U) (r : List V) (f : U → Bool) (g : V → Bool) :
    paritySum l (fun i => paritySum r (fun j => f i && g j)) =
      (paritySum l f && paritySum r g) := by
  simp only [parity_scale]
  rw [show (fun i => f i && paritySum r g) = (fun i => paritySum r g && f i) by funext i; exact Bool.and_comm _ _, parity_scale, Bool.and_comm]

theorem parity_perm {l r : List U} (h : l.Perm r) (f : U → Bool) :
    paritySum l f = paritySum r f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [paritySum,ih]
  | swap => simp only [paritySum, Bool.xor_left_comm, Bool.xor_comm, Bool.xor_assoc]
  | trans _ _ h1 h2 => exact h1.trans h2

theorem parity_map (l : List U) (g : U → V) (f : V → Bool) :
    paritySum (l.map g) f = paritySum l (fun i => f (g i)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [paritySum,ih]

theorem regroup {need : V → Prop} (parts : List (SplitData U V need))
    (terms : List (U → V)) (hp : (parts.map joinRows).Perm terms)
    (weightFn : (U → V) → Bool) :
    paritySum terms weightFn = paritySum parts (fun s => weightFn (joinRows s)) :=
  (parity_perm hp.symm weightFn).trans (parity_map _ _ _)
end FlagshipII
