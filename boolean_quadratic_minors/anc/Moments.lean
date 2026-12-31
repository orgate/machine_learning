import Blocks
namespace FlagshipII
variable {V J : Type}

theorem sum_empty_support (l : List V) (f : V → Bool) (h : ∀ x ∈ l, f x = false) :
    paritySum l f = false := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [paritySum,h x (by simp),ih (fun y hy => h y (by simp [hy]))]
    rfl

-- General triangular moment system. The distinguished row lists its point
-- first and every other element in that row has smaller rank.
theorem moment_kernel (X : V → Prop) (row : J → List V) (rank : V → Nat)
    (inside : ∀ j x, x ∈ row j → X x)
    (tri : ∀ x, X x → ∃ j tail, row j = x::tail ∧ ∀ y ∈ tail, rank y < rank x)
    (f : V → Bool) : (∀ j, paritySum (row j) f = false) ↔ ∀ x, X x → f x = false := by
  constructor
  · intro h x hx
    suffices aux : ∀ n y, rank y < n → X y → f y = false from aux (rank x + 1) x (by omega) hx
    intro n
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro y hy hY
      obtain ⟨j,l,hr,hl⟩ := tri y hY
      have z : paritySum l f = false := by
        apply sum_empty_support
        intro a ha
        have hlt := hl a ha
        exact ih a (by omega) (inside j a (by simp [hr,ha]))
      have hj := h j
      rw [hr,paritySum,z,Bool.xor_false] at hj
      exact hj
  · intro h j
    exact sum_empty_support _ _ (fun x hx => h x (inside j x hx))

-- A toggle acts inside an arbitrary finite weighted sum.
theorem sum_toggle (l : List V) (rest x r : V → Bool) :
    (paritySum l (fun a => rest a && !r a) ^^
     paritySum l (fun a => rest a && !(r a ^^ (!x a)))) =
      paritySum l (fun a => rest a && !x a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [paritySum]
    rw [← ih, ← selectorDeletion (rest a) (x a) (r a)]
    simp only [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

theorem m10_graph :
    ∀ i j : Fin 10, bit (m10[i.val]?.getD 0) j.val =
      ((j.val == (i.val+1)%10) || (j.val == (i.val+9)%10) || (j.val == (i.val+5)%10)) := by
  decide +kernel
end FlagshipII
