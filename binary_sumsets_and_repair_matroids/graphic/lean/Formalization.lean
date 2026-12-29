import Mathlib
open scoped BigOperators

namespace GraphicRepair
abbrev F := ZMod 2

/-- Parity of a vector on a finite set of vertices. -/
def parity {V : Type*} (s : Finset V) (x : V → F) : F := ∑ v ∈ s, x v

theorem parity_add {V : Type*} (s : Finset V) (x y : V → F) :
    parity s (fun v => x v + y v) = parity s x + parity s y := by
  simp [parity, Finset.sum_add_distrib]

/-- A parity mismatch necessitates a differing vertex in this component. -/
theorem parity_mismatch {V : Type*} (s : Finset V) (x y : V → F)
    (h : parity s x ≠ parity s y) : ∃ v ∈ s, x v ≠ y v := by
  classical
  by_contra hn
  push_neg at hn
  apply h
  unfold parity
  exact Finset.sum_congr rfl hn

/-- Independent component parity obstructions require distinct repaired vertices. -/
theorem repair_lower_bound {V I : Type*} [Fintype I] [DecidableEq V]
    (s : I → Finset V) (R : Finset V) (x y : V → F)
    (disj : ∀ i j, i ≠ j → Disjoint (s i) (s j))
    (h : ∀ i, parity (s i) x ≠ parity (s i) y)
    (cover : ∀ v, x v ≠ y v → v ∈ R) : Fintype.card I ≤ R.card := by
  classical
  choose v hv hd using fun i => parity_mismatch (s i) x y (h i)
  let f : I → ↥R := fun i => ⟨v i, cover (v i) (hd i)⟩
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hne
    have heq : v i = v j := congrArg Subtype.val hij
    have hmem : v i ∈ s j := heq.symm ▸ hv j
    exact (Finset.disjoint_left.mp (disj i j hne)) (hv i) hmem
  simpa using Fintype.card_le_of_injective f hf

end GraphicRepair
#print axioms GraphicRepair.parity_mismatch
#print axioms GraphicRepair.repair_lower_bound
