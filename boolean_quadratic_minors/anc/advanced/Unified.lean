import Inverse
import Sharp
import Subdivision
import MomentRank
import BooleanRing
namespace BooleanMinors
open Matrix Finset MvPolynomial
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
def polynomialClass (L : List (Finset V)) : BR V :=
  reduceB V (L.map (fun s => ∏ i ∈ s, X i)).sum
theorem quotient_representation (C : Matrix V V F) (l : V → F) (L : List (Finset V))
    (d : ℕ) (hd : ∀ t ∈ L, t.card ≤ d) (J D : Finset V) (sub : D ⊆ J) :
    moment C l J D (quotientEquiv V (polynomialClass L)) =
      (L.map (expansion C l d J D)).sum := by
  rw [polynomialClass,quotient_poly,uniform C l L d hd J D sub]
theorem quotient_selector (C : Matrix V V F) (l : V → F) (L : List (Finset V))
    (d : ℕ) (hd : ∀ t ∈ L, t.card ≤ d) (J D : Finset V) (sub : D ⊆ J)
    [Invertible (mask C J D)] :
    quotientEquiv V (polynomialClass L) (((mask C J D)⁻¹).mulVec (rhs l J D)) =
      (L.map (inverseExpansion C l d J D)).sum := by
  rw [polynomialClass,quotient_poly,selector_inverse C l L d hd J D sub]
theorem quotient_subdivision (u v : E → V) (l : List (Finset (V ⊕ E))) (d : ∀ a ∈ l, a.card ≤ 3) :
    (∀ x, evenSub u v x → quotientEquiv _ (polynomialClass l) x = 0) ↔
      quotientEquiv _ (polynomialClass l) ∈ W u v := by
  simp only [polynomialClass,quotient_poly]
  exact subdivision u v l d
end
end BooleanMinors
