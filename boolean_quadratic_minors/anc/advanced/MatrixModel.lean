import Jacobi
open Matrix Finset
namespace BooleanMinors
noncomputable section
variable {R : Type} [Fintype R] [DecidableEq R]
def mask (C : Matrix R R F) (J D : Finset R) := Matrix.of fun i j =>
  if i ∈ J ∧ j ∈ J then C i j + if i = j ∧ i ∈ D then (1:F) else 0
  else if i=j then 1 else 0
def rhs (l : R → F) (J D : Finset R) (i : R) :=
  if i ∈ J then l i + if i ∈ D then 1 else 0 else 0
def padInv (C : Matrix R R F) (J D : Finset R) : Matrix R R F :=
  Matrix.of fun i j => if i ∈ J ∧ j ∈ J then (mask C J D)⁻¹ i j else 0
end
end BooleanMinors
