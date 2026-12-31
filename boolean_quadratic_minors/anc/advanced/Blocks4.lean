import MatrixModel
open Matrix Finset
namespace BooleanMinors
noncomputable section
abbrev Q := Fin 4
def bit (n : ℕ) (i : Q) : F := if n.testBit i.val then 1 else 0
def base : Matrix Q Q F := Matrix.of fun i => bit (![7,13,8,12] i)
def chosen (s : Q) := bit (![0,9,15,15] s)
def toggle (s : Q) := bit (![0,0,9,15] s)
def localB (s : Q) : Matrix Q Q F := Matrix.of fun i j =>
  if chosen s i = 1 ∧ chosen s j = 1 then base i j + if i = j then toggle s i else 0
  else if i=j then 1 else 0
def localW (s : Q) : Matrix Q Q F := Matrix.of fun i =>
  bit (![![1,2,4,8],![1,2,4,8],![14,9,8,4],![15,9,8,12]] s i)
def localM (s : Q) : Matrix Q Q F := Matrix.of fun i =>
  bit (![![0,0,0,0],![1,0,0,8],![14,9,8,4],![15,9,8,12]] s i)
theorem supported : ∀ s i : Q, toggle s i ≠ 0 → chosen s i = 1 := by decide +kernel
theorem local_inverse (s : Q) : localB s * localW s = 1 := by
  revert s
  suffices ∀ s i j : Q, (localB s * localW s) i j = (1 : Matrix Q Q F) i j from
    fun s => Matrix.ext (this s)
  simp only [Matrix.mul_apply,Fin.sum_univ_four]
  decide +kernel
theorem local_pad : ∀ s i j : Q, (if chosen s i = 1 ∧ chosen s j = 1 then
    localW s i j else 0) = localM s i j := by decide +kernel
theorem local_even (i j : Q) : ∑ s, localM s i j = 0 := by
  revert i j
  simp only [Fin.sum_univ_four]
  decide +kernel
def value (s : Q) := (localM s).mulVec (toggle s) 0
theorem local_odd : ∑ s, value s = 1 := by
  simp only [value,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  decide +kernel
variable {D : Type} [Fintype D] [DecidableEq D]
abbrev Ix (D : Type) := Q × D
def C0 (D : Type) [DecidableEq D] : Matrix (Ix D) (Ix D) F :=
  blockDiagonal fun _ => base
def J0 (x : D → Q) (i : Ix D) := chosen (x i.2) i.1
def D0 (x : D → Q) (i : Ix D) := toggle (x i.2) i.1
def full (x : D → Q) : Matrix (Ix D) (Ix D) F := Matrix.of fun i j =>
  if J0 x i = 1 ∧ J0 x j = 1 then C0 D i j + if i=j then D0 x i else 0
  else if i=j then 1 else 0
def padded (x : D → Q) : Matrix (Ix D) (Ix D) F := Matrix.of fun i j =>
  if J0 x i = 1 ∧ J0 x j = 1 then (full x)⁻¹ i j else 0
omit [Fintype D] in
theorem full_block (x : D → Q) : full x = blockDiagonal (fun d => localB (x d)) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases h : a=b
  · subst b; simp [full,J0,D0,C0,blockDiagonal_apply,localB]
  · simp [full,J0,D0,C0,blockDiagonal_apply,h]
theorem full_product (x : D → Q) :
    full x * blockDiagonal (fun d => localW (x d)) = 1 := by
  rw [full_block,← Matrix.blockDiagonal_mul]
  simp_rw [local_inverse]
  exact Matrix.blockDiagonal_one
theorem padded_eq (x : D → Q) : padded x = blockDiagonal (fun d => localM (x d)) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [padded,of_apply,Matrix.inv_eq_right_inv (full_product x),blockDiagonal_apply,J0]
  by_cases h : a=b
  · subst b; simp [local_pad]
  · simp [h]
theorem selector_eval (x : D → Q) (d : D) :
    (padded x).mulVec (D0 x) (0,d) = value (x d) := by
  rw [padded_eq]
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,blockDiagonal_apply,D0,value,ite_mul]
theorem observation_odd (D : Type) [Fintype D] [DecidableEq D] :
    ∑ x : D → Q, ∏ d, (padded x).mulVec (D0 x) (0,d) = 1 := by
  simp_rw [selector_eval]
  rw [← Fintype.prod_sum (fun _ : D => value)]
  simp [local_odd]
end
end BooleanMinors
