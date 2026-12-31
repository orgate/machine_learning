import Core
open Matrix Finset
namespace BooleanMinors
noncomputable section
variable {N I J : Type} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]
theorem sign_scalar (u : ℤˣ) : (↑(u : ℤ) : F) = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> rw [h] <;> simp [neg_same]
theorem permanent (A : Matrix N N F) :
    A.det = ∑ σ : Equiv.Perm N, ∏ i, A (σ i) i := by
  simp only [det_apply',sign_scalar,one_mul]
theorem reindex_det (e f : I ≃ N) (A : Matrix N N F) :
    (A.submatrix e f).det = A.det := by
  have h : A.submatrix e f = (A.submatrix e e).submatrix id (f.trans e.symm) := by
    ext; simp
  rw [h,det_permute',sign_scalar,one_mul,det_submatrix_equiv_self]
def keep (e : (J ⊕ I) ≃ N) (j : J) := e (.inl j)
def pick (e : (J ⊕ I) ≃ N) (i : I) := e (.inr i)
theorem jacobi (A : Matrix N N F) [Invertible A] (r c : (J ⊕ I) ≃ N) :
    ((A⁻¹).submatrix (pick c) (pick r)).det = (A.submatrix (keep r) (keep c)).det := by
  let B := A.submatrix r c
  let U := (A⁻¹).submatrix c r
  have unit := isUnit_det_of_invertible A
  have hu : B * U = 1 := by
    unfold B U
    rw [submatrix_mul_equiv,mul_nonsing_inv _ unit,submatrix_one_equiv]
  have hd : B.det = 1 := (reindex_det r c A).trans ((dichotomy _).resolve_left unit.ne_zero)
  have aux : B * fromBlocks (1 : Matrix J J F) U.toBlocks₁₂ 0 U.toBlocks₂₂ =
      fromBlocks B.toBlocks₁₁ 0 B.toBlocks₂₁ (1 : Matrix I I F) := by
    have top := congrArg Matrix.toBlocks₁₂ hu
    have bot := congrArg Matrix.toBlocks₂₂ hu
    rw [← fromBlocks_toBlocks B,← fromBlocks_toBlocks U,fromBlocks_multiply] at top bot
    simp at top bot
    conv => lhs; lhs; rw [← fromBlocks_toBlocks B]
    rw [fromBlocks_multiply]
    simp [top,bot]
    constructor <;> ext i j <;> simp [toBlocks₁₂,toBlocks₂₂,Matrix.one_apply]
  have h := congrArg Matrix.det aux
  rw [det_mul,hd,one_mul,det_fromBlocks_zero₂₁,det_one,one_mul,
    det_fromBlocks_zero₁₂,det_one,mul_one] at h
  exact h
end
end BooleanMinors
