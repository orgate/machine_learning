import Deletion
namespace BooleanMinors
open Matrix Finset
open scoped Classical
noncomputable section
variable {R : Type} [Fintype R] [DecidableEq R] {T : Finset R}
theorem det_missing {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I F) (i : I)
    (h : (∀ j, A i j = 0) ∨ (∀ j, A j i = 0)) : A.det = 0 := by
  rw [permanent]
  apply sum_eq_zero
  intro σ _
  rcases h with h|h
  · exact prod_eq_zero (mem_univ (σ.symm i)) (by simp [h])
  · exact prod_eq_zero (mem_univ i) (h _)

theorem complement_piece (C : Matrix R R F) (J D : Finset R)
    (S : Kept (required T)) (K : R → Prop) (e : {i // ¬K i} ≃ Subtype S.val) :
    term C J D S K = if fits J S K then
      ((mask C J D).submatrix (keep (rowSplit K)) (keep (colSplit S K e))).det else 0 := by
  unfold term
  split
  · rw [as_det _ _ _ e]
    congr 1
    ext i j
    simp only [of_apply,submatrix_apply,oldCols_spec S (e j),weight]
    rfl
  · rfl

theorem inverse_piece (C : Matrix R R F) (J D : Finset R) [Invertible (mask C J D)]
    (S : Kept (required T)) (K : R → Prop) (e : {i // ¬K i} ≃ Subtype S.val) :
    term C J D S K = ((padInv C J D).submatrix (pick (colSplit S K e)) (pick (rowSplit K))).det := by
  rw [complement_piece _ _ _ _ _ e]
  split
  · rename_i ok
    have mat : (padInv C J D).submatrix (pick (colSplit S K e)) (pick (rowSplit K)) =
        ((mask C J D)⁻¹).submatrix (pick (colSplit S K e)) (pick (rowSplit K)) := by
      ext i j
      have hi : (deleted S K e i).val ∈ J := Classical.byContradiction
        (fun n => (deleted S K e i).property (ok _ n).2)
      have hj : j.val ∈ J := Classical.byContradiction (fun n => (ok _ n).1 j.property)
      simp only [submatrix_apply,padInv,of_apply]
      exact if_pos ⟨hi,hj⟩
    rw [mat,jacobi]
  · rename_i no
    unfold fits at no
    push_neg at no
    obtain ⟨i,hi,h⟩ := no
    symm
    by_cases hk : K i
    · apply det_missing _ ⟨i,hk⟩
      right
      intro j
      simp [padInv,pick,rowSplit,hi]
    · let a : {j // ¬ S.val (some j)} := ⟨i,h hk⟩
      apply det_missing _ ((deleted S K e).symm a)
      left
      intro j
      simp [padInv,pick,colSplit,a,hi]
def invTerm (C : Matrix R R F) (J D : Finset R) (S : Kept (required T)) (K : R → Prop) :=
  if h : Nonempty ({i // ¬K i} ≃ Subtype S.val) then
    ((padInv C J D).submatrix (pick (colSplit S K (Classical.choice h))) (pick (rowSplit K))).det
  else 0
theorem inverse_term_eq (C : Matrix R R F) (J D : Finset R) [Invertible (mask C J D)]
    (S : Kept (required T)) (K : R → Prop) : term C J D S K = invTerm C J D S K := by
  unfold invTerm
  split
  · exact inverse_piece _ _ _ _ _ _
  · rename_i h
    letI : IsEmpty ({i // ¬K i} ≃ Subtype S.val) := not_nonempty_iff.mp h
    simp [term,bijSum]
def inverseExpansion (C : Matrix R R F) (l : R → F) (d : ℕ) (J D T : Finset R) :=
  ∑ S : Kept (required T), ∑ K : R → Prop with Fintype.card (Subtype K) ≤ 2*d,
    coefficient (weight C l) S K * invTerm C J D S K
theorem selector_inverse (C : Matrix R R F) (l : R → F) (L : List (Finset R))
    (d : ℕ) (hd : ∀ t ∈ L, t.card ≤ d) (J D : Finset R) (sub : D ⊆ J)
    [Invertible (mask C J D)] :
    poly L (((mask C J D)⁻¹).mulVec (rhs l J D)) = (L.map (inverseExpansion C l d J D)).sum := by
  rw [selector C l L d hd J D sub]
  congr 1
  apply List.map_congr_left
  intro t _
  unfold expansion inverseExpansion
  apply sum_congr rfl
  intro S _
  apply sum_congr rfl
  intro K _
  rw [inverse_term_eq]
end
end BooleanMinors
