import Expansion
namespace BooleanMinors
open Matrix Finset
open scoped Classical
noncomputable section
variable {R : Type} [Fintype R] [DecidableEq R] {T : Finset R}
def fits (J : Finset R) (S : Kept (required T)) (K : R → Prop) :=
  ∀ i ∉ J, ¬ K i ∧ S.val (some i)
def term (C : Matrix R R F) (J D : Finset R) (S : Kept (required T)) (K : R → Prop) :=
  if fits J S K then bijSum (weight (mask C J D) 0) S K else 0
def moment (C : Matrix R R F) (l : R → F) (J D : Finset R) :=
  raw (mask C J D) (rhs l J D)
def expansion (C : Matrix R R F) (l : R → F) (d : ℕ) (J D T : Finset R) :=
  ∑ S : Kept (required T), ∑ K : R → Prop with Fintype.card (Subtype K) ≤ 2*d,
    coefficient (weight C l) S K * term C J D S K
omit [Fintype R] [DecidableEq R] in
theorem oldCols_spec (S : Kept (required T)) (a : Subtype S.val) :
    a.val = some (oldCols S a).val := Classical.choose_spec (sreq S a)
theorem bij_rhs (C : Matrix R R F) (l : R → F) (S : Kept (required T)) (K : R → Prop) :
    bijSum (weight C l) S K = bijSum (weight C 0) S K := by
  apply sum_congr rfl
  intro e _
  apply prod_congr rfl
  intro j _
  rw [oldCols_spec S (e j)]
  rfl
theorem compatible (C : Matrix R R F) (l : R → F) (J : Finset R) (sub : T ⊆ J)
    (S : Kept (required T)) (K : R → Prop) :
    coefficient (weight (mask C J ∅) (rhs l J ∅)) S K *
      bijSum (weight (mask C J ∅) (rhs l J ∅)) S K =
    coefficient (weight C l) S K * term C J ∅ S K := by
  rw [bij_rhs]
  unfold term
  split
  · rename_i ok
    congr 1
    apply sum_congr rfl
    intro h _
    apply prod_congr rfl
    intro i _
    have hi : i.val ∈ J := Classical.byContradiction fun n => (ok _ n).1 i.property
    cases a : (h.val i).val with
    | none => simp [weight,rhs,hi]
    | some j =>
      have hj : j ∈ J := Classical.byContradiction fun n =>
        (h.val i).property (a.symm ▸ (ok j n).2)
      simp [weight,mask,hi,hj]
  · rename_i no
    unfold fits at no
    push_neg at no
    obtain ⟨i,hi,bad⟩ := no
    rw [mul_zero]
    by_cases a : S.val (some i)
    · have k : K i := Classical.byContradiction fun n => bad n a
      have z : bijSum (weight (mask C J ∅) 0) S K = 0 := by
        apply sum_eq_zero
        intro e _
        let j := e.symm ⟨some i,a⟩
        have n : j.val ≠ i := fun he => j.property (he.symm ▸ k)
        have r : (e j).val = some i := congrArg Subtype.val (e.apply_symm_apply _)
        exact prod_eq_zero (mem_univ j) (by simp [r,weight,mask,hi,n])
      rw [z,mul_zero]
    · have z : coefficient (weight (mask C J ∅) (rhs l J ∅)) S K = 0 := by
        apply sum_eq_zero
        intro h _
        obtain ⟨j,k,ne,hj,hk⟩ := h.property (some i) (fun ht => hi (sub ht)) a
        by_cases e : j.val = i
        · have n : k.val ≠ i := fun he => ne (Subtype.ext (e.trans he.symm))
          exact prod_eq_zero (mem_univ k) (by simp [hk,weight,mask,hi,n])
        · exact prod_eq_zero (mem_univ j) (by simp [hj,weight,mask,hi,e])
      rw [z,zero_mul]
theorem inactive (C : Matrix R R F) (l : R → F) (J D : Finset R)
    (x : R → F) (i : R) (hi : i ∉ J) :
    (mask C J D).mulVec x i = x i ∧ rhs l J D i = 0 := by
  simp [mulVec,dotProduct,mask,rhs,hi,ite_mul]
theorem base_expansion (C : Matrix R R F) (l : R → F) (T : Finset R)
    (d : ℕ) (ht : T.card ≤ d) (J : Finset R) :
    moment C l J ∅ (mono T) = expansion C l d J ∅ T := by
  by_cases sub : T ⊆ J
  · unfold moment expansion
    rw [raw_expansion]
    apply sum_congr rfl
    intro S _
    rw [sum_filter]
    apply sum_congr rfl
    intro K _
    rw [compatible _ _ _ sub]
    split
    · rfl
    · rename_i big
      unfold term
      split
      · unfold coefficient bijSum
        rw [sum_mul]
        apply sum_eq_zero
        intro h _
        rw [mul_sum]
        apply sum_eq_zero
        intro e _
        exact False.elim (big ((order_bound S K e h).trans (Nat.mul_le_mul_left _ ht)))
      · rw [mul_zero]
  · obtain ⟨i,hi,hj⟩ := not_subset.mp sub
    have z (S : Kept (required T)) (K : R → Prop) : term C J ∅ S K = 0 := by
      exact if_neg (fun a => S.property (some i) (a i hj).2 hi)
    simp only [expansion,z,mul_zero,sum_const_zero]
    apply sum_eq_zero
    intro x _
    split
    · rename_i hx
      obtain ⟨a,b⟩ := inactive C l J ∅ x i hj
      exact prod_eq_zero hi (a.symm.trans ((congrFun hx i).trans b))
    · rfl
end
end BooleanMinors
