import Toggle
namespace BooleanMinors
open Matrix Finset
open scoped Classical
noncomputable section
variable {R : Type} [Fintype R] [DecidableEq R]
def row (C : Matrix R R F) (l x : R → F) (J D : Finset R) (i : R) :=
  1 + rhs l J D i + (mask C J D).mulVec x i
theorem moment_form (C : Matrix R R F) (l : R → F) (P : (R → F) → F) (J D : Finset R) :
    moment C l J D P = ∑ x, P x * ∏ i, row C l x J D i := by
  apply sum_congr rfl
  intro x _
  have a := indicator (mask C J D) (rhs l J D) x
  simp only [Fintype.sum_option,weight,token,mul_one] at a
  change (∏ i, row C l x J D i) = _ at a
  rw [a]
  split <;> simp
theorem moment_toggle (C : Matrix R R F) (l : R → F) (P : (R → F) → F)
    (J D : Finset R) (i : R) (hi : i ∈ J) (n : i ∉ D) :
    moment C l J (insert i D) P = moment C l J D P + moment C l (J.erase i) D P := by
  simp only [moment_form,← sum_add_distrib,← mul_add]
  apply sum_congr rfl
  intro x _
  congr 1
  let a := row C l x J (insert i D)
  let b := row C l x J D
  let c := row C l x (J.erase i) D
  have ci : c i = 1+x i := by
    have t := inactive C l (J.erase i) D x i (by simp)
    simp [c,row,t]
  have ai : a i = b i + (1+x i) := by
    have r : (mask C J (insert i D)).mulVec x i = (mask C J D).mulVec x i + x i := by
      simp [mulVec,dotProduct,mask_change C J D i hi n,add_mul,ite_mul,sum_add_distrib]
    unfold a b row
    rw [r]
    simp [rhs,hi,n]
    ring
  have ab : ∏ j ∈ univ.erase i, a j = ∏ j ∈ univ.erase i, b j := by
    apply prod_congr rfl
    intro j hj
    have ne := (mem_erase.mp hj).1
    simp [a,b,row,rhs,ne,mulVec,dotProduct,mask_change C J D i hi n]
  have bc (z : x i = 0) : ∏ j ∈ univ.erase i, b j = ∏ j ∈ univ.erase i, c j := by
    apply prod_congr rfl
    intro j hj
    have ne := (mem_erase.mp hj).1
    have r : (mask C J D).mulVec x j = (mask C (J.erase i) D).mulVec x j := by
      apply sum_congr rfl
      intro k _
      by_cases h : k=i
      · simp [h,z]
      · simp [mask,h,ne]
    unfold b c row
    rw [r]
    simp [rhs,ne]
  change ∏ j, a j = (∏ j, b j) + ∏ j, c j
  rw [← mul_prod_erase univ a (mem_univ i),← mul_prod_erase univ b (mem_univ i),
    ← mul_prod_erase univ c (mem_univ i),ab,ci,ai,add_mul]
  rcases dichotomy (x i) with h|h
  · rw [bc h]
  · rw [h,show (1:F)+1=0 by decide,zero_mul,zero_mul]
theorem uniform_monomial (C : Matrix R R F) (l : R → F) (T : Finset R)
    (d : ℕ) (ht : T.card ≤ d) (J D : Finset R) (sub : D ⊆ J) :
    moment C l J D (mono T) = expansion C l d J D T := by
  induction D using Finset.induction_on generalizing J with
  | empty => exact base_expansion _ _ _ _ ht _
  | @insert i D n ih =>
    have hi := sub (mem_insert_self i D)
    have s : D ⊆ J := fun _ h => sub (mem_insert_of_mem h)
    have t : D ⊆ J.erase i := fun j h => mem_erase.mpr ⟨fun eq => n (eq ▸ h),s h⟩
    rw [moment_toggle _ _ _ _ _ _ hi n,ih J s,ih _ t]
    simp only [expansion,cut_change C J D i hi n,mul_add,sum_add_distrib]
theorem uniform (C : Matrix R R F) (l : R → F) (L : List (Finset R))
    (d : ℕ) (hd : ∀ T ∈ L, T.card ≤ d) (J D : Finset R) (sub : D ⊆ J) :
    moment C l J D (poly L) = (L.map (expansion C l d J D)).sum := by
  induction L with
  | nil => simp [moment,raw,poly]
  | cons T L ih =>
    rw [List.map_cons,List.sum_cons, ← ih (fun t h => hd t (by simp [h]))]
    have he : expansion C l d J D T = moment C l J D (mono T) :=
      (uniform_monomial C l T d (hd T (by simp)) J D sub).symm
    rw [he]
    simp only [moment,raw,poly,List.map_cons,List.sum_cons,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    split <;> simp
theorem selector (C : Matrix R R F) (l : R → F) (L : List (Finset R))
    (d : ℕ) (hd : ∀ T ∈ L, T.card ≤ d) (J D : Finset R) (sub : D ⊆ J)
    [Invertible (mask C J D)] :
    poly L (((mask C J D)⁻¹).mulVec (rhs l J D)) = (L.map (expansion C l d J D)).sum := by
  rw [← uniform C l L d hd J D sub]
  let A := mask C J D
  let b := rhs l J D
  have inv := isUnit_det_of_invertible A
  have he (x : R → F) : A.mulVec x = b ↔ x = (A⁻¹).mulVec b := by
    constructor
    · intro h
      rw [← h,mulVec_mulVec,nonsing_inv_mul A inv,one_mulVec]
    · intro h
      rw [h,mulVec_mulVec,mul_nonsing_inv A inv,one_mulVec]
  change poly L ((A⁻¹).mulVec b) = ∑ x, if A.mulVec x = b then poly L x else 0
  simp_rw [he]
  rw [Fintype.sum_ite_eq']
end
end BooleanMinors
