import Compatible
namespace BooleanMinors
open Matrix Finset
open scoped Classical
noncomputable section
variable {R : Type} [Fintype R] [DecidableEq R] {T : Finset R}
omit [Fintype R] in
theorem mask_change (C : Matrix R R F) (J D : Finset R) (i : R) (hi : i ∈ J)
    (n : i ∉ D) (a b : R) :
    mask C J (insert i D) a b = mask C J D a b + if a=i ∧ b=i then 1 else 0 := by
  by_cases p : a=i
  · subst a
    by_cases q : b=i
    · subst b; simp [mask,n,hi]
    · simp [mask,n,hi,Ne.symm q,q]
  · simp [mask,p]
theorem cut_change (C : Matrix R R F) (J D : Finset R) (i : R) (hi : i ∈ J)
    (n : i ∉ D) (S : Kept (required T)) (K : R → Prop) :
    term C J (insert i D) S K = term C J D S K + term C (J.erase i) D S K := by
  have f : fits (J.erase i) S K ↔ fits J S K ∧ (¬ K i ∧ S.val (some i)) := by
    constructor
    · exact fun h => ⟨fun j hj => h j (by simp [hj]),h i (by simp)⟩
    · rintro ⟨a,b⟩ j hj
      by_cases e : j=i
      · subst j; exact b
      · exact a _ (by simpa [e] using hj)
  unfold term
  rw [f]
  by_cases ok : fits J S K
  · simp only [ok,true_and,if_true]
    let fix := ¬ K i ∧ S.val (some i)
    have eq (e : {j // ¬K j} ≃ Subtype S.val) (U V : Finset R) :
        (∏ j, weight (mask C U V) 0 j.val (e j).val) =
        ∏ j, mask C U V j.val (oldCols S (e j)).val := by
      apply prod_congr rfl
      intro j _
      rw [oldCols_spec S (e j)]; rfl
    unfold bijSum
    simp_rw [eq]
    have cond {A : Type} [Fintype A] (p : Prop) [Decidable p] (f : A → F) :
        (if p then ∑ a, f a else 0) = ∑ a, if p then f a else 0 := by by_cases h : p <;> simp [h]
    rw [cond,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    let g := e.trans (oldCols S)
    let val := fun U V (j : {j // ¬K j}) => mask C U V j.val (g j).val
    change (∏ j, val J (insert i D) j) = (∏ j, val J D j) +
      if fix then (∏ j, val (J.erase i) D j) else 0
    by_cases a : ∃ j : {j // ¬K j}, j.val = i ∧ (g j).val = i
    · obtain ⟨j,hj,hg⟩ := a
      have yes : fix := ⟨hj ▸ j.property,hg ▸ (g j).property⟩
      rw [if_pos yes,← mul_prod_erase _ _ (mem_univ j),← mul_prod_erase univ (val J D) (mem_univ j),
        ← mul_prod_erase univ (val (J.erase i) D) (mem_univ j)]
      have m : val J (insert i D) j = val J D j + 1 := by simp [val,mask_change C J D i hi n,hj,hg]
      have r : val (J.erase i) D j = 1 := by simp [val,mask,hj,hg]
      have p (k : {j // ¬K j}) (ne : k ≠ j) : k.val ≠ i := fun h => ne (Subtype.ext (h.trans hj.symm))
      have t (k) (ne : k ≠ j) : (g k).val ≠ i := fun h => ne (g.injective (Subtype.ext (h.trans hg.symm)))
      have u : ∏ k ∈ univ.erase j, val J (insert i D) k = ∏ k ∈ univ.erase j, val J D k := by
        apply prod_congr rfl
        intro k hk
        simp [val,mask_change C J D i hi n,p k (mem_erase.mp hk).1]
      have v : ∏ k ∈ univ.erase j, val (J.erase i) D k = ∏ k ∈ univ.erase j, val J D k := by
        apply prod_congr rfl
        intro k hk
        simp [val,mask,p k (mem_erase.mp hk).1,t k (mem_erase.mp hk).1]
      rw [u,v,m,r,add_mul]
    · have z : (if fix then (∏ j, val (J.erase i) D j) else 0) = 0 := by
        split
        · rename_i h
          let j : {j // ¬K j} := ⟨i,h.1⟩
          have m : (g j).val ≠ i := fun t => a ⟨j,rfl,t⟩
          apply prod_eq_zero (mem_univ j)
          simp [val,show j.val = i from rfl,mask,Ne.symm m]
        · rfl
      rw [z,add_zero]
      apply prod_congr rfl
      intro j _
      simp only [val,mask_change C J D i hi n,if_neg (show ¬ (j.val = i ∧ (g j).val = i) from
        fun h => a ⟨j,h⟩),add_zero]
  · simp [ok]
end
end BooleanMinors
