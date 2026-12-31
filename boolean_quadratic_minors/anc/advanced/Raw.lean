import MatrixModel
open Matrix Finset
namespace BooleanMinors
noncomputable section
open scoped Classical
variable {R : Type} [Fintype R] [DecidableEq R]
def required (T : Finset R) : Option R → Prop
  | none => False
  | some i => i ∉ T
def token (x : R → F) : Option R → F
  | none => 1
  | some i => x i
def weight (C : Matrix R R F) (l : R → F) (i : R) : Option R → F
  | none => 1 + l i
  | some j => C i j
def raw (C : Matrix R R F) (l : R → F) (P : (R → F) → F) :=
  ∑ x, if C.mulVec x = l then P x else 0
omit [DecidableEq R] in
theorem indicator (C : Matrix R R F) (l x : R → F) :
    (∏ i, ∑ a, weight C l i a * token x a) = if C.mulVec x = l then 1 else 0 := by
  simp only [Fintype.sum_option,weight,token,mul_one]
  change (∏ i, (1+l i+C.mulVec x i)) = _
  split
  · rename_i h
    rw [h]
    exact prod_eq_one (fun _ _ => (show ∀ a : F, 1+a+a=1 by decide) _)
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have z : ∀ a b : F, b ≠ a → 1+a+b=0 := by decide
    exact Finset.prod_eq_zero (mem_univ i) (z _ _ hi)
theorem cube (T : Finset R) (f : R → Option R) :
    (∑ x : R → F, mono T x * ∏ i, token x (f i)) =
      if ∀ a, required T a → ∃ i, f i = a then 1 else 0 := by
  let hit (j : R) := j ∈ T ∨ ∃ i, f i = some j
  have eq (x : R → F) :
      mono T x * ∏ i, token x (f i) = ∏ j, if hit j then x j else 1 := by
    by_cases h : ∃ j, hit j ∧ x j = 0
    · obtain ⟨j,hj,hz⟩ := h
      rw [Finset.prod_eq_zero (f:=fun j => if hit j then x j else 1) (mem_univ j) (show (if hit j then x j else 1) = 0 by simp [hj,hz])]
      rcases hj with hj|⟨i,hi⟩
      · unfold mono; rw [Finset.prod_eq_zero hj hz,zero_mul]
      · rw [Finset.prod_eq_zero (mem_univ i) (show token x (f i) = 0 by simp [hi,token,hz]),mul_zero]
    · have hx (j) (hj : hit j) : x j = 1 := (dichotomy _).resolve_left (fun hz => h ⟨j,hj,hz⟩)
      have hm : mono T x = 1 := Finset.prod_eq_one (fun j hj => hx j (.inl hj))
      have hf (i) : token x (f i) = 1 := by
        cases he : f i with
        | none => rfl
        | some j => exact hx j (.inr ⟨i,he⟩)
      rw [hm, Finset.prod_eq_one (fun i _ => hf i),one_mul]
      symm
      exact Finset.prod_eq_one (fun i _ => by split; exact hx _ ‹_›; rfl)
  simp_rw [eq]
  rw [← Fintype.prod_sum (fun j (v : F) => if hit j then v else 1)]
  have ones : (∑ a : F, a) = 1 := by decide +kernel
  have zeros : (∑ _a : F, (1:F)) = 0 := by decide +kernel
  split
  · rename_i h
    apply Finset.prod_eq_one
    intro j _
    have hh : hit j := or_iff_not_imp_left.mpr (fun n => h (some j) n)
    simp [hh,ones]
  · rename_i h
    push_neg at h
    obtain ⟨_|j,hj,n⟩ := h
    · exact False.elim hj
    · have hh : ¬hit j := not_or.mpr ⟨hj,not_exists.mpr n⟩
      exact prod_eq_zero (mem_univ j) (by simp [hh,zeros])
end
end BooleanMinors
