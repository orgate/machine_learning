import Blocks4
open Matrix Finset
namespace BooleanMinors
noncomputable section
variable {D U : Type} [Fintype D] [DecidableEq D] [Fintype U]
theorem product_zero (g : U → D) (a : U → Q → F) (h : ∀ i, ∑ s, a i s = 0)
    (lt : Fintype.card U < 2 * Fintype.card D) :
    ∑ x : D → Q, ∏ i, a i (x (g i)) = 0 := by
  classical
  let B (d : D) := univ.filter fun i => g i = d
  have small : ∃ d, (B d).card ≤ 1 := by
    by_contra! n
    have c := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := g) (fun i _ => mem_univ _)
    have t : (∑ _d : D, 2) ≤ ∑ d, (B d).card := sum_le_sum (fun d _ => n d)
    unfold B at t
    rw [← c] at t
    simp [mul_comm] at t
    omega
  let b (d : D) (s : Q) := ∏ i ∈ B d, a i s
  have eq (x : D → Q) : ∏ i, a i (x (g i)) = ∏ d, b d (x d) := by
    rw [← prod_fiberwise univ g (fun i => a i (x (g i)))]
    apply prod_congr rfl
    intro d _
    apply prod_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  simp_rw [eq]
  rw [← Fintype.prod_sum b]
  obtain ⟨d,hd⟩ := small
  apply prod_eq_zero (mem_univ d)
  by_cases z : B d = ∅
  · simpa [b,z] using (show ∑ _ : Q, (1:F) = 0 by decide +kernel)
  obtain ⟨i,hi⟩ := card_eq_one.mp (Nat.le_antisymm hd (card_pos.mpr (nonempty_iff_ne_empty.mpr z)))
  simp [b,hi,h]
theorem all_minor_parity [DecidableEq U] (rows cols : U → Ix D)
    (lt : Fintype.card U < 2*Fintype.card D) :
    ∑ x : D → Q, ((padded x).submatrix rows cols).det = 0 := by
  simp_rw [permanent,padded_eq,submatrix_apply,blockDiagonal_apply]
  rw [sum_comm]
  apply sum_eq_zero
  intro σ _
  exact product_zero (fun i => (rows (σ i)).2)
    (fun i s => if (rows (σ i)).2 = (cols i).2 then localM s (rows (σ i)).1 (cols i).1 else 0)
    (fun i => by by_cases a : (rows (σ i)).2 = (cols i).2 <;> simp [a,local_even]) lt
theorem sharp_matrix {L : Type} [Fintype L] (k : L → ℕ)
    (r c : (i : L) → Fin (k i) → Ix D) (w : L → F) (lt : ∀ i, k i < 2*Fintype.card D) :
    ¬ ∀ x : D → Q, (∏ d, (padded x).mulVec (D0 x) (0,d)) =
      ∑ i, w i * ((padded x).submatrix (r i) (c i)).det := by
  intro he
  have h := observation_odd D
  simp_rw [he] at h
  rw [Finset.sum_comm] at h
  have hz (i : L) : (∑ x : D → Q, w i * ((padded x).submatrix (r i) (c i)).det) = 0 := by
    rw [← Finset.mul_sum, all_minor_parity (r i) (c i) (by simpa using lt i),mul_zero]
  simp [hz] at h
def activeSet (x : D → Q) := univ.filter fun i => J0 x i = 1
def diagSet (x : D → Q) := univ.filter fun i => D0 x i = 1
omit [DecidableEq D] in
theorem sharp_sub (x : D → Q) : diagSet x ⊆ activeSet x := by
  simp only [diagSet,activeSet,subset_iff,mem_filter,mem_univ,true_and]
  intro i h
  exact supported _ _ (by rw [show toggle (x i.2) i.1 = 1 from h]; decide)
theorem sharp_mask (x : D → Q) : mask (C0 D) (activeSet x) (diagSet x) = full x := by
  ext i j
  simp [mask,activeSet,diagSet,full]
  rcases dichotomy (D0 x i) with h|h <;> simp [h]
theorem sharp_pad (x : D → Q) : padInv (C0 D) (activeSet x) (diagSet x) = padded x := by
  ext i j
  simp only [padInv,sharp_mask,padded,of_apply]
  simp [activeSet]
theorem sharp_rhs (x : D → Q) : rhs 0 (activeSet x) (diagSet x) = D0 x := by
  funext i
  by_cases h : D0 x i = 1
  · have a := sharp_sub x (show i ∈ diagSet x by simp [diagSet,h])
    simp [rhs,a,diagSet,h]
  · have z := (dichotomy _).resolve_right h
    simp [rhs,diagSet,z]
end
end BooleanMinors
