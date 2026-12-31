import Unified
namespace BooleanMinors
open Matrix Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
def principal (C : Matrix V V F) (l : V → F) (J D : Finset V) :=
  ((mask C J D)⁻¹).mulVec (rhs l J D)
def feasible (C : Matrix V V F) (l x : V → F) :=
  ∀ i, x i ≠ 0 → C.mulVec x i = l i
theorem support_sol (C : Matrix V V F) (l x : V → F) (J D : Finset V)
    (sol : (mask C J D).mulVec x = rhs l J D) :
    (∀ i ∉ J, x i = 0) ∧ feasible C l x := by
  have z (i) (hi : i ∉ J) : x i = 0 := by
    have a := inactive C l J D x i hi
    exact a.1.symm.trans ((congrFun sol i).trans a.2)
  refine ⟨z,fun i hn => ?_⟩
  have hi : i ∈ J := Classical.byContradiction (fun n => hn (z i n))
  have eq : (mask C J D).mulVec x i = C.mulVec x i + if i ∈ D then 1 else 0 := by
    have a (j : V) : mask C J D i j * x j =
        C i j * x j + if i=j then (if i ∈ D then 1 else 0) else 0 := by
      by_cases e : i=j
      · subst j; simp [mask,hi,(dichotomy _).resolve_left hn]
      by_cases hj : j ∈ J
      · simp [mask,hi,hj,e]
      · simp [z j hj,e]
    simp only [mulVec,dotProduct,a,sum_add_distrib]
    simp
  have a := congrFun sol i
  rw [eq] at a
  exact add_right_cancel (a.trans (by simp [rhs,hi]))
theorem principal_ok (C : Matrix V V F) (l : V → F) (J D : Finset V)
    [Invertible (mask C J D)] :
    feasible C l (principal C l J D) ∧ principal C l J D =
      (padInv C J D).mulVec (fun i => l i + if i ∈ D then 1 else 0) := by
  have a := support_sol C l (principal C l J D) J D (by
    rw [principal,mulVec_mulVec,mul_nonsing_inv _ (isUnit_det_of_invertible _),one_mulVec])
  refine ⟨a.2,?_⟩
  funext i
  by_cases hi : i ∈ J
  · apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ J <;> simp [rhs,padInv,hi,hj]
  · rw [a.1 i hi]
    simp [padInv,hi,mulVec,dotProduct]
theorem principal_kernel (C : Matrix V V F) (l : V → F) (P : (V → F) → F) :
    (∀ J, moment C l J ∅ P = 0) ↔ ∀ x, feasible C l x → P x = 0 := by
  let supp (x : V → F) := univ.filter fun i => x i ≠ 0
  have mem (x : V → F) (i : V) : i ∈ supp x ↔ x i ≠ 0 := by simp [supp]
  constructor
  · intro h x hx
    have main (s : Finset V) : ∀ y, supp y = s → feasible C l y → P y = 0 := by
      induction s using Finset.strongInductionOn with
      | _ s ih =>
        intro y hy fy
        have sol : (mask C s ∅).mulVec y = rhs l s ∅ := by
          funext i
          have m (j) : j ∈ s ↔ y j ≠ 0 := hy ▸ mem y j
          by_cases hi : i ∈ s
          · have eq : (mask C s ∅).mulVec y i = C.mulVec y i := by
              apply sum_congr rfl
              intro j _
              by_cases hj : j ∈ s
              · simp [mask,hi,hj]
              · have z := not_not.mp (mt (m j).mpr hj)
                simp [z]
            rw [eq,fy i ((m i).mp hi)]
            simp [rhs,hi]
          · have a := inactive C l s ∅ y i hi
            exact a.1.trans ((not_not.mp (mt (m i).mpr hi)).trans a.2.symm)
        have a := h s
        unfold moment raw at a
        rw [sum_eq_single y] at a
        · simpa [sol] using a
        · intro z _ ne
          split
          · rename_i hz
            obtain ⟨b,fz⟩ := support_sol _ _ _ _ _ hz
            have sub : supp z ⊆ s := fun i hi => Classical.byContradiction
              (fun n => (mem z i).mp hi (b i n))
            have ns : supp z ≠ s := by
              intro eq
              apply ne
              funext i
              have t : z i ≠ 0 ↔ y i ≠ 0 := by rw [← mem,← mem,eq,hy]
              rcases dichotomy (z i) with q|q <;> rcases dichotomy (y i) with r|r <;> simp [q,r] at t ⊢
            exact ih _ (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ns⟩) _ rfl fz
          · rfl
        · simp
    exact main _ x rfl hx
  · intro h J
    apply sum_eq_zero
    intro x _
    split
    · rename_i hx; exact h _ (support_sol _ _ _ _ _ hx).2
    · rfl
theorem sharp_witness (V : Type) [Fintype V] [DecidableEq V] :
    ∃ T : Finset (Ix V), T.card = Fintype.card V ∧
      ∀ (L : Type) [Fintype L] (k : L → ℕ) (r c : (i : L) → Fin (k i) → Ix V) (w : L → F),
      (∀ i, k i < 2*Fintype.card V) →
      ¬ ∀ J D, D ⊆ J → IsUnit (mask (C0 V) J D).det →
        mono T (principal (C0 V) 0 J D) =
          ∑ i, w i * ((padInv (C0 V) J D).submatrix (r i) (c i)).det := by
  let f := fun d : V => ((0 : Q),d)
  have inj : Function.Injective f := fun _ _ e => congrArg Prod.snd e
  refine ⟨univ.image f,by rw [card_image_of_injective _ inj,card_univ],?_⟩
  intro L inst k r c w lt h
  apply sharp_matrix k r c w lt
  intro x
  have unit : IsUnit (mask (C0 V) (activeSet x) (diagSet x)).det := by
    rw [sharp_mask]; exact isUnit_det_of_right_inverse (full_product x)
  letI := invertibleOfIsUnitDet _ unit
  have a := h _ _ (sharp_sub x) unit
  have eq := (principal_ok (C0 V) 0 (activeSet x) (diagSet x)).2
  have b : (fun i => (0:F) + if i ∈ diagSet x then 1 else 0) = D0 x := by
    funext i
    rcases dichotomy (D0 x i) with h|h <;> simp [diagSet,h]
  simp only [Pi.zero_apply] at eq
  simp_rw [sharp_pad] at a
  rw [eq,sharp_pad,b,mono,prod_image inj.injOn] at a
  exact a
end
end BooleanMinors
