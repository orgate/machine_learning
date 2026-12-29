import PairSpan
open Module Paper04.OccurrenceRank
namespace BinaryPairs
variable {I V : Type*} [Fintype I] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] (p : I × Bool → V)
noncomputable section
def Q (l : D V) : F := ∑ i : I, l (p (i,false)) * l (p (i,true))
def om : D V →ₗ[F] V where
  toFun l := ∑ i : I, (l (p (i,true)) • p (i,false) + l (p (i,false)) • p (i,true))
  map_add' l m := by
    simp only [LinearMap.add_apply, add_smul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; abel
  map_smul' a l := by
    simp only [RingHom.id_apply, LinearMap.smul_apply,smul_eq_mul, mul_smul,
      Finset.smul_sum, smul_add]

theorem polar (l m : D V) : Q p (l+m) = Q p l + Q p m + l (om p m) := by
  simp only [Q, om, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
    map_sum,map_add,map_smul,smul_eq_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

theorem symm_form (l m : D V) : l (om p m) = m (om p l) := by
  apply add_left_cancel (a := Q p l + Q p m)
  rw [← polar, add_comm l m, polar, add_comm (Q p m)]

theorem alt (l : D V) : l (om p l) = 0 := by
  have dbl : ∀ a : F, a+a=0 := by decide
  have h := polar p l l
  rw [show l+l=0 by ext x; exact dbl _, dbl, zero_add] at h
  rw [← h]; simp [Q]

theorem factor (hr : finrank F (LinearMap.range (om p)) ≤ 2)
    (a b : D V) (hab : a (om p b) = 1) (l : D V) :
    om p l = l (om p b) • om p a + l (om p a) • om p b := by
  have hba := (symm_form p b a).trans hab
  have hi : LinearIndependent F ![om p a,om p b] := by
    apply LinearIndependent.pair_iff.mpr
    intro s t h
    constructor
    · simpa [map_smul,hba,alt] using congrArg b h
    · simpa [map_smul,hab,alt] using congrArg a h
  have hle : Submodule.span F (Set.range ![om p a,om p b]) ≤ LinearMap.range (om p) := by
    apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    fin_cases i
    · exact ⟨a,rfl⟩
    · exact ⟨b,rfl⟩
  have he := Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_span_eq_card hi]; simpa using hr)
  have hx : om p l ∈ Submodule.span F (Set.range ![om p a,om p b]) := he.symm ▸
    (show om p l ∈ LinearMap.range (om p) from ⟨l,rfl⟩)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  rw [symm_form p l b, symm_form p l a, ← hc]
  simp [map_smul,hba,hab,alt]

theorem canonical (hr : finrank F (LinearMap.range (om p)) ≤ 2)
    (a b : D V) (hab : a (om p b) = 1) :
    ∃ h : V, ∀ l : D V, l h = Q p l + l (om p a) * l (om p b) + l (om p a) + l (om p b) := by
  let f := fun l : D V => Q p l + l (om p a) * l (om p b) + l (om p a) + l (om p b)
  have ha : ∀ l m, f (l+m) = f l + f m := by
    intro l m
    unfold f
    rw [polar, factor p hr a b hab m]
    simp only [LinearMap.add_apply,map_add,map_smul,smul_eq_mul]
    have h2 : (2 : F) = 0 := by decide
    ring_nf
    simp [h2]
  let L : D (D V) := {
    toFun := f
    map_add' := ha
    map_smul' := by
        intro c l
        have hc : c = 0 ∨ c = 1 := by revert c; decide
        rcases hc with rfl|rfl <;> simp [f,Q] }
  obtain ⟨h,hh⟩ := (Module.evalEquiv F V).surjective L
  exact ⟨h, fun l => DFunLike.congr_fun hh l⟩
end
end BinaryPairs
