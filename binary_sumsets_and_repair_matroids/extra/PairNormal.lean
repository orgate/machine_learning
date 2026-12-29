import PairForm
open Module Paper04.OccurrenceRank
namespace BinaryPairs
variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] (p : I × Bool → V)
theorem separate (W : Submodule F V) {x : V} (h : x ∉ W) :
    ∃ l : D V, l ∈ W.dualAnnihilator ∧ l x = 1 := by
  have hn := mt (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W x).mp h
  push_neg at hn
  obtain ⟨l,hl,hne⟩ := hn
  exact ⟨l,hl,(show ∀ z : F, z ≠ 0 → z = 1 by decide) _ hne⟩

theorem normal (total : space p Finset.univ = ⊤)
    {S : Finset (I × Bool)} (hs : Cert p S) (l : D V)
    (hl : l ∈ (space p S).dualAnnihilator) (hne : l ≠ 0) :
    Q p l = 0 ∧ om p l ≠ 0 := by
  classical
  have hz := (Submodule.mem_dualAnnihilator l).mp hl
  have used : ∀ e ∈ S, l (p e) = 0 := fun e he => hz _ (Submodule.subset_span ⟨e,he,rfl⟩)
  have free : ∀ i ∉ S.image Prod.fst, ∀ b, l (p (i,b)) = 0 :=
    fun i hi b => hz _ (hs.2.2 i hi b)
  constructor
  · apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ S.image Prod.fst
    · obtain ⟨⟨j,b⟩,he,hj⟩ := Finset.mem_image.mp hi
      change j = i at hj
      subst j
      cases b
      · rw [used _ he,zero_mul]
      · rw [used _ he,mul_zero]
    · rw [free i hi false,zero_mul]
  intro h
  let t := fun i => l (p (i,true)) • p (i,false) + l (p (i,false)) • p (i,true)
  change ∑ i, t i = 0 at h
  rw [← Finset.sum_subset (Finset.subset_univ (S.image Prod.fst))
    (fun i _ hi => by simp [t,free i hi]), Finset.sum_image hs.2.1, ← Finset.sum_attach] at h
  have hh : ∑ e : S, l (p (e.val.1,!e.val.2)) • p e.val = 0 := by
    rw [← h]
    apply Finset.sum_congr rfl
    rintro ⟨⟨i,b⟩,he⟩ _
    cases b <;> simp [t,used _ he]
  have other := Fintype.linearIndependent_iff.mp hs.1
    (fun e : S => l (p (e.val.1,!e.val.2))) hh
  have hall : ∀ e, l (p e) = 0 := by
    rintro ⟨i,b⟩
    by_cases hi : i ∈ S.image Prod.fst
    · obtain ⟨⟨j,c⟩,he,hj⟩ := Finset.mem_image.mp hi
      change j = i at hj
      subst j
      have ho := other ⟨(i,c),he⟩
      cases c <;> cases b <;> first | exact used _ he | exact ho
    · exact free _ hi _
  have hk : space p Finset.univ ≤ LinearMap.ker l := by
    apply Submodule.span_le.mpr
    rintro x ⟨e,_,rfl⟩
    exact hall e
  rw [total] at hk
  exact hne (LinearMap.ext fun x => hk (Submodule.mem_top : x ∈ (⊤ : Submodule F V)))
end BinaryPairs
