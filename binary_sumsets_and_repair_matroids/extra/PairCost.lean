import PairClassification
open Module Paper04.OccurrenceRank
namespace BinaryPairs
variable {I V J : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Fintype J] [DecidableEq J] (p : I × Bool → V)
  (h : V) (hh : ∀ x, ¬ Reach p x ↔ x - h ∈ common p)
  (e : J → V)
include hh

theorem coordinate_test (A : Finset J) :
    (∀ x, ∃ B : Finset J, B ⊆ A ∧ Reach p (x + ∑ j ∈ B, e j)) ↔
      ∃ j ∈ A, e j ∉ common p := by
  classical
  constructor
  · intro hu
    obtain ⟨B,hb,hr⟩ := hu h
    by_contra! hn
    apply (hh _).mpr _ hr
    rw [add_sub_cancel_left]
    exact (common p).sum_mem (fun j hj => hn j (hb hj))
  · rintro ⟨j,hj,hout⟩ x
    by_cases hx : Reach p x
    · exact ⟨∅,Finset.empty_subset _,by simpa⟩
    refine ⟨{j},Finset.singleton_subset_iff.mpr hj,?_⟩
    rw [Finset.sum_singleton]
    by_contra hn
    apply hout
    have hd := (common p).sub_mem ((hh _).mp hn) ((hh _).mp hx)
    rwa [show x + e j - h - (x - h) = e j by abel] at hd

theorem coordinate_cost (gen : Submodule.span F (Set.range e) = ⊤)
    (c : Finset J → ℝ) (mono : ∀ A B, A ⊆ B → c A ≤ c B) :
    ∃ j : J, e j ∉ common p ∧
      (∀ x, ¬ Reach p x → Reach p (x+e j) ∧
        ∀ A : Finset J, Reach p (x + ∑ i ∈ A, e i) → c {j} ≤ c A) ∧
      (∀ x, ∃ A : Finset J, Reach p (x + ∑ i ∈ A, e i) ∧ c A ≤ c {j}) := by
  classical
  let T := Finset.univ.filter (fun j => e j ∉ common p)
  have ht : T.Nonempty := by
    by_contra hn
    have hs : Submodule.span F (Set.range e) ≤ common p := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      by_contra he
      exact hn ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
    rw [gen] at hs
    exact (hh 0).mpr (hs Submodule.mem_top) ⟨∅,by simp,by simp⟩
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image T (fun i => c {i}) ht
  have he := (Finset.mem_filter.mp hj).2
  have hr : ∀ x, ¬ Reach p x → Reach p (x+e j) := by
    intro x hx
    by_contra hn
    apply he
    have hd := (common p).sub_mem ((hh _).mp hn) ((hh _).mp hx)
    rwa [show x + e j - h - (x - h) = e j by abel] at hd
  refine ⟨j,he,?_,?_⟩
  · intro x hx
    refine ⟨hr x hx,?_⟩
    intro A ha
    have ex : ∃ i ∈ A, e i ∉ common p := by
      by_contra! hn
      apply (hh _).mpr _ ha
      rw [show x + (∑ i ∈ A, e i) - h = x - h + ∑ i ∈ A, e i by abel]
      exact (common p).add_mem ((hh x).mp hx) ((common p).sum_mem hn)
    obtain ⟨i,hi,ho⟩ := ex
    exact (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho⟩)).trans
      (mono _ _ (Finset.singleton_subset_iff.mpr hi))
  · intro x
    by_cases hx : Reach p x
    · exact ⟨∅,by simpa,mono _ _ (Finset.empty_subset _)⟩
    exact ⟨{j},by simpa using hr x hx,le_rfl⟩
end BinaryPairs
