import Mathlib

/- Draft of the general mathematical bridge between missing cosets and universal
   repairs. Written for the user's mathlib project; not compiled in this session. -/
namespace Portfolio

/-- A fixed translation repairs every point outside the complement of one coset
    exactly when the translating vector is outside the period subgroup. -/
theorem universalRepair_iff {V : Type*} [AddCommGroup V]
    (W : AddSubgroup V) (h c : V) :
    (∀ x : V, x - h ∉ W ∨ (x + c) - h ∉ W) ↔ c ∉ W := by
  classical
  constructor
  · intro hu hc
    have hzero : h - h ∈ W := by simpa only [sub_self] using W.zero_mem
    have hnext : (h + c) - h ∈ W := by
      have heq : (h + c) - h = c := by abel
      rw [heq]
      exact hc
    rcases hu h with h1 | h2
    · exact h1 hzero
    · exact h2 hnext
  · intro hc x
    by_cases hx : x - h ∈ W
    · right
      intro hxc
      apply hc
      have hd := W.sub_mem hxc hx
      have heq : (x + c) - h - (x - h) = c := by abel
      rw [heq] at hd
      exact hd
    · exact Or.inl hx

/-- A subgroup of available repair shifts suffices for every target iff it
    is not contained in the period subgroup. -/
theorem subgroupRepair_iff {V : Type*} [AddCommGroup V]
    (W U : AddSubgroup V) (h : V) :
    (∀ x : V, ∃ c ∈ U, (x + c) - h ∉ W) ↔ ¬ U ≤ W := by
  classical
  constructor
  · intro hu hle
    obtain ⟨c, hc, hn⟩ := hu h
    apply hn
    have heq : (h + c) - h = c := by abel
    rw [heq]
    exact hle hc
  · intro hn
    have hex : ∃ c : V, c ∈ U ∧ c ∉ W := by
      by_contra he
      apply hn
      intro c hc
      by_contra hw
      exact he ⟨c, hc, hw⟩
    obtain ⟨c, hcU, hcW⟩ := hex
    intro x
    rcases (universalRepair_iff W h c).2 hcW x with hx | hxc
    · refine ⟨0, U.zero_mem, ?_⟩
      simpa only [add_zero] using hx
    · exact ⟨c, hcU, hxc⟩

#print axioms universalRepair_iff
#print axioms subgroupRepair_iff
end Portfolio
