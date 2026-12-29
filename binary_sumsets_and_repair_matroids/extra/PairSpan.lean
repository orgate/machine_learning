import TransversalCompletion
import OccurrenceRank
open Paper04 Paper04.TransversalCompletion Paper04.OccurrenceRank Module
namespace BinaryPairs
abbrev F := ZMod 2
variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] (p : I × Bool → V)
abbrev D (V : Type*) [AddCommGroup V] [Module F V] := Module.Dual F V

-- A subset of occurrences with no repeated gate, summed once each.
def Reach (x : V) : Prop :=
  ∃ S : Finset (I × Bool), Set.InjOn Prod.fst (S : Set (I × Bool)) ∧ ∑ e ∈ S, p e = x

def Cert (S : Finset (I × Bool)) : Prop :=
  LinearIndependent F (fun e : S => p e.val) ∧ Set.InjOn Prod.fst (S : Set (I × Bool)) ∧
  ∀ i ∉ S.image Prod.fst, ∀ b, p (i,b) ∈ space p S

theorem cover (x : V) : Reach p x ↔ ∃ S, Cert p S ∧ x ∈ space p S := by
  classical
  constructor
  · rintro ⟨U, hu, rfl⟩
    let R := model p
    obtain ⟨A,hau,ha,hr⟩ := R.independent_subset U
    have hda := R.dominates_reverse_of_rank_eq (R.dominates_of_subset hau) (ha.trans hr)
    obtain ⟨S,hs,hd,_,T,ht,ho⟩ :=
      completion_and_tight R Prod.fst Finset.univ A
        ⟨Finset.subset_univ _,ha,hu.mono (Finset.coe_subset.mpr hau)⟩
    refine ⟨S,⟨(indep_iff p S).mp hs.2.1,hs.2.2,?_⟩,?_⟩
    · intro i hi b
      have hit : i ∈ T := by_contra fun hn => hi (ho i hn)
      apply space_mono p (part_subset Prod.fst S T)
      apply (dominates_iff p _ _).mp ht
      exact Submodule.subset_span ⟨(i,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩,rfl⟩
    · apply (dominates_iff p _ _).mp (R.dominates_trans hd hda)
      exact (space p U).sum_mem fun e he => Submodule.subset_span ⟨e,he,rfl⟩
  · rintro ⟨S,hs,hx⟩
    rw [space_range,Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c,rfl⟩ := hx
    let f := fun e => if h : e ∈ S then c ⟨e,h⟩ else 0
    refine ⟨S.filter (fun e => f e = 1),hs.2.1.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)),?_⟩
    rw [Finset.sum_filter, ← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro e _
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h01 (c e) with h|h <;> simp [f,e.property,h]
end BinaryPairs
