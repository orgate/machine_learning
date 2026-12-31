import Dimension
namespace BooleanMinors
open Finset LinearMap Module
noncomputable section
variable {V E : Type} [Fintype V] [DecidableEq V]
def low (V : Type) [Fintype V] (d : ℕ) := (univ : Finset V).powerset.filter fun t => t.card ≤ d
theorem low_card (V : Type) [Fintype V] :
    (low V 2).card = 1 + Fintype.card V + Nat.choose (Fintype.card V) 2 := by
  classical
  let a := fun k => powersetCard k (univ : Finset V)
  have h : low V 2 = (a 0 ∪ a 1) ∪ a 2 := by
    ext t
    simp only [low,a,mem_filter,mem_union,mem_powersetCard,mem_powerset,subset_univ,true_and]
    omega
  have d : Disjoint (a 0 ∪ a 1) (a 2) := by
    rw [disjoint_left]
    intro t
    simp only [a,mem_union,mem_powersetCard,subset_univ,true_and]
    omega
  have f : Disjoint (a 0) (a 1) := by
    rw [disjoint_left]
    intro t
    simp only [a,mem_union,mem_powersetCard,subset_univ,true_and]
    omega
  rw [h,card_union_of_disjoint d,card_union_of_disjoint f]
  simp [a,card_powersetCard]
def evalCoeffs (d : ℕ) : (↥(low V d) → F) →ₗ[F] ((V → F) → F) where
  toFun c x := ∑ t, c t * mono t.val x
  map_add' := by intros; funext; simp [add_mul,sum_add_distrib]
  map_smul' := by intros; funext; simp [mul_assoc,mul_sum]
theorem eval_inj (d : ℕ) : Function.Injective (evalCoeffs (V:=V) d) := by
  classical
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro c hc
  have zero (s : Finset V) : ∀ hs : s ∈ low V d, c ⟨s,hs⟩ = 0 := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro hs
      have e : (∑ t, c t * mono t.val (pointOf s)) = 0 := congrFun hc (pointOf s)
      rw [sum_eq_single (⟨s,hs⟩ : ↥(low V d))] at e
      · have z : mono s (pointOf s) = 1 := prod_eq_one fun i hi => if_pos hi
        simpa [z] using e
      · intro t _ ne
        by_cases h : t.val ⊆ s
        · rw [ih t.val (Finset.ssubset_iff_subset_ne.mpr ⟨h,fun he => ne (Subtype.ext he)⟩) t.property,zero_mul]
        · obtain ⟨i,hi,n⟩ := not_subset.mp h
          have z : mono t.val (pointOf s) = 0 := prod_eq_zero hi (if_neg n)
          rw [z,mul_zero]
      · simp
  exact funext fun s => zero _ s.property
theorem coeff_list (d : ℕ) (c : ↥(low V d) → F) :
    ∃ l, (∀ t ∈ l, t.card ≤ d) ∧ evalCoeffs d c = poly l := by
  classical
  have a (s : Finset ↥(low V d)) :
      ∃ l : List (Finset V), (∀ t ∈ l, t.card ≤ d) ∧
       ∀ x, (∑ t ∈ s, c t * mono t.val x) = poly l x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨[],by simp,by simp [poly]⟩
    | @insert i s ni ih =>
      obtain ⟨l,hl,eq⟩ := ih
      rcases dichotomy (c i) with h|h
      · exact ⟨l,hl,by intro x; simp [sum_insert ni,h,eq]⟩
      · exact ⟨i.val::l,by simpa using And.intro (mem_filter.mp i.property).2 hl,
          by intro x; rw [sum_insert ni,eq]; simp [poly,h]⟩
  obtain ⟨l,h,eq⟩ := a univ
  exact ⟨l,h,funext eq⟩
theorem contains_mono (t : Finset V) (d : ℕ) (h : t.card ≤ d) :
    mono t ∈ LinearMap.range (evalCoeffs d) := by
  classical
  let a : ↥(low V d) := ⟨t,by simp [low,h]⟩
  refine ⟨fun i => if i = a then 1 else 0,?_⟩
  funext x
  simp [evalCoeffs,ite_mul,a]
end
end BooleanMinors
