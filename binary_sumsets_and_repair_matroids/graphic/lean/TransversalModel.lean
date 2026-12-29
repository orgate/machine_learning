import GraphicIncidence
open scoped BigOperators
namespace Paper04
abbrev K2 := ZMod 2
variable {V G : Type*} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G]

/-- The center is included in every gate's head choices; selecting it is zero. -/
structure StarModel (V G : Type*) where
  center : G → Option V
  allowed : G → Option V → Prop
  center_allowed : ∀ g, allowed g (center g)

namespace StarModel
variable (M : StarModel V G)
def valid (a : G → Option V) : Prop := ∀ g, M.allowed g (a g)
def value (a : G → Option V) : V → K2 :=
  ∑ g : G, GraphicIncidence.link (M.center g) (a g)
def reachable (x : V → K2) : Prop := ∃ a, M.valid a ∧ M.value a = x

structure Selection (M : StarModel V G) where
  used : Finset G
  head : G → Option V
  valid_head : M.valid head

variable {M}

def Selection.vec (S : M.Selection) (i : S.used) : V → K2 :=
  GraphicIncidence.link (M.center i.val) (S.head i.val)
def Selection.space (S : M.Selection) : Submodule K2 (V → K2) :=
  Submodule.span K2 (Set.range S.vec)
def Selection.independent (S : M.Selection) : Prop := LinearIndependent K2 S.vec
def Selection.maximum (S : M.Selection) : Prop := S.independent ∧
  ∀ T : M.Selection, T.independent → T.used.card ≤ S.used.card

def Selection.edges (S : M.Selection) (a b : Option V) : Prop :=
  ∃ i : S.used, a = M.center i.val ∧ b = S.head i.val

theorem Selection.edgeVectors_eq (S : M.Selection) :
    GraphicIncidence.edgeVectors S.edges = Set.range S.vec := by
  ext x
  constructor
  · rintro ⟨a, b, ⟨i, rfl, rfl⟩, hx⟩
    exact ⟨i, hx.symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨M.center i.val, S.head i.val, ⟨i, rfl, rfl⟩, rfl⟩

/-- Binary subset sums of a selected family are reachable. The proof uses the
finite edge-sum characterization, with coefficient functions on selected gates. -/
theorem Selection.span_reachable (S : M.Selection) {x : V → K2} (hx : x ∈ S.space) :
    M.reachable x := by
  classical
  change x ∈ Submodule.span K2 (Set.range S.vec) at hx
  obtain ⟨c, hc⟩ : ∃ c : S.used → K2, (∑ i : S.used, c i • S.vec i) = x := by
    first
    | exact (mem_span_range_iff_exists_fun K2).mp hx
    | exact (Submodule.mem_span_range_iff_exists_fun K2).mp hx
    | let W : Submodule K2 (V → K2) := {
        carrier := { y | ∃ c : S.used → K2, (∑ i : S.used, c i • S.vec i) = y }
        zero_mem' := by
          exact ⟨fun _ => 0, by simp⟩
        add_mem' := by
          rintro a b ⟨c, rfl⟩ ⟨d, rfl⟩
          exact ⟨fun i => c i + d i, by simp [add_smul, Finset.sum_add_distrib]⟩
        smul_mem' := by
          rintro a b ⟨c, rfl⟩
          exact ⟨fun i => a * c i, by simp [mul_smul, Finset.smul_sum]⟩ }
      have hs : Submodule.span K2 (Set.range S.vec) ≤ W := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        change ∃ c : S.used → K2, (∑ j : S.used, c j • S.vec j) = S.vec i
        refine ⟨fun j => if j = i then 1 else 0, ?_⟩
        rw [Finset.sum_eq_single i]
        · simp
        · intro j hj hne
          simp [hne]
        · simp
      exact hs hx
  let a : G → Option V := fun g => if hg : g ∈ S.used then
      if c ⟨g, hg⟩ = 1 then S.head g else M.center g
    else M.center g
  refine ⟨a, ?_, ?_⟩
  · intro g
    by_cases hg : g ∈ S.used
    · by_cases hz : c ⟨g, hg⟩ = 1
      · simpa [a, hg, hz] using S.valid_head g
      · simpa [a, hg, hz] using M.center_allowed g
    · simpa [a, hg] using M.center_allowed g
  · rw [← hc]
    unfold value
    have hz : ∀ g ∉ S.used, GraphicIncidence.link (M.center g) (a g) = 0 := by
      intro g hg
      simp [a, hg, GraphicIncidence.link_self]
    rw [← Finset.sum_subset (Finset.subset_univ S.used) (fun g _ hg => hz g hg)]
    rw [← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro i hi
    have hcases : c i = 0 ∨ c i = 1 := by
      generalize c i = z
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hcases with h | h <;>
      simp [a, i.property, h, Selection.vec, GraphicIncidence.link_self]

variable (M)

/-- Explicit classical dependency: span-preserving augmentation of choices to a
maximum independent transversal. Not installed as a global assumption. -/
def Completion : Prop := ∀ a : G → Option V, M.valid a →
    ∃ S : M.Selection, S.maximum ∧
      ∀ g, GraphicIncidence.link (M.center g) (a g) ∈ S.space

/-- Once augmentation is supplied, the union of maximum spans is exact. -/
theorem reachable_iff_maximum_span (hcomp : M.Completion) (x : V → K2) :
    M.reachable x ↔ ∃ S : M.Selection, S.maximum ∧ x ∈ S.space := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨S, hS, h⟩ := hcomp a ha
    exact ⟨S, hS, S.space.sum_mem (fun g _ => h g)⟩
  · rintro ⟨S, _, hx⟩
    exact S.span_reachable hx
end StarModel
end Paper04
#print axioms Paper04.StarModel.Selection.edgeVectors_eq
#print axioms Paper04.StarModel.Selection.span_reachable
#print axioms Paper04.StarModel.reachable_iff_maximum_span
