import ParityCover
import GraphicIncidence
open scoped BigOperators
namespace Paper04
abbrev F := ZMod 2
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- Linear map whose coordinates are the block parities. -/
def blockMap (b : I → Finset V) : (V → F) →ₗ[F] (I → F) where
  toFun x i := GraphicRepair.parity (b i) x
  map_add' x y := by
    funext i
    exact GraphicRepair.parity_add (b i) x y
  map_smul' a x := by
    funext i
    change (∑ v ∈ b i, a * x v) = a * (∑ v ∈ b i, x v)
    rw [Finset.mul_sum]

/-- Disjoint nonempty blocks give independent parity constraints. -/
theorem blockMap_surjective (b : I → Finset V)
    (hd : ∀ i j, i ≠ j → Disjoint (b i) (b j))
    (hn : ∀ i, (b i).Nonempty) : Function.Surjective (blockMap b) := by
  classical
  intro y
  choose f hf using hn
  let K : Finset I := Finset.univ.filter (fun i => y i = 1)
  refine ⟨GraphicRepair.bit (K.image f), ?_⟩
  funext i
  change GraphicRepair.parity (b i) (GraphicRepair.bit (K.image f)) = y i
  rw [GraphicRepair.parity_selected b f hd hf K i]
  have h : y i = 0 ∨ y i = 1 := by
    generalize y i = z
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h with h | h <;> simp [K, h]

/-- Exact rank-nullity count, including the case of zero blocks. -/
theorem block_kernel_codimension (b : I → Finset V)
    (hd : ∀ i j, i ≠ j → Disjoint (b i) (b j))
    (hn : ∀ i, (b i).Nonempty) :
    Module.finrank F (LinearMap.ker (blockMap b)) + Fintype.card I = Fintype.card V := by
  have hr : LinearMap.range (blockMap b) = ⊤ :=
    LinearMap.range_eq_top.mpr (blockMap_surjective b hd hn)
  have h := LinearMap.finrank_range_add_finrank_ker (blockMap b)
  rw [hr] at h
  simp only [finrank_top, Module.finrank_fintype_fun_eq_card] at h
  omega

/-- Reindex the nonroot fibers by precisely their actual representatives. -/
noncomputable def rootless (E : Option V → Option V → Prop) : Finset V := by
  classical
  exact Finset.univ.filter (fun a => (GraphicIncidence.fiber (GraphicIncidence.graphAnchor E) a).Nonempty)

noncomputable def graphBlocks (E : Option V → Option V → Prop) : rootless E → Finset V :=
  fun a => GraphicIncidence.fiber (GraphicIncidence.graphAnchor E) a.val

theorem graphBlocks_nonempty (E : Option V → Option V → Prop) (a : rootless E) :
    (graphBlocks E a).Nonempty := by
  classical
  have h := a.property
  unfold rootless at h
  unfold graphBlocks
  exact (Finset.mem_filter.mp h).2

theorem graphBlocks_disjoint (E : Option V → Option V → Prop) (a b : rootless E)
    (hab : a ≠ b) : Disjoint (graphBlocks E a) (graphBlocks E b) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v ha hb
  have h₁ : GraphicIncidence.graphAnchor E v = some a.val := (Finset.mem_filter.mp ha).2
  have h₂ : GraphicIncidence.graphAnchor E v = some b.val := (Finset.mem_filter.mp hb).2
  exact hab (Subtype.ext (Option.some.inj (h₁.symm.trans h₂)))

theorem graph_span_eq_kernel (E : Option V → Option V → Prop) :
    Submodule.span F (GraphicIncidence.edgeVectors E) = LinearMap.ker (blockMap (graphBlocks E)) := by
  classical
  ext x
  rw [GraphicIncidence.span_iff_graph_parity]
  change (∀ a : V, GraphicIncidence.blockParity (GraphicIncidence.graphAnchor E) a x = 0) ↔
    blockMap (graphBlocks E) x = 0
  constructor
  · intro h
    funext a
    exact h a.val
  · intro h a
    by_cases ha : (GraphicIncidence.fiber (GraphicIncidence.graphAnchor E) a).Nonempty
    · have hm : a ∈ rootless E := by simp [rootless, ha]
      exact congrFun h (⟨a, hm⟩ : rootless E)
    · have he : GraphicIncidence.fiber (GraphicIncidence.graphAnchor E) a = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp ha
      simp [GraphicIncidence.blockParity, GraphicIncidence.parity, he]

/-- The count of rootless components is the incidence-span codimension. -/
theorem graph_rank_count (E : Option V → Option V → Prop) :
    Module.finrank F (Submodule.span F (GraphicIncidence.edgeVectors E)) +
      (rootless E).card = Fintype.card V := by
  classical
  rw [graph_span_eq_kernel]
  simpa using block_kernel_codimension (graphBlocks E) (graphBlocks_disjoint E) (graphBlocks_nonempty E)
end Paper04
#print axioms Paper04.blockMap_surjective
#print axioms Paper04.block_kernel_codimension
#print axioms Paper04.graph_span_eq_kernel
#print axioms Paper04.graph_rank_count
