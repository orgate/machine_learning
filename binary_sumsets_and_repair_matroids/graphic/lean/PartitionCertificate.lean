import ForestRank
import TransversalModel
open scoped BigOperators
namespace Paper04
variable {V G I : Type*} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G]
  [Fintype I] [DecidableEq I]

/-- A partition witness: a root block is labeled none; other blocks have labels I.
Every noncrossing gate has all its choices within its center's block. -/
structure PartitionWitness (M : StarModel V G) (I : Type*) where
  label : Option V → Option I
  root_label : label none = none
  crossing : Finset G
  noncrossing : ∀ g, g ∉ crossing → ∀ a, M.allowed g a → label a = label (M.center g)
  rep : I → V
  rep_label : ∀ i, label (some (rep i)) = some i

namespace PartitionWitness
variable {M : StarModel V G} (P : PartitionWitness M I)
def blocks (i : I) : Finset V := Finset.univ.filter (fun v => P.label (some v) = some i)

theorem disjoint_blocks (i j : I) (h : i ≠ j) : Disjoint (P.blocks i) (P.blocks j) := by
  apply Finset.disjoint_left.mpr
  intro v hi hj
  exact h (Option.some.inj ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))

theorem rep_mem (i : I) : P.rep i ∈ P.blocks i := by
  simp [blocks, P.rep_label i]

/-- Explicit target: the crossing centers plus one representative per rootless block. -/
def target : V → F :=
  (∑ g ∈ P.crossing, GraphicIncidence.delta (M.center g)) +
    GraphicRepair.bit (Finset.univ.image P.rep)

private theorem delta_block (a : Option V) (i : I) :
    GraphicRepair.parity (P.blocks i) (GraphicIncidence.delta a) =
      if P.label a = some i then 1 else 0 := by
  change GraphicIncidence.parity (P.blocks i) (GraphicIncidence.delta a) = _
  rw [GraphicIncidence.parity_delta]
  cases a with
  | none => simp [P.root_label]
  | some v => simp [blocks]

private theorem link_block (a b : Option V) (i : I) :
    GraphicRepair.parity (P.blocks i) (GraphicIncidence.link a b) =
      (if P.label a = some i then 1 else 0) + (if P.label b = some i then 1 else 0) := by
  change GraphicRepair.parity (P.blocks i) (fun v => GraphicIncidence.delta a v + GraphicIncidence.delta b v) = _
  rw [GraphicRepair.parity_add, P.delta_block, P.delta_block]

private theorem self_zero (x : F) : x + x = 0 := by
  have hc : x = 0 ∨ x = 1 := by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hc with hc | hc <;> rw [hc] <;> decide

/-- Each block not hit by a crossing head must be hit by a repair. -/
theorem unhit_block (a : G → Option V) (ha : M.valid a) (E : Finset V)
    (he : M.value a = GraphicRepair.flip P.target E) (i : I)
    (hunhit : ∀ g ∈ P.crossing, P.label (a g) ≠ some i) : ∃ v ∈ P.blocks i, v ∈ E := by
  classical
  let q := blockMap P.blocks
  have hy : q (M.value a) i = q (∑ g ∈ P.crossing, GraphicIncidence.delta (M.center g)) i := by
    unfold StarModel.value
    simp only [map_sum, Finset.sum_apply]
    change (∑ g : G, GraphicRepair.parity (P.blocks i) (GraphicIncidence.link (M.center g) (a g))) =
      ∑ g ∈ P.crossing, GraphicRepair.parity (P.blocks i) (GraphicIncidence.delta (M.center g))
    rw [← Finset.sum_subset (Finset.subset_univ P.crossing)]
    · apply Finset.sum_congr rfl
      intro g hg
      rw [P.link_block, P.delta_block, if_neg (hunhit g hg), add_zero]
    · intro g _ hg
      rw [P.link_block, P.noncrossing g hg (a g) (ha g)]
      exact self_zero _
  have ht : q P.target i = q (∑ g ∈ P.crossing, GraphicIncidence.delta (M.center g)) i + 1 := by
    unfold target
    rw [map_add]
    change q _ i + GraphicRepair.parity (P.blocks i) (GraphicRepair.bit (Finset.univ.image P.rep)) = _
    rw [GraphicRepair.parity_selected P.blocks P.rep P.disjoint_blocks P.rep_mem Finset.univ i]
    simp
  have hm : GraphicRepair.parity (P.blocks i) P.target ≠ GraphicRepair.parity (P.blocks i) (M.value a) := by
    change q P.target i ≠ q (M.value a) i
    rw [ht, hy]
    intro h
    have h' : (1 : F) = 0 := add_left_cancel (show q (∑ g ∈ P.crossing, GraphicIncidence.delta (M.center g)) i + 1 = q (∑ g ∈ P.crossing, GraphicIncidence.delta (M.center g)) i + 0 by simpa using h)
    exact one_ne_zero h'
  rw [he] at hm
  obtain ⟨v, hv, hne⟩ := GraphicRepair.parity_mismatch (P.blocks i) P.target (GraphicRepair.flip P.target E) hm
  refine ⟨v, hv, ?_⟩
  by_contra hn
  apply hne
  simp [GraphicRepair.flip, GraphicRepair.bit, hn]

/-- The classical partition lower bound, proved for any supplied partition.
The existence of a rank-tight partition is a separate min--max obligation. -/
theorem partition_lower_bound (E : Finset V) (he : M.reachable (GraphicRepair.flip P.target E)) :
    Fintype.card I ≤ P.crossing.card + E.card := by
  classical
  obtain ⟨a, ha, h⟩ := he
  let hit : Finset I := Finset.univ.filter (fun i => ∃ g ∈ P.crossing, P.label (a g) = some i)
  have hp : ∀ i : hit, ∃ g, g ∈ P.crossing ∧ P.label (a g) = some i.val := by
    intro i
    exact (Finset.mem_filter.mp i.property).2
  choose f hf hf' using hp
  let f' : hit → P.crossing := fun i => ⟨f i, hf i⟩
  have hinj : Function.Injective f' := by
    intro i j hij
    apply Subtype.ext
    have hfg : f i = f j := congrArg Subtype.val hij
    exact Option.some.inj ((hf' i).symm.trans (hfg.symm ▸ hf' j))
  have hcard : hit.card ≤ P.crossing.card := by
    simpa using Fintype.card_le_of_injective f' hinj
  let miss : Finset I := Finset.univ \ hit
  have hm : ∀ i : miss, ∃ v ∈ P.blocks i.val, v ∈ E := by
    intro i
    apply P.unhit_block a ha E h i.val
    intro g hg heq
    exact (Finset.mem_sdiff.mp i.property).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, heq⟩)
  choose u hu hu' using hm
  let u' : miss → E := fun i => ⟨u i, hu' i⟩
  have hinj' : Function.Injective u' := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    have hv : u i = u j := congrArg Subtype.val hij
    exact (Finset.disjoint_left.mp (P.disjoint_blocks i.val j.val hne)) (hu i) (hv.symm ▸ hu j)
  have hcard' : miss.card ≤ E.card := by
    simpa using Fintype.card_le_of_injective u' hinj'
  have hsum : miss.card + hit.card = Fintype.card I := by
    simpa [miss] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ hit)
  omega
end PartitionWitness
end Paper04
#print axioms Paper04.PartitionWitness.unhit_block
#print axioms Paper04.PartitionWitness.partition_lower_bound
