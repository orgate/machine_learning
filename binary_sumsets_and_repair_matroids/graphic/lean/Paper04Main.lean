import PartitionCertificate
import RepairRank
import ProjectedRank
open scoped BigOperators
namespace Paper04
variable {V G I : Type*} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G]
  [Fintype I] [DecidableEq I]

namespace StarModel
variable (M : StarModel V G)
abbrev MaxSelection := { S : M.Selection // S.maximum }

/-- A maximum family has uniform rootless component count. -/
theorem maximum_blocks_card (S T : M.MaxSelection) :
    (rootless S.val.edges).card = (rootless T.val.edges).card := by
  have hs := graph_rank_count S.val.edges
  have ht := graph_rank_count T.val.edges
  rw [S.val.edgeVectors_eq] at hs
  rw [T.val.edgeVectors_eq] at ht
  have h₁ : Module.finrank F (Submodule.span F (Set.range S.val.vec)) = S.val.used.card := by
    simpa using finrank_span_eq_card S.property.1
  have h₂ : Module.finrank F (Submodule.span F (Set.range T.val.vec)) = T.val.used.card := by
    simpa using finrank_span_eq_card T.property.1
  rw [h₁] at hs
  rw [h₂] at ht
  have hle := S.property.2 T.val T.property.1
  have hge := T.property.2 S.val S.property.1
  omega

/-- Reindex every maximum selection by the rootless components of one fixed
maximum selection; no arbitrary extra blocks are introduced. -/
noncomputable def blockEquiv (S T : M.MaxSelection) : rootless S.val.edges ≃ rootless T.val.edges :=
  Fintype.equivOfCardEq (by simpa using M.maximum_blocks_card S T)

noncomputable def maxBlocks (S : M.MaxSelection) (T : M.MaxSelection) (i : rootless S.val.edges) : Finset V :=
  graphBlocks T.val.edges (M.blockEquiv S T i)

theorem maxBlocks_disjoint (S T : M.MaxSelection) (i j : rootless S.val.edges) (hne : i ≠ j) :
    Disjoint (M.maxBlocks S T i) (M.maxBlocks S T j) :=
  graphBlocks_disjoint T.val.edges _ _ (fun h => hne ((M.blockEquiv S T).injective h))

theorem maxBlocks_nonempty (S T : M.MaxSelection) (i : rootless S.val.edges) :
    (M.maxBlocks S T i).Nonempty := graphBlocks_nonempty T.val.edges _

theorem maxBlocks_parity (S T : M.MaxSelection) (x : V → F) :
    x ∈ T.val.space ↔ ∀ i, GraphicRepair.parity (M.maxBlocks S T i) x = 0 := by
  have h := graph_span_eq_kernel T.val.edges
  rw [T.val.edgeVectors_eq] at h
  change x ∈ Submodule.span F (Set.range T.val.vec) ↔ _
  rw [h]
  change blockMap (graphBlocks T.val.edges) x = 0 ↔ _
  constructor
  · intro he i
    exact congrFun he (M.blockEquiv S T i)
  · intro he
    funext j
    obtain ⟨i, rfl⟩ := (M.blockEquiv S T).surjective j
    exact he i

theorem reachable_iff_blocks (hcomp : M.Completion) (S : M.MaxSelection) (x : V → F) :
    M.reachable x ↔ GraphicRepair.covered (M.maxBlocks S) x := by
  rw [M.reachable_iff_maximum_span hcomp]
  constructor
  · rintro ⟨T, hT, hx⟩
    exact ⟨⟨T, hT⟩, (M.maxBlocks_parity S ⟨T, hT⟩ x).mp hx⟩
  · rintro ⟨T, hT⟩
    exact ⟨T.val, T.property, (M.maxBlocks_parity S T x).mpr hT⟩

/-- A tight partition proves existence of the common-odd target rather than
requiring it as a hypothesis. Tightness is the classical rank min--max witness. -/
theorem commonOdd_from_partition (hcomp : M.Completion) (S : M.MaxSelection)
    (P : PartitionWitness M I)
    (htight : Fintype.card I = P.crossing.card + (rootless S.val.edges).card) :
    GraphicRepair.commonOdd (M.maxBlocks S) P.target := by
  classical
  apply (GraphicRepair.deep_iff_commonOdd (M.maxBlocks S) (M.maxBlocks_disjoint S)
    (M.maxBlocks_nonempty S) P.target).mp
  intro E he
  have hr := (M.reachable_iff_blocks hcomp S _).mpr he
  have hl := P.partition_lower_bound E hr
  simpa using (show (rootless S.val.edges).card ≤ E.card by omega)

/-- The complete deepest-hole statement for original star choices, conditional
on the two explicitly named classical certificates (Completion and tight partition). -/
theorem deepest_hole_coset (hcomp : M.Completion) (S : M.MaxSelection)
    (P : PartitionWitness M I)
    (htight : Fintype.card I = P.crossing.card + (rootless S.val.edges).card) (x : V → F) :
    (∀ E : Finset V, M.reachable (GraphicRepair.flip x E) → (rootless S.val.edges).card ≤ E.card) ↔
      (∀ y : V → F, M.reachable (fun v => y v + (x v + P.target v)) ↔ M.reachable y) := by
  classical
  have hc := M.commonOdd_from_partition hcomp S P htight
  have h := GraphicRepair.deepest_coset (M.maxBlocks S) (M.maxBlocks_disjoint S)
    (M.maxBlocks_nonempty S) P.target x hc
  simpa only [GraphicRepair.deep, GraphicRepair.period, ← M.reachable_iff_blocks hcomp S, Fintype.card_coe] using h

/-- The exact radius is the maximum independent-transversal defect. -/
theorem radius_certificate_graphic (hcomp : M.Completion) (S : M.MaxSelection)
    (P : PartitionWitness M I)
    (htight : Fintype.card I = P.crossing.card + (rootless S.val.edges).card) :
    (∀ E : Finset V, M.reachable (GraphicRepair.flip P.target E) →
      (rootless S.val.edges).card ≤ E.card) ∧
    (∀ x : V → F, ∃ E : Finset V, M.reachable (GraphicRepair.flip x E) ∧
      E.card ≤ (rootless S.val.edges).card) := by
  classical
  letI : Nonempty M.MaxSelection := ⟨S⟩
  have h := GraphicRepair.radius_certificate (M.maxBlocks S) (M.maxBlocks_disjoint S)
    (M.maxBlocks_nonempty S) P.target (M.commonOdd_from_partition hcomp S P htight)
  simpa only [GraphicRepair.deep, ← M.reachable_iff_blocks hcomp S, Fintype.card_coe] using h

/-- Universal correction sets are precisely those containing a selector. -/
theorem universal_graphic (hcomp : M.Completion) (S : M.MaxSelection)
    (P : PartitionWitness M I)
    (htight : Fintype.card I = P.crossing.card + (rootless S.val.edges).card) (J : Finset V) :
    (∀ x : V → F, ∃ E : Finset V, E ⊆ J ∧ M.reachable (GraphicRepair.flip x E)) ↔
      ∃ B : Finset V, B ⊆ J ∧ GraphicRepair.onePer (M.maxBlocks S) B := by
  have h := GraphicRepair.universal_iff (M.maxBlocks S) (M.maxBlocks_disjoint S)
    P.target (M.commonOdd_from_partition hcomp S P htight) J
  simpa only [GraphicRepair.universal, ← M.reachable_iff_blocks hcomp S] using h

/-- Inclusion-monotone costs: a cheapest selector is simultaneously worst-case
optimal in the original graphic reachable-set model. -/
theorem monotone_graphic {W : Type*} [Preorder W] (hcomp : M.Completion) (S : M.MaxSelection)
    (P : PartitionWitness M I)
    (htight : Fintype.card I = P.crossing.card + (rootless S.val.edges).card)
    (c : Finset V → W) (hc : ∀ A B : Finset V, A ⊆ B → c A ≤ c B)
    (B : Finset V) (hB : GraphicRepair.onePer (M.maxBlocks S) B)
    (hmin : ∀ J, GraphicRepair.onePer (M.maxBlocks S) J → c B ≤ c J) :
    (M.reachable (GraphicRepair.flip P.target B) ∧
      (∀ J, M.reachable (GraphicRepair.flip P.target J) → c B ≤ c J) ∧
      (∀ x : V → F, ∃ E : Finset V, M.reachable (GraphicRepair.flip x E) ∧ c E ≤ c B)) := by
  have h := GraphicRepair.monotone_cost_certificate (M.maxBlocks S) (M.maxBlocks_disjoint S)
    P.target (M.commonOdd_from_partition hcomp S P htight) c hc B hB hmin
  simpa only [← M.reachable_iff_blocks hcomp S] using h

/-- For a repair rank model whose bases match the maximum-forest selectors,
connect the residual-rank optimization to the original reachable set. -/
theorem residual_radius_graphic (hcomp : M.Completion) (S : M.MaxSelection)
    (P : PartitionWitness M I)
    (htight : Fintype.card I = P.crossing.card + (rootless S.val.edges).card)
    (R : RankModel V)
    (hbase : ∀ B, R.basis B ↔ GraphicRepair.onePer (M.maxBlocks S) B)
    (J : Finset V) :
    (∀ E : Finset V, M.reachable (GraphicRepair.flip P.target E) →
      R.rank Finset.univ - R.rank J ≤ (E \ J).card) ∧
    (∀ x : V → F, ∃ E : Finset V, M.reachable (GraphicRepair.flip x E) ∧
      (E \ J).card ≤ R.rank Finset.univ - R.rank J) := by
  classical
  obtain ⟨B, hB, hcost, hmin⟩ := R.residual_rank J
  have h := GraphicRepair.free_coordinates_certificate (M.maxBlocks S) (M.maxBlocks_disjoint S)
    P.target (M.commonOdd_from_partition hcomp S P htight) J B ((hbase B).mp hB) (by
      intro C hc
      rw [hcost]
      exact hmin C ((hbase C).mpr hc))
  rw [hcost] at h
  simpa only [← M.reachable_iff_blocks hcomp S] using h.2
end StarModel
end Paper04
#print axioms Paper04.StarModel.maximum_blocks_card
#print axioms Paper04.StarModel.reachable_iff_blocks
#print axioms Paper04.StarModel.commonOdd_from_partition
#print axioms Paper04.StarModel.deepest_hole_coset
#print axioms Paper04.StarModel.radius_certificate_graphic
#print axioms Paper04.StarModel.residual_radius_graphic

#print axioms Paper04.StarModel.universal_graphic
#print axioms Paper04.StarModel.monotone_graphic
