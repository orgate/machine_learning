import CoordinateAugment
import StarTight
import RadoRank

set_option maxHeartbeats 1000000
namespace Paper04
namespace RankModel
variable {A B : Type*} [DecidableEq A] [Fintype A] [DecidableEq B] [Fintype B]
/-- Restrict a rank model along an injective ground-set map. -/
def pullback (R : RankModel B) (f : A → B) (hf : Function.Injective f) : RankModel A where
  rank S := R.rank (S.image f)
  empty := by simp [R.empty]
  card_le S := by simpa [Finset.card_image_of_injective S hf] using R.card_le (S.image f)
  mono S T h := R.mono _ _ (Finset.image_subset_image h)
  step S e := by simpa [Finset.image_insert] using R.step (S.image f) (f e)
  diminishing S T e h := by
    simpa [Finset.image_insert] using R.diminishing (S.image f) (T.image f) (f e) (Finset.image_subset_image h)
end RankModel

namespace StarModel
variable {V G : Type*} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G]
variable (M : StarModel V G)

noncomputable def maxSel : M.MaxSelection :=
  ⟨Classical.choose M.maximum_exists, Classical.choose_spec M.maximum_exists⟩

def gateColors : Finset (G ⊕ V) := (Finset.univ : Finset G).image Sum.inl

def coordColors (J : Finset V) : Finset (G ⊕ V) := (gateColors : Finset (G ⊕ V)) ∪ J.image Sum.inr

theorem inl_mem_colors (J : Finset V) (g : G) : Sum.inl g ∈ (coordColors J : Finset (G ⊕ V)) := by
  simp [coordColors,gateColors]

theorem inr_mem_colors (J : Finset V) (v : V) : Sum.inr v ∈ (coordColors J : Finset (G ⊕ V)) ↔ v ∈ J := by
  simp [coordColors,gateColors]

/-- The underlying vector map is independent of which coordinate gates are enabled. -/
theorem coords_occVec_eq (J : Finset V) : (M.withCoords J).occVec = (M.withCoords Finset.univ).occVec := rfl

theorem coords_occRank_eq (J : Finset V) : (M.withCoords J).occRank = (M.withCoords Finset.univ).occRank := rfl

/-- Restrict the all-coordinate Rado family by its colors. Disabling a coordinate
keeps its zero option, which can never occur in an independent selection. -/
theorem coords_good_iff (J : Finset V) (T : Finset (Occurrence V (G ⊕ V))) :
    TransversalCompletion.good (M.withCoords Finset.univ).occRank Prod.fst
      (TransversalCompletion.part Prod.fst (M.withCoords Finset.univ).available (coordColors J)) T ↔
    TransversalCompletion.good (M.withCoords J).occRank Prod.fst (M.withCoords J).available T := by
  classical
  constructor
  · intro h
    refine ⟨?_,?_,h.2.2⟩
    · intro e he
      have ht := Finset.mem_filter.mp (h.1 he)
      have ha := ((M.withCoords Finset.univ).mem_available e).mp ht.1
      apply ((M.withCoords J).mem_available e).mpr
      rcases e with ⟨g,a⟩
      cases g with
      | inl g => exact ha
      | inr v =>
        have hv := (inr_mem_colors (G:=G) J v).mp ht.2
        change a = none ∨ (v ∈ Finset.univ ∧ a = some v) at ha
        rcases ha with h | ⟨_,h⟩
        · exact Or.inl h
        · exact Or.inr ⟨hv,h⟩
    · simpa only [M.coords_occRank_eq J] using h.2.1
  · intro h
    refine ⟨?_,?_,h.2.2⟩
    · intro e he
      have ha := ((M.withCoords J).mem_available e).mp (h.1 he)
      have hli := (OccurrenceRank.indep_iff (M.withCoords J).occVec T).mp h.2.1
      have hn : (M.withCoords J).occVec e ≠ 0 := hli.ne_zero ⟨e,he⟩
      apply Finset.mem_filter.mpr
      rcases e with ⟨g,a⟩
      cases g with
      | inl g => exact ⟨((M.withCoords Finset.univ).mem_available _).mpr ha,inl_mem_colors J g⟩
      | inr v =>
        change a = none ∨ (v ∈ J ∧ a = some v) at ha
        rcases ha with h | ⟨hv,ha⟩
        · subst a
          exfalso
          apply hn
          exact GraphicIncidence.link_self none
        · exact ⟨((M.withCoords Finset.univ).mem_available _).mpr (Or.inr ⟨Finset.mem_univ _,ha⟩),
            (inr_mem_colors (G:=G) J v).mpr hv⟩
    · simpa only [M.coords_occRank_eq J] using h.2.1

noncomputable def allRado : RankModel (G ⊕ V) :=
  RadoRank.model (M.withCoords Finset.univ).occRank Prod.fst (M.withCoords Finset.univ).available

noncomputable def coordRho (J : Finset V) : Nat := M.allRado.rank (coordColors J)

theorem coordRho_eq_max (J : Finset V) (S : (M.withCoords J).MaxSelection) : M.coordRho J = S.val.used.card := by
  classical
  let N := M.withCoords Finset.univ
  let R := N.occRank
  let D := N.available
  let T := RadoRank.best R Prod.fst D (coordColors J)
  have hT := (M.coords_good_iff J T).mp (RadoRank.best_good R Prod.fst D (coordColors J))
  let U := (M.withCoords J).selectionOf T hT.1
  have hl := S.property.2 U ((M.withCoords J).selectionOf_independent T hT)
  rw [← U.occurrences_card, (M.withCoords J).selectionOf_occurrences T hT.1 hT.2.2] at hl
  have hS := (M.coords_good_iff J S.val.occurrences).mpr (S.val.occurrences_good S.property.1)
  have hu := RadoRank.best_max R Prod.fst D (coordColors J) S.val.occurrences hS
  rw [S.val.occurrences_card] at hu
  change T.card = S.val.used.card
  exact le_antisymm hl hu

theorem max_rank_count (S : M.MaxSelection) : S.val.used.card + (rootless S.val.edges).card = Fintype.card V := by
  have h := graph_rank_count S.val.edges
  rw [S.val.edgeVectors_eq] at h
  have hr : Module.finrank F (Submodule.span F (Set.range S.val.vec)) = S.val.used.card := by
    simpa using finrank_span_eq_card S.property.1
  rwa [hr] at h

theorem coord_rank_count (J : Finset V) (S : (M.withCoords J).MaxSelection) :
    M.coordRho J + (rootless S.val.edges).card = Fintype.card V := by
  rw [M.coordRho_eq_max J S]
  exact (M.withCoords J).max_rank_count S

/-- Rank fullness of the augmented transversal system is equivalent to universal
repair. This uses the radius theorem instead of another forest-completion proof. -/
theorem universal_iff_coord_full (J : Finset V) :
    (∀ x : V → F, ∃ E : Finset V, E ⊆ J ∧ M.reachable (GraphicRepair.flip x E)) ↔ M.coordRho J = Fintype.card V := by
  let N := M.withCoords J
  let S := N.maxSel
  have hr := M.coord_rank_count J S
  have hd := N.unconditional_radius S
  constructor
  · intro h
    have hu := (M.coords_reachable_iff J (N.deepestTarget S)).mpr (h _)
    have he := hd.1 ∅ (by simpa [flip_empty] using hu)
    have hz : (rootless S.val.edges).card = 0 :=
      Nat.le_zero.mp (by simpa only [Finset.card_empty] using he)
    simpa only [hz, Nat.add_zero] using hr
  · intro h x
    obtain ⟨E,hE,hc⟩ := hd.2 x
    have hz : E.card = 0 := by omega
    have he : E = ∅ := Finset.card_eq_zero.mp hz
    rw [he,flip_empty] at hE
    exact (M.coords_reachable_iff J x).mp hE

theorem coordRho_empty (S : M.MaxSelection) : M.coordRho ∅ = S.val.used.card := by
  let N := M.withCoords ∅
  let T := N.maxSel
  have hM := M.unconditional_radius S
  have hN := N.unconditional_radius T
  have hMc := M.max_rank_count S
  have hNc := M.coord_rank_count ∅ T
  obtain ⟨E,hE,hc⟩ := hN.2 (M.deepestTarget S)
  have hl := hM.1 E ((M.coords_empty_reachable _).mp hE)
  obtain ⟨B,hB,hb⟩ := hM.2 (N.deepestTarget T)
  have hu := hN.1 B ((M.coords_empty_reachable _).mpr hB)
  omega

theorem coordRho_univ : M.coordRho Finset.univ = Fintype.card V :=
  (M.universal_iff_coord_full Finset.univ).mp (fun x => (M.coords_reachable_iff Finset.univ x).mp (M.coords_univ_reachable x))

/-- A genuine contracted Rado rank on ordinary coordinates. -/
noncomputable def repairRank : RankModel V :=
  (M.allRado.contract (gateColors : Finset (G ⊕ V))).pullback Sum.inr Sum.inr_injective

theorem repairRank_eq (J : Finset V) : M.repairRank.rank J = M.coordRho J - M.coordRho ∅ := by
  simp [repairRank,RankModel.pullback,RankModel.contract,coordRho,coordColors]

theorem repairRank_full (S : M.MaxSelection) : M.repairRank.rank Finset.univ = (rootless S.val.edges).card := by
  rw [M.repairRank_eq,M.coordRho_univ,M.coordRho_empty S]
  have h := M.max_rank_count S
  omega

private theorem coordRho_lower (J : Finset V) : M.coordRho ∅ ≤ M.coordRho J := by
  apply M.allRado.mono
  simp only [coordColors,Finset.image_empty,Finset.union_empty]
  exact Finset.subset_union_left

/-- Close the previously explicit basis-correspondence hypothesis by identifying
full contracted rank with universal repair and using the selector cardinality. -/
theorem repair_basis_iff (S : M.MaxSelection) (B : Finset V) :
    M.repairRank.basis B ↔ GraphicRepair.onePer (M.maxBlocks S) B := by
  classical
  have htotal := M.repairRank_full S
  have hr := M.repairRank_eq B
  have hlo := M.coordRho_lower B
  have he := M.coordRho_empty S
  have hcard := M.max_rank_count S
  constructor
  · intro h
    have hB := h.1
    have hf := h.2
    unfold RankModel.indep at hB
    have hfull : M.coordRho B = Fintype.card V := by omega
    have hu := (M.universal_iff_coord_full B).mpr hfull
    obtain ⟨C,hCB,hC⟩ := (M.unconditional_universal S B).mp hu
    have hc := GraphicRepair.onePer_card (M.maxBlocks S) (M.maxBlocks_disjoint S) C hC
    rw [Fintype.card_coe] at hc
    have hEq : C = B := Finset.eq_of_subset_of_card_le hCB (by omega)
    simpa [hEq] using hC
  · intro h
    have hu := (M.unconditional_universal S B).mpr ⟨B,fun _ h => h,h⟩
    have hfull := (M.universal_iff_coord_full B).mp hu
    have hc := GraphicRepair.onePer_card (M.maxBlocks S) (M.maxBlocks_disjoint S) B h
    rw [Fintype.card_coe] at hc
    constructor
    · unfold RankModel.indep
      omega
    · omega

theorem unconditional_residual (S : M.MaxSelection) (J : Finset V) :
    (∀ E : Finset V, M.reachable (GraphicRepair.flip (M.deepestTarget S) E) →
      M.repairRank.rank Finset.univ - M.repairRank.rank J ≤ (E \ J).card) ∧
    (∀ x : V → F, ∃ E : Finset V, M.reachable (GraphicRepair.flip x E) ∧
      (E \ J).card ≤ M.repairRank.rank Finset.univ - M.repairRank.rank J) := by
  classical
  obtain ⟨B, hB, hcost, hmin⟩ := M.repairRank.residual_rank J
  have h := GraphicRepair.free_coordinates_certificate (M.maxBlocks S) (M.maxBlocks_disjoint S)
    (M.deepestTarget S) (M.deepestTarget_commonOdd S) J B ((M.repair_basis_iff S B).mp hB) (by
      intro C hc
      rw [hcost]
      exact hmin C ((M.repair_basis_iff S C).mpr hc))
  rw [hcost] at h
  simpa only [← M.reachable_iff_blocks M.completion_proof S] using h.2
end StarModel
end Paper04

#print axioms Paper04.StarModel.coords_good_iff
#print axioms Paper04.StarModel.coordRho_eq_max
#print axioms Paper04.StarModel.universal_iff_coord_full
#print axioms Paper04.StarModel.repairRank
#print axioms Paper04.StarModel.repair_basis_iff
#print axioms Paper04.StarModel.unconditional_residual
