import StarCompletion
import Paper04Main

set_option maxHeartbeats 1000000

namespace GraphicIncidence
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem fiber_delta_parity (anchor : V → Option V) (a : Option V) (i : V) :
    parity (fiber anchor i) (delta a) = (if label anchor a = some i then 1 else 0) := by
  classical
  rw [parity_delta]
  cases a <;> simp [fiber, label]

/-- A link in the incidence span cannot join two different components. -/
theorem link_same_label (E : Option V → Option V → Prop) (a b : Option V)
    (h : link a b ∈ Submodule.span F (edgeVectors E)) :
    label (graphAnchor E) a = label (graphAnchor E) b := by
  classical
  rw [span_iff_graph_parity] at h
  have hp (i : V) : (if label (graphAnchor E) a = some i then (1 : F) else 0) +
      (if label (graphAnchor E) b = some i then (1 : F) else 0) = 0 := by
    have hh := h i
    change parity (fiber (graphAnchor E) i) (delta a + delta b) = 0 at hh
    rw [parity_add, fiber_delta_parity, fiber_delta_parity] at hh
    exact hh
  cases ha : label (graphAnchor E) a with
  | none =>
    cases hb : label (graphAnchor E) b with
    | none => rfl
    | some j => simpa [ha,hb] using hp j
  | some i =>
    cases hb : label (graphAnchor E) b with
    | none => simpa [ha,hb] using hp i
    | some j =>
      by_cases he : j = i
      · simp [he]
      · have hh := hp i
        simp [ha,hb,he] at hh
end GraphicIncidence

namespace Paper04.StarModel
variable {V G : Type*} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G]
variable (M : StarModel V G)

namespace Selection
variable {M}
def restrictColors (S : M.Selection) (A : Finset G) : M.Selection :=
  ⟨S.used.filter (fun g => g ∈ A), S.head, S.valid_head⟩

theorem restrict_occurrences (S : M.Selection) (A : Finset G) :
    (S.restrictColors A).occurrences = TransversalCompletion.part Prod.fst S.occurrences A := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp he
    have hg' := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨g,hg'.1,rfl⟩,hg'.2⟩
  · intro he
    have he' := Finset.mem_filter.mp he
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp he'.1
    exact Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr ⟨hg,he'.2⟩,rfl⟩

theorem restrict_independent (S : M.Selection) (h : S.independent) (A : Finset G) :
    (S.restrictColors A).independent := by
  apply (S.restrictColors A).occurrences_indep.mp
  rw [S.restrict_occurrences]
  exact M.occRank.indep_subset (TransversalCompletion.part_subset Prod.fst S.occurrences A) (S.occurrences_indep.mpr h)
end Selection

/-- Obtain a tight color family from any actual maximum selection. -/
theorem maximum_tight_colors (S : M.MaxSelection) :
    ∃ A : Finset G,
      M.occRank.dominates (TransversalCompletion.part Prod.fst S.val.occurrences A)
        (TransversalCompletion.part Prod.fst M.available A) ∧
      ∀ g : G, g ∉ A → g ∈ S.val.used := by
  classical
  have hs := S.val.occurrences_good S.property.1
  have hmax : TransversalCompletion.locallyMax M.occRank Prod.fst M.available S.val.occurrences ∅ := by
    intro T ht _
    let U := M.selectionOf T ht.1
    have h := S.property.2 U (M.selectionOf_independent T ht)
    rw [← U.occurrences_card, ← S.val.occurrences_card, M.selectionOf_occurrences T ht.1 ht.2.2] at h
    exact h
  obtain ⟨A,hdom,hocc⟩ := TransversalCompletion.tight_of_localMax M.occRank Prod.fst M.available hs
    (M.occRank.dominates_of_subset (Finset.empty_subset _)) hmax
  refine ⟨A,hdom,?_⟩
  intro g hg
  obtain ⟨e,he,heg⟩ := Finset.mem_image.mp (hocc g hg)
  obtain ⟨g',hg',rfl⟩ := Finset.mem_image.mp he
  change g' = g at heg
  exact heg ▸ hg'

noncomputable def typedLabel (E : Option V → Option V → Prop) (a : Option V) : Option (rootless E) := by
  classical
  exact if h : ∃ i : rootless E, GraphicIncidence.label (GraphicIncidence.graphAnchor E) a = some i.val then
    some (Classical.choose h) else none

theorem typedLabel_same (E : Option V → Option V → Prop) {a b : Option V}
    (h : GraphicIncidence.label (GraphicIncidence.graphAnchor E) a = GraphicIncidence.label (GraphicIncidence.graphAnchor E) b) :
    typedLabel E a = typedLabel E b := by
  classical
  by_cases ha : ∃ i : rootless E, GraphicIncidence.label (GraphicIncidence.graphAnchor E) a = some i.val
  · have hb : ∃ i : rootless E, GraphicIncidence.label (GraphicIncidence.graphAnchor E) b = some i.val := by
      rw [← h]
      exact ha
    simp only [typedLabel, dif_pos ha, dif_pos hb]
    congr 1
    apply Subtype.ext
    exact Option.some.inj ((Classical.choose_spec ha).symm.trans (h.trans (Classical.choose_spec hb)))
  · have hb : ¬ ∃ i : rootless E, GraphicIncidence.label (GraphicIncidence.graphAnchor E) b = some i.val := by
      rw [← h]
      exact ha
    simp [typedLabel, ha, hb]

theorem typedLabel_root (E : Option V → Option V → Prop) : typedLabel E none = none := by
  classical
  simp [typedLabel, GraphicIncidence.label]

noncomputable def blockRep (E : Option V → Option V → Prop) (i : rootless E) : V :=
  Classical.choose (graphBlocks_nonempty E i)

theorem blockRep_label (E : Option V → Option V → Prop) (i : rootless E) :
    typedLabel E (some (blockRep E i)) = some i := by
  classical
  have hv : blockRep E i ∈ graphBlocks E i := Classical.choose_spec (graphBlocks_nonempty E i)
  have ha : GraphicIncidence.label (GraphicIncidence.graphAnchor E) (some (blockRep E i)) = some i.val :=
    (Finset.mem_filter.mp hv).2
  unfold typedLabel
  split_ifs with h
  · congr 1
    apply Subtype.ext
    exact Option.some.inj ((Classical.choose_spec h).symm.trans ha)
  · exact (h ⟨i,ha⟩).elim

/-- The certificate partition is the component partition of the restricted
selected graph. All colors in the tight family are internal. -/
noncomputable def partitionOf (S : M.MaxSelection) (A : Finset G)
    (hdom : M.occRank.dominates (TransversalCompletion.part Prod.fst S.val.occurrences A)
      (TransversalCompletion.part Prod.fst M.available A)) :
    PartitionWitness M (rootless (S.val.restrictColors A).edges) where
  label := typedLabel (S.val.restrictColors A).edges
  root_label := typedLabel_root _
  crossing := Finset.univ \ A
  noncrossing g hg a ha := by
    classical
    have hgA : g ∈ A := by simpa using hg
    have hga : (g,a) ∈ TransversalCompletion.part Prod.fst M.available A :=
      Finset.mem_filter.mpr ⟨(M.mem_available _).mpr ha,hgA⟩
    have hx := (OccurrenceRank.closes_iff M.occVec _ (g,a)).mp (hdom (g,a) hga)
    rw [← S.val.restrict_occurrences, (S.val.restrictColors A).occurrences_space] at hx
    change GraphicIncidence.link (M.center g) a ∈ Submodule.span K2 (Set.range (S.val.restrictColors A).vec) at hx
    rw [← (S.val.restrictColors A).edgeVectors_eq] at hx
    exact typedLabel_same _ (GraphicIncidence.link_same_label _ _ _ hx).symm
  rep := blockRep _
  rep_label := blockRep_label _

/-- Pure arithmetic, isolated from dependent graph and rank expressions. -/
private theorem tight_count_nat (s t ks kt r q : Nat)
    (hS : s + ks = r) (hT : t + kt = r)
    (hle : t ≤ s) (hq : q = s - t) : kt = q + ks := by
  omega

/-- The count needed to apply the integrated main theorems. -/
theorem partitionOf_tight (S : M.MaxSelection) (A : Finset G)
    (hdom : M.occRank.dominates (TransversalCompletion.part Prod.fst S.val.occurrences A)
      (TransversalCompletion.part Prod.fst M.available A))
    (hocc : ∀ g : G, g ∉ A → g ∈ S.val.used) :
    Fintype.card (rootless (S.val.restrictColors A).edges) =
      (M.partitionOf S A hdom).crossing.card + (rootless S.val.edges).card := by
  classical
  let T := S.val.restrictColors A
  have hS := graph_rank_count S.val.edges
  have hT := graph_rank_count T.edges
  rw [S.val.edgeVectors_eq] at hS
  rw [T.edgeVectors_eq] at hT
  have hi : T.independent := S.val.restrict_independent S.property.1 A
  have hrS : Module.finrank F (Submodule.span F (Set.range S.val.vec)) = S.val.used.card := by
    simpa using finrank_span_eq_card S.property.1
  have hrT : Module.finrank F (Submodule.span F (Set.range T.vec)) = T.used.card := by
    simpa using finrank_span_eq_card hi
  have hSc : S.val.used.card + (rootless S.val.edges).card = Fintype.card V := by
    simpa only [hrS] using hS
  have hTc : T.used.card + (rootless T.edges).card = Fintype.card V := by
    simpa only [hrT] using hT
  have hs : T.used ⊆ S.val.used := Finset.filter_subset _ _
  have hdiff : S.val.used \ T.used = Finset.univ \ A := by
    ext g
    simp only [T, Selection.restrictColors, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hg,hng⟩ hA
      exact hng ⟨hg,hA⟩
    · intro hg
      exact ⟨hocc g hg,fun h => hg h.2⟩
  have hc : (Finset.univ \ A).card = S.val.used.card - T.used.card := by
    rw [← hdiff]
    exact Finset.card_sdiff hs
  rw [Fintype.card_coe]
  change (rootless T.edges).card = (Finset.univ \ A).card + (rootless S.val.edges).card
  exact tight_count_nat S.val.used.card T.used.card (rootless S.val.edges).card
    (rootless T.edges).card (Fintype.card V) (Finset.univ \ A).card
    hSc hTc (Finset.card_le_card hs) hc

/-- Only retain the existence of a common-odd target, not a dependent
record containing the partition and its index type. -/
theorem commonOdd_exists (S : M.MaxSelection) :
    ∃ x : V → F, GraphicRepair.commonOdd (M.maxBlocks S) x := by
  obtain ⟨A,hdom,hocc⟩ := M.maximum_tight_colors S
  let P : PartitionWitness M (rootless (S.val.restrictColors A).edges) :=
    M.partitionOf S A hdom
  have ht : Fintype.card (rootless (S.val.restrictColors A).edges) =
      P.crossing.card + (rootless S.val.edges).card :=
    M.partitionOf_tight S A hdom hocc
  exact ⟨P.target, M.commonOdd_from_partition M.completion_proof S P ht⟩

noncomputable def deepestTarget (S : M.MaxSelection) : V → F :=
  Classical.choose (M.commonOdd_exists S)

theorem deepestTarget_commonOdd (S : M.MaxSelection) :
    GraphicRepair.commonOdd (M.maxBlocks S) (M.deepestTarget S) :=
  Classical.choose_spec (M.commonOdd_exists S)

/-- No completion or partition hypothesis remains in these wrappers. -/
theorem unconditional_radius (S : M.MaxSelection) :
    (∀ E : Finset V, M.reachable (GraphicRepair.flip (M.deepestTarget S) E) → (rootless S.val.edges).card ≤ E.card) ∧
    (∀ x : V → F, ∃ E : Finset V, M.reachable (GraphicRepair.flip x E) ∧ E.card ≤ (rootless S.val.edges).card) := by
  classical
  letI : Nonempty M.MaxSelection := ⟨S⟩
  have h := GraphicRepair.radius_certificate (M.maxBlocks S) (M.maxBlocks_disjoint S)
    (M.maxBlocks_nonempty S) (M.deepestTarget S) (M.deepestTarget_commonOdd S)
  simpa only [GraphicRepair.deep, ← M.reachable_iff_blocks M.completion_proof S, Fintype.card_coe] using h

theorem unconditional_coset (S : M.MaxSelection) (x : V → F) :
    (∀ E : Finset V, M.reachable (GraphicRepair.flip x E) → (rootless S.val.edges).card ≤ E.card) ↔
      (∀ y : V → F, M.reachable (fun v => y v + (x v + M.deepestTarget S v)) ↔ M.reachable y) := by
  classical
  have h := GraphicRepair.deepest_coset (M.maxBlocks S) (M.maxBlocks_disjoint S)
    (M.maxBlocks_nonempty S) (M.deepestTarget S) x (M.deepestTarget_commonOdd S)
  simpa only [GraphicRepair.deep, GraphicRepair.period, ← M.reachable_iff_blocks M.completion_proof S, Fintype.card_coe] using h

theorem unconditional_universal (S : M.MaxSelection) (J : Finset V) :
    (∀ x : V → F, ∃ E : Finset V, E ⊆ J ∧ M.reachable (GraphicRepair.flip x E)) ↔
      ∃ B : Finset V, B ⊆ J ∧ GraphicRepair.onePer (M.maxBlocks S) B := by
  have h := GraphicRepair.universal_iff (M.maxBlocks S) (M.maxBlocks_disjoint S)
    (M.deepestTarget S) (M.deepestTarget_commonOdd S) J
  simpa only [GraphicRepair.universal, ← M.reachable_iff_blocks M.completion_proof S] using h

theorem unconditional_monotone {W : Type*} [Preorder W] (S : M.MaxSelection)
    (c : Finset V → W) (hc : ∀ A B, A ⊆ B → c A ≤ c B) (B : Finset V)
    (hB : GraphicRepair.onePer (M.maxBlocks S) B)
    (hmin : ∀ J, GraphicRepair.onePer (M.maxBlocks S) J → c B ≤ c J) :
    (M.reachable (GraphicRepair.flip (M.deepestTarget S) B) ∧
      (∀ J, M.reachable (GraphicRepair.flip (M.deepestTarget S) J) → c B ≤ c J)) ∧
    (∀ x : V → F, ∃ E : Finset V, M.reachable (GraphicRepair.flip x E) ∧ c E ≤ c B) := by
  have h := GraphicRepair.monotone_cost_certificate (M.maxBlocks S) (M.maxBlocks_disjoint S)
    (M.deepestTarget S) (M.deepestTarget_commonOdd S) c hc B hB hmin
  simp only [← M.reachable_iff_blocks M.completion_proof S] at h
  exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
end Paper04.StarModel

#print axioms Paper04.StarModel.commonOdd_exists
#print axioms Paper04.StarModel.deepestTarget_commonOdd
#print axioms Paper04.StarModel.unconditional_radius
#print axioms Paper04.StarModel.unconditional_coset
#print axioms Paper04.StarModel.unconditional_universal
#print axioms Paper04.StarModel.unconditional_monotone
