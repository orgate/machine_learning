import StarTight
import RadoRank

set_option maxHeartbeats 1000000
namespace Paper04.StarModel
variable {V G X : Type*} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G]
  [AddCommGroup X] [Module F X] [FiniteDimensional F X]
variable (M : StarModel V G)

/-- The projected Rado problem uses the same colored occurrences and the
composed vector map. -/
noncomputable def projectedRho (q : (V → F) →ₗ[F] X) : Nat :=
  RadoRank.rho (OccurrenceRank.model (fun e => q (M.occVec e))) Prod.fst M.available Finset.univ

private theorem all_colors (D : Finset (Occurrence V G)) :
    TransversalCompletion.part Prod.fst D (Finset.univ : Finset G) = D := by
  ext e; simp [TransversalCompletion.part]

theorem occurrence_projection (q : (V → F) →ₗ[F] X) (T : Finset (Occurrence V G)) :
    OccurrenceRank.space (fun e => q (M.occVec e)) T = (OccurrenceRank.space M.occVec T).map q := by
  have h : (fun e => q (M.occVec e)) '' (T : Set (Occurrence V G)) =
      q '' (M.occVec '' (T : Set (Occurrence V G))) := by
    ext x
    constructor
    · rintro ⟨e,he,rfl⟩
      exact ⟨M.occVec e,⟨e,he,rfl⟩,rfl⟩
    · rintro ⟨y,⟨e,he,rfl⟩,rfl⟩
      exact ⟨e,he,rfl⟩
  unfold OccurrenceRank.space
  rw [Submodule.map_span, h]

/-- Each maximum original span gives a lower bound on the projected oracle rank. -/
theorem projected_upper (q : (V → F) →ₗ[F] X) (S : M.MaxSelection) :
    Module.finrank F (S.val.space.map q) ≤ M.projectedRho q := by
  let R := OccurrenceRank.model (fun e => q (M.occVec e))
  let T := S.val.occurrences
  obtain ⟨Q,hQT,hQi,hQr⟩ := R.independent_subset T
  have hgood : TransversalCompletion.good R Prod.fst
      (TransversalCompletion.part Prod.fst M.available (Finset.univ : Finset G)) Q := by
    rw [all_colors]
    exact ⟨hQT.trans S.val.occurrences_available,hQi,
      fun x hx y hy h => S.val.occurrences_inj (hQT hx) (hQT hy) h⟩
  have hmax := RadoRank.best_max R Prod.fst M.available Finset.univ Q hgood
  change Q.card ≤ M.projectedRho q at hmax
  rw [hQr] at hmax
  change Module.finrank F (OccurrenceRank.space (fun e => q (M.occVec e)) T) ≤ _ at hmax
  rw [M.occurrence_projection, S.val.occurrences_space] at hmax
  exact hmax

/-- Conversely a maximum projected independent selection lifts, then the
span-preserving completion theorem extends it to a maximum original span. -/
theorem projected_attains (q : (V → F) →ₗ[F] X) :
    ∃ S : M.MaxSelection, Module.finrank F (S.val.space.map q) = M.projectedRho q := by
  classical
  let R := OccurrenceRank.model (fun e => q (M.occVec e))
  let T := RadoRank.best R Prod.fst M.available Finset.univ
  have hT := RadoRank.best_good R Prod.fst M.available Finset.univ
  change TransversalCompletion.good R Prod.fst (TransversalCompletion.part Prod.fst M.available (Finset.univ : Finset G)) T at hT
  rw [all_colors] at hT
  have hli := (OccurrenceRank.indep_iff (fun e => q (M.occVec e)) T).mp hT.2.1
  have hli' : LinearIndependent F (fun i : T => M.occVec i.val) := hli.of_comp q
  have hgood : TransversalCompletion.good M.occRank Prod.fst M.available T :=
    ⟨hT.1,(OccurrenceRank.indep_iff M.occVec T).mpr hli',hT.2.2⟩
  obtain ⟨U,hU,hdom,hmax,_,_,_⟩ := TransversalCompletion.completion_and_tight M.occRank Prod.fst M.available T hgood
  let S := M.selectionOf U hU.1
  have hSU : S.occurrences = U := M.selectionOf_occurrences U hU.1 hU.2.2
  have hS : S.maximum := by
    refine ⟨M.selectionOf_independent U hU,?_⟩
    intro P hp
    have h := hmax P.occurrences (P.occurrences_good hp)
    rw [← hSU,P.occurrences_card,S.occurrences_card] at h
    exact h
  have hs := (OccurrenceRank.dominates_iff M.occVec T U).mp hdom
  have hmap : (OccurrenceRank.space M.occVec T).map q ≤ (OccurrenceRank.space M.occVec U).map q := Submodule.map_mono hs
  have hl := Submodule.finrank_mono hmap
  rw [← M.occurrence_projection q T,← hSU,S.occurrences_space] at hl
  have hr : Module.finrank F (OccurrenceRank.space (fun e => q (M.occVec e)) T) = T.card := hT.2.1
  rw [hr] at hl
  change M.projectedRho q ≤ _ at hl
  exact ⟨⟨S,hS⟩,le_antisymm (M.projected_upper q ⟨S,hS⟩) hl⟩

/-- Periods are exactly the intersection of all maximum transversal spans. -/
theorem period_iff_max_spans (S : M.MaxSelection) (w : V → F) :
    (∀ y : V → F, M.reachable (fun v => y v + w v) ↔ M.reachable y) ↔
      ∀ T : M.MaxSelection, w ∈ T.val.space := by
  have hh := M.deepestTarget_commonOdd S
  have h := GraphicRepair.period_iff_commonZero (M.maxBlocks S) (M.maxBlocks_disjoint S)
    (M.maxBlocks_nonempty S) (M.deepestTarget S) hh w
  have he : (∀ y : V → F, M.reachable (fun v => y v + w v) ↔ M.reachable y) ↔
      GraphicRepair.commonZero (M.maxBlocks S) w := by
    simpa only [GraphicRepair.period, ← M.reachable_iff_blocks M.completion_proof S] using h
  rw [he]
  constructor
  · intro h T
    exact (M.maxBlocks_parity S T w).mpr (h T)
  · intro h T
    exact (M.maxBlocks_parity S T w).mp (h T)

/-- Dimension of the mapped space equals the range of the restricted map. -/
private theorem mapped_eq_range {Y : Type*} [AddCommGroup Y] [Module F Y]
    (W : Submodule F (V → F)) (q : (V → F) →ₗ[F] Y) : W.map q = LinearMap.range (q.comp W.subtype) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,x.property,rfl⟩

/-- The projected rank oracle characterizes nonzero translation periods. -/
theorem period_iff_projected_rank (S : M.MaxSelection) (w : V → F) (hw : w ≠ 0) :
    (∀ y : V → F, M.reachable (fun v => y v + w v) ↔ M.reachable y) ↔
      M.projectedRho ((Submodule.span F ({w} : Set (V → F))).mkQ) + 1 = S.val.used.card := by
  classical
  let q := (Submodule.span F ({w} : Set (V → F))).mkQ
  letI : Nonempty M.MaxSelection := ⟨S⟩
  have hd (T : M.MaxSelection) : Module.finrank F T.val.space = S.val.used.card := by
    have h : Module.finrank F T.val.space = T.val.used.card := by simpa [Selection.space] using finrank_span_eq_card T.property.1
    have h₁ := S.property.2 T.val T.property.1
    have h₂ := T.property.2 S.val S.property.1
    omega
  have hu (T : M.MaxSelection) : Module.finrank F (LinearMap.range (quotientRestriction T.val.space w)) ≤ M.projectedRho q := by
    change Module.finrank F (LinearMap.range (q.comp T.val.space.subtype)) ≤ M.projectedRho q
    rw [← mapped_eq_range]
    exact M.projected_upper q T
  have ha : ∃ T : M.MaxSelection, Module.finrank F (LinearMap.range (quotientRestriction T.val.space w)) = M.projectedRho q := by
    obtain ⟨T,hT⟩ := M.projected_attains q
    refine ⟨T,?_⟩
    change Module.finrank F (LinearMap.range (q.comp T.val.space.subtype)) = M.projectedRho q
    rw [← mapped_eq_range]
    exact hT
  rw [M.period_iff_max_spans S w]
  exact projected_rank_test (fun T : M.MaxSelection => T.val.space) S.val.used.card (M.projectedRho q) hd w hw hu ha
end Paper04.StarModel
#print axioms Paper04.StarModel.projected_attains
#print axioms Paper04.StarModel.period_iff_projected_rank
