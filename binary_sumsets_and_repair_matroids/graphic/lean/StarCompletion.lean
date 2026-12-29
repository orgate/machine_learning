import TransversalCompletion
import OccurrenceRank
import TransversalModel

set_option maxHeartbeats 1000000

namespace Paper04.StarModel
variable {V G : Type*} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G]
variable (M : StarModel V G)

abbrev Occurrence (V G : Type*) := G × Option V

def occVec (e : Occurrence V G) : V → K2 := GraphicIncidence.link (M.center e.1) e.2

noncomputable def available : Finset (Occurrence V G) := by
  classical
  exact Finset.univ.filter (fun e => M.allowed e.1 e.2)

theorem mem_available (e : Occurrence V G) : e ∈ M.available ↔ M.allowed e.1 e.2 := by
  classical
  simp [available]

noncomputable def occRank : RankModel (Occurrence V G) := OccurrenceRank.model M.occVec

namespace Selection
variable {M}
def occurrences (S : M.Selection) : Finset (Occurrence V G) := S.used.image (fun g => (g, S.head g))

theorem occurrences_card (S : M.Selection) : S.occurrences.card = S.used.card := by
  apply Finset.card_image_of_injective
  intro a b h
  exact congrArg Prod.fst h

theorem occurrences_inj (S : M.Selection) : Set.InjOn Prod.fst (S.occurrences : Set (Occurrence V G)) := by
  intro a ha b hb he
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hb
  change g = h at he
  subst h
  rfl

theorem occurrences_available (S : M.Selection) : S.occurrences ⊆ M.available := by
  intro e he
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp he
  exact (M.mem_available _).mpr (S.valid_head g)

theorem occurrences_space (S : M.Selection) : OccurrenceRank.space M.occVec S.occurrences = S.space := by
  have h : M.occVec '' (S.occurrences : Set (Occurrence V G)) = Set.range S.vec := by
    ext x
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp he
      exact ⟨⟨g, hg⟩, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨(g.val, S.head g.val), Finset.mem_image.mpr ⟨g.val, g.property, rfl⟩, rfl⟩
  unfold OccurrenceRank.space Selection.space
  rw [h]

theorem occurrences_indep (S : M.Selection) : M.occRank.indep S.occurrences ↔ S.independent := by
  change Module.finrank K2 (OccurrenceRank.space M.occVec S.occurrences) = S.occurrences.card ↔ LinearIndependent K2 S.vec
  rw [S.occurrences_space, S.occurrences_card]
  constructor
  · intro h
    apply linearIndependent_iff_card_le_finrank_span.mpr
    change Fintype.card S.used ≤ Module.finrank K2 S.space
    simpa [h]
  · intro h
    simpa [Selection.space] using finrank_span_eq_card h

theorem occurrences_good (S : M.Selection) (h : S.independent) :
    TransversalCompletion.good M.occRank Prod.fst M.available S.occurrences :=
  ⟨S.occurrences_available, S.occurrences_indep.mpr h, S.occurrences_inj⟩
end Selection

noncomputable def chosenHead (T : Finset (Occurrence V G)) (g : G) : Option V := by
  classical
  exact if h : ∃ a, (g,a) ∈ T then Classical.choose h else M.center g

theorem chosenHead_eq (T : Finset (Occurrence V G)) (hi : Set.InjOn Prod.fst (T : Set (Occurrence V G)))
    {g : G} {a : Option V} (ha : (g,a) ∈ T) : M.chosenHead T g = a := by
  classical
  unfold chosenHead
  split_ifs with h
  · have h' := hi (Classical.choose_spec h) ha (rfl : (g, Classical.choose h).1 = (g,a).1)
    exact congrArg Prod.snd h'
  · exact (h ⟨a,ha⟩).elim

noncomputable def selectionOf (T : Finset (Occurrence V G)) (hT : T ⊆ M.available) : M.Selection where
  used := T.image Prod.fst
  head := M.chosenHead T
  valid_head g := by
    classical
    unfold chosenHead
    split_ifs with h
    · exact (M.mem_available _).mp (hT (Classical.choose_spec h))
    · exact M.center_allowed g

theorem selectionOf_occurrences (T : Finset (Occurrence V G)) (hT : T ⊆ M.available)
    (hi : Set.InjOn Prod.fst (T : Set (Occurrence V G))) : (M.selectionOf T hT).occurrences = T := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp he
    change g ∈ T.image Prod.fst at hg
    obtain ⟨p,hp,hpg⟩ := Finset.mem_image.mp hg
    rcases p with ⟨g',a⟩
    change g' = g at hpg
    subst g'
    change (g, M.chosenHead T g) ∈ T
    rw [M.chosenHead_eq T hi hp]
    exact hp
  · intro he
    rcases e with ⟨g,a⟩
    apply Finset.mem_image.mpr
    refine ⟨g, Finset.mem_image.mpr ⟨(g,a), he, rfl⟩, ?_⟩
    change (g, M.chosenHead T g) = (g,a)
    rw [M.chosenHead_eq T hi he]

theorem selectionOf_independent (T : Finset (Occurrence V G))
    (hT : TransversalCompletion.good M.occRank Prod.fst M.available T) : (M.selectionOf T hT.1).independent := by
  apply (M.selectionOf T hT.1).occurrences_indep.mp
  rw [M.selectionOf_occurrences T hT.1 hT.2.2]
  exact hT.2.1

/-- The previously open Completion hypothesis, obtained from the generic
finite rank exchange proof. This theorem assumes no transversal completion. -/
theorem completion_proof : M.Completion := by
  classical
  intro a ha
  let S₀ : M.Selection := ⟨Finset.univ, a, ha⟩
  let U := S₀.occurrences
  obtain ⟨Q,hQU,hQi,hQr⟩ := M.occRank.independent_subset U
  have hQ : TransversalCompletion.good M.occRank Prod.fst M.available Q :=
    ⟨hQU.trans S₀.occurrences_available, hQi, fun x hx y hy he => S₀.occurrences_inj (hQU hx) (hQU hy) he⟩
  have hdom : M.occRank.dominates Q U := by
    apply M.occRank.dominates_reverse_of_rank_eq (M.occRank.dominates_of_subset hQU)
    exact hQi.trans hQr
  obtain ⟨T,hT,hTQ,hmax,_,_,_⟩ := TransversalCompletion.completion_and_tight M.occRank Prod.fst M.available Q hQ
  let S := M.selectionOf T hT.1
  have hST : S.occurrences = T := M.selectionOf_occurrences T hT.1 hT.2.2
  refine ⟨S, ⟨M.selectionOf_independent T hT, ?_⟩, ?_⟩
  · intro P hp
    have h := hmax P.occurrences (P.occurrences_good hp)
    rw [← hST, P.occurrences_card, S.occurrences_card] at h
    exact h
  · intro g
    have hspan := (OccurrenceRank.dominates_iff M.occVec U T).mp (M.occRank.dominates_trans hTQ hdom)
    have hg : (g,a g) ∈ U := Finset.mem_image.mpr ⟨g,Finset.mem_univ _,rfl⟩
    have h := hspan (Submodule.subset_span (show M.occVec (g,a g) ∈ M.occVec '' (U : Set (Occurrence V G)) from ⟨(g,a g),hg,rfl⟩))
    rw [← hST, S.occurrences_space] at h
    exact h

/-- Every finite star model has a maximum independent selection. -/
theorem maximum_exists : ∃ S : M.Selection, S.maximum := by
  obtain ⟨S,hS,_⟩ := M.completion_proof M.center M.center_allowed
  exact ⟨S,hS⟩
end Paper04.StarModel
#print axioms Paper04.StarModel.completion_proof
#print axioms Paper04.StarModel.maximum_exists
