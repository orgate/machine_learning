import TransversalCompletion

set_option maxHeartbeats 1000000

/-! Independent-representative rank as a genuine RankModel on colors, derived
from the tight-family certificate rather than assumed as another axiom. -/
namespace Paper04.RadoRank
open TransversalCompletion
variable {E G : Type*} [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]
variable (R : RankModel E) (c : E → G) (D : Finset E)

private theorem empty_good (J : Finset G) : good R c (part c D J) ∅ := by
  refine ⟨Finset.empty_subset _, ?_, ?_⟩
  · simp [RankModel.indep, R.empty]
  · simp

noncomputable def best (J : Finset G) : Finset E :=
  Classical.choose (completion_and_tight R c (part c D J) ∅ (empty_good R c D J))

theorem best_good (J : Finset G) : good R c (part c D J) (best R c D J) :=
  (Classical.choose_spec (completion_and_tight R c (part c D J) ∅ (empty_good R c D J))).1

theorem best_max (J : Finset G) (T : Finset E) (h : good R c (part c D J) T) : T.card ≤ (best R c D J).card :=
  (Classical.choose_spec (completion_and_tight R c (part c D J) ∅ (empty_good R c D J))).2.2.1 T h

noncomputable def rho (J : Finset G) : Nat := (best R c D J).card

private theorem part_mono {J K : Finset G} (h : J ⊆ K) : part c D J ⊆ part c D K := by
  intro x hx
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,h (Finset.mem_filter.mp hx).2⟩

private theorem part_inter (J K : Finset G) : part c D (J ∩ K) = part c D J ∩ part c D K := by
  ext e; simp only [part, Finset.mem_filter, Finset.mem_inter]; tauto
private theorem part_union (J K : Finset G) : part c D (J ∪ K) = part c D J ∪ part c D K := by
  ext e; simp only [part, Finset.mem_filter, Finset.mem_union]; tauto

private theorem image_subset (J : Finset G) (T : Finset E) (h : good R c (part c D J) T) : T.image c ⊆ J := by
  intro g hg
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hg
  exact (Finset.mem_filter.mp (h.1 he)).2

theorem rho_mono {J K : Finset G} (h : J ⊆ K) : rho R c D J ≤ rho R c D K := by
  have hT := best_good R c D J
  exact best_max R c D K _ ⟨hT.1.trans (part_mono c D h),hT.2⟩

theorem rho_card (J : Finset G) : rho R c D J ≤ J.card := by
  have hT := best_good R c D J
  have h := Finset.card_le_card (image_subset R c D J _ hT)
  rw [Finset.card_image_of_injOn hT.2.2] at h
  exact h

/-- Weak duality for every color subset A. -/
theorem rho_bound (J A : Finset G) : rho R c D J ≤ R.rank (part c D A) + (J \ A).card := by
  let T := best R c D J
  let U := part c T A
  have hT := best_good R c D J
  have hu : U ⊆ part c D A := by
    intro e he
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hT.1 (Finset.mem_filter.mp he).1)).1,(Finset.mem_filter.mp he).2⟩
  have hi := R.indep_subset (part_subset c T A) hT.2.1
  have hr := R.mono U (part c D A) hu
  unfold RankModel.indep at hi
  have ho : (T \ U).image c ⊆ J \ A := by
    intro g hg
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hg
    have ht := (Finset.mem_sdiff.mp he).1
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (hT.1 ht)).2,fun ha =>
      (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨ht,ha⟩)⟩
  have hinj : Set.InjOn c ((T \ U : Finset E) : Set E) := by
    intro x hx y hy hxy
    exact hT.2.2 (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy
  have hcard := Finset.card_le_card ho
  rw [Finset.card_image_of_injOn hinj, Finset.card_sdiff (part_subset c T A)] at hcard
  have huc := Finset.card_le_card (part_subset c T A)
  change R.rank U = U.card at hi
  change T.card - U.card ≤ (J \ A).card at hcard
  change U.card ≤ T.card at huc
  have huRank : U.card ≤ R.rank (part c D A) := by omega
  change T.card ≤ R.rank (part c D A) + (J \ A).card
  omega

/-- Strong duality: the orbit certificate attains the rank upper bound. -/
theorem rho_tight (J : Finset G) : ∃ A : Finset G, A ⊆ J ∧ rho R c D J = R.rank (part c D A) + (J \ A).card := by
  classical
  let T := best R c D J
  have hT := best_good R c D J
  obtain ⟨A,hdom,hocc⟩ := (Classical.choose_spec (completion_and_tight R c (part c D J) ∅ (empty_good R c D J))).2.2.2
  let B := A ∩ J
  let U := part c T A
  have hpart : part c (part c D J) A = part c D B := by
    ext e; simp only [B, part, Finset.mem_filter, Finset.mem_inter]; tauto
  rw [hpart] at hdom
  have hsub : U ⊆ part c D B := by
    intro e he
    have h := Finset.mem_filter.mp (hT.1 (Finset.mem_filter.mp he).1)
    exact Finset.mem_filter.mpr ⟨h.1,Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp he).2,h.2⟩⟩
  have hle := R.rank_le_of_dominates hdom
  have hge := R.mono U (part c D B) hsub
  have hi := R.indep_subset (part_subset c T A) hT.2.1
  unfold RankModel.indep at hi
  have hEq : (T \ U).image c = J \ B := by
    ext g
    constructor
    · intro hg
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hg
      have ht := (Finset.mem_sdiff.mp he).1
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (hT.1 ht)).2,fun hb =>
        (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨ht,(Finset.mem_inter.mp hb).1⟩)⟩
    · intro hg
      have hg' := Finset.mem_sdiff.mp hg
      have hna : g ∉ A := fun ha => hg'.2 (Finset.mem_inter.mpr ⟨ha,hg'.1⟩)
      obtain ⟨e,he,heq⟩ := Finset.mem_image.mp (hocc g hna)
      exact Finset.mem_image.mpr ⟨e,Finset.mem_sdiff.mpr ⟨he,fun h => hna (heq ▸ (Finset.mem_filter.mp h).2)⟩,heq⟩
  have hinj : Set.InjOn c ((T \ U : Finset E) : Set E) := by
    intro x hx y hy hxy
    exact hT.2.2 (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy
  have hc := Finset.card_image_of_injOn hinj
  rw [hEq, Finset.card_sdiff (part_subset c T A)] at hc
  have hu := Finset.card_le_card (part_subset c T A)
  change R.rank (part c D B) ≤ R.rank U at hle
  change R.rank U = U.card at hi
  change (J \ B).card = T.card - U.card at hc
  change U.card ≤ T.card at hu
  have hRank : R.rank (part c D B) = U.card := by omega
  refine ⟨B,Finset.inter_subset_right,?_⟩
  change T.card = R.rank (part c D B) + (J \ B).card
  omega

theorem rho_submod (J K : Finset G) : rho R c D (J ∪ K) + rho R c D (J ∩ K) ≤ rho R c D J + rho R c D K := by
  obtain ⟨A,hAJ,hA⟩ := rho_tight R c D J
  obtain ⟨B,hBK,hB⟩ := rho_tight R c D K
  have h₁ := rho_bound R c D (J ∪ K) (A ∪ B)
  have h₂ := rho_bound R c D (J ∩ K) (A ∩ B)
  have hr := R.submodular (part c D A) (part c D B)
  rw [part_union] at h₁
  rw [part_inter] at h₂
  have hu : A ∪ B ⊆ J ∪ K := by
    intro g hg; rcases Finset.mem_union.mp hg with h | h
    · exact Finset.mem_union_left _ (hAJ h)
    · exact Finset.mem_union_right _ (hBK h)
  have hi : A ∩ B ⊆ J ∩ K := fun _ h => Finset.mem_inter.mpr ⟨hAJ (Finset.mem_inter.mp h).1,hBK (Finset.mem_inter.mp h).2⟩
  rw [Finset.card_sdiff hu] at h₁
  rw [Finset.card_sdiff hi] at h₂
  rw [Finset.card_sdiff hAJ] at hA
  rw [Finset.card_sdiff hBK] at hB
  have hcu := Finset.card_union_add_card_inter J K
  have hca := Finset.card_union_add_card_inter A B
  have hcl := Finset.card_le_card hu
  have hci := Finset.card_le_card hi
  have hcj := Finset.card_le_card hAJ
  have hck := Finset.card_le_card hBK
  omega

/-- The Rado rank axioms are conclusions of the generic proof. -/
noncomputable def model : RankModel G where
  rank := rho R c D
  empty := Nat.eq_zero_of_le_zero (by simpa using rho_card R c D ∅)
  card_le := rho_card R c D
  mono _ _ h := rho_mono R c D h
  step J e := by
    have h := rho_submod R c D J ({e} : Finset G)
    have hcard := rho_card R c D ({e} : Finset G)
    have hu : J ∪ {e} = insert e J := by ext x; simp [or_comm]
    rw [hu] at h
    simp only [Finset.card_singleton] at hcard
    omega
  diminishing A B e hAB := by
    by_cases he : e ∈ B
    · rw [Finset.insert_eq_of_mem he]
      have h := rho_mono R c D (Finset.subset_insert e A)
      omega
    · have hu : B ∪ insert e A = insert e B := by
        ext x; simp only [Finset.mem_union,Finset.mem_insert]; constructor <;> intro h
        · rcases h with h | h | h
          · exact Or.inr h
          · exact Or.inl h
          · exact Or.inr (hAB h)
        · rcases h with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
      have hi : B ∩ insert e A = A := by
        ext x; simp only [Finset.mem_inter,Finset.mem_insert]; constructor
        · rintro ⟨hb,h | ha⟩
          · exact (he (h ▸ hb)).elim
          · exact ha
        · intro ha; exact ⟨hAB ha,Or.inr ha⟩
      have h := rho_submod R c D B (insert e A)
      rw [hu,hi] at h
      omega
end Paper04.RadoRank
#print axioms Paper04.RadoRank.rho_tight
#print axioms Paper04.RadoRank.rho_submod
#print axioms Paper04.RadoRank.model
