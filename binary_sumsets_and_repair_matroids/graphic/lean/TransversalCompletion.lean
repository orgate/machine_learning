import RankClosure

set_option maxHeartbeats 1000000

/-! A finite rank-model proof of span-preserving independent-transversal completion.
The orbit is an existence proof, not an efficient enumeration algorithm. -/
namespace Paper04.TransversalCompletion
variable {E G : Type*} [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]
variable (R : RankModel E) (color : E → G) (D : Finset E)

def good (T : Finset E) : Prop := T ⊆ D ∧ R.indep T ∧ Set.InjOn color (T : Set E)
def free (T : Finset E) (g : G) : Prop := ∀ e ∈ T, color e ≠ g

noncomputable def part (T : Finset E) (A : Finset G) : Finset E := T.filter (fun e => color e ∈ A)

theorem part_subset (T : Finset E) (A : Finset G) : part color T A ⊆ T := Finset.filter_subset _ _

theorem free_of_not_mem_image {T : Finset E} {g : G} (h : g ∉ T.image color) : free color T g := by
  intro e he heq
  exact h (Finset.mem_image.mpr ⟨e, he, heq⟩)

private theorem free_not_mem {T : Finset E} {f : E} (h : free color T (color f)) : f ∉ T :=
  fun hf => h f hf rfl

private theorem good_insert {T : Finset E} {f : E} (hT : good R color D T) (hf : f ∈ D)
    (hfree : free color T (color f)) (hcl : ¬R.closes T f) : good R color D (insert f T) := by
  refine ⟨?_, R.indep_insert hT.2.1 hcl, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hf
    · exact hT.1 hx
  · intro x hx y hy hxy
    change x ∈ insert f T at hx
    change y ∈ insert f T at hy
    rcases Finset.mem_insert.mp hx with hxf | hxT
    · rcases Finset.mem_insert.mp hy with hyf | hyT
      · exact hxf.trans hyf.symm
      · exact (hfree y hyT (hxy.symm.trans (congrArg color hxf))).elim
    · rcases Finset.mem_insert.mp hy with hyf | hyT
      · exact (hfree x hxT (hxy.trans (congrArg color hyf))).elim
      · exact hT.2.2 hxT hyT hxy

private theorem good_erase {T : Finset E} (hT : good R color D T) (e : E) : good R color D (T.erase e) :=
  ⟨(Finset.erase_subset e T).trans hT.1, R.indep_subset (Finset.erase_subset e T) hT.2.1,
    fun _ hx _ hy h => hT.2.2 (Finset.erase_subset e T hx) (Finset.erase_subset e T hy) h⟩

/-- An exchange leaves the total rank closure and cardinality unchanged. -/
inductive Orbit (R₀ : RankModel E) (c₀ : E → G) (D₀ : Finset E) (S : Finset E) : Finset E → Prop
  | start : Orbit R₀ c₀ D₀ S S
  | swap {T : Finset E} (path : Orbit R₀ c₀ D₀ S T) (e f : E) (he : e ∈ T)
      (hf : f ∈ D₀) (hfree : free c₀ T (c₀ f))
      (hgood : good R₀ c₀ D₀ (insert f (T.erase e)))
      (hcard : (insert f (T.erase e)).card = T.card)
      (hfwd : R₀.dominates T (insert f (T.erase e)))
      (hbwd : R₀.dominates (insert f (T.erase e)) T) : Orbit R₀ c₀ D₀ S (insert f (T.erase e))

theorem orbit_invariants {S T : Finset E} (hs : good R color D S) (h : Orbit R color D S T) :
    good R color D T ∧ T.card = S.card ∧ R.dominates S T ∧ R.dominates T S := by
  induction h with
  | start => exact ⟨hs, rfl, R.dominates_of_subset (fun _ h => h), R.dominates_of_subset (fun _ h => h)⟩
  | swap path e f he hf hfree hgood hcard hfwd hbwd ih =>
    exact ⟨hgood, hcard.trans ih.2.1, R.dominates_trans ih.2.2.1 hfwd, R.dominates_trans hbwd ih.2.2.2⟩

noncomputable def active (S : Finset E) : Finset G := by
  classical
  exact Finset.univ.filter (fun g => ∃ T, Orbit R color D S T ∧ free color T g)

theorem mem_active {S : Finset E} {g : G} : g ∈ active R color D S ↔ ∃ T, Orbit R color D S T ∧ free color T g := by
  classical
  simp [active]

private theorem dropped_free {T : Finset E} {e f : E} (hT : good R color D T) (he : e ∈ T)
    (hf : free color T (color f)) : free color (insert f (T.erase e)) (color e) := by
  intro x hx hxe
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hf e he hxe.symm
  · exact (Finset.mem_erase.mp hx).1 (hT.2.2 (Finset.mem_erase.mp hx).2 he hxe)

/-- Maximality with a required span, as opposed to global maximality. -/
def locallyMax (S Q : Finset E) : Prop :=
  ∀ T, good R color D T → R.dominates T Q → T.card ≤ S.card

/-- A vector of a free color cannot escape the total span, since insertion
would give a larger good selection still dominating Q. -/
private theorem free_closes {S Q T : Finset E} (hs : good R color D S)
    (hq : R.dominates S Q) (hm : locallyMax R color D S Q)
    (path : Orbit R color D S T) {f : E} (hf : f ∈ D) (hfree : free color T (color f)) : R.closes T f := by
  by_contra h
  have ht := orbit_invariants R color D hs path
  have hg := good_insert R color D ht.1 hf hfree h
  have hdom : R.dominates (insert f T) Q := R.dominates_trans
    (R.dominates_of_subset (Finset.subset_insert f T)) (R.dominates_trans ht.2.2.2 hq)
  have hle := hm _ hg hdom
  rw [Finset.card_insert_of_not_mem (free_not_mem color hfree), ht.2.1] at hle
  omega

/-- Stronger closure: every free-color vector lies in the span of the active
part of the current selection. Otherwise a legal swap frees an inactive color. -/
private theorem free_closes_active {S Q T : Finset E} (hs : good R color D S)
    (hq : R.dominates S Q) (hm : locallyMax R color D S Q)
    (path : Orbit R color D S T) {f : E} (hf : f ∈ D) (hfree : free color T (color f)) :
    R.closes (part color T (active R color D S)) f := by
  classical
  let A := active R color D S
  have ht := orbit_invariants R color D hs path
  have hcl := free_closes R color D hs hq hm path hf hfree
  let Z := T.filter (fun e => color e ∉ A)
  have hdel : ∀ e ∈ Z, R.closes (T.erase e) f := by
    intro e heZ
    by_contra hecl
    have he := (Finset.mem_filter.mp heZ).1
    have heA := (Finset.mem_filter.mp heZ).2
    let U := insert f (T.erase e)
    have hf' : free color (T.erase e) (color f) := fun x hx => hfree x (Finset.mem_erase.mp hx).2
    have hu : good R color D U := good_insert R color D (good_erase R color D ht.1 e) hf hf' hecl
    have hc : U.card = T.card := by
      dsimp [U]
      rw [Finset.card_insert_of_not_mem (free_not_mem color hf'), Finset.card_erase_of_mem he]
      have hpos := Finset.card_pos.mpr ⟨e, he⟩
      omega
    have hdom : R.dominates T U := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hcl
      · exact R.closes_of_mem (Finset.mem_erase.mp hx).2
    have hrank : R.rank U = R.rank T := by
      have h₁ := hu.2.1
      have h₂ := ht.1.2.1
      unfold RankModel.indep at h₁ h₂
      omega
    have hback := R.dominates_reverse_of_rank_eq hdom hrank
    have hpath : Orbit R color D S U := Orbit.swap (R₀:=R) (c₀:=color) (D₀:=D) (S:=S) path e f he hf hfree hu hc hdom hback
    have ha : color e ∈ A := (mem_active R color D).mpr ⟨U, hpath, dropped_free R color D ht.1 he hfree⟩
    exact heA ha
  have h := R.closes_sdiff ht.1.2.1 f Z hcl hdel
  have heq : T \ Z = part color T A := by
    ext x
    simp only [Z, part, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  rwa [heq] at h

/-- Exchanges preserve the closure of the active part, not merely total rank. -/
private theorem active_invariant {S Q T : Finset E} (hs : good R color D S)
    (hq : R.dominates S Q) (hm : locallyMax R color D S Q)
    (path : Orbit R color D S T) :
    R.dominates (part color S (active R color D S)) (part color T (active R color D S)) := by
  classical
  induction path with
  | start => exact R.dominates_of_subset (fun _ h => h)
  | @swap T path e f he hf hfree hgood hcard hfwd hbwd ih =>
    apply R.dominates_trans ih
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    rcases Finset.mem_insert.mp hx'.1 with rfl | hxT
    · exact free_closes_active R color D hs hq hm path hf hfree
    · exact R.closes_of_mem (Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hxT).2, hx'.2⟩)

/-- A tight certificate comprises a set of colors A all of whose available
occurrences are spanned by the A-part of S, with every other color occupied. -/
theorem tight_of_localMax {S Q : Finset E} (hs : good R color D S)
    (hq : R.dominates S Q) (hm : locallyMax R color D S Q) :
    ∃ A : Finset G, R.dominates (part color S A) (part color D A) ∧
      ∀ g : G, g ∉ A → g ∈ S.image color := by
  classical
  let A := active R color D S
  refine ⟨A, ?_, ?_⟩
  · intro e he
    have he' := Finset.mem_filter.mp he
    obtain ⟨T, path, hfree⟩ := (mem_active R color D).mp he'.2
    exact R.dominates_trans (active_invariant R color D hs hq hm path)
      (show R.dominates (part color T A) ({e} : Finset E) from by
        intro x hx
        have hxe : x = e := Finset.mem_singleton.mp hx
        subst x
        exact free_closes_active R color D hs hq hm path he'.1 hfree) e (Finset.mem_singleton_self e)
  · intro g hg
    by_contra hnot
    exact hg ((mem_active R color D).mpr ⟨S, Orbit.start (R₀:=R) (c₀:=color) (D₀:=D) (S:=S), free_of_not_mem_image color hnot⟩)

/-- Complementary counting certificate: every competing good set is no larger. -/
theorem upper_from_tight {S T : Finset E} (hs : good R color D S) (ht : good R color D T)
    (A : Finset G) (hdom : R.dominates (part color S A) (part color D A))
    (hocc : ∀ g : G, g ∉ A → g ∈ S.image color) : T.card ≤ S.card := by
  classical
  let SA := part color S A
  let TA := part color T A
  have hTA : TA ⊆ part color D A := by
    intro e he
    exact Finset.mem_filter.mpr ⟨ht.1 (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩
  have hle := R.rank_le_of_dominates (R.dominates_trans hdom (R.dominates_of_subset hTA))
  have hTi := R.indep_subset (part_subset color T A) ht.2.1
  have hSi := R.indep_subset (part_subset color S A) hs.2.1
  unfold RankModel.indep at hTi hSi
  change R.rank TA ≤ R.rank SA at hle
  have hOutside : (T \ TA).image color ⊆ (S \ SA).image color := by
    intro g hg
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hg
    have heA : color e ∉ A := by
      intro hA
      exact (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1, hA⟩)
    obtain ⟨f, hf, heq⟩ := Finset.mem_image.mp (hocc (color e) heA)
    refine Finset.mem_image.mpr ⟨f, Finset.mem_sdiff.mpr ⟨hf, ?_⟩, heq⟩
    intro h
    exact heA (heq ▸ (Finset.mem_filter.mp h).2)
  have hTo : Set.InjOn color ((T \ TA : Finset E) : Set E) := by
    intro x hx y hy hxy
    exact ht.2.2 (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy
  have hSo : Set.InjOn color ((S \ SA : Finset E) : Set E) := by
    intro x hx y hy hxy
    exact hs.2.2 (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy
  have hc := Finset.card_le_card hOutside
  rw [Finset.card_image_of_injOn hTo, Finset.card_image_of_injOn hSo] at hc
  rw [Finset.card_sdiff (part_subset color T A), Finset.card_sdiff (part_subset color S A)] at hc
  have h₁ := Finset.card_le_card (part_subset color T A)
  have h₂ := Finset.card_le_card (part_subset color S A)
  change R.rank TA = TA.card at hTi
  change R.rank SA = SA.card at hSi
  have hpart : TA.card ≤ SA.card := by omega
  change T.card - TA.card ≤ S.card - SA.card at hc
  change TA.card ≤ T.card at h₁
  change SA.card ≤ S.card at h₂
  omega

/-- Complete a good starting selection to a global maximum without losing
its rank closure. No augmentation or min--max theorem is assumed. -/
theorem completion_and_tight (Q : Finset E) (hq : good R color D Q) :
    ∃ S : Finset E, good R color D S ∧ R.dominates S Q ∧
      (∀ T, good R color D T → T.card ≤ S.card) ∧
      ∃ A : Finset G, R.dominates (part color S A) (part color D A) ∧
        ∀ g : G, g ∉ A → g ∈ S.image color := by
  classical
  let candidates := (Finset.univ : Finset (Finset E)).filter (fun S => good R color D S ∧ R.dominates S Q)
  have hn : candidates.Nonempty := ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq, R.dominates_of_subset (fun _ h => h)⟩⟩
  obtain ⟨S, hS, hm⟩ := Finset.exists_max_image candidates Finset.card hn
  have hs := (Finset.mem_filter.mp hS).2
  have hmax : locallyMax R color D S Q := by
    intro T ht hdom
    exact hm T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hdom⟩)
  obtain ⟨A, hA, hocc⟩ := tight_of_localMax R color D hs.1 hs.2 hmax
  exact ⟨S, hs.1, hs.2, fun T ht => upper_from_tight R color D hs.1 ht A hA hocc, A, hA, hocc⟩

end Paper04.TransversalCompletion
#print axioms Paper04.TransversalCompletion.completion_and_tight
#print axioms Paper04.TransversalCompletion.tight_of_localMax
