import Mathlib
open scoped BigOperators

namespace GraphicRepair
abbrev F := ZMod 2

/-- Parity of a vector on a finite set of vertices. -/
def parity {V : Type*} (s : Finset V) (x : V → F) : F := ∑ v ∈ s, x v

theorem parity_add {V : Type*} (s : Finset V) (x y : V → F) :
    parity s (fun v => x v + y v) = parity s x + parity s y := by
  simp [parity, Finset.sum_add_distrib]

/-- A parity mismatch necessitates a differing vertex in this component. -/
theorem parity_mismatch {V : Type*} (s : Finset V) (x y : V → F)
    (h : parity s x ≠ parity s y) : ∃ v ∈ s, x v ≠ y v := by
  classical
  by_contra hn
  push_neg at hn
  apply h
  unfold parity
  exact Finset.sum_congr rfl hn

/-- Independent component parity obstructions require distinct repaired vertices. -/
theorem repair_lower_bound {V I : Type*} [Fintype I] [DecidableEq V]
    (s : I → Finset V) (R : Finset V) (x y : V → F)
    (disj : ∀ i j, i ≠ j → Disjoint (s i) (s j))
    (h : ∀ i, parity (s i) x ≠ parity (s i) y)
    (cover : ∀ v, x v ≠ y v → v ∈ R) : Fintype.card I ≤ R.card := by
  classical
  choose v hv hd using fun i => parity_mismatch (s i) x y (h i)
  let f : I → ↥R := fun i => ⟨v i, cover (v i) (hd i)⟩
  have hf : Function.Injective f := by
    intro i j hij
    by_contra hne
    have heq : v i = v j := congrArg Subtype.val hij
    have hmem : v i ∈ s j := heq.symm ▸ hv j
    exact (Finset.disjoint_left.mp (disj i j hne)) (hv i) hmem
  simpa using Fintype.card_le_of_injective f hf

end GraphicRepair
#print axioms GraphicRepair.parity_mismatch
#print axioms GraphicRepair.repair_lower_bound

namespace GraphicRepair

section Cover
variable {V I T : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]

/-- A coordinate error indexed by its support. -/
def bit (J : Finset V) (v : V) : F := if v ∈ J then 1 else 0

def flip (x : V → F) (J : Finset V) : V → F := fun v => x v + bit J v

def covered (s : T → I → Finset V) (x : V → F) : Prop :=
  ∃ t, ∀ i, parity (s t i) x = 0

def commonOdd (s : T → I → Finset V) (x : V → F) : Prop :=
  ∀ t i, parity (s t i) x = 1

def commonZero (s : T → I → Finset V) (x : V → F) : Prop :=
  ∀ t i, parity (s t i) x = 0

def onePer (s : T → I → Finset V) (J : Finset V) : Prop :=
  ∃ t : T, ∃ f : I → V, (∀ i, f i ∈ s t i) ∧ J = Finset.univ.image f

def universal (s : T → I → Finset V) (J : Finset V) : Prop :=
  ∀ x : V → F, ∃ E : Finset V, E ⊆ J ∧ covered s (flip x E)

def deep (s : T → I → Finset V) (x : V → F) : Prop :=
  ∀ J : Finset V, covered s (flip x J) → Fintype.card I ≤ J.card

def period (s : T → I → Finset V) (w : V → F) : Prop :=
  ∀ x : V → F, covered s (fun v => x v + w v) ↔ covered s x

private theorem field_cases (a : F) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem add_self_zeroF (a : F) : a + a = 0 := by
  rcases field_cases a with h | h <;> rw [h] <;> decide

private theorem reps_injective (b : I → Finset V) (f : I → V)
    (hd : ∀ i j, i ≠ j → Disjoint (b i) (b j))
    (hf : ∀ i, f i ∈ b i) : Function.Injective f := by
  intro i j h
  by_contra hn
  exact (Finset.disjoint_left.mp (hd i j hn)) (hf i) (h.symm ▸ hf j)

/-- Selecting one representative from each chosen block changes precisely those parities. -/
theorem parity_selected (b : I → Finset V) (f : I → V)
    (hd : ∀ i j, i ≠ j → Disjoint (b i) (b j))
    (hf : ∀ i, f i ∈ b i) (K : Finset I) (i : I) :
    parity (b i) (bit (K.image f)) = if i ∈ K then 1 else 0 := by
  classical
  have inj := reps_injective b f hd hf
  have hm : f i ∈ K.image f ↔ i ∈ K := by
    constructor
    · intro hi
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hi
      exact (inj he) ▸ hj
    · intro hi
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  unfold parity
  rw [Finset.sum_eq_single (f i)]
  · simp [bit, hm]
  · intro v hv hne
    have hnot : v ∉ K.image f := by
      intro hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      have hji : j = i := by
        by_contra hn
        exact (Finset.disjoint_left.mp (hd j i hn)) (hf j) (hj.symm ▸ hv)
      apply hne
      simpa [hji] using hj.symm
    simp [bit, hnot]
  · intro hn
    exact False.elim (hn (hf i))

/-- A chosen representative in every block repairs any target by a subset. -/
theorem onePer_universal (s : T → I → Finset V)
    (hd : ∀ t i j, i ≠ j → Disjoint (s t i) (s t j))
    (J : Finset V) (hJ : onePer s J) : universal s J := by
  classical
  obtain ⟨t, f, hf, rfl⟩ := hJ
  intro x
  let K : Finset I := Finset.univ.filter (fun i => parity (s t i) x ≠ 0)
  refine ⟨K.image f, ?_, t, ?_⟩
  · intro v hv
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
  · intro i
    change parity (s t i) (fun v => x v + bit (K.image f) v) = 0
    rw [parity_add, parity_selected (s t) f (hd t) hf K i]
    rcases field_cases (parity (s t i) x) with h | h <;> simp [K, h] <;> decide

/-- A selector has exactly one coordinate per disjoint block. -/
theorem onePer_card (s : T → I → Finset V)
    (hd : ∀ t i j, i ≠ j → Disjoint (s t i) (s t j))
    (J : Finset V) (hJ : onePer s J) : J.card = Fintype.card I := by
  classical
  obtain ⟨t, f, hf, rfl⟩ := hJ
  rw [Finset.card_image_of_injective _ (reps_injective (s t) f (hd t) hf), Finset.card_univ]

/-- Every repair of a common-odd target contains a selector from some block system. -/
theorem repair_contains_onePer (s : T → I → Finset V)
    (h : V → F) (hh : commonOdd s h) (J : Finset V)
    (hJ : covered s (flip h J)) : ∃ B : Finset V, B ⊆ J ∧ onePer s B := by
  classical
  obtain ⟨t, ht⟩ := hJ
  have hex : ∀ i, ∃ v ∈ s t i, v ∈ J := by
    intro i
    have hm : parity (s t i) h ≠ parity (s t i) (flip h J) := by
      rw [hh t i, ht i]
      decide
    obtain ⟨v, hv, hne⟩ := parity_mismatch (s t i) h (flip h J) hm
    refine ⟨v, hv, ?_⟩
    by_contra hn
    apply hne
    simp [flip, bit, hn]
  choose f hf hmem using hex
  refine ⟨Finset.univ.image f, ?_, t, f, hf, rfl⟩
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  exact hmem i

/-- Common-odd targets are at distance at least the number of blocks. -/
theorem commonOdd_deep (s : T → I → Finset V)
    (hd : ∀ t i j, i ≠ j → Disjoint (s t i) (s t j))
    (h : V → F) (hh : commonOdd s h) : deep s h := by
  intro J hJ
  obtain ⟨B, hsub, hB⟩ := repair_contains_onePer s h hh J hJ
  rw [← onePer_card s hd B hB]
  exact Finset.card_le_card hsub

/-- A common-odd target is repaired by every full selector. -/
theorem onePer_repairs_commonOdd (s : T → I → Finset V)
    (hd : ∀ t i j, i ≠ j → Disjoint (s t i) (s t j))
    (h : V → F) (hh : commonOdd s h) (J : Finset V)
    (hJ : onePer s J) : covered s (flip h J) := by
  classical
  obtain ⟨t, f, hf, rfl⟩ := hJ
  refine ⟨t, ?_⟩
  intro i
  change parity (s t i) (fun v => h v + bit (Finset.univ.image f) v) = 0
  rw [parity_add, hh t i, parity_selected (s t) f (hd t) hf Finset.univ i]
  simp <;> decide

/-- All minimum-cardinality repairs, not just some, are precisely selectors. -/
theorem minimum_repairs_iff (s : T → I → Finset V)
    (hd : ∀ t i j, i ≠ j → Disjoint (s t i) (s t j))
    (h : V → F) (hh : commonOdd s h) (J : Finset V) :
    (covered s (flip h J) ∧ J.card = Fintype.card I) ↔ onePer s J := by
  constructor
  · rintro ⟨hJ, hc⟩
    obtain ⟨B, hsub, hB⟩ := repair_contains_onePer s h hh J hJ
    have he : B = J := Finset.eq_of_subset_of_card_le hsub (by rw [hc, onePer_card s hd B hB])
    exact he ▸ hB
  · intro hJ
    exact ⟨onePer_repairs_commonOdd s hd h hh J hJ, onePer_card s hd J hJ⟩

/-- Universal correction sets are exactly sets containing some selector. -/
theorem universal_iff (s : T → I → Finset V)
    (hd : ∀ t i j, i ≠ j → Disjoint (s t i) (s t j))
    (h : V → F) (hh : commonOdd s h) (J : Finset V) :
    universal s J ↔ ∃ B : Finset V, B ⊆ J ∧ onePer s B := by
  constructor
  · intro hu
    obtain ⟨E, hE, hr⟩ := hu h
    obtain ⟨B, hB, hsel⟩ := repair_contains_onePer s h hh E hr
    refine ⟨B, ?_, hsel⟩
    intro v hv
    exact hE (hB hv)
  · rintro ⟨B, hB, hsel⟩ x
    obtain ⟨E, hE, hr⟩ := onePer_universal s hd B hsel x
    refine ⟨E, ?_, hr⟩
    intro v hv
    exact hB (hE hv)

/-- Domination holds for every inclusion-monotone cost, not only additive weights. -/
theorem repair_dominates (s : T → I → Finset V)
    (hd : ∀ t i j, i ≠ j → Disjoint (s t i) (s t j))
    (h : V → F) (hh : commonOdd s h) (J : Finset V)
    (hJ : covered s (flip h J)) : universal s J :=
  (universal_iff s hd h hh J).mpr (repair_contains_onePer s h hh J hJ)

theorem monotone_cost_certificate {W : Type*} [Preorder W]
    (s : T → I → Finset V)
    (hd : ∀ t i j, i ≠ j → Disjoint (s t i) (s t j))
    (h : V → F) (hh : commonOdd s h)
    (c : Finset V → W) (hc : ∀ A B : Finset V, A ⊆ B → c A ≤ c B)
    (B : Finset V) (hB : onePer s B)
    (hmin : ∀ J, onePer s J → c B ≤ c J) :
    (covered s (flip h B) ∧
      (∀ J, covered s (flip h J) → c B ≤ c J) ∧
      (∀ x : V → F, ∃ E : Finset V, covered s (flip x E) ∧ c E ≤ c B)) := by
  refine ⟨onePer_repairs_commonOdd s hd h hh B hB, ?_, ?_⟩
  · intro J hJ
    obtain ⟨A, hsub, hA⟩ := repair_contains_onePer s h hh J hJ
    exact le_trans (hmin A hA) (hc A J hsub)
  · intro x
    obtain ⟨E, hsub, hr⟩ := onePer_universal s hd B hB x
    exact ⟨E, hr, hc E B hsub⟩

/-- Zero-cost coordinates are a special case of the monotone cost theorem. -/
theorem free_coordinates_certificate (s : T → I → Finset V)
    (hd : ∀ t i j, i ≠ j → Disjoint (s t i) (s t j))
    (h : V → F) (hh : commonOdd s h) (U B : Finset V)
    (hB : onePer s B)
    (hmin : ∀ J, onePer s J → (B \ U).card ≤ (J \ U).card) :
    covered s (flip h B) ∧
      (∀ J, covered s (flip h J) → (B \ U).card ≤ (J \ U).card) ∧
      (∀ x : V → F, ∃ E : Finset V, covered s (flip x E) ∧
        (E \ U).card ≤ (B \ U).card) := by
  apply monotone_cost_certificate s hd h hh (fun E => (E \ U).card) _ B hB hmin
  intro A D hAD
  apply Finset.card_le_card
  intro v hv
  exact Finset.mem_sdiff.mpr ⟨hAD (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩

/-- Exact characterization of deepest targets in the block-cover model. -/
theorem deep_iff_commonOdd (s : T → I → Finset V)
    (hd : ∀ t i j, i ≠ j → Disjoint (s t i) (s t j))
    (hne : ∀ t i, (s t i).Nonempty) (h : V → F) :
    deep s h ↔ commonOdd s h := by
  classical
  constructor
  · intro hdeep t i
    by_contra hn
    have hz : parity (s t i) h = 0 := (field_cases _).resolve_right hn
    have hex : ∀ j, ∃ v, v ∈ s t j := hne t
    choose f hf using hex
    let K : Finset I := Finset.univ.filter (fun j => parity (s t j) h ≠ 0)
    have hr : covered s (flip h (K.image f)) := by
      refine ⟨t, ?_⟩
      intro j
      change parity (s t j) (fun v => h v + bit (K.image f) v) = 0
      rw [parity_add, parity_selected (s t) f (hd t) hf K j]
      rcases field_cases (parity (s t j) h) with hj | hj <;> simp [K, hj] <;> decide
    have hsub : K ⊆ Finset.univ.erase i := by
      intro j hj
      have hnon : parity (s t j) h ≠ 0 := (Finset.mem_filter.mp hj).2
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_univ _⟩
      intro he
      exact hnon (he.symm ▸ hz)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at hle
    have himage : (K.image f).card ≤ K.card := Finset.card_image_le
    have hlo := hdeep (K.image f) hr
    letI : Nonempty I := ⟨i⟩
    have hp : 0 < Fintype.card I := Fintype.card_pos
    omega
  · exact commonOdd_deep s hd h

/-- The radius is the block count, when a common-odd target exists. -/
theorem radius_certificate [Nonempty T] (s : T → I → Finset V)
    (hd : ∀ t i j, i ≠ j → Disjoint (s t i) (s t j))
    (hne : ∀ t i, (s t i).Nonempty) (h : V → F) (hh : commonOdd s h) :
    deep s h ∧ (∀ x : V → F, ∃ E : Finset V,
      covered s (flip x E) ∧ E.card ≤ Fintype.card I) := by
  classical
  refine ⟨commonOdd_deep s hd h hh, ?_⟩
  let t : T := Classical.choice inferInstance
  have hex : ∀ j, ∃ v, v ∈ s t j := hne t
  choose f hf using hex
  let B : Finset V := Finset.univ.image f
  have hB : onePer s B := ⟨t, f, hf, rfl⟩
  intro x
  obtain ⟨E, hE, hr⟩ := onePer_universal s hd B hB x
  refine ⟨E, hr, ?_⟩
  rw [← onePer_card s hd B hB]
  exact Finset.card_le_card hE

/-- Translates of a common-odd target are deepest exactly along the common kernel. -/
theorem deep_translate_iff (s : T → I → Finset V)
    (hd : ∀ t i j, i ≠ j → Disjoint (s t i) (s t j))
    (hne : ∀ t i, (s t i).Nonempty) (h w : V → F) (hh : commonOdd s h) :
    deep s (fun v => h v + w v) ↔ commonZero s w := by
  rw [deep_iff_commonOdd s hd hne]
  constructor
  · intro ht t i
    have e := ht t i
    rw [parity_add, hh t i] at e
    exact add_left_cancel (show (1 : F) + parity (s t i) w = 1 + 0 by simpa using e)
  · intro hw t i
    rw [parity_add, hh t i, hw t i, add_zero]

/-- The common kernel is exactly the translation stabilizer of the covered set. -/
theorem period_iff_commonZero (s : T → I → Finset V)
    (hd : ∀ t i j, i ≠ j → Disjoint (s t i) (s t j))
    (hne : ∀ t i, (s t i).Nonempty) (h : V → F) (hh : commonOdd s h)
    (w : V → F) : period s w ↔ commonZero s w := by
  constructor
  · intro hp
    apply (deep_translate_iff s hd hne h w hh).mp
    intro J hJ
    have he : flip (fun v => h v + w v) J = (fun v => flip h J v + w v) := by
      funext v
      simp only [flip]
      abel
    rw [he] at hJ
    exact commonOdd_deep s hd h hh J ((hp (flip h J)).mp hJ)
  · intro hw x
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      intro i
      have e := ht i
      rw [parity_add, hw t i, add_zero] at e
      exact e
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      intro i
      rw [parity_add, ht i, hw t i, add_zero]

/-- All deepest targets form a single coset of the translation stabilizer. -/
theorem deepest_coset (s : T → I → Finset V)
    (hd : ∀ t i j, i ≠ j → Disjoint (s t i) (s t j))
    (hne : ∀ t i, (s t i).Nonempty) (h x : V → F) (hh : commonOdd s h) :
    deep s x ↔ period s (fun v => x v + h v) := by
  have he : (fun v => h v + (x v + h v)) = x := by
    funext v
    rw [← add_assoc, add_comm (h v) (x v), add_assoc, add_self_zeroF, add_zero]
  have eq := deep_translate_iff s hd hne h (fun v => x v + h v) hh
  rw [he] at eq
  exact eq.trans (period_iff_commonZero s hd hne h hh _).symm

end Cover
end GraphicRepair

#print axioms GraphicRepair.parity_selected
#print axioms GraphicRepair.onePer_universal
#print axioms GraphicRepair.minimum_repairs_iff
#print axioms GraphicRepair.universal_iff
#print axioms GraphicRepair.monotone_cost_certificate
#print axioms GraphicRepair.deep_iff_commonOdd
#print axioms GraphicRepair.radius_certificate
#print axioms GraphicRepair.period_iff_commonZero
#print axioms GraphicRepair.deepest_coset

#print axioms GraphicRepair.free_coordinates_certificate
