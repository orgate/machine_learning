import PairNormal
import CosetRepair
open Module Paper04.OccurrenceRank
namespace BinaryPairs
variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] (p : I × Bool → V)
noncomputable def common : Submodule F V := ⨅ S, ⨅ _ : Cert p S, space p S

theorem hole_test (h : V)
    (odd : ∀ S, Cert p S → ∀ l : D V, l ∈ (space p S).dualAnnihilator → l ≠ 0 → l h = 1)
    (proper : ∀ S, Cert p S → space p S ≠ ⊤)
    (x : V) : ¬ Reach p x ↔ x - h ∈ common p := by
  classical
  rw [cover,common,Submodule.mem_iInf]
  constructor
  · intro hn S
    rw [Submodule.mem_iInf]
    intro hs
    obtain ⟨m,hm,hmx⟩ := separate (space p S) (show x ∉ space p S from fun hx => hn ⟨S,hs,hx⟩)
    have hm0 : m ≠ 0 := by intro he; simp [he] at hmx
    by_contra hbad
    obtain ⟨l,hl,hlx⟩ := separate (space p S) hbad
    have hl0 : l ≠ 0 := by intro he; simp [he] at hlx
    have hmh := odd S hs m hm hm0
    have hlh := odd S hs l hl hl0
    have he : l = m := by
      by_contra hne
      have hd := odd S hs (l-m) ((space p S).dualAnnihilator.sub_mem hl hm) (sub_ne_zero.mpr hne)
      simp [hlh,hmh] at hd
    simp [he,hmx,hmh] at hlx
  · rintro hc ⟨S,hs,hx⟩
    have hh := (space p S).sub_mem hx (((Submodule.mem_iInf _).mp (hc S)) hs)
    rw [sub_sub_cancel] at hh
    obtain ⟨l,hl,hk⟩ := (space p S).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr (proper S hs))
    have hz : l h = 0 := hk hh
    have ha := odd S hs l ((Submodule.mem_dualAnnihilator l).mpr fun _ hy => hk hy) hl
    exact zero_ne_one (hz.symm.trans ha)

theorem proper_formula (total : space p Finset.univ = ⊤)
    (hr : finrank F (LinearMap.range (om p)) ≤ 2)
    (proper : ∀ S, Cert p S → space p S ≠ ⊤) :
    ∃ a b : D V, ∃ h : V, a (om p b) = 1 ∧
      (∀ l : D V, l h = Q p l + l (om p a) * l (om p b) + l (om p a) + l (om p b)) ∧
      (∀ x, ¬ Reach p x ↔ x - h ∈ common p) := by
  classical
  have hz : Reach p 0 := ⟨∅,by simp,by simp⟩
  obtain ⟨S,hs,_⟩ := (cover p 0).mp hz
  obtain ⟨b,hb0,hk⟩ := (space p S).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr (proper S hs))
  have hb : b ∈ (space p S).dualAnnihilator := (Submodule.mem_dualAnnihilator b).mpr fun _ hy => hk hy
  have hn := (normal p total hs b hb hb0).2
  obtain ⟨a,_,hab⟩ := separate (⊥ : Submodule F V) (show om p b ∉ (⊥ : Submodule F V) by simpa using hn)
  obtain ⟨h,hh⟩ := canonical p hr a b hab
  refine ⟨a,b,h,hab,hh, hole_test p h ?_ proper⟩
  intro T ht l hl hl0
  obtain ⟨hq,hnz⟩ := normal p total ht l hl hl0
  have hor : l (om p a) ≠ 0 ∨ l (om p b) ≠ 0 := by
    by_contra! hbad
    apply hnz
    rw [factor p hr a b hab l,hbad.1,hbad.2,zero_smul,zero_smul,add_zero]
  rw [hh,hq]
  exact (show ∀ u v : F, u ≠ 0 ∨ v ≠ 0 → 0 + u*v + u + v = 1 by decide) _ _ hor

theorem classification (total : space p Finset.univ = ⊤)
    (hr : finrank F (LinearMap.range (om p)) ≤ 2) :
    (∀ x, Reach p x) ∨ ∃ h : V, ∀ x, ¬ Reach p x ↔ x - h ∈ common p := by
  classical
  by_cases full : ∀ x, Reach p x
  · exact Or.inl full
  right
  push_neg at full
  obtain ⟨x,hx⟩ := full
  have hout : ∀ S, Cert p S → x ∉ space p S :=
    fun S hs hy => hx ((cover p x).mpr ⟨S,hs,hy⟩)
  have proper : ∀ S, Cert p S → space p S ≠ ⊤ := by
    intro S hs he
    exact hout S hs (by rw [he]; trivial)
  obtain ⟨_,_,h,_,_,hh⟩ := proper_formula p total hr proper
  exact ⟨h,hh⟩

theorem repair (h : V) (hh : ∀ x, ¬ Reach p x ↔ x - h ∈ common p)
    (U : Submodule F V) :
    (∀ x, ∃ c ∈ U, Reach p (x+c)) ↔ ¬ U ≤ common p := by
  classical
  have hR : ∀ x, Reach p x ↔ x - h ∉ common p := fun x => by rw [← hh,not_not]
  simp only [hR]
  exact Portfolio.subgroupRepair_iff (common p).toAddSubgroup U.toAddSubgroup h

theorem zero_full (total : space p Finset.univ = ⊤) (hom : om p = 0) (x : V) :
    Reach p x := by
  have hz : Reach p 0 := ⟨∅,by simp,by simp⟩
  obtain ⟨S,hs,_⟩ := (cover p 0).mp hz
  apply (cover p x).mpr
  refine ⟨S,hs,?_⟩
  by_contra hx
  obtain ⟨l,hl,he⟩ := separate _ hx
  have hn : l ≠ 0 := by intro h; simp [h] at he
  exact (normal p total hs l hl hn).2 (by rw [hom]; rfl)

theorem period (h : V) (hh : ∀ x, ¬ Reach p x ↔ x - h ∈ common p) (z : V) :
    (∀ x, Reach p (x+z) ↔ Reach p x) ↔ z ∈ common p := by
  classical
  constructor
  · intro hp
    have hn : ¬ Reach p h := (hh h).mpr (by simp)
    have ht := (hh (h+z)).mp (mt (hp h).mp hn)
    simpa only [add_sub_cancel_left] using ht
  · intro hz x
    rw [← not_iff_not,hh,hh,show x+z-h = x-h+z by abel]
    exact ⟨fun he => by simpa using (common p).sub_mem he hz,
      fun he => (common p).add_mem he hz⟩
end BinaryPairs
