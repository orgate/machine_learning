import Core
namespace BooleanMinors
open Finset
noncomputable section
variable {V A : Type} [DecidableEq V]
theorem small_test (L : List (Finset A)) (g : Finset V → A → F) (k : ℕ)
    (dep : ∀ t ∈ L, ∃ b : Finset V, b.card ≤ k ∧ ∀ i ∉ b, ∀ s,
        mono t (g (insert i s)) = mono t (g s))
    (h : ∀ s : Finset V, s.card ≤ k → poly L (g s) = 0) (s : Finset V) :
    poly L (g s) = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.card ≤ k
    · exact h _ hs
    have cancel (l : List (Finset A)) (hl : ∀ t ∈ l, t ∈ L) :
        ∑ a ∈ s.powerset, poly l (g a) = 0 := by
      induction l with
      | nil => simp [poly]
      | cons t l recu =>
        have r := recu (by intro a ha; exact hl a (by simp [ha]))
        simp only [poly,List.map_cons,List.sum_cons,sum_add_distrib] at r ⊢
        rw [r,add_zero]
        obtain ⟨b,hb,eq⟩ := dep t (hl t (by simp))
        obtain ⟨i,hi,hout⟩ := not_subset.mp (show ¬ s ⊆ b from
          fun u => hs ((card_le_card u).trans hb))
        have a := sum_powerset_insert (show i ∉ s.erase i by simp) (fun a => mono t (g a))
        rw [insert_erase hi] at a
        simp only [eq i hout] at a
        rw [a]
        exact (show ∀ x : F, x+x=0 by decide) _
    have e := cancel L (fun _ a => a)
    rw [sum_eq_single s] at e
    · exact e
    · intro a ha ne
      exact ih a (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ha,ne⟩)
    · simp
variable {E : Type} [Fintype E]
def evenSub (u v : E → V) (x : V ⊕ E → F) :=
  (∀ e, x (.inr e) ≠ 0 → x (.inl (u e)) = x (.inl (v e))) ∧
  (∀ i, x (.inl i) ≠ 0 → ∑ e, (if u e = i ∨ v e = i then x (.inr e) else 0) = 0)
def ends (u v : E → V) : V ⊕ E → Finset V
  | .inl i => {i}
  | .inr e => {u e,v e}
def vary (u v : E → V) (x : V ⊕ E → F) (s : Finset V) : V ⊕ E → F
  | .inl i => if i ∈ s then x (.inl i) else 1
  | .inr e => if x (.inl (u e)) = 0 ∧ ¬(u e ∈ s ∧ v e ∈ s) then 0 else x (.inr e)
theorem vary_ok (u v : E → V) (x : V ⊕ E → F) (hx : evenSub u v x) (s : Finset V) :
    evenSub u v (vary u v x s) := by
  constructor
  · intro e h
    simp only [vary] at *
    split at h
    · contradiction
    · rename_i a
      have t := hx.1 e h
      rcases dichotomy (x (.inl (u e))) with z|z
      · have m := not_not.mp (fun n => a ⟨z,n⟩)
        simp [m,t]
      · simp [← t,z]
  · intro i h
    have aux (e : E) (he : u e = i ∨ v e = i) (hn : x (.inr e) ≠ 0) :
        x (.inl (u e)) = x (.inl i) := by
      rcases he with he|he
      · rw [he]
      · rw [hx.1 e hn,he]
    by_cases z : x (.inl i) = 0
    · apply sum_eq_zero
      intro e _
      split
      · rename_i he
        by_cases hn : x (.inr e) = 0
        · simp [vary,hn]
        have hi : i ∉ s := by simpa [vary,z] using h
        have a := (aux e he hn).trans z
        rcases he with he|he <;> simp [vary,a,he,hi,z]
      · rfl
    · refine Eq.trans ?_ (hx.2 i z)
      apply sum_congr rfl
      intro e _
      split
      · rename_i he
        by_cases hn : x (.inr e) = 0
        · simp [vary,hn]
        simp [vary,aux e he hn,z]
      · rfl
theorem exclusion [Fintype V] (u v : E → V) (L : List (Finset (V ⊕ E))) (d : ℕ)
    (hd : ∀ t ∈ L, t.card ≤ d) (x : V ⊕ E → F) (hx : evenSub u v x) (nz : poly L x ≠ 0) :
    ∃ w, evenSub u v w ∧ poly L w ≠ 0 ∧ (univ.filter fun i => w (.inl i) = 0).card ≤ 2*d := by
  classical
  by_contra! fail
  apply nz
  have whole : vary u v x univ = x := by ext (i|e) <;> simp [vary]
  refine (congrArg (poly L) whole.symm).trans ?_
  apply small_test L (vary u v x) (2*d)
  · intro t ht
    refine ⟨t.biUnion (ends u v),?_,?_⟩
    · calc
        _ ≤ ∑ a ∈ t, (ends u v a).card := card_biUnion_le
        _ ≤ ∑ _a ∈ t, 2 := by
          apply sum_le_sum
          intro a _
          cases a with
          | inl i => simp [ends]
          | inr e => exact (card_insert_le _ _).trans (by simp)
        _ ≤ 2*d := by simp [mul_comm,hd t ht]
    · intro i hi s
      apply prod_congr rfl
      intro a ha
      have h : i ∉ ends u v a := fun h => hi (mem_biUnion.mpr ⟨a,ha,h⟩)
      cases a <;> simp [ends] at h
      · simp [vary,Ne.symm h]
      · simp [vary,Ne.symm h.1,Ne.symm h.2]
  · intro s hs
    by_contra h
    apply (not_lt_of_ge _ ) (fail _ (vary_ok u v x hx s) h)
    refine (card_le_card ?_).trans hs
    intro i hi
    by_contra hno
    simp [vary,hno] at hi
def matchingTerm (E : Type) [Fintype E] [DecidableEq E] : Finset ((E × Bool) ⊕ E) :=
  univ.image Sum.inr
theorem matching_sharp (E : Type) [Fintype E] [DecidableEq E] :
    (matchingTerm E).card = Fintype.card E ∧
    (∃ x, evenSub (fun i : E => (i,false)) (fun i => (i,true)) x ∧
      poly [matchingTerm E] x ≠ 0) ∧
    ∀ x, evenSub (fun i : E => (i,false)) (fun i => (i,true)) x →
      poly [matchingTerm E] x ≠ 0 →
      (univ.filter fun i => x (.inl i) = 0).card = 2 * Fintype.card E := by
  refine ⟨by simp [matchingTerm,card_image_of_injective _ Sum.inr_injective],?_,?_⟩
  · refine ⟨Sum.elim (fun _ => 0) (fun _ => 1),by simp [evenSub],?_⟩
    simp [poly,mono,matchingTerm,prod_image Sum.inr_injective.injOn]
  · intro x h nz
    have z (i : E × Bool) : x (.inl i) = 0 := by
      by_contra hi
      have a := h.2 i hi
      obtain ⟨e,b⟩ := i
      have zero : x (.inr e) = 0 := by cases b <;> simpa using a
      apply nz
      simp only [poly,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,mono]
      exact prod_eq_zero (mem_image_of_mem _ (mem_univ e)) zero
    simp [z,Fintype.card_prod,mul_comm]
end
end BooleanMinors
