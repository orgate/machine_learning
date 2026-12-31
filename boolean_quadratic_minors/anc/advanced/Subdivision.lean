import Static
open Finset LinearMap
namespace BooleanMinors
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
def Represented (u v : E → V) (P : Point V E → F) :=
  ∃ H L M, Quad E H ∧ P - form u H L M ∈ W u v
omit [DecidableEq E] in
theorem rep_add (u v : E → V) {P R : Point V E → F} (a : Represented u v P)
    (b : Represented u v R) : Represented u v (P+R) := by
  obtain ⟨H,L,M,h,r⟩ := a
  obtain ⟨G,A,B,g,t⟩ := b
  refine ⟨H+G,L+A,M+B,.plus h g,?_⟩
  convert (W u v).add_mem r t using 1
  funext x
  simp only [form,Pi.add_apply,Pi.sub_apply,LinearMap.add_apply,mul_add,sum_add_distrib]
  ring
omit [DecidableEq E] in
theorem rep_zero (u v : E → V) : Represented u v 0 := by
  refine ⟨_,0,0,.lin 0,?_⟩
  have a : form u (⇑(0 : (E → F) →ₗ[F] F)) 0 0 = 0 := by ext; simp [form]
  rw [a,sub_self]
  exact (W u v).zero_mem
theorem rep_term (u v : E → V) (a : Finset (V ⊕ E)) (h : a.card ≤ 3)
    (e : E) (i : V) (he : Sum.inr e ∈ a) (hi : Sum.inl i ∈ a)
    (incid : u e = i ∨ v e = i) : Represented u v (mono a) := by
  let b := (a.erase (.inl i)).erase (.inr e)
  have good : Sum.inr e ∈ a.erase (.inl i) := by simp [he]
  have eq (x : Point V E) : mono a x = x (.inl i) * x (.inr e) * mono b x := by
    unfold mono b
    rw [mul_assoc,mul_prod_erase _ _ good,mul_prod_erase _ _ hi]
  have card : b.card ≤ 1 := by
    unfold b
    rw [card_erase_of_mem good,card_erase_of_mem hi]
    omega
  have main (m : Point V E → F) (hm : Low m) (me : ∀ x, mono b x = m x)
      (H L M) (hq : Quad E H) (fe : ∀ x, form u H L M x = Z u x e * m x) :
      Represented u v (mono a) := by
    refine ⟨H,L,M,hq,?_⟩
    convert (W u v).neg_mem (switch u v e i incid hm) using 1
    funext x
    simp only [Pi.sub_apply,Pi.neg_apply,fe,eq,me]
    ring
  by_cases z : b = ∅
  · apply main _ Low.one (by simp [z,mono]) _ 0 0 (Quad.lin (proj e))
    simp [form]
  have one := card_eq_one.mp (show b.card = 1 from Nat.le_antisymm card
    (card_pos.mpr (nonempty_iff_ne_empty.mpr z)))
  obtain ⟨j,hj⟩ := one
  cases j with
  | inl j =>
    apply main _ (Low.var (.inl j)) (by simp [hj,mono]) _
      (fun k => if k = j then proj e else 0) 0 (Quad.lin (proj e))
    intro x
    unfold form
    rw [sum_eq_single j]
    · simp only [proj_apply,if_true,Pi.zero_apply,LinearMap.zero_apply,mul_zero,sum_const_zero,Bv]
      have h2 : ∀ a b : F, a + (1-b)*a + 0 = a*b := by decide
      exact h2 _ _
    · intro k _ ne; simp [ne]
    · simp
  | inr j =>
    apply main _ (Low.var (.inr j)) (by simp [hj,mono]) _
      0 (fun k => if k = j then proj e else 0) (Quad.pair (proj e) (proj j))
    intro x
    simp only [form,Pi.zero_apply,LinearMap.zero_apply,mul_zero,sum_const_zero,add_zero]
    rw [sum_eq_single j]
    · simp only [proj_apply,if_true,Te]
      ring
    · intro k _ ne; simp [ne]
    · simp
omit [Fintype V] [DecidableEq E] in
theorem static_sound (u v : E → V) (P : Point V E → F) (h : P ∈ W u v)
    (x : Point V E) (hx : evenSub u v x) : P x = 0 := by
  have zero (a) : q u v a x = 0 := by
    cases a with
    | inl i =>
      by_cases z : x (.inl i) = 0
      · simp [q,z]
      · simp [q,inc_eval,hx.2 i z]
    | inr e =>
      by_cases z : x (.inr e) = 0
      · simp [q,Z,z]
      · simp [q,Z,hx.1 e z]
  unfold W at h
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨a,m,_,rfl⟩ := hp
    simp [zero]
  | zero => rfl
  | add _ _ _ _ ha hb => simp [ha,hb]
  | smul _ _ _ ha => simp [ha]
theorem subdivision (u v : E → V) (l : List (Finset (V ⊕ E))) (d : ∀ a ∈ l, a.card ≤ 3) :
    (∀ x, evenSub u v x → poly l x = 0) ↔ poly l ∈ W u v := by
  refine ⟨fun van => ?_,static_sound u v _⟩
  let ind := fun s : Finset (V ⊕ E) => ∀ e, Sum.inr e ∈ s → ∀ i, Sum.inl i ∈ s →
    ¬(u e = i ∨ v e = i)
  have rep : Represented u v (poly l) := by
    apply prune ind (fun _ _ sub h e a i b => h e (sub a) i (sub b))
      _ (rep_zero u v) (fun _ _ => rep_add u v)
    · intro a ha n
      unfold ind at n
      push_neg at n
      obtain ⟨e,he,i,hi,t⟩ := n
      exact rep_term u v a (d _ ha) e i he hi t
    · intro s hs
      apply van
      constructor
      · intro e he
        have a : Sum.inr e ∈ s := by by_contra h; simp [pointOf,h] at he
        have b : Sum.inl (u e) ∉ s := fun h => hs e a _ h (.inl rfl)
        have c : Sum.inl (v e) ∉ s := fun h => hs e a _ h (.inr rfl)
        simp [pointOf,b,c]
      · intro i hi
        have a : Sum.inl i ∈ s := by by_contra h; simp [pointOf,h] at hi
        apply sum_eq_zero
        intro e _
        split
        · rename_i t
          exact if_neg (fun h => hs e h i a t)
        · rfl
  obtain ⟨H,L,M,hq,h⟩ := rep
  have hf := forms_static u v H L M hq (by
    intro x hx
    exact (sub_eq_zero.mp (show poly l x - form u H L M x = 0 from
      static_sound _ _ _ h x hx)).symm.trans (van x hx))
  simpa using (W u v).add_mem h hf
end
end BooleanMinors
