import Obstruction
open Finset
namespace BooleanMinors
noncomputable section
variable {V E : Type} [DecidableEq V] [Fintype E]
def EvenSet (u v : E → V) (s : Finset V) :=
  ∀ i ∈ s, (∑ e ∈ edges u v s, if u e = i ∨ v e = i then (1:F) else 0) = 0
theorem cuts_zero (u v : E → V) (g : SimpleEnds u v) (p : V → F)
    (s : Finset V) (h : EvenSet u v s) : ∑ e ∈ edges u v s, gradient u v p e = 0 := by
  calc
    _ = ∑ e ∈ edges u v s, ∑ i ∈ s, p i * (if u e = i ∨ v e = i then 1 else 0) := by
      apply sum_congr rfl
      intro e he
      simp [edges] at he
      have r (i : V) : p i * (if u e = i ∨ v e = i then 1 else 0) =
          (if u e = i then p i else 0) + (if v e = i then p i else 0) := by
        by_cases a : u e = i
        · subst i; simp [Ne.symm (g.1 e)]
        · simp [a,mul_ite]
      simp_rw [r]
      simp [sum_add_distrib,he,grad_add]
    _ = 0 := by
      rw [sum_comm]
      apply sum_eq_zero
      intro i hi
      rw [← mul_sum,h i hi,mul_zero]
theorem cut_complete (u v : E → V) (g : SimpleEnds u v) (w : E → F)
    (van : ∀ s, EvenSet u v s → ∑ e ∈ edges u v s, w e = 0)
    (s : Finset V) : Sol u v w s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_contra bad
    have small (i) (hi : i ∈ s) := ih _ (erase_ssubset hi)
    have ev : EvenSet u v s := fun i hi => (obstruction u v g w s bad small i hi).1
    rcases s.eq_empty_or_nonempty with rfl|⟨b,hb⟩
    · exact bad ⟨0,by simp [edges]⟩
    obtain ⟨p,h⟩ := (obstruction u v g w s bad small b hb).2
    rw [sum_sub_distrib,van s ev,cuts_zero u v g p s ev] at h
    simp at h
def edgeEval (u v : E → V) : (E → F) →ₗ[F] ((V → F) → F) where
  toFun w x := ∑ e, w e * (x (u e) * x (v e))
  map_add' := by intros; funext; simp [add_mul,sum_add_distrib]
  map_smul' := by intros; funext; simp [mul_assoc,mul_sum]
theorem edge_value (u v : E → V) (w : E → F) (s : Finset V) :
    edgeEval u v w (pointOf s) = ∑ e ∈ edges u v s, w e := by
  simp only [edgeEval,LinearMap.coe_mk,AddHom.coe_mk,edges,sum_filter,pointOf]
  apply sum_congr rfl
  intro e _
  by_cases a : u e ∈ s <;> by_cases b : v e ∈ s <;> simp [a,b]
theorem quadratic [Fintype V] (u v : E → V) (g : SimpleEnds u v)
    (l : List (Finset V)) (h : ∀ a ∈ l, a.card ≤ 2) :
    (∀ s, EvenSet u v s → poly l (pointOf s) = 0) ↔
      ∃ p, poly l = edgeEval u v (gradient u v p) := by
  classical
  constructor
  · intro van
    let ind := fun s : Finset V => ∀ e, u e ∈ s → v e ∉ s
    have a : poly l ∈ LinearMap.range (edgeEval u v) := by
      apply prune ind (fun _ _ sub h e a b => h e (sub a) (sub b)) _
        (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
      · intro t ht n
        unfold ind at n
        push_neg at n
        obtain ⟨e,he,hf⟩ := n
        have eq : {u e,v e} = t := eq_of_subset_of_card_le
          (by intro a ha; simp at ha; rcases ha with rfl|rfl <;> assumption) (by simpa [g.1 e] using h t ht)
        refine ⟨fun f => if f = e then 1 else 0,?_⟩
        funext x
        rw [← eq]
        simp [edgeEval,mono,ite_mul,g.1 e]
      · intro s hs
        apply van
        intro i _
        apply sum_eq_zero
        intro e he
        simp [edges] at he
        exact False.elim (hs e he.1 he.2)
    obtain ⟨w,hw⟩ := a
    obtain ⟨p,hp⟩ := cut_complete u v g w (by
      intro s hs
      rw [← edge_value,hw,van s hs]) univ
    have he : gradient u v p = w := funext fun e => hp e (by simp [edges])
    exact ⟨p,by rw [he,hw]⟩
  · rintro ⟨p,hp⟩ s hs
    rw [hp,edge_value,cuts_zero u v g p s hs]
end
end BooleanMinors
