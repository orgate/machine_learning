import Potential
namespace BooleanMinors
open Finset
noncomputable section
variable {V E : Type} [DecidableEq V] [Fintype E]
theorem obstruction (u v : E → V) (g : SimpleEnds u v) (w : E → F) (s : Finset V)
    (bad : ¬ Sol u v w s) (minim : ∀ i ∈ s, Sol u v w (s.erase i)) (b : V) (hb : b ∈ s) :
    (∑ e ∈ edges u v s, if u e = b ∨ v e = b then (1:F) else 0) = 0 ∧
      ∃ p, (∑ e ∈ edges u v s, (w e - gradient u v p e)) = 1 := by
  classical
  obtain ⟨p,hp⟩ := minim b hb
  let r := w - gradient u v p
  have fail : ¬Sol u v r s := by
    rintro ⟨q,hq⟩
    apply bad
    refine ⟨q+p,fun e he => ?_⟩
    rw [map_add,Pi.add_apply,hq _ he]
    exact sub_add_cancel _ _
  have off (e) (he : e ∈ edges u v s) (n : ¬ touches u v b e) : r e = 0 := by
    simp [edges,touches] at he n
    exact sub_eq_zero.mpr (hp e (by simp [edges,he,n])).symm
  let star := (edges u v s).filter fun e => u e = b ∨ v e = b
  have pot (e) (he : e ∈ star) :
      other u v b e ∈ s ∧ ∃ P : V → F, P b = 0 ∧
        ∀ f ∈ edges u v (s.erase (other u v b e)), gradient u v P f = r f := by
    have a := (mem_filter.mp he).1
    simp [edges] at a
    have h : other u v b e ∈ s := by unfold other; split <;> simp [a]
    obtain ⟨q,hq⟩ := minim _ h
    let t := q-p
    refine ⟨h,fun i => t i - t b,sub_self _,?_⟩
    intro f hf
    change (t (u f) - t b) - (t (v f) - t b) = _
    rw [sub_sub_sub_cancel_right]
    change gradient u v (q-p) f = _
    rw [map_sub,Pi.sub_apply,hq _ hf]
    rfl
  have inj (e) (he : e ∈ star) (f) (hf : f ∈ star) (same : r e = r f) : e = f := by
    have ae : touches u v b e := (mem_filter.mp he).2
    have af : touches u v b f := (mem_filter.mp hf).2
    obtain ⟨di,a⟩ := partner u v g b ae
    obtain ⟨dj,d⟩ := partner u v g b af
    by_cases ne : other u v b e = other u v b f
    · apply g.2
      rcases a with ⟨h,k⟩|⟨h,k⟩ <;> rcases d with ⟨l,m⟩|⟨l,m⟩ <;> simp [h,k,l,m,ne]
    obtain ⟨hi,P,pb,cp⟩ := pot e he
    obtain ⟨hj,Q,qb,cq⟩ := pot f hf
    apply False.elim
    apply fail
    apply combine u v g s b r off _ _ di dj ne (r e) P Q pb qb _ _ cp cq
    · rw [same,← cp f (by
        rcases d with ⟨l,m⟩|⟨l,m⟩ <;> simp [edges,l,m,hb,hj,Ne.symm di,Ne.symm ne]),at_b u v g b P af,pb,zero_add]
    · rw [← cq e (by
        rcases a with ⟨l,m⟩|⟨l,m⟩ <;> simp [edges,l,m,hb,hi,Ne.symm dj,ne]),at_b u v g b Q ae,qb,zero_add]
  have sur (c : F) : ∃ e ∈ star, r e = c := by
    by_contra! n
    apply fail
    refine ⟨fun i => if i = b then 1-c else 0,?_⟩
    intro e he
    by_cases t : touches u v b e
    · have a : 1-c = r e := (show ∀ x y : F, y ≠ x → 1-x=y by decide) c _ (n e (mem_filter.mpr ⟨he,t⟩))
      rw [at_b u v g b _ t]
      simp [(partner u v g b t).1,a]
    · rw [off e he t,grad_add]
      unfold touches at t
      push_neg at t
      simp [t]
  have changeVar (k : F → F) : ∑ e ∈ star, k (r e) = ∑ a, k a :=
    sum_bij (fun e _ => r e) (fun _ _ => mem_univ _) inj
      (fun c _ => by obtain ⟨e,h,k⟩ := sur c; exact ⟨e,h,k⟩) (fun _ _ => rfl)
  constructor
  · rw [← sum_filter]
    exact (changeVar (fun _ => 1)).trans (by decide +kernel)
  · refine ⟨p,?_⟩
    exact (show ∑ e ∈ edges u v s, r e = 1 from by
      refine Eq.trans ?_ ((changeVar id).trans (show ∑ a : F, id a = 1 by decide +kernel))
      symm
      apply sum_subset (filter_subset _ _)
      intro e he hn
      exact off e he (fun h => hn (mem_filter.mpr ⟨he,h⟩)))
end
end BooleanMinors
