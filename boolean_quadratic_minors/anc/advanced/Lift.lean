import Support
open Finset LinearMap
namespace BooleanMinors
noncomputable section
variable {I E X : Type}
theorem corrector {K : Type} [Field K] (A : (E → K) →ₗ[K] (I → K)) :
    ∃ B : (I → K) →ₗ[K] (E → K), ∀ z, A (z - B (A z)) = 0 := by
  obtain ⟨g,hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨B,hB⟩ := g.exists_extend
  refine ⟨B,fun z => ?_⟩
  have hb : B (A z) = g (A.rangeRestrict z) := DFunLike.congr_fun hB (A.rangeRestrict z)
  rw [map_sub,hb,sub_eq_zero]
  exact Eq.symm <| congrArg Subtype.val (DFunLike.congr_fun hg (A.rangeRestrict z))
theorem linear_rows [Fintype I] (W : Submodule F (X → F)) (r : X → I → F)
    (L : (I → F) →ₗ[F] F) (hr : ∀ i, (fun x => r x i) ∈ W) :
    (fun x => L (r x)) ∈ W := by
  classical
  let a := fun i : I => L (fun j => if i = j then 1 else 0)
  have eq : (fun x => L (r x)) = ∑ i, a i • (fun x => r x i) := by
    funext x
    conv => lhs; rw [pi_eq_sum_univ (r x)]
    simp [map_sum,Finset.sum_apply,a,mul_comm]
  rw [eq]
  exact W.sum_mem fun i _ => W.smul_mem _ (hr i)
theorem lift_linear [Fintype I] (W : Submodule F (X → F)) (z : X → E → F)
    (A : (E → F) →ₗ[F] (I → F)) (L : (E → F) →ₗ[F] F) (m : X → F)
    (van : ∀ y, A y = 0 → L y = 0)
    (hr : ∀ i, (fun x => m x * A (z x) i) ∈ W) :
    (fun x => m x * L (z x)) ∈ W := by
  obtain ⟨B,hB⟩ := corrector (K := F) A
  have eq (x : X) : L (z x) = L (B (A (z x))) := sub_eq_zero.mp
    ((map_sub _ _ _).symm.trans (van _ (hB (z x))))
  simpa only [comp_apply,map_smul,smul_eq_mul,eq] using
    linear_rows W (fun x => m x • A (z x)) (L.comp B) hr
inductive Quad (E : Type) : ((E → F) → F) → Prop
  | lin (a : (E → F) →ₗ[F] F) : Quad E a
  | pair (a b : (E → F) →ₗ[F] F) : Quad E (fun y => a y * b y)
  | plus {p q} : Quad E p → Quad E q → Quad E (p+q)
theorem lift_quad [Fintype I] (W : Submodule F (X → F)) (z : X → E → F)
    (A : (E → F) →ₗ[F] (I → F)) (H : (E → F) → F) (hq : Quad E H)
    (van : ∀ y, A y = 0 → H y = 0)
    (hr : ∀ i, (fun x => A (z x) i) ∈ W)
    (hm : ∀ i (a : (E → F) →ₗ[F] F), (fun x => a (z x) * A (z x) i) ∈ W) :
    (fun x => H (z x)) ∈ W := by
  obtain ⟨B,hB⟩ := corrector (K := F) A
  let p := LinearMap.id (R := F) (M := E → F) - B.comp A
  have dif (a : (E → F) →ₗ[F] F) (x : X) : a (z x) - a (p (z x)) = a (B (A (z x))) := by
    simp [p]
  have aux (a b : (E → F) →ₗ[F] F) :
      (fun x => a (z x) * (b (z x) - b (p (z x)))) ∈ W := by
    simp_rw [dif]
    simpa only [comp_apply,map_smul,smul_eq_mul] using
      linear_rows W (fun x => a (z x) • A (z x)) (b.comp B) (fun i => hm i a)
  have main : (fun x => H (z x) - H (p (z x))) ∈ W := by
    clear van
    induction hq with
    | lin a =>
      simp_rw [dif]
      exact linear_rows W (fun x => A (z x)) (a.comp B) hr
    | pair a b =>
      convert W.add_mem (aux a b) (aux (b.comp p) a) using 1
      funext x
      simp only [Pi.add_apply,comp_apply]
      ring
    | plus hp hq ih jh =>
      convert W.add_mem ih jh using 1
      funext x
      simp only [Pi.add_apply]
      ring
  have h (x : X) : H (p (z x)) = 0 := van _ (hB _)
  simpa only [h,sub_zero] using main
end
end BooleanMinors
