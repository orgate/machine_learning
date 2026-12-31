import Lift
namespace BooleanMinors
open Finset LinearMap
noncomputable section
variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
abbrev Point (V E : Type) := V ⊕ E → F
def Z (u : E → V) (x : Point V E) (e : E) := x (.inl (u e)) * x (.inr e)
def Bv (i : V) (x : Point V E) := 1 - x (.inl i)
def Te (u : E → V) (e : E) (x : Point V E) := x (.inr e) - Z u x e
def inc (u v : E → V) : (E → F) →ₗ[F] (V → F) :=
  Matrix.mulVecLin (Matrix.of fun i e => if u e = i ∨ v e = i then 1 else 0)
omit [Fintype V] in
theorem inc_eval (u v : E → V) (y : E → F) (i : V) :
    inc u v y i = ∑ e, if u e = i ∨ v e = i then y e else 0 := by
  simp [inc,Matrix.mulVec,dotProduct,ite_mul]
def blockRows (u v : E → V) (s : V → Prop) : (E → F) →ₗ[F] (V ⊕ E → F) := by
  classical
  exact LinearMap.pi (Sum.elim (fun i => (proj i).comp (inc u v))
    (fun e => if s (u e) ∨ s (v e) then proj e else 0))
def form (u : E → V) (H : (E → F) → F) (L : V → (E → F) →ₗ[F] F)
    (M : E → (E → F) →ₗ[F] F) (x : Point V E) :=
  H (Z u x) + ∑ i, Bv i x * L i (Z u x) + ∑ e, Te u e x * M e (Z u x)
def testPoint (s : V → Prop) (y t : E → F) : Point V E := by
  classical
  exact Sum.elim (fun i => if s i then 0 else 1) (y+t)
omit [Fintype V] in
theorem test_ok (u v : E → V) (s : V → Prop) (y t : E → F)
    (hy : blockRows u v s y = 0) (ht : ∀ e, t e ≠ 0 → s (u e) ∧ s (v e)) :
    evenSub u v (testPoint s y t) ∧ Z u (testPoint s y t) = y ∧
      (fun e => Te u e (testPoint s y t)) = t := by
  classical
  have hz (e : E) (h : s (u e) ∨ s (v e)) : y e = 0 := by
    simpa [blockRows,h] using congrFun hy (.inr e)
  have nt (e : E) (h : ¬s (u e)) : t e = 0 := by
    by_contra hn
    exact h (ht e hn).1
  have he : Z u (testPoint s y t) = y := by
    funext e
    by_cases h : s (u e)
    · simp [Z,testPoint,h,hz e (.inl h)]
    · simp [Z,testPoint,h,nt e h]
  refine ⟨⟨?_,?_⟩,he,?_⟩
  · intro e hn
    by_cases a : s (u e) ∨ s (v e)
    · have h : t e ≠ 0 := by simpa [testPoint,hz e a] using hn
      simp [testPoint,(ht e h).1,(ht e h).2]
    · push_neg at a
      simp [testPoint,a]
  · intro i hi
    have n : ¬ s i := by intro h; simp [testPoint,h] at hi
    have h : inc u v y i = 0 := congrFun hy (.inl i)
    rw [inc_eval] at h
    refine Eq.trans ?_ h
    apply sum_congr rfl
    intro e _
    split
    · rename_i a
      have z : t e = 0 := by
        by_contra hn
        rcases a with a|a
        · exact n (a ▸ (ht e hn).1)
        · exact n (a ▸ (ht e hn).2)
      simp [testPoint,z]
    · rfl
  · funext e
    unfold Te
    rw [he]
    simp [testPoint]
theorem global_lift (u v : E → V) (W : Submodule F (Point V E → F))
    (H : (E → F) → F) (L : V → (E → F) →ₗ[F] F) (M : E → (E → F) →ₗ[F] F)
    (hq : Quad E H) (van : ∀ x, evenSub u v x → form u H L M x = 0)
    (hr : ∀ i, (fun x => inc u v (Z u x) i) ∈ W)
    (hm : ∀ i (a : (E → F) →ₗ[F] F), (fun x => a (Z u x) * inc u v (Z u x) i) ∈ W)
    (hb : ∀ i j, (fun x => Bv i x * blockRows u v (· = i) (Z u x) j) ∈ W)
    (ht : ∀ e j, (fun x => Te u e x * blockRows u v (fun i => i = u e ∨ i = v e) (Z u x) j) ∈ W) :
    form u H L M ∈ W := by
  classical
  have test (s : V → Prop) (y t : E → F) (hy : blockRows u v s y = 0)
      (at' : ∀ e, t e ≠ 0 → s (u e) ∧ s (v e)) :
      H y + (∑ i, if s i then L i y else 0) + (∑ e, t e * M e y) = 0 := by
    obtain ⟨h,hz,he⟩ := test_ok u v s y t hy at'
    have r := van _ h
    unfold form at r
    simp only [hz,show ∀ e, Te u e (testPoint s y t) = t e from congrFun he] at r
    simpa [Bv,testPoint,sub_ite,ite_mul] using r
  have hv (y : E → F) (hy : inc u v y = 0) : H y = 0 := by
    have h : blockRows u v (fun _ => False) y = 0 := by
      funext j
      cases j <;> simp [blockRows,hy]
    simpa using test _ y 0 h (by simp)
  have l (i : V) : (fun x => Bv i x * L i (Z u x)) ∈ W := by
    apply lift_linear W (Z u) _ _ _ _ (hb i)
    intro y hy
    have h : inc u v y = 0 := funext fun j => congrFun hy (.inl j)
    have r := test _ y 0 hy (by simp)
    rw [sum_eq_single i] at r
    · simpa [hv y h] using r
    · intro j _ ne; simp [ne]
    · simp
  have m (e : E) : (fun x => Te u e x * M e (Z u x)) ∈ W := by
    apply lift_linear W (Z u) _ _ _ _ (ht e)
    intro y hy
    have h := test _ y 0 hy (by simp)
    simp only [Pi.zero_apply,zero_mul,sum_const_zero,add_zero] at h
    have a := test _ y (fun f => if f = e then 1 else 0) hy (by
      intro f hf; by_cases he : f = e; · subst f; simp
      · simp [he] at hf)
    simpa [h,ite_mul] using a
  convert W.add_mem (W.add_mem (lift_quad W (Z u) _ _ hq hv hr hm)
    (W.sum_mem (t := univ) fun i _ => l i)) (W.sum_mem (t := univ) fun e _ => m e) using 1
  funext x
  simp [form,Finset.sum_apply]
end
end BooleanMinors
