import Global
open Finset LinearMap
namespace BooleanMinors
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
inductive Low {A : Type} : ((A → F) → F) → Prop
  | one : Low (fun _ => 1)
  | var (i : A) : Low (fun x => x i)
  | pair (i j : A) : Low (fun x => x i * x j)
  | sub {f g} : Low f → Low g → Low (fun x => f x - g x)
def q (u v : E → V) : V ⊕ E → Point V E → F
  | .inl i => fun x => x (.inl i) * inc u v (fun e => x (.inr e)) i
  | .inr e => fun x => Z u x e - x (.inl (v e)) * x (.inr e)
def W (u v : E → V) : Submodule F (Point V E → F) :=
  Submodule.span F {p | ∃ a m, Low m ∧ p = fun x => m x * q u v a x}
omit [Fintype V] in
theorem gen (u v : E → V) (a : V ⊕ E) {m : Point V E → F} (h : Low m) :
    (fun x => m x * q u v a x) ∈ W u v := Submodule.subset_span ⟨a,m,h,rfl⟩
omit [Fintype V] in
theorem switch (u v : E → V) (e : E) (i : V) (a : u e = i ∨ v e = i)
    {m : Point V E → F} (h : Low m) :
    (fun x => m x * (Z u x e - x (.inl i) * x (.inr e))) ∈ W u v := by
  rcases a with rfl|rfl
  · simp [Z]; exact (W u v).zero_mem
  · exact gen u v (.inr e) h
omit [Fintype V] in
theorem vertex_row (u v : E → V) (i : V) {m : Point V E → F} (h : Low m) :
    (fun x => m x * inc u v (Z u x) i) ∈ W u v := by
  let f (e : E) (x : Point V E) :=
    if u e = i ∨ v e = i then m x * (Z u x e - x (.inl i) * x (.inr e)) else 0
  have hf (e) : f e ∈ W u v := by
    by_cases a : u e = i ∨ v e = i
    · simpa only [f,if_pos a] using switch u v e i a h
    · simp [f,a]; exact (W u v).zero_mem
  convert (W u v).add_mem (gen u v (.inl i) h)
    ((W u v).sum_mem (t := univ) fun e _ => hf e) using 1
  funext x
  simp only [Pi.add_apply,Finset.sum_apply,q,inc_eval,mul_sum,← sum_add_distrib,f]
  apply sum_congr rfl
  intro e _
  split <;> ring
omit [Fintype V] in
theorem blocked (u v : E → V) (s : V → Prop) (m : Point V E → F) (h : Low m)
    (kill : ∀ i, s i → ∀ e, (fun x => x (.inl i) * x (.inr e) * m x) ∈ W u v)
    (j : V ⊕ E) : (fun x => m x * blockRows u v s (Z u x) j) ∈ W u v := by
  classical
  cases j with
  | inl i => exact vertex_row u v i h
  | inr e =>
    by_cases he : s (u e) ∨ s (v e)
    · obtain ⟨i,hi,ha⟩ : ∃ i, s i ∧ (u e = i ∨ v e = i) := by
        rcases he with a|a
        · exact ⟨_,a,.inl rfl⟩
        · exact ⟨_,a,.inr rfl⟩
      convert (W u v).add_mem (switch u v e i ha h) (kill i hi e) using 1
      funext x
      simp [blockRows,he]
      ring
    · simp [blockRows,he]
      exact (W u v).zero_mem
theorem forms_static (u v : E → V) (H : (E → F) → F)
    (L : V → (E → F) →ₗ[F] F) (M : E → (E → F) →ₗ[F] F)
    (hq : Quad E H) (van : ∀ x, evenSub u v x → form u H L M x = 0) :
    form u H L M ∈ W u v := by
  apply global_lift u v _ _ _ _ hq van
  · intro i
    simpa using vertex_row u v i Low.one
  · intro i a
    have h := linear_rows (W u v) (fun x => inc u v (Z u x) i • Z u x) a
      (fun e => by simpa only [Pi.smul_apply,smul_eq_mul,Z,mul_comm] using vertex_row u v i (Low.pair (.inl (u e)) (.inr e)))
    simpa [mul_comm] using h
  · intro i
    apply blocked u v _ _ (Low.sub Low.one (Low.var _))
    intro j hj e
    change j = i at hj
    subst j
    convert (W u v).zero_mem using 1
    funext x
    rcases dichotomy (x (.inl i)) with a|a <;> simp [Bv,a]
  · intro f
    apply blocked u v _ _ (Low.sub (Low.var _) (Low.pair _ _))
    intro i hi e
    convert (W u v).neg_mem (switch u v f i (Or.imp Eq.symm Eq.symm hi)
      (Low.pair (.inl i) (.inr e))) using 1
    funext x
    rcases dichotomy (x (.inl i)) with a|a <;> simp only [Te,Pi.neg_apply,a,Z] <;> ring
end
end BooleanMinors
