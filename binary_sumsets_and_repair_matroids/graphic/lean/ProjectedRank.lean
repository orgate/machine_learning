import Mathlib
open scoped BigOperators
namespace Paper04
abbrev F₂ := ZMod 2

section Linear
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {X : Type*} [AddCommGroup X] [Module F₂ X] [FiniteDimensional F₂ X]

/-- Quotient by a nonzero direction, restricted to one candidate subspace. -/
def quotientRestriction (S : Submodule F₂ X) (w : X) :
    S →ₗ[F₂] (X ⧸ Submodule.span F₂ ({w} : Set X)) :=
  (Submodule.span F₂ ({w} : Set X)).mkQ.comp S.subtype

theorem restriction_ker (S : Submodule F₂ X) (w : X) :
    LinearMap.ker (quotientRestriction S w) = (Submodule.span F₂ ({w} : Set X)).comap S.subtype := by
  ext x
  simp [quotientRestriction, LinearMap.mem_ker]

/-- Dimension of the projected space: exactly one direction is lost iff the
nonzero quotient direction belongs to the original space. -/
theorem projected_dimension (S : Submodule F₂ X) (w : X) (hw : w ≠ 0) :
    Module.finrank F₂ (LinearMap.range (quotientRestriction S w)) +
      (if w ∈ S then 1 else 0) = Module.finrank F₂ S := by
  classical
  have h := LinearMap.finrank_range_add_finrank_ker (quotientRestriction S w)
  by_cases hm : w ∈ S
  · have hle : Submodule.span F₂ ({w} : Set X) ≤ S := by
      apply Submodule.span_le.mpr
      simpa using hm
    have he := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
    rw [finrank_span_singleton hw] at he
    rw [restriction_ker, he] at h
    simpa [hm] using h
  · have hz : (Submodule.span F₂ ({w} : Set X)).comap S.subtype = ⊥ := by
      ext x
      constructor
      · intro hx
        change (x : X) ∈ Submodule.span F₂ ({w} : Set X) at hx
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
        have hc : a = 0 ∨ a = 1 := by
          fin_cases a
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hc with hc | hc
        · have hzero : (x : X) = 0 := by simpa [hc] using ha.symm
          have hx0 : x = 0 := Subtype.ext hzero
          simp [hx0]
        · have he : w = (x : X) := by simpa [hc] using ha
          exact False.elim (hm (he.symm ▸ x.property))
      · intro hx
        have hx0 : x = 0 := by simpa using hx
        simp [hx0]
    rw [restriction_ker, hz, finrank_bot] at h
    simpa [hm] using h

/-- Exact maximum projected dimension test on a nonempty family of equal-rank
spaces. The bridge from maximum transversal queries to this maximum is made
explicit in the integration report. -/
theorem projected_rank_test {T : Type*} [Nonempty T] (W : T → Submodule F₂ X)
    (rho q : Nat) (hd : ∀ t, Module.finrank F₂ (W t) = rho)
    (w : X) (hw : w ≠ 0)
    (hupper : ∀ t, Module.finrank F₂ (LinearMap.range (quotientRestriction (W t) w)) ≤ q)
    (hattain : ∃ t, Module.finrank F₂ (LinearMap.range (quotientRestriction (W t) w)) = q) :
    (∀ t, w ∈ W t) ↔ q + 1 = rho := by
  classical
  constructor
  · intro h
    obtain ⟨t, ht⟩ := hattain
    have hh := projected_dimension (W t) w hw
    simpa [h t, hd t, ht] using hh
  · intro h t
    by_contra hn
    have hh := projected_dimension (W t) w hw
    simp [hn, hd t] at hh
    have hle := hupper t
    omega
end Linear

section RowCertificate
variable {V I T : Type*} [DecidableEq V]

/-- A completed separating-row computation needs only equality of homogeneous
kernels. This proves the correctness of the affine right-hand side transfer. -/
theorem affine_kernel_transfer (all : T → V → ZMod 2) (rows : I → V → ZMod 2)
    (eval : (V → ZMod 2) → (V → ZMod 2) → ZMod 2)
    (hadd : ∀ n x y, eval n (fun v => x v + y v) = eval n x + eval n y)
    (hk : ∀ x, (∀ t, eval (all t) x = 0) ↔ ∀ i, eval (rows i) x = 0)
    (h : V → ZMod 2) (ha : ∀ t, eval (all t) h = 1)
    (hb : ∀ i, eval (rows i) h = 1) (x : V → ZMod 2) :
    (∀ t, eval (all t) x = 1) ↔ ∀ i, eval (rows i) x = 1 := by
  have hzero : ∀ a : ZMod 2, a + 1 = 0 ↔ a = 1 := by
    intro a
    have hc : a = 0 ∨ a = 1 := by
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hc with hc | hc <;> rw [hc] <;> decide
  have hh := hk (fun v => x v + h v)
  simp only [hadd, ha, hb, hzero] at hh
  exact hh

/-- Sum of the decreasing per-stage query budget: 1 + ... + r. -/
theorem query_budget (r : Nat) :
    2 * (∑ k ∈ Finset.range (r + 1), k) = r * (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    change 2 * (∑ k ∈ Finset.range ((r + 1) + 1), k) = (r + 1) * ((r + 1) + 1)
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring
end RowCertificate
end Paper04
#print axioms Paper04.projected_dimension
#print axioms Paper04.projected_rank_test
#print axioms Paper04.affine_kernel_transfer
#print axioms Paper04.query_budget
