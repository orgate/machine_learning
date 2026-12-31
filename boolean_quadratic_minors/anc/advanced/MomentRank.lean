import Coords
namespace BooleanMinors
open Finset LinearMap Module
open scoped Classical
noncomputable section
variable {V E C : Type} [Fintype V] [Fintype E] [Fintype C] [DecidableEq V]
def systems (u v : E → V) (s : Finset V) :=
  s.powerset.filter fun t => ∀ i ∈ s,
    (∑ e ∈ edges u v (insert i t), if u e = i ∨ v e = i then (1:F) else 0) = 0
def moments (u v : E → V) : ((V → F) → F) →ₗ[F] (Finset V → F) where
  toFun P s := ∑ t ∈ systems u v s, P (pointOf t)
  map_add' := by intros; funext; simp [sum_add_distrib]
  map_smul' := by intros; funext; simp [mul_sum]
theorem triangular (u v : E → V) (P : (V → F) → F) :
    moments u v P = 0 ↔ ∀ t, EvenSet u v t → P (pointOf t) = 0 := by
  constructor
  · intro h t
    induction t using Finset.strongInductionOn with
    | _ t ih =>
      intro ev
      have ht : t ∈ systems u v t := by
        apply mem_filter.mpr
        refine ⟨mem_powerset.mpr (Subset.refl _),fun i hi => ?_⟩
        rw [insert_eq_of_mem hi]
        exact ev i hi
      have z : ∑ a ∈ systems u v t, P (pointOf a) = 0 := congrFun h t
      rw [sum_eq_single t] at z
      · exact z
      · intro a ha ne
        obtain ⟨ha,hb⟩ := mem_filter.mp ha
        have sub := mem_powerset.mp ha
        apply ih a (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
        intro i hi
        simpa [insert_eq_of_mem hi] using hb i (sub hi)
      · exact fun n => False.elim (n ht)
  · intro h
    funext s
    apply sum_eq_zero
    intro a ha
    obtain ⟨ha,hb⟩ := mem_filter.mp ha
    apply h
    intro i hi
    simpa [insert_eq_of_mem hi] using hb i (mem_powerset.mp ha hi)
theorem moment_rank (u v : E → V) (g : SimpleEnds u v)
    (c : V → C) (onto : Function.Surjective c)
    (hc : ∀ i j, c i = c j ↔ linked u v i j) :
    finrank F (LinearMap.range ((moments u v).comp (evalCoeffs 2))) =
      1 + Nat.choose (Fintype.card V) 2 + Fintype.card C := by
  let B := evalCoeffs (V:=V) 2
  let A := (moments u v).comp B
  let D := (edgeEval u v).comp (gradient u v)
  have im : ∀ w, edgeEval u v w ∈ LinearMap.range B := by
    intro w
    have e : edgeEval u v w = ∑ i, w i • mono {u i,v i} := by
      funext x
      simp [edgeEval,Finset.sum_apply,mono,g.1]
    rw [e]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (contains_mono _ _ card_le_two))
  have eq : LinearMap.range (B.comp (LinearMap.ker A).subtype) = LinearMap.range D := by
    ext P
    constructor
    · rintro ⟨⟨b,hb⟩,rfl⟩
      obtain ⟨l,hl,he⟩ := coeff_list 2 b
      have zero : moments u v (evalCoeffs 2 b) = 0 := mem_ker.mp hb
      rw [he,triangular,quadratic u v g l hl] at zero
      obtain ⟨p,hp⟩ := zero
      exact ⟨p,hp.symm.trans he.symm⟩
    · rintro ⟨p,rfl⟩
      obtain ⟨b,hb⟩ := im (gradient u v p)
      have z : b ∈ LinearMap.ker A := by
        change moments u v (B b) = 0
        rw [hb,triangular]
        intro t ht
        rw [edge_value,cuts_zero _ _ g _ _ ht]
      exact ⟨⟨b,z⟩,hb⟩
  have h := quadratic_dimension u v g c onto hc
  change finrank F (LinearMap.range D) + _ = _ at h
  rw [← eq,finrank_range_of_inj (show Function.Injective (B.comp (LinearMap.ker A).subtype)
    from fun _ _ e => Subtype.ext (eval_inj 2 e))] at h
  have z := A.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_coe,low_card] at z
  change finrank F (LinearMap.range A) = _
  omega
end
end BooleanMinors
