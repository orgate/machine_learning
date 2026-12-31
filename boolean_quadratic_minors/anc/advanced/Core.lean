import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Rank
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring
open Finset
namespace BooleanMinors
abbrev F := ZMod 2
theorem dichotomy : ∀ a : F, a = 0 ∨ a = 1 := by decide
theorem neg_same : ∀ a : F, -a = a := by decide
variable {R : Type}
def mono (T : Finset R) (x : R → F) : F := ∏ i ∈ T, x i
def poly (L : List (Finset R)) (x : R → F) : F := (L.map (fun T => mono T x)).sum
variable {A : Type} [DecidableEq A]
def pointOf (s : Finset A) (i : A) : F := if i ∈ s then 1 else 0
def coeff (l : List (Finset A)) (t : Finset A) : F :=
  (l.map fun a => if t = a then (1:F) else 0).sum
theorem reconstruct (l : List (Finset A)) (s : Finset A) :
    poly l (pointOf s) = ∑ t ∈ s.powerset, coeff l t := by
  induction l with
  | nil => simp [poly,coeff]
  | cons a l ih =>
    have h : mono a (pointOf s) = if a ⊆ s then 1 else 0 := by
      split
      · rename_i ha
        exact prod_eq_one fun i hi => if_pos (ha hi)
      · rename_i ha
        obtain ⟨i,hi,hout⟩ := not_subset.mp ha
        exact prod_eq_zero hi (if_neg hout)
    simp only [poly,coeff,List.map_cons,List.sum_cons,sum_add_distrib] at ih ⊢
    simp [ih,h]
theorem independent_zero (l : List (Finset A)) (ind : Finset A → Prop)
    (down : ∀ s t, t ⊆ s → ind s → ind t)
    (only : ∀ a ∈ l, ind a) (ev : ∀ s, ind s → poly l (pointOf s) = 0) :
    poly l = 0 := by
  have z (s : Finset A) : ind s → coeff l s = 0 := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro hs
      have e := ev s hs
      rw [reconstruct,sum_eq_single s] at e
      · exact e
      · intro a ha ne
        exact ih a (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ha,ne⟩)
          (down _ _ (mem_powerset.mp ha) hs)
      · simp
  funext x
  let s := l.toFinset.biUnion id
  let b := s.filter fun i => x i = 1
  have eq : poly l x = poly l (pointOf b) := by
    unfold poly
    congr 1
    apply List.map_congr_left
    intro t ht
    apply prod_congr rfl
    intro i hi
    have a : i ∈ s := mem_biUnion.mpr ⟨t,List.mem_toFinset.mpr ht,hi⟩
    rcases dichotomy (x i) with h|h <;> simp [pointOf,b,a,h]
  rw [eq,reconstruct]
  apply sum_eq_zero
  intro t _
  by_cases m : t ∈ l
  · exact z t (only _ m)
  · unfold coeff
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    exact if_neg (by rintro rfl; contradiction)
theorem prune (ind : Finset A → Prop) (down : ∀ s t, t ⊆ s → ind s → ind t)
    (R : ((A → F) → F) → Prop) (zr : R 0)
    (add : ∀ p q, R p → R q → R (p+q))
    (l : List (Finset A)) (step : ∀ a ∈ l, ¬ ind a → R (mono a))
    (ev : ∀ s, ind s → poly l (pointOf s) = 0) : R (poly l) := by
  have split (k : List (Finset A)) (sub : ∀ t ∈ k, t ∈ l) :
      ∃ r p, (∀ a ∈ r, ind a) ∧ R p ∧ poly k = poly r + p ∧
        ∀ s, ind s → p (pointOf s) = 0 := by
    induction k with
    | nil => exact ⟨[],0,by simp,zr,by simp,by simp⟩
    | cons a k ih =>
      obtain ⟨r,p,hr,hp,eq,he⟩ := ih (fun t h => sub t (by simp [h]))
      have b : poly (a::k) = mono a + poly k := by funext; simp [poly]
      by_cases ha : ind a
      · refine ⟨a::r,p,?_,hp,?_,he⟩
        · simpa using And.intro ha hr
        · rw [b,eq,← add_assoc]
          have z : mono a + poly r = poly (a::r) := by funext; simp [poly]
          rw [z]
      · refine ⟨r,mono a + p,hr,add _ _ (step a (sub _ (by simp)) ha) hp,?_,?_⟩
        · rw [b,eq,add_left_comm]
        · intro s hs
          obtain ⟨i,hi,hout⟩ := not_subset.mp (show ¬ a ⊆ s from fun g => ha (down s a g hs))
          rw [Pi.add_apply,he s hs,add_zero]
          exact prod_eq_zero hi (if_neg hout)
  obtain ⟨r,p,hr,hp,eq,he⟩ := split l (fun _ h => h)
  have h := independent_zero r ind down hr (by
    intro s hs
    have a := ev s hs
    rwa [eq,Pi.add_apply,he s hs,add_zero] at a)
  rwa [eq,h,zero_add]
end BooleanMinors
