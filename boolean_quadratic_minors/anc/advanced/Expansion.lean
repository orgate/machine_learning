import Raw
import Partition
open Matrix Finset
namespace BooleanMinors
noncomputable section
open scoped Classical
variable {R : Type} [Fintype R] [DecidableEq R]
theorem raw_expansion (C : Matrix R R F) (l : R → F) (T : Finset R) :
    raw C l (mono T) = ∑ S : Kept (required T), ∑ K : R → Prop,
      coefficient (weight C l) S K * bijSum (weight C l) S K := by
  rw [← split_sum]
  let ok (f : R → Option R) := ∀ a, required T a → ∃ i, f i = a
  let w (f : R → Option R) := ∏ i, weight C l i (f i)
  have a (x : R → F) : (if C.mulVec x = l then mono T x else 0) =
      ∑ f : R → Option R, w f * (mono T x * ∏ i, token x (f i)) := by
    have h := indicator C l x
    rw [Fintype.prod_sum] at h
    have q : (if C.mulVec x = l then mono T x else 0) =
        mono T x * (if C.mulVec x = l then 1 else 0) := by split <;> simp
    rw [q,← h,mul_sum]
    apply sum_congr rfl
    intro f _
    rw [prod_mul_distrib]
    unfold w
    ring
  unfold raw
  simp_rw [a]
  rw [sum_comm]
  have b : (∑ f : Cov R (required T), ∏ i, weight C l i (f.val i)) =
      ∑ f ∈ univ.filter ok, w f := by
    symm
    exact sum_subtype _ (fun f => by simp [ok]) w
  rw [b,sum_filter]
  apply sum_congr rfl
  intro f _
  rw [← mul_sum,cube]
  simp [ok,mul_ite]
variable {T : Finset R}
omit [Fintype R] [DecidableEq R] in
theorem sreq (S : Kept (required T)) (a : Subtype S.val) :
    ∃ j, a.val = some j := by
  rcases a with ⟨_|j,h⟩
  · exact False.elim (S.property _ h)
  · exact ⟨j,rfl⟩
def oldCols (S : Kept (required T)) : Subtype S.val ≃ {i : R // S.val (some i)} where
  toFun a := ⟨Classical.choose (sreq S a),by rw [← Classical.choose_spec (sreq S a)]; exact a.property⟩
  invFun i := ⟨some i.val,i.property⟩
  left_inv a := Subtype.ext (Classical.choose_spec (sreq S a)).symm
  right_inv i := Subtype.ext (Option.some.inj (Classical.choose_spec (sreq S ⟨some i.val,i.property⟩)).symm)
def rowSplit (K : R → Prop) : ({i // ¬K i} ⊕ Subtype K) ≃ R :=
  (Equiv.sumComm _ _).trans (Equiv.sumCompl K)
def deleted (S : Kept (required T)) (K : R → Prop) (e : {i // ¬K i} ≃ Subtype S.val) :
    Subtype K ≃ {j // ¬ S.val (some j)} :=
  Fintype.equivOfCardEq (by
    have eq := Fintype.card_congr (e.trans (oldCols S))
    have hk := Fintype.card_le_of_injective _ (Subtype.val_injective (p:=K))
    rw [Fintype.card_subtype_compl] at eq
    rw [Fintype.card_subtype_compl]
    exact (Nat.sub_sub_self hk).symm.trans (congrArg (fun k => Fintype.card R - k) eq))
def colSplit (S : Kept (required T)) (K : R → Prop) (e : {i // ¬K i} ≃ Subtype S.val) :
    ({i // ¬K i} ⊕ Subtype K) ≃ R :=
  (Equiv.sumCongr (e.trans (oldCols S)) (deleted S K e)).trans (Equiv.sumCompl _)
theorem order_bound (S : Kept (required T)) (K : R → Prop)
    (e : {i // ¬K i} ≃ Subtype S.val) (h : Heavy S K) :
    Fintype.card (Subtype K) ≤ 2*T.card := by
  let t (i : Subtype K) := (h.val i).val
  let I := univ.filter (fun j => ¬ S.val (some j))
  have card : I.card = Fintype.card (Subtype K) := by
    rw [Fintype.card_congr (deleted S K e),Fintype.card_subtype]
  have c (j) (hj : j ∈ I \ T) : 2 ≤ (univ.filter (fun i => t i = some j)).card := by
    obtain ⟨hi,ht⟩ := mem_sdiff.mp hj
    obtain ⟨a,b,n,ha,hb⟩ := h.property (some j) ht (mem_filter.mp hi).2
    exact one_lt_card.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,b,mem_filter.mpr ⟨mem_univ _,hb⟩,n⟩
  have b : ∑ _j ∈ I \ T, 2 ≤ Fintype.card (Subtype K) := by
    apply le_trans (sum_le_sum c)
    rw [← Fintype.card_congr (Equiv.refl (Subtype K))]
    have eq := sum_card_fiberwise_eq_card_filter (univ : Finset (Subtype K)) ((I \ T).image some) t
    rw [sum_image (Option.some_injective _).injOn] at eq
    rw [eq]
    exact (card_filter_le _ _).trans (le_of_eq card_univ)
  have a := card_le_card_sdiff_add_card (s:=I) (t:=T)
  simp only [sum_const,smul_eq_mul] at b
  omega
end
end BooleanMinors
