import Quadratic
open LinearMap Module Finset
namespace BooleanMinors
noncomputable section
variable {V E C : Type} [Fintype V] [Fintype E] [Fintype C] [DecidableEq V]
omit [Fintype V] in
theorem faithful (u v : E → V) (g : SimpleEnds u v) : Function.Injective (edgeEval u v) := by
  classical
  have hit (e : E) : edges u v {u e,v e} = {e} := by
    ext f
    simp [edges]
    constructor
    · rintro ⟨h|h,k|k⟩
      · exact False.elim (g.1 f (h.trans k.symm))
      · exact g.2 _ _ (.inl ⟨h,k⟩)
      · exact g.2 _ _ (.inr ⟨h,k⟩)
      · exact False.elim (g.1 f (h.trans k.symm))
    · rintro rfl; simp
  intro a b eq
  funext e
  simpa [edge_value,hit] using congrFun eq (pointOf {u e,v e})
theorem quadratic_dimension (u v : E → V) (g : SimpleEnds u v)
    (c : V → C) (onto : Function.Surjective c)
    (hc : ∀ i j, c i = c j ↔ linked u v i j) :
    finrank F (LinearMap.range ((edgeEval u v).comp (gradient u v))) + Fintype.card C =
      Fintype.card V := by
  have k : LinearMap.ker ((edgeEval u v).comp (gradient u v)) = LinearMap.ker (gradient u v) := by
    ext x
    rw [mem_ker,mem_ker,comp_apply,← map_zero (edgeEval u v), (faithful u v g).eq_iff]
  have a := ((edgeEval u v).comp (gradient u v)).finrank_range_add_finrank_ker
  rw [k] at a
  have b := (gradient u v).finrank_range_add_finrank_ker
  have e := gradient_rank u v c onto hc
  omega
end
end BooleanMinors
