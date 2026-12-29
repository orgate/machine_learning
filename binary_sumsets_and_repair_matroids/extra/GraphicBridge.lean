import CoordinateRank
namespace Paper04.StarModel
variable {V G : Type*} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G]
variable (M : StarModel V G) (S : M.MaxSelection) (x : V → F)
variable (hx : ∀ E : Finset V, M.reachable (GraphicRepair.flip x E) →
    (rootless S.val.edges).card ≤ E.card)
include hx

theorem same_repairs (J : Finset V) :
    M.reachable (GraphicRepair.flip x J) ↔
    M.reachable (GraphicRepair.flip (M.deepestTarget S) J) := by
  have hp := (M.unconditional_coset S x).mp hx (GraphicRepair.flip (M.deepestTarget S) J)
  have he : (fun v => GraphicRepair.flip (M.deepestTarget S) J v +
      (x v + M.deepestTarget S v)) = GraphicRepair.flip x J := by
    funext v
    have hz : ∀ a : ZMod 2, a + a = 0 := by decide
    unfold GraphicRepair.flip
    rw [show M.deepestTarget S v + GraphicRepair.bit J v + (x v + M.deepestTarget S v) =
        x v + GraphicRepair.bit J v + (M.deepestTarget S v + M.deepestTarget S v) by ac_rfl,
        hz, add_zero]
  rwa [he] at hp

theorem common_cost (c : Finset V → ℝ) (hc : ∀ A B, A ⊆ B → c A ≤ c B) :
    ∃ B : Finset V, M.repairRank.basis B ∧ M.reachable (GraphicRepair.flip x B) ∧
      (∀ J, M.reachable (GraphicRepair.flip x J) → c B ≤ c J) ∧
      (∀ y : V → F, ∃ E : Finset V, M.reachable (GraphicRepair.flip y E) ∧ c E ≤ c B) := by
  classical
  obtain ⟨A, _, hi, hr⟩ := M.repairRank.independent_subset Finset.univ
  have ha : M.repairRank.basis A := ⟨hi, hi.trans hr⟩
  let bs := Finset.univ.filter (fun B : Finset V => M.repairRank.basis B)
  have hbs : bs.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  obtain ⟨B,hB,hmin⟩ := Finset.exists_min_image bs c hbs
  have hb := (Finset.mem_filter.mp hB).2
  have h := M.unconditional_monotone S c hc B ((M.repair_basis_iff S B).mp hb)
    (fun J hj => hmin J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (M.repair_basis_iff S J).mpr hj⟩))
  exact ⟨B,hb,(M.same_repairs S x hx B).mpr h.1.1,
    fun J hj => h.1.2 J ((M.same_repairs S x hx J).mp hj),h.2⟩

theorem common_residual (J : Finset V) :
    (∀ E : Finset V, M.reachable (GraphicRepair.flip x E) →
      M.repairRank.rank Finset.univ - M.repairRank.rank J ≤ (E \ J).card) ∧
    (∀ y : V → F, ∃ E : Finset V, M.reachable (GraphicRepair.flip y E) ∧
      (E \ J).card ≤ M.repairRank.rank Finset.univ - M.repairRank.rank J) := by
  have h := M.unconditional_residual S J
  exact ⟨fun E he => h.1 E ((M.same_repairs S x hx E).mp he),h.2⟩
end Paper04.StarModel
