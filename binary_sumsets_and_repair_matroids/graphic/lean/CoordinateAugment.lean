import Paper04Main

set_option maxHeartbeats 1000000
open scoped BigOperators
namespace Paper04.StarModel
variable {V G : Type*} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G]
variable (M : StarModel V G)

/-- Add singleton coordinate gates. Disabled coordinates have only a zero choice. -/
def withCoords (J : Finset V) : StarModel V (G ⊕ V) where
  center := Sum.elim M.center (fun _ => none)
  allowed := Sum.elim M.allowed (fun v a => a = none ∨ (v ∈ J ∧ a = some v))
  center_allowed := by
    intro g
    cases g with
    | inl g => exact M.center_allowed g
    | inr v => exact Or.inl rfl

def selectedCoords (J : Finset V) (b : G ⊕ V → Option V) : Finset V :=
  J.filter (fun v => b (Sum.inr v) = some v)

private theorem binary_self_zero (z : F) : z + z = 0 := by
  have hc : z = 0 ∨ z = 1 := by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hc with h | h <;> rw [h] <;> decide

theorem flip_twice (x : V → F) (E : Finset V) : GraphicRepair.flip (GraphicRepair.flip x E) E = x := by
  funext v
  change (x v + GraphicRepair.bit E v) + GraphicRepair.bit E v = x v
  rw [add_assoc, binary_self_zero, add_zero]

private theorem coords_term (J : Finset V) (b : G ⊕ V → Option V) (hb : (M.withCoords J).valid b)
    (v w : V) : GraphicIncidence.link none (b (Sum.inr v)) w =
      (if v = w then GraphicRepair.bit (selectedCoords J b) v else 0) := by
  have h : b (Sum.inr v) = none ∨ (v ∈ J ∧ b (Sum.inr v) = some v) := hb (Sum.inr v)
  rcases h with h | ⟨hv, h⟩
  · simp [h, GraphicIncidence.link, GraphicIncidence.delta, GraphicRepair.bit, selectedCoords]
  · simp [h, hv, GraphicIncidence.link, GraphicIncidence.delta, GraphicRepair.bit, selectedCoords]

theorem coords_value (J : Finset V) (b : G ⊕ V → Option V) (hb : (M.withCoords J).valid b) :
    (M.withCoords J).value b = M.value (fun g => b (Sum.inl g)) + GraphicRepair.bit (selectedCoords J b) := by
  classical
  unfold StarModel.value
  rw [Fintype.sum_sum_type]
  change (∑ g : G, GraphicIncidence.link (M.center g) (b (Sum.inl g))) +
      (∑ v : V, GraphicIncidence.link none (b (Sum.inr v))) = _
  congr 1
  funext w
  rw [Finset.sum_apply]
  simp_rw [M.coords_term J b hb]
  rw [Finset.sum_eq_single w]
  · simp
  · intro v hv hne; simp [hne]
  · simp

/-- The augmented reachable set is exactly the sumset with free flips in J. -/
theorem coords_reachable_iff (J : Finset V) (x : V → F) :
    (M.withCoords J).reachable x ↔ ∃ E : Finset V, E ⊆ J ∧ M.reachable (GraphicRepair.flip x E) := by
  classical
  constructor
  · rintro ⟨b,hb,hx⟩
    let E := selectedCoords J b
    refine ⟨E,Finset.filter_subset _ _,fun g => b (Sum.inl g),fun g => hb (Sum.inl g),?_⟩
    have hv := M.coords_value J b hb
    rw [hx] at hv
    have hh : GraphicRepair.flip (M.value (fun g => b (Sum.inl g))) E = x := hv.symm
    calc
      M.value (fun g => b (Sum.inl g)) =
          GraphicRepair.flip (GraphicRepair.flip (M.value (fun g => b (Sum.inl g))) E) E :=
        (flip_twice (M.value (fun g => b (Sum.inl g))) E).symm
      _ = GraphicRepair.flip x E := congrArg (fun y => GraphicRepair.flip y E) hh
  · rintro ⟨E,hE,a,ha,hx⟩
    let b : G ⊕ V → Option V := Sum.elim a (fun v => if v ∈ E then some v else none)
    have hb : (M.withCoords J).valid b := by
      intro g
      cases g with
      | inl g => exact ha g
      | inr v =>
        change (if v ∈ E then some v else none) = none ∨
          (v ∈ J ∧ (if v ∈ E then some v else none) = some v)
        by_cases hv : v ∈ E
        · exact Or.inr ⟨hE hv,by simp [hv]⟩
        · exact Or.inl (by simp [hv])
    refine ⟨b,hb,?_⟩
    have hselected : selectedCoords J b = E := by
      ext v
      by_cases hv : v ∈ E
      · simp [selectedCoords,b,hv,hE hv]
      · simp [selectedCoords,b,hv]
    rw [M.coords_value J b hb,hselected]
    change M.value a + GraphicRepair.bit E = x
    rw [hx]
    exact flip_twice x E

theorem zero_reachable : M.reachable 0 := by
  refine ⟨M.center,M.center_allowed,?_⟩
  simp [StarModel.value,GraphicIncidence.link_self]

theorem flip_empty (x : V → F) : GraphicRepair.flip x ∅ = x := by
  funext v
  simp [GraphicRepair.flip,GraphicRepair.bit]

theorem coords_empty_reachable (x : V → F) : (M.withCoords ∅).reachable x ↔ M.reachable x := by
  rw [M.coords_reachable_iff]
  constructor
  · rintro ⟨E,hE,hx⟩
    have he : E = ∅ := Finset.eq_of_subset_of_card_le hE (by simp)
    simpa [he,flip_empty] using hx
  · intro h
    exact ⟨∅,Finset.empty_subset _,by simpa [flip_empty] using h⟩

theorem coords_univ_reachable (x : V → F) : (M.withCoords Finset.univ).reachable x := by
  classical
  apply (M.coords_reachable_iff Finset.univ x).mpr
  let E := Finset.univ.filter (fun v => x v = 1)
  refine ⟨E,Finset.subset_univ _,?_⟩
  have h : GraphicRepair.flip x E = 0 := by
    funext v
    have hc : x v = 0 ∨ x v = 1 := by
      generalize x v = z
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hc with hc | hc
    · simp [GraphicRepair.flip,GraphicRepair.bit,E,hc]
    · have hzero : (1 : F) + 1 = 0 := binary_self_zero 1
      simp [GraphicRepair.flip,GraphicRepair.bit,E,hc,hzero]
  rw [h]
  exact M.zero_reachable
end Paper04.StarModel
#print axioms Paper04.StarModel.coords_reachable_iff
#print axioms Paper04.StarModel.coords_univ_reachable
