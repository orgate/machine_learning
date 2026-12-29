import GraphicBridge
namespace Paper04.StarModel
variable {V G : Type*} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G]
variable (M : StarModel V G)
def ham (x y : V → F) := (Finset.univ.filter fun i => x i ≠ y i).card

theorem flip_dist (x : V → F) (J : Finset V) :
    ham x (GraphicRepair.flip x J) = J.card := by
  unfold ham
  congr 1
  ext i
  by_cases hi : i ∈ J <;> simp [GraphicRepair.flip, GraphicRepair.bit, hi]

theorem flip_diff (x y : V → F) :
    GraphicRepair.flip x (Finset.univ.filter fun i => x i ≠ y i) = y := by
  funext i
  simp only [GraphicRepair.flip,GraphicRepair.bit,Finset.mem_filter,Finset.mem_univ,true_and]
  exact (show ∀ a b : F, a + (if a ≠ b then 1 else 0) = b by decide) (x i) (y i)

noncomputable def distance (x : V → F) : ℕ :=
  sInf {n : ℕ | ∃ y, M.reachable y ∧ ham x y = n}

theorem distance_le (x y : V → F) (hy : M.reachable y) : M.distance x ≤ ham x y :=
  Nat.sInf_le (show ham x y ∈ {n : ℕ | ∃ z, M.reachable z ∧ ham x z = n} from ⟨y,hy,rfl⟩)

theorem lower_iff (S : M.MaxSelection) (x : V → F) (d : ℕ) :
    d ≤ M.distance x ↔ ∀ J, M.reachable (GraphicRepair.flip x J) → d ≤ J.card := by
  constructor
  · intro h J hj
    simpa only [flip_dist] using h.trans (M.distance_le x _ hj)
  intro h
  obtain ⟨E,he,_⟩ := (M.unconditional_radius S).2 x
  have hn : {n : ℕ | ∃ y, M.reachable y ∧ ham x y = n}.Nonempty :=
    ⟨_,_,he,rfl⟩
  obtain ⟨y,hy,heq⟩ := Nat.sInf_mem hn
  unfold distance
  rw [← heq]
  exact h _ (by rw [flip_diff]; exact hy)

theorem metric_radius (S : M.MaxSelection) :
    IsGreatest (Set.range M.distance) (Fintype.card V - S.val.used.card) := by
  have hcount := M.max_rank_count S
  rw [show Fintype.card V - S.val.used.card = (rootless S.val.edges).card by omega]
  have hu : ∀ x, M.distance x ≤ (rootless S.val.edges).card := by
    intro x
    obtain ⟨J,hj,hc⟩ := (M.unconditional_radius S).2 x
    have h := M.distance_le x _ hj
    rw [flip_dist] at h
    exact h.trans hc
  refine ⟨⟨M.deepestTarget S, le_antisymm (hu _) ((M.lower_iff S _ _).mpr
    (M.unconditional_radius S).1)⟩,?_⟩
  rintro _ ⟨x,rfl⟩
  exact hu x

theorem metric_coset (S : M.MaxSelection) (x : V → F) :
    M.distance x = Fintype.card V - S.val.used.card ↔
    ∀ y : V → F, M.reachable (fun i => y i + (x i + M.deepestTarget S i)) ↔ M.reachable y := by
  have hu := (M.metric_radius S).2 (Set.mem_range_self x)
  have he : Fintype.card V - S.val.used.card = (rootless S.val.edges).card := by
    have hc := M.max_rank_count S
    omega
  rw [← M.unconditional_coset S x, ← M.lower_iff S, ← he]
  exact ⟨fun h => h.ge, fun h => le_antisymm hu h⟩
end Paper04.StarModel
