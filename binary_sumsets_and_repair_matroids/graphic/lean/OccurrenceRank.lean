import RankClosure

set_option maxHeartbeats 1000000

/-! Instantiate the finite rank interface with the dimension of the span of
indexed vector occurrences. Repeated vectors are allowed. -/
namespace Paper04.OccurrenceRank
abbrev K := ZMod 2
variable {E X : Type*} [DecidableEq E] [Fintype E]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable (v : E → X)

def space (S : Finset E) : Submodule K X := Submodule.span K (v '' (S : Set E))

theorem space_range (S : Finset E) : space v S = Submodule.span K (Set.range (fun i : S => v i.val)) := by
  have h : v '' (S : Set E) = Set.range (fun i : S => v i.val) := by
    ext x
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨⟨e, he⟩, rfl⟩
    · rintro ⟨e, rfl⟩
      exact ⟨e.val, e.property, rfl⟩
  rw [space, h]

theorem space_mono {A B : Finset E} (h : A ⊆ B) : space v A ≤ space v B :=
  Submodule.span_mono (Set.image_mono h)

theorem space_union (A B : Finset E) : space v (A ∪ B) = space v A ⊔ space v B := by
  simp [space, Finset.coe_union, Set.image_union, Submodule.span_union]

theorem space_insert (A : Finset E) (e : E) : space v (insert e A) = space v A ⊔ Submodule.span K ({v e} : Set X) := by
  simp [space, Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]

noncomputable def rank (S : Finset E) : Nat := Module.finrank K (space v S)

theorem rank_mono {A B : Finset E} (h : A ⊆ B) : rank v A ≤ rank v B :=
  Submodule.finrank_mono (space_mono v h)

theorem rank_submod (A B : Finset E) : rank v (A ∪ B) + rank v (A ∩ B) ≤ rank v A + rank v B := by
  have h : space v (A ∩ B) ≤ space v A ⊓ space v B :=
    le_inf (space_mono v Finset.inter_subset_left) (space_mono v Finset.inter_subset_right)
  have hm := Submodule.finrank_mono h
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (space v A) (space v B)
  unfold rank
  rw [space_union]
  omega

theorem rank_step (A : Finset E) (e : E) : rank v (insert e A) ≤ rank v A + 1 := by
  have hs : Module.finrank K (Submodule.span K ({v e} : Set X)) ≤ 1 := by
    have hset : Set.range (fun _ : Unit => v e) = ({v e} : Set X) := by
      ext x
      constructor
      · rintro ⟨u, rfl⟩
        simp
      · intro hx
        exact ⟨(), (Set.mem_singleton_iff.mp hx).symm⟩
    rw [← hset]
    have hunit : Module.finrank K (Submodule.span K (Set.range (fun _ : Unit => v e))) ≤ Fintype.card Unit := by
      first
      | exact finrank_range_le_card (R := K) (fun _ : Unit => v e)
      | exact finrank_range_le_card (K := K) (fun _ : Unit => v e)
      | exact finrank_range_le_card (fun _ : Unit => v e)
    simpa using hunit
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (space v A) (Submodule.span K ({v e} : Set X))
  unfold rank
  rw [space_insert]
  omega

noncomputable def model : RankModel E where
  rank := rank v
  empty := by simp [rank, space]
  card_le S := by
    unfold rank
    rw [space_range]
    simpa using (finrank_range_le_card (fun i : S => v i.val))
  mono A B h := rank_mono v h
  step := rank_step v
  diminishing A B e hAB := by
    by_cases he : e ∈ B
    · rw [Finset.insert_eq_of_mem he]
      have h := rank_mono v (Finset.subset_insert e A)
      omega
    · have hu : B ∪ insert e A = insert e B := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; constructor <;> intro h
        · rcases h with h | h | h
          · exact Or.inr h
          · exact Or.inl h
          · exact Or.inr (hAB h)
        · rcases h with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
      have hi : B ∩ insert e A = A := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]; constructor
        · rintro ⟨hb, h | ha⟩
          · exact (he (h ▸ hb)).elim
          · exact ha
        · intro ha; exact ⟨hAB ha, Or.inr ha⟩
      have h := rank_submod v B (insert e A)
      rw [hu, hi] at h
      omega

theorem indep_iff (S : Finset E) : (model v).indep S ↔ LinearIndependent K (fun i : S => v i.val) := by
  change Module.finrank K (space v S) = S.card ↔ _
  rw [space_range]
  constructor
  · intro h
    apply (linearIndependent_iff_card_le_finrank_span).mpr
    change Fintype.card S ≤ Module.finrank K (Submodule.span K (Set.range (fun i : S => v i.val)))
    simpa [h]
  · intro h
    simpa using finrank_span_eq_card h

theorem closes_iff (S : Finset E) (e : E) : (model v).closes S e ↔ v e ∈ space v S := by
  change rank v (insert e S) = rank v S ↔ _
  constructor
  · intro h
    have hl := space_mono v (Finset.subset_insert e S)
    have heq : space v S = space v (insert e S) := by
      apply Submodule.eq_of_le_of_finrank_le hl
      exact h.le
    rw [heq]
    exact Submodule.subset_span ⟨e, Finset.mem_insert_self _ _, rfl⟩
  · intro h
    have hl : Submodule.span K ({v e} : Set X) ≤ space v S := Submodule.span_le.mpr (by simpa using h)
    unfold rank
    rw [space_insert, sup_eq_left.mpr hl]

theorem dominates_iff (A B : Finset E) : (model v).dominates B A ↔ space v A ≤ space v B := by
  constructor
  · intro h
    apply Submodule.span_le.mpr
    rintro x ⟨e, he, rfl⟩
    exact (closes_iff v B e).mp (h e he)
  · intro h e he
    exact (closes_iff v B e).mpr (h (Submodule.subset_span ⟨e, he, rfl⟩))
end Paper04.OccurrenceRank
#print axioms Paper04.OccurrenceRank.model
#print axioms Paper04.OccurrenceRank.indep_iff
#print axioms Paper04.OccurrenceRank.dominates_iff
