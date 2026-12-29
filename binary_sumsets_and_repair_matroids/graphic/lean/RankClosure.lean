import RepairRank

set_option maxHeartbeats 1000000

namespace Paper04.RankModel
variable {E : Type*} [DecidableEq E] [Fintype E]
variable (R : RankModel E)

/-- Rank closure and span domination, on a finite occurrence ground set. -/
def closes (B : Finset E) (x : E) : Prop := R.rank (insert x B) = R.rank B

def dominates (B A : Finset E) : Prop := ∀ x ∈ A, R.closes B x

theorem closes_of_mem {B : Finset E} {x : E} (hx : x ∈ B) : R.closes B x := by
  unfold closes
  rw [Finset.insert_eq_of_mem hx]

theorem closes_mono {A B : Finset E} (hAB : A ⊆ B) {x : E} (hx : R.closes A x) : R.closes B x := by
  have h := R.diminishing A B x hAB
  have h' := R.mono B (insert x B) (Finset.subset_insert _ _)
  unfold closes at hx ⊢
  omega

theorem dominates_of_subset {A B : Finset E} (h : A ⊆ B) : R.dominates B A :=
  fun x hx => R.closes_of_mem (h hx)

theorem dominates_rank {A B : Finset E} (h : R.dominates B A) : R.rank (A ∪ B) = R.rank B := by
  classical
  revert h
  induction A using Finset.induction_on with
  | empty => intro _; simp
  | @insert x A hx ih =>
    intro h
    have hA : R.dominates B A := fun y hy => h y (Finset.mem_insert_of_mem hy)
    have he := R.closes_mono (show B ⊆ A ∪ B from Finset.subset_union_right) (h x (Finset.mem_insert_self _ _))
    have hu : insert x A ∪ B = insert x (A ∪ B) := by ext y; simp [or_assoc]
    unfold closes at he
    rw [hu, he, ih hA]

theorem dominates_of_rank {A B : Finset E} (h : R.rank (A ∪ B) = R.rank B) : R.dominates B A := by
  intro x hx
  have hs : insert x B ⊆ A ∪ B := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Finset.mem_union_left _ hx
    · exact Finset.mem_union_right _ hy
  have h₁ := R.mono (insert x B) (A ∪ B) hs
  have h₂ := R.mono B (insert x B) (Finset.subset_insert _ _)
  unfold closes
  omega

theorem dominates_trans {A B C : Finset E} (hAB : R.dominates A B) (hBC : R.dominates B C) : R.dominates A C := by
  intro x hx
  have hBA := R.dominates_rank hAB
  have hEq := R.insert_equal_rank (show A ⊆ B ∪ A from Finset.subset_union_right) hBA.symm x
  have hcl := R.closes_mono (show B ⊆ B ∪ A from Finset.subset_union_left) (hBC x hx)
  unfold closes at hcl ⊢
  omega

theorem rank_le_of_dominates {A B : Finset E} (h : R.dominates B A) : R.rank A ≤ R.rank B := by
  have h₁ := R.mono A (A ∪ B) Finset.subset_union_left
  rw [R.dominates_rank h] at h₁
  exact h₁

theorem dominates_reverse_of_rank_eq {A B : Finset E} (h : R.dominates B A)
    (hr : R.rank A = R.rank B) : R.dominates A B := by
  apply R.dominates_of_rank
  rw [Finset.union_comm, R.dominates_rank h, hr]

/-- Diminishing marginal rank extends from one insertion to a finite
set of insertions.  The inclusion A ⊆ B is held fixed throughout. -/
theorem diminishing_union (A B C : Finset E) (hAB : A ⊆ B) :
    R.rank (B ∪ C) + R.rank A ≤ R.rank (A ∪ C) + R.rank B := by
  classical
  induction C using Finset.induction_on with
  | empty => simp [Nat.add_comm]
  | @insert e C he ih =>
    have hsub : A ∪ C ⊆ B ∪ C := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (hAB hx)
      · exact Finset.mem_union_right _ hx
    have hA : A ∪ insert e C = insert e (A ∪ C) := by
      ext x; simp [or_left_comm, or_assoc, or_comm]
    have hB : B ∪ insert e C = insert e (B ∪ C) := by
      ext x; simp [or_left_comm, or_assoc, or_comm]
    rw [hA, hB]
    have hm := R.diminishing (A ∪ C) (B ∪ C) e hsub
    omega

/-- Derive the two-set submodular inequality from decreasing marginal rank. -/
theorem submodular (A B : Finset E) : R.rank (A ∪ B) + R.rank (A ∩ B) ≤ R.rank A + R.rank B := by
  classical
  have h := R.diminishing_union (A ∩ B) A B Finset.inter_subset_left
  have heq : (A ∩ B) ∪ B = B := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  rw [heq] at h
  omega

/-- Intersect closures of subsets of one independent set. -/
theorem closes_inter {T A B : Finset E} (ht : R.indep T) (ha : A ⊆ T) (hb : B ⊆ T)
    {x : E} (hxa : R.closes A x) (hxb : R.closes B x) : R.closes (A ∩ B) x := by
  classical
  have hu : A ∪ B ⊆ T := by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact ha h
    · exact hb h
  have hi : A ∩ B ⊆ T := fun e he => ha (Finset.mem_inter.mp he).1
  have ra := R.indep_subset ha ht
  have rb := R.indep_subset hb ht
  have ru := R.indep_subset hu ht
  have ri := R.indep_subset hi ht
  unfold indep at ra rb ru ri
  have h := R.submodular (insert x A) (insert x B)
  have hU : insert x A ∪ insert x B = insert x (A ∪ B) := by ext y; by_cases hy : y = x <;> simp_all
  have hI : insert x A ∩ insert x B = insert x (A ∩ B) := by ext y; by_cases hy : y = x <;> simp_all
  rw [hU, hI] at h
  have hm := R.mono (A ∪ B) (insert x (A ∪ B)) (Finset.subset_insert _ _)
  have hm' := R.mono (A ∩ B) (insert x (A ∩ B)) (Finset.subset_insert _ _)
  have hc := Finset.card_union_add_card_inter A B
  unfold closes at hxa hxb ⊢
  omega

/-- If every single deletion of D retains x in its closure, deleting all of D does too. -/
theorem closes_sdiff {T : Finset E} (ht : R.indep T) (x : E) (D : Finset E)
    (hx : R.closes T x) (hd : ∀ e ∈ D, R.closes (T.erase e) x) : R.closes (T \ D) x := by
  classical
  revert hd
  induction D using Finset.induction_on with
  | empty => intro _; simpa using hx
  | @insert e D he ih =>
    intro hd
    have h := ih (fun f hf => hd f (Finset.mem_insert_of_mem hf))
    have h' := R.closes_inter ht (Finset.sdiff_subset : T \ D ⊆ T) (Finset.erase_subset e T) h (hd e (Finset.mem_insert_self _ _))
    have heq : (T \ D) ∩ T.erase e = T \ insert e D := by
      ext y; by_cases hy : y = e <;> simp_all
    rwa [heq] at h'

theorem indep_insert {T : Finset E} (ht : R.indep T) {x : E} (hx : ¬R.closes T x) : R.indep (insert x T) := by
  have hnot : x ∉ T := fun h => hx (R.closes_of_mem h)
  have h₁ := R.mono T (insert x T) (Finset.subset_insert _ _)
  have h₂ := R.step T x
  unfold closes at hx
  unfold indep at ht ⊢
  rw [Finset.card_insert_of_not_mem hnot]
  omega
end Paper04.RankModel

#print axioms Paper04.RankModel.submodular
#print axioms Paper04.RankModel.closes_sdiff
#print axioms Paper04.RankModel.dominates_trans
