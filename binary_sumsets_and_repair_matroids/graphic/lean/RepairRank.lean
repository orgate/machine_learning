import Mathlib
open scoped BigOperators
namespace Paper04
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Finite rank-function interface. The decreasing-marginal axiom is the
standard submodular rank inequality specialized to inserting one element.
Instantiating this interface with the contracted Rado rank is a separate task. -/
structure RankModel (V : Type*) [DecidableEq V] where
  rank : Finset V → Nat
  empty : rank ∅ = 0
  card_le : ∀ S, rank S ≤ S.card
  mono : ∀ A B, A ⊆ B → rank A ≤ rank B
  step : ∀ S e, rank (insert e S) ≤ rank S + 1
  diminishing : ∀ A B e, A ⊆ B →
    rank (insert e B) + rank A ≤ rank (insert e A) + rank B

namespace RankModel
variable (R : RankModel V)
def indep (A : Finset V) : Prop := R.rank A = A.card
def basis (A : Finset V) : Prop := R.indep A ∧ R.rank A = R.rank Finset.univ

theorem insert_equal_rank {A B : Finset V} (hAB : A ⊆ B) (hr : R.rank A = R.rank B) (e : V) :
    R.rank (insert e A) = R.rank (insert e B) := by
  have h₁ := R.mono (insert e A) (insert e B) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr (hAB h)))
  -- Diminishing marginal rank gives the reverse inequality.
  exact le_antisymm h₁ (by
    have h₂ := R.diminishing A B e hAB
    omega)

/-- An independent subset can be extended to a maximum independent subset
inside any superset. The proof is finite greedy induction, not matroid axioms
asserted for the output bases. -/
theorem extend_aux (A S : Finset V) (hi : R.indep A) :
    ∃ B : Finset V, A ⊆ B ∧ B ⊆ A ∪ S ∧ R.indep B ∧ R.rank B = R.rank (A ∪ S) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨A, (fun _ h => h), by simp, hi, by simp⟩
  | @insert e S he ih =>
    obtain ⟨B, hAB, hBS, hB, hr⟩ := ih
    have hbase : A ∪ insert e S = insert e (A ∪ S) := by ext x; simp [or_left_comm, or_assoc, or_comm]
    rw [hbase]
    have hEq := R.insert_equal_rank hBS hr e
    have hm := R.mono B (insert e B) (Finset.subset_insert e B)
    by_cases hsame : R.rank (insert e B) = R.rank B
    · refine ⟨B, hAB, ?_, hB, ?_⟩
      · exact hBS.trans (Finset.subset_insert e _)
      · rw [← hEq, hsame]
    · have hinc : R.rank (insert e B) = R.rank B + 1 := by
        have h := R.step B e
        omega
      have hen : e ∉ B := by
        intro h
        exact hsame (by rw [Finset.insert_eq_of_mem h])
      refine ⟨insert e B, hAB.trans (Finset.subset_insert e B), ?_, ?_, hEq⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with h | h
        · exact Finset.mem_insert.mpr (Or.inl h)
        · exact Finset.mem_insert.mpr (Or.inr (hBS h))
      · unfold indep at hB ⊢
        rw [hinc, Finset.card_insert_of_not_mem hen, hB]

theorem independent_subset (S : Finset V) :
    ∃ A : Finset V, A ⊆ S ∧ R.indep A ∧ A.card = R.rank S := by
  have hi : R.indep (∅ : Finset V) := by simp [indep, R.empty]
  obtain ⟨B, _, hBS, hB, hr⟩ := R.extend_aux ∅ S hi
  have hb := hB
  unfold indep at hb
  exact ⟨B, by simpa using hBS, hB, hb.symm.trans (by simpa using hr)⟩

theorem extend_basis (A : Finset V) (hi : R.indep A) :
    ∃ B : Finset V, A ⊆ B ∧ R.basis B := by
  obtain ⟨B, hAB, _, hB, hr⟩ := R.extend_aux A Finset.univ hi
  have hu : A ∪ (Finset.univ : Finset V) = Finset.univ := by
    ext x
    simp
  rw [hu] at hr
  exact ⟨B, hAB, hB, hr⟩

/-- If S is independent, every subset is independent. -/
theorem indep_subset {A B : Finset V} (hAB : A ⊆ B) (hB : R.indep B) : R.indep A := by
  classical
  have h : ∀ C : Finset V, R.rank (A ∪ C) ≤ R.rank A + C.card := by
    intro C
    induction C using Finset.induction_on with
    | empty => simp
    | @insert e C he ih =>
      have heq : A ∪ insert e C = insert e (A ∪ C) := by ext x; simp [or_left_comm, or_assoc, or_comm]
      rw [heq, Finset.card_insert_of_not_mem he]
      have hs := R.step (A ∪ C) e
      omega
  have hEq : A ∪ (B \ A) = B := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hx | ⟨hx, _⟩)
      · exact hAB hx
      · exact hx
    · intro hx
      by_cases ha : x ∈ A
      · exact Or.inl ha
      · exact Or.inr ⟨hx, ha⟩
  have hh := h (B \ A)
  rw [hEq, Finset.card_sdiff hAB] at hh
  have hc := Finset.card_le_card hAB
  have ha := R.card_le A
  unfold indep at hB ⊢
  omega

/-- Contract any fixed ground subset, including a dependent gate family.
This proves the rank-function axioms of the contraction from those of the
ambient rank function. Coordinates in the contracted set become loops. -/
def contract (G : Finset V) : RankModel V where
  rank J := R.rank (G ∪ J) - R.rank G
  empty := by simp
  card_le := by
    intro J
    classical
    have h : R.rank (G ∪ J) ≤ R.rank G + J.card := by
      induction J using Finset.induction_on with
      | empty => simp
      | @insert e J he ih =>
        have heq : G ∪ insert e J = insert e (G ∪ J) := by ext x; simp [or_left_comm, or_comm, or_assoc]
        rw [heq, Finset.card_insert_of_not_mem he]
        have hs := R.step (G ∪ J) e
        omega
    omega
  mono := by
    intro A B hAB
    have h : G ∪ A ⊆ G ∪ B := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · exact Finset.mem_union.mpr (Or.inl hv)
      · exact Finset.mem_union.mpr (Or.inr (hAB hv))
    have hm := R.mono (G ∪ A) (G ∪ B) h
    omega
  step := by
    intro S e
    have heq : G ∪ insert e S = insert e (G ∪ S) := by ext x; simp [or_left_comm, or_comm, or_assoc]
    rw [heq]
    have hs := R.step (G ∪ S) e
    omega
  diminishing := by
    intro A B e hAB
    have heq (J : Finset V) : G ∪ insert e J = insert e (G ∪ J) := by ext x; simp [or_left_comm, or_comm, or_assoc]
    rw [heq A, heq B]
    have hsub : G ∪ A ⊆ G ∪ B := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · exact Finset.mem_union.mpr (Or.inl hv)
      · exact Finset.mem_union.mpr (Or.inr (hAB hv))
    have hd := R.diminishing (G ∪ A) (G ∪ B) e hsub
    have hA := R.mono G (G ∪ A) Finset.subset_union_left
    have hB := R.mono G (G ∪ B) Finset.subset_union_left
    have hA' := R.mono (G ∪ A) (insert e (G ∪ A)) (Finset.subset_insert _ _)
    have hB' := R.mono (G ∪ B) (insert e (G ∪ B)) (Finset.subset_insert _ _)
    omega

/-- The basis-exchange property follows from the rank interface. -/
theorem basis_exchange (A B : Finset V) (hA : R.basis A) (hB : R.basis B)
    (e : V) (he : e ∈ A) (heB : e ∉ B) :
    ∃ f ∈ B, f ∉ A ∧ R.basis (insert f (A.erase e)) := by
  classical
  let C := A.erase e
  have hCA : C ⊆ A := Finset.erase_subset e A
  have hC := R.indep_subset hCA hA.1
  obtain ⟨D, hCD, hDB, hD, hr⟩ := R.extend_aux C B hC
  have hBU : B ⊆ C ∪ B := Finset.subset_union_right
  have hU : R.rank (C ∪ B) = R.rank Finset.univ := by
    have hl := R.mono B (C ∪ B) hBU
    have hu := R.mono (C ∪ B) Finset.univ (Finset.subset_univ _)
    rw [hB.2] at hl
    omega
  have hDfull : R.rank D = R.rank Finset.univ := hr.trans hU
  have hDcard : D.card = A.card := hD.symm.trans (hDfull.trans (hA.2.symm.trans hA.1))
  have hccard : C.card = A.card - 1 := Finset.card_erase_of_mem he
  have hpos : 0 < A.card := Finset.card_pos.mpr ⟨e, he⟩
  have hlt : C.card < D.card := by omega
  obtain ⟨f, hfD, hfC⟩ := Finset.exists_mem_not_mem_of_card_lt_card hlt
  have hfB : f ∈ B := (Finset.mem_union.mp (hDB hfD)).resolve_left hfC
  have hfA : f ∉ A := by
    intro hfA
    apply hfC
    exact Finset.mem_erase.mpr ⟨fun h => heB (h ▸ hfB), hfA⟩
  have hins : insert f C ⊆ D := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · exact h.symm ▸ hfD
    · exact hCD h
  have hi := R.indep_subset hins hD
  have hcard : (insert f C).card = A.card := by
    rw [Finset.card_insert_of_not_mem hfC, hccard]
    omega
  exact ⟨f, hfB, hfA, hi, hi.trans (hcard.trans (hA.1.symm.trans hA.2))⟩

/-- Residual-radius optimization over bases reduces to the rank of free coordinates. -/
theorem residual_rank (J : Finset V) :
    ∃ B : Finset V, R.basis B ∧ (B \ J).card = R.rank Finset.univ - R.rank J ∧
      ∀ C : Finset V, R.basis C → R.rank Finset.univ - R.rank J ≤ (C \ J).card := by
  classical
  obtain ⟨A, hAJ, hA, hcard⟩ := R.independent_subset J
  obtain ⟨B, hAB, hB⟩ := R.extend_basis A hA
  have bound : ∀ C : Finset V, R.basis C → (C ∩ J).card ≤ R.rank J := by
    intro C hC
    have hi := R.indep_subset (Finset.inter_subset_left : C ∩ J ⊆ C) hC.1
    have hm := R.mono (C ∩ J) J Finset.inter_subset_right
    unfold indep at hi
    omega
  have hAJB : A ⊆ B ∩ J := by
    intro v hv
    exact Finset.mem_inter.mpr ⟨hAB hv, hAJ hv⟩
  have hl := Finset.card_le_card hAJB
  have hb := bound B hB
  have hsplit : ∀ C : Finset V, (C \ J).card + (C ∩ J).card = C.card := by
    intro C
    exact Finset.card_sdiff_add_card_inter C J
  have hbcard : B.card = R.rank Finset.univ := hB.1.symm.trans hB.2
  refine ⟨B, hB, ?_, ?_⟩
  · have hh := hsplit B
    omega
  · intro C hC
    have hc := bound C hC
    have hh := hsplit C
    have hccard : C.card = R.rank Finset.univ := hC.1.symm.trans hC.2
    omega
end RankModel
end Paper04
#print axioms Paper04.RankModel.extend_aux
#print axioms Paper04.RankModel.indep_subset
#print axioms Paper04.RankModel.residual_rank

#print axioms Paper04.RankModel.basis_exchange

#print axioms Paper04.RankModel.contract
