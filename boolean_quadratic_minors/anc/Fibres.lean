import Graph
namespace FlagshipII
-- A required column (outside T) is ordinary exactly when it has one preimage.
variable {R A : Type}
def singletonF (f : R → A) (c : A) : Prop :=
  ∃ i, f i = c ∧ ∀ j, f j = c → j = i

def ordinary (need : A → Prop) (f : R → A) (a : A) := need a ∧ singletonF f a
def erows (need : A → Prop) (f : R → A) (r : R) := ¬ordinary need f (f r)

structure SplitData (R A : Type) (need : A → Prop) where
  single : A → Prop
  excRow : R → Prop
  req : ∀ a, single a → need a
  ex : {r // excRow r} → {a // ¬single a}
  reg : {r // ¬excRow r} → {a // single a}
  hits : ∀ a, need a → ¬ single a → ∃ i j, i ≠ j ∧ (ex i).val = a ∧ (ex j).val = a
  bij : ∀ a, singletonF reg a

variable {need : A → Prop}
noncomputable def joinRows (s : SplitData R A need) (r : R) : A := by
  classical
  exact if h : s.excRow r then (s.ex ⟨r,h⟩).val else (s.reg ⟨r,h⟩).val

theorem join_ex (s : SplitData R A need) (i : {r // s.excRow r}) :
    joinRows s i.val = (s.ex i).val := by simp [joinRows,i.property]
theorem join_reg (s : SplitData R A need) (i : {r // ¬s.excRow r}) :
    joinRows s i.val = (s.reg i).val := by simp [joinRows,i.property]

theorem join_single (s : SplitData R A need) (a : A) :
    ordinary need (joinRows s) a ↔ s.single a := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    obtain ⟨i,j,hne,hi,hj⟩ := s.hits _ h.1 hn
    obtain ⟨_,_,uniq⟩ := h.2
    exact hne (Subtype.ext ((uniq _ ((join_ex s i).trans hi)).trans
      (uniq _ ((join_ex s j).trans hj)).symm))
  · intro ha
    obtain ⟨i,hi,hu⟩ := s.bij ⟨a,ha⟩
    refine ⟨s.req a ha, i.val, (join_reg s i).trans (congrArg Subtype.val hi), ?_⟩
    intro j hj
    by_cases he : s.excRow j
    · have ne := (s.ex ⟨j,he⟩).property
      have eq := (join_ex s ⟨j,he⟩).symm.trans hj
      exact False.elim (ne (eq.symm ▸ ha))
    · exact congrArg Subtype.val (hu ⟨j,he⟩ (Subtype.ext ((join_reg s ⟨j,he⟩).symm.trans hj)))

theorem join_mask (s : SplitData R A need) (r : R) :
    erows need (joinRows s) r ↔ s.excRow r := by
  unfold erows
  rw [join_single]
  by_cases h : s.excRow r
  · rw [show joinRows s r = _ from join_ex s ⟨r,h⟩]
    exact iff_of_true (s.ex ⟨r,h⟩).property h
  · rw [show joinRows s r = _ from join_reg s ⟨r,h⟩]
    exact iff_of_false (fun k => k (s.reg ⟨r,h⟩).property) h

theorem join_covers (s : SplitData R A need) (a : A) (ha : need a) :
    ∃ r, joinRows s r = a := by
  by_cases h : s.single a
  · obtain ⟨r,hr,_⟩ := ((join_single s a).mpr h).2
    exact ⟨r,hr⟩
  · obtain ⟨i,_,_,hi,_⟩ := s.hits a ha h
    exact ⟨i.val,(join_ex s i).trans hi⟩

def splitRows (f : R → A) (cov : ∀ a, need a → ∃ i, f i = a) : SplitData R A need where
  single := ordinary need f
  excRow := erows need f
  req := fun _ h => h.1
  ex := fun i => ⟨f i.val, i.property⟩
  reg := fun i => ⟨f i.val, Classical.byContradiction i.property⟩
  hits := by
    intro a ha hn
    obtain ⟨i,hi⟩ := cov a ha
    have aux : ∃ j, f j = a ∧ j ≠ i := by
      apply Classical.byContradiction
      intro no
      exact hn ⟨ha,i,hi,fun j hj => Classical.byContradiction (fun ne => no ⟨j,hj,ne⟩)⟩
    obtain ⟨j,hj,ne⟩ := aux
    exact ⟨⟨j,by unfold erows; rwa [hj]⟩,⟨i,by unfold erows; rwa [hi]⟩,
      fun eq => ne (congrArg Subtype.val eq),hj,hi⟩
  bij := by
    intro a
    obtain ⟨i,hi,hu⟩ := a.property.2
    exact ⟨⟨i,by unfold erows; rw [hi]; exact fun k => k a.property⟩,
      Subtype.ext hi,fun j hj => Subtype.ext (hu j.val (congrArg Subtype.val hj))⟩

theorem join_split (f : R → A) (cov : ∀ a, need a → ∃ i, f i = a) :
    joinRows (splitRows f cov) = f := by
  funext r
  unfold joinRows
  split <;> rfl
theorem join_inj (s t : SplitData R A need) (h : joinRows s = joinRows t) : s = t := by
  have hs : s.single = t.single := by
    funext a
    apply propext
    rw [← join_single, ← join_single t, h]
  have he : s.excRow = t.excRow := by
    funext r
    apply propext
    rw [← join_mask, ← join_mask t, h]
  cases s with
  | mk a b c d e f g =>
    cases t with
    | mk aa bb cc dd ee ff gg =>
      change a = aa at hs
      change b = bb at he
      subst aa bb
      have hd : d = dd := by
        funext i
        apply Subtype.ext
        exact (join_ex ⟨a,b,c,d,e,f,g⟩ i).symm.trans
          ((congrFun h i.val).trans (join_ex ⟨a,b,cc,dd,ee,ff,gg⟩ i))
      have hg : e = ee := by
        funext i
        apply Subtype.ext
        exact (join_reg ⟨a,b,c,d,e,f,g⟩ i).symm.trans
          ((congrFun h i.val).trans (join_reg ⟨a,b,cc,dd,ee,ff,gg⟩ i))
      subst dd ee
      rfl

theorem split_join (s : SplitData R A need) :
    splitRows (joinRows s) (join_covers s) = s :=
  join_inj _ _ (join_split _ _)
end FlagshipII
