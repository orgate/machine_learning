import MatrixModel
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

namespace BooleanMinors
noncomputable section
open scoped Classical
open Finset FlagshipII Matrix
variable {R A : Type}
abbrev Kept (need : A → Prop) := {S : A → Prop // ∀ a, S a → need a}
abbrev Heavy {need : A → Prop} (S : Kept need) (K : R → Prop) :=
  {h : Subtype K → {a // ¬S.val a} // ∀ a, need a → ¬ S.val a →
    ∃ i j, i ≠ j ∧ (h i).val = a ∧ (h j).val = a}
abbrev Parts (R : Type) (need : A → Prop) :=
  Σ S : Kept need, Σ K : R → Prop, Heavy S K × ({i // ¬ K i} ≃ Subtype S.val)
abbrev Cov (R : Type) (need : A → Prop) := {f : R → A // ∀ a, need a → ∃ i, f i = a}
variable {need : A → Prop}
def partsData (p : Parts R need) : SplitData R A need where
  single := p.1.val
  excRow := p.2.1
  req := p.1.property
  ex := p.2.2.1.val
  reg := p.2.2.2
  hits := p.2.2.1.property
  bij a := ⟨p.2.2.2.symm a,Equiv.apply_symm_apply _ _,fun _ h =>
    p.2.2.2.injective (h.trans (Equiv.apply_symm_apply _ _).symm)⟩
def dataParts (s : SplitData R A need) : Parts R need :=
  ⟨⟨s.single,s.req⟩,s.excRow,⟨s.ex,s.hits⟩,Equiv.ofBijective s.reg (by
    constructor
    · intro i j eq
      obtain ⟨k,_,h⟩ := s.bij (s.reg j)
      exact (h i eq).trans (h j rfl).symm
    · intro a
      obtain ⟨i,h,_⟩ := s.bij a
      exact ⟨i,h⟩)⟩
def partitionEquiv (R : Type) (need : A → Prop) : Parts R need ≃ Cov R need where
  toFun p := ⟨joinRows (partsData p),join_covers _⟩
  invFun f := dataParts (splitRows f.val f.property)
  left_inv p := by
    change dataParts (splitRows (joinRows (partsData p)) _) = _
    rw [split_join]
    rcases p with ⟨S,K,h,e⟩
    have eq : Equiv.ofBijective e (show Function.Bijective e from e.bijective) = e := Equiv.ext (fun _ => rfl)
    exact congrArg (fun f : {i // ¬K i} ≃ Subtype S.val => (⟨S,K,h,f⟩ : Parts R need)) eq
  right_inv f := Subtype.ext (join_split f.val f.property)
variable [Fintype R] [Fintype A] [DecidableEq R] [DecidableEq A]
def coefficient (b : R → A → F) (S : Kept need) (K : R → Prop) : F :=
  ∑ h : Heavy S K, ∏ i, b i.val (h.val i).val
def bijSum (b : R → A → F) (S : Kept need) (K : R → Prop) : F :=
  ∑ e : {i // ¬K i} ≃ Subtype S.val, ∏ i, b i.val (e i).val
set_option synthInstance.maxSize 4096 in
theorem split_sum (b : R → A → F) (need : A → Prop) :
    ∑ f : Cov R need, ∏ i, b i (f.val i) =
      ∑ S : Kept need, ∑ K : R → Prop, coefficient b S K * bijSum b S K := by
  letI ff (S : Kept need) (K : R → Prop) : Fintype (Heavy S K × ({i // ¬ K i} ≃ Subtype S.val)) := inferInstance
  letI gg (S : Kept need) : Fintype (Σ K : R → Prop, Heavy S K × ({i // ¬ K i} ≃ Subtype S.val)) := inferInstance
  letI : Fintype (Parts R need) := inferInstance
  rw [← Equiv.sum_comp (partitionEquiv R need) (fun f => ∏ i, b i (f.val i))]
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro S _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro K _
  rw [Fintype.sum_prod_type]
  unfold coefficient bijSum
  rw [sum_mul]
  apply sum_congr rfl
  intro h _
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  let s := partsData (need:=need) (R:=R) ⟨S,K,h,e⟩
  change (∏ i, b i (joinRows s i)) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype K]
  congr 1
  · apply prod_congr rfl
    intro i _
    rw [join_ex s i]; rfl
  · apply prod_congr rfl
    intro i _
    rw [join_reg s i]; rfl
theorem as_det (b : R → A → F) (S : Kept need) (K : R → Prop)
    (e : {i // ¬K i} ≃ Subtype S.val) :
    bijSum b S K = (Matrix.of fun i j : {i // ¬ K i} => b i.val (e j).val).det := by
  rw [permanent]
  let t : Equiv.Perm {i // ¬ K i} ≃ ({i // ¬K i} ≃ Subtype S.val) :=
    ⟨fun σ => σ.symm.trans e,fun f => e.trans f.symm,
     by intro σ; ext; simp,by intro f; ext; simp⟩
  symm
  unfold bijSum
  refine Fintype.sum_equiv t _ _ ?_
  intro σ
  refine Fintype.prod_equiv σ _ _ ?_
  intro i
  simp [t]
end
end BooleanMinors
