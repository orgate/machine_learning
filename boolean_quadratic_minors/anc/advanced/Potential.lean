import Core
open Module LinearMap Finset
namespace BooleanMinors
noncomputable section
variable {V E C : Type}
def gradient (u v : E → V) : (V → F) →ₗ[F] (E → F) where
  toFun p e := p (u e) - p (v e)
  map_add' := by intros; ext; simp; ring
  map_smul' := by intros; ext; simp [mul_sub]
def componentPull (c : V → C) : (C → F) →ₗ[F] (V → F) where
  toFun p i := p (c i)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
def linked (u v : E → V) (i j : V) := Relation.EqvGen (fun a b => ∃ e, u e = a ∧ v e = b) i j
theorem gradient_rank [Fintype V] [Fintype C] (u v : E → V) (c : V → C)
    (onto : Function.Surjective c) (hc : ∀ i j, c i = c j ↔ linked u v i j) :
    finrank F (LinearMap.range (gradient u v)) + Fintype.card C = Fintype.card V := by
  have inj : Function.Injective (componentPull c) := by
    intro p q h
    funext a
    obtain ⟨i,rfl⟩ := onto a
    exact congrFun h i
  have ker : LinearMap.ker (gradient u v) = LinearMap.range (componentPull c) := by
    ext p
    constructor
    · intro h
      have same (i j) (a : linked u v i j) : p i = p j := by
        induction a with
        | rel i j he =>
          obtain ⟨e,rfl,rfl⟩ := he
          exact sub_eq_zero.mp (congrFun (mem_ker.mp h) e)
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih jh => exact ih.trans jh
      choose g hg using onto
      exact ⟨fun a => p (g a),funext fun i => same _ _ ((hc _ _).mp (hg _))⟩
    · rintro ⟨q,rfl⟩
      apply mem_ker.mpr
      funext e
      change q (c (u e)) - q (c (v e)) = 0
      rw [(hc _ _).mpr (.rel _ _ ⟨e,rfl,rfl⟩),sub_self]
  have r := (gradient u v).finrank_range_add_finrank_ker
  rwa [ker,finrank_range_of_inj inj,finrank_pi,finrank_pi] at r
variable [DecidableEq V] [Fintype E]
def SimpleEnds (u v : E → V) : Prop :=
  (∀ e, u e ≠ v e) ∧ ∀ e f, (u e = u f ∧ v e = v f) ∨ (u e = v f ∧ v e = u f) → e = f
def edges (u v : E → V) (s : Finset V) := univ.filter fun e => u e ∈ s ∧ v e ∈ s
def touches (u v : E → V) (b : V) (e : E) := u e = b ∨ v e = b
def other (u v : E → V) (b : V) (e : E) := if u e = b then v e else u e
def Sol (u v : E → V) (w : E → F) (s : Finset V) :=
  ∃ p, ∀ e ∈ edges u v s, gradient u v p e = w e
omit [Fintype E] in
theorem partner (u v : E → V) (g : SimpleEnds u v) (b : V) {e : E} (h : touches u v b e) :
    other u v b e ≠ b ∧ ((u e = b ∧ v e = other u v b e) ∨
      (u e = other u v b e ∧ v e = b)) := by
  have a := g.1 e
  rcases h with rfl|rfl <;> simp [other,a,Ne.symm a]
omit [Fintype E] [DecidableEq V] in
theorem grad_add (u v : E → V) (p : V → F) (e : E) :
    gradient u v p e = p (u e) + p (v e) := by simp [gradient,sub_eq_add_neg,neg_same]
omit [Fintype E] in
theorem at_b (u v : E → V) (g : SimpleEnds u v) (b : V) (p : V → F) {e : E}
    (he : touches u v b e) : gradient u v p e = p b + p (other u v b e) := by
  rw [grad_add]
  rcases (partner u v g b he).2 with ⟨a,c⟩|⟨a,c⟩ <;> rw [a,c]; exact add_comm _ _
def gate (c a b : F) : F := if a = c ∨ b = c then c else a
theorem gate_laws : ∀ c a b : F, gate c a a = a ∧ gate c a c = c ∧ gate c c b = c := by decide
theorem combine (u v : E → V) (g : SimpleEnds u v) (s : Finset V) (b : V)
    (r : E → F) (off : ∀ e ∈ edges u v s, ¬ touches u v b e → r e = 0)
    (i j : V) (di : i ≠ b) (dj : j ≠ b) (ne : i ≠ j) (c : F)
    (P : V → F) (Q : V → F) (pb : P b = 0) (qb : Q b = 0)
    (pj : P j = c) (qi : Q i = c)
    (hp : ∀ e ∈ edges u v (s.erase i), gradient u v P e = r e)
    (hq : ∀ e ∈ edges u v (s.erase j), gradient u v Q e = r e) :
    Sol u v r s := by
  let a := fun t => gate c (P t) (Q t)
  refine ⟨a,?_⟩
  intro e he
  have sp (k) (hk : ¬ touches u v k e) : e ∈ edges u v (s.erase k) := by
    simp [edges,touches] at he hk ⊢
    exact ⟨⟨hk.1,he.1⟩,hk.2,he.2⟩
  have left (h : ¬ touches u v i e) := hp e (sp i h)
  have right (h : ¬ touches u v j e) := hq e (sp j h)
  by_cases t : touches u v b e
  · let k := other u v b e
    have ep (x) (dx : x ≠ b) (nx : k ≠ x) : ¬ touches u v x e := by
      rcases (partner u v g b t).2 with ⟨d,f⟩|⟨d,f⟩ <;>
        simp only [touches,d,f] <;> exact not_or.mpr (by first | exact ⟨Ne.symm dx,nx⟩ | exact ⟨nx,Ne.symm dx⟩)
    have l (h : k ≠ i) : P k = r e := by simpa [at_b u v g b P t,pb,k] using left (ep _ di h)
    have d (h : k ≠ j) : Q k = r e := by simpa [at_b u v g b Q t,qb,k] using right (ep _ dj h)
    rw [at_b u v g b a t,show a b = 0 by simp [a,pb,qb,(gate_laws c 0 0).1],zero_add]
    change gate c (P k) (Q k) = _
    by_cases h : k = i
    · rw [← d (h ▸ ne : k ≠ j),h,qi,(gate_laws _ _ 0).2.1]
    by_cases m : k = j
    · rw [← l h,m,pj,(gate_laws _ 0 _).2.2]
    rw [l h,d m,(gate_laws c _ 0).1]
  · rw [off e he t]
    change a (u e) - a (v e) = 0
    apply sub_eq_zero.mpr
    have l (h : ¬ touches u v i e) : P (u e) = P (v e) := sub_eq_zero.mp ((left h).trans (off e he t))
    have d (h : ¬ touches u v j e) : Q (u e) = Q (v e) := sub_eq_zero.mp ((right h).trans (off e he t))
    by_cases hi : touches u v i e <;> by_cases hj : touches u v j e
    · rcases hi with hi|hi <;> rcases hj with hj|hj
      · exact False.elim (ne (hi.symm.trans hj))
      · simp [a,hi,hj,pj,qi,gate]
      · simp [a,hi,hj,pj,qi,gate]
      · exact False.elim (ne (hi.symm.trans hj))
    · unfold a
      rw [d hj]
      rcases hi with hi|hi
      · rw [← d hj,hi,qi]; simp [gate]
      · rw [hi,qi]; simp [gate]
    · unfold a
      rw [l hi]
      rcases hj with hj|hj
      · rw [← l hi,hj,pj]; simp [gate]
      · rw [hj,pj]; simp [gate]
    · simp [a,l hi,d hj]
end
end BooleanMinors
