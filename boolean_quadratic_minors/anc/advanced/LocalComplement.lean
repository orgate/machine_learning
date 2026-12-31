import Core
namespace BooleanMinors
open Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
abbrev LCGraph (V : Type) := V → V → F
abbrev LCPoly (V : Type) := (V → F) → F
def lcSimple (A : LCGraph V) := (∀ i, A i i = 0) ∧ ∀ i k, A i k = A k i
def lc (A : LCGraph V) (j : V) : LCGraph V := fun i k =>
  A i k + A i j * (A j k + if k = i then 1 else 0)
def lcRow (A : LCGraph V) (i : V) (x : V → F) := ∑ k, A i k * x k
def lcPhi (A : LCGraph V) (j : V) (x : V → F) : V → F :=
  fun k => x k + if k = j then 1 + lcRow A j x else 0
def lcGen (A : LCGraph V) (i : V) : LCPoly V := fun x => x i * lcRow A i x
variable (A : LCGraph V) (j : V)
omit [Fintype V] in
theorem lc_simple (h : lcSimple A) : lcSimple (lc A j) := by
  constructor
  · intro i
    simp only [lc,h.1 i,h.2 j i,if_true,zero_add]
    exact (show ∀ a : F, a * (a+1) = 0 by decide) _
  · intro i k
    by_cases e : k = i
    · subst k; rfl
    simp only [lc,if_neg e,if_neg (Ne.symm e),add_zero]
    rw [h.2 i k,h.2 j k,h.2 j i,mul_comm (A i j)]
theorem lc_row_phi (i : V) (x : V → F) :
    lcRow A i (lcPhi A j x) = lcRow A i x + A i j * (1 + lcRow A j x) := by
  simp [lcRow,lcPhi,mul_add,sum_add_distrib]
theorem lc_involution (h : lcSimple A) : Function.Involutive (lcPhi A j) := by
  intro x
  funext i
  change lcPhi A j x i + (if i = j then 1 + lcRow A j (lcPhi A j x) else 0) = x i
  rw [lc_row_phi,h.1,zero_mul,add_zero]
  exact (show ∀ a b : F, a+b+b=a by decide) _ _
theorem lc_gen_pull (h : lcSimple A) (i : V) (x : V → F) :
    lcGen (lc A j) i (lcPhi A j x) = lcGen A i x := by
  have row (y : V → F) : lcRow (lc A j) i y =
      lcRow A i y + A i j * (lcRow A j y + y i) := by
    simp only [lcRow,lc,add_mul,sum_add_distrib,mul_assoc,← mul_sum]
    simp
  unfold lcGen
  rw [row,lc_row_phi,lc_row_phi,h.1,zero_mul,add_zero]
  by_cases e : i = j
  · subst i
    simp only [lcPhi,if_true,h.1,zero_mul,add_zero]
    exact (show ∀ a b : F, (a+(1+b))*b=a*b by decide) _ _
  · simp only [lcPhi,if_neg e,add_zero]
    exact (show ∀ a b c d : F, a*(b+c*(1+d)+c*(d+a))=a*b by decide) _ _ _ _

def lcDeg (V : Type) (d : ℕ) : Submodule F (LCPoly V) :=
  Submodule.span F {p | ∃ t : Finset V, t.card ≤ d ∧ p = mono t}
omit [Fintype V] [DecidableEq V] in
theorem lc_mono_mem (d : ℕ) (t : Finset V) (ht : t.card ≤ d) :
    mono t ∈ lcDeg V d := Submodule.subset_span ⟨t,ht,rfl⟩
omit [Fintype V] in
theorem lc_mul_var (d : ℕ) (t : Finset V) (ht : t.card < d) (i : V) :
    (fun x => mono t x * x i) ∈ lcDeg V d := by
  have e : (fun x => mono t x * x i) = mono (insert i t) := by
    funext x
    by_cases hi : i ∈ t
    · rw [insert_eq_of_mem hi]
      unfold mono
      rw [← prod_erase_mul t x hi]
      exact (show ∀ a b : F, a*b*b=a*b by decide) _ _
    · simp [mono,prod_insert hi,mul_comm]
  rw [e]
  exact lc_mono_mem _ _ (le_trans (card_insert_le _ _) ht)
theorem lc_mono_pull (d : ℕ) (s : Finset V) (hs : s.card ≤ d) :
    (fun x => mono s (lcPhi A j x)) ∈ lcDeg V d := by
  have fix (t : Finset V) (ht : j ∉ t) (x : V → F) :
      mono t (lcPhi A j x) = mono t x := by
    apply prod_congr rfl
    intro i hi
    simp [lcPhi,show i ≠ j from fun h => ht (h ▸ hi)]
  by_cases hj : j ∈ s
  · let t := s.erase j
    have ht : t.card < d := lt_of_lt_of_le (card_erase_lt_of_mem hj) hs
    have e : (fun x => mono s (lcPhi A j x)) =
        (fun x => mono t x * x j) + mono t +
        ∑ i, A j i • (fun x => mono t x * x i) := by
      funext x
      have k : mono s (lcPhi A j x) = mono t x * lcPhi A j x j := by
        rw [← fix t (by simp [t]) x]
        exact (prod_erase_mul s (lcPhi A j x) hj).symm
      rw [k]
      simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,lcPhi,if_true,
        lcRow,mul_add,mul_one,mul_sum,← add_assoc]
      congr 1
      apply sum_congr rfl
      intros
      ring
    rw [e]
    exact (lcDeg V d).add_mem ((lcDeg V d).add_mem (lc_mul_var d t ht j)
      (lc_mono_mem d t ht.le)) ((lcDeg V d).sum_mem fun i _ =>
        (lcDeg V d).smul_mem _ (lc_mul_var d t ht i))
  · rw [show (fun x => mono s (lcPhi A j x)) = mono s from funext (fix s hj)]
    exact lc_mono_mem d s hs

def lcPull : LCPoly V →ₗ[F] LCPoly V where
  toFun p x := p (lcPhi A j x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lc_twice (h : lcSimple A) (p : LCPoly V) :
    lcPull A j (lcPull A j p) = p := funext fun x => congrArg p (lc_involution A j h x)
theorem lc_degree (d : ℕ) (p : LCPoly V) (hp : p ∈ lcDeg V d) :
    lcPull A j p ∈ lcDeg V d := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨s,hs,rfl⟩ := hp
    exact lc_mono_pull A j d s hs
  | zero => rw [map_zero]; exact (lcDeg V d).zero_mem
  | add _ _ _ _ a b => rw [map_add]; exact (lcDeg V d).add_mem a b
  | smul c _ _ a => rw [map_smul]; exact (lcDeg V d).smul_mem c a

def lcW (B : LCGraph V) : Submodule F (LCPoly V) :=
  Submodule.span F {p | ∃ i m, m ∈ lcDeg V 2 ∧ p = m * lcGen B i}
def lcVan (B : LCGraph V) : Submodule F (LCPoly V) where
  carrier := {p | ∀ x, (∀ i, lcGen B i x = 0) → p x = 0}
  zero_mem' _ _ := rfl
  add_mem' := by intro p q a b x hx; simp [a x hx,b x hx]
  smul_mem' := by intro c p a x hx; simp [a x hx]
def lcId (B : LCGraph V) : Submodule F (LCPoly V) := lcDeg V 3 ⊓ lcVan B
def lcStatic (B : LCGraph V) : Submodule F (LCPoly V) := lcDeg V 3 ⊓ lcW B
omit [DecidableEq V] in
theorem lc_sound (B : LCGraph V) : lcStatic B ≤ lcId B := by
  refine inf_le_inf_left _ (Submodule.span_le.mpr ?_)
  rintro p ⟨i,m,_,rfl⟩ x hx
  simp [hx i]
theorem lc_transport (B C : LCGraph V)
    (e : ∀ i x, lcGen B i (lcPhi A j x) = lcGen C i x)
    (p : LCPoly V) (hp : p ∈ lcW B) : lcPull A j p ∈ lcW C := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i,m,hm,rfl⟩ := hp
    refine Submodule.subset_span ⟨i,lcPull A j m,lc_degree A j 2 m hm,?_⟩
    funext x
    exact congrArg (fun z => m (lcPhi A j x) * z) (e i x)
  | zero => rw [map_zero]; exact (lcW C).zero_mem
  | add _ _ _ _ a b => rw [map_add]; exact (lcW C).add_mem a b
  | smul c _ _ a => rw [map_smul]; exact (lcW C).smul_mem c a
theorem lc_reverse (h : lcSimple A) (i : V) (x : V → F) :
    lcGen A i (lcPhi A j x) = lcGen (lc A j) i x := by
  rw [← lc_gen_pull A j h i (lcPhi A j x),lc_involution A j h x]
theorem lc_W_iff (h : lcSimple A) (p : LCPoly V) :
    lcPull A j p ∈ lcW A ↔ p ∈ lcW (lc A j) := by
  refine ⟨fun hp => ?_,lc_transport A j _ _ (lc_gen_pull A j h) p⟩
  have r := lc_transport A j _ _ (lc_reverse A j h) _ hp
  rwa [lc_twice A j h] at r
theorem lc_static_iff (h : lcSimple A) (p : LCPoly V) :
    lcPull A j p ∈ lcStatic A ↔ p ∈ lcStatic (lc A j) := by
  refine ⟨fun hp => ⟨?_,(lc_W_iff A j h p).mp hp.2⟩,
    fun hp => ⟨lc_degree A j 3 p hp.1,(lc_W_iff A j h p).mpr hp.2⟩⟩
  have r := lc_degree A j 3 _ hp.1
  rwa [lc_twice A j h] at r
theorem lc_id_iff (h : lcSimple A) (p : LCPoly V) :
    lcPull A j p ∈ lcId A ↔ p ∈ lcId (lc A j) := by
  constructor
  · intro hp
    refine ⟨?_,?_⟩
    · have r := lc_degree A j 3 _ hp.1
      rwa [lc_twice A j h] at r
    · intro x hx
      have z : p (lcPhi A j (lcPhi A j x)) = 0 :=
        hp.2 (lcPhi A j x) (fun i => (lc_reverse A j h i x).trans (hx i))
      rwa [lc_involution A j h x] at z
  · intro hp
    exact ⟨lc_degree A j 3 p hp.1, fun x hx =>
      hp.2 (lcPhi A j x) (fun i => (lc_gen_pull A j h i x).trans (hx i))⟩

def lcOnId (h : lcSimple A) : lcId (lc A j) ≃ₗ[F] lcId A where
  toFun p := ⟨lcPull A j p.val,(lc_id_iff A j h _).mpr p.property⟩
  invFun p := ⟨lcPull A j p.val,(lc_id_iff A j h _).mp (by
    rw [lc_twice A j h]; exact p.property)⟩
  left_inv p := Subtype.ext (lc_twice A j h p.val)
  right_inv p := Subtype.ext (lc_twice A j h p.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def lcDen (B : LCGraph V) := (lcStatic B).comap (lcId B).subtype
theorem lc_den_map (h : lcSimple A) :
    (lcDen (lc A j)).map (lcOnId A j h).toLinearMap = lcDen A := by
  ext p
  obtain ⟨r,rfl⟩ := (lcOnId A j h).surjective p
  constructor
  · rintro ⟨s,hs,he⟩
    have eq : s = r := (lcOnId A j h).injective he
    subst s
    exact (lc_static_iff A j h r.val).mpr hs
  · intro hr
    exact ⟨r,(lc_static_iff A j h r.val).mp hr,rfl⟩
def lcQuotient (h : lcSimple A) :
    (lcId (lc A j) ⧸ lcDen (lc A j)) ≃ₗ[F] (lcId A ⧸ lcDen A) :=
  Submodule.Quotient.equiv _ _ (lcOnId A j h) (lc_den_map A j h)
theorem lc_gap (h : lcSimple A) :
    Module.finrank F (lcId (lc A j) ⧸ lcDen (lc A j)) =
      Module.finrank F (lcId A ⧸ lcDen A) :=
  (lcQuotient A j h).finrank_eq
theorem lc_complete (h : lcSimple A) :
    lcStatic (lc A j) = lcId (lc A j) ↔ lcStatic A = lcId A := by
  constructor
  · intro e
    refine le_antisymm (lc_sound _) ?_
    intro p hp
    have z := (lc_id_iff A j h (lcPull A j p)).mp (by rwa [lc_twice A j h])
    rw [← e] at z
    have r := (lc_static_iff A j h _).mpr z
    rwa [lc_twice A j h] at r
  · intro e
    refine le_antisymm (lc_sound _) ?_
    intro p hp
    apply (lc_static_iff A j h _).mp
    rw [e]
    exact (lc_id_iff A j h _).mpr hp

def lcSequence (B : LCGraph V) (js : List V) := js.foldl lc B
theorem lc_orbit (h : lcSimple A) (js : List V) :
    lcSimple (lcSequence A js) ∧
    Nonempty ((lcId (lcSequence A js) ⧸ lcDen (lcSequence A js)) ≃ₗ[F]
      (lcId A ⧸ lcDen A)) ∧
    (lcStatic (lcSequence A js) = lcId (lcSequence A js) ↔ lcStatic A = lcId A) ∧
    Module.finrank F (lcId (lcSequence A js) ⧸ lcDen (lcSequence A js)) =
      Module.finrank F (lcId A ⧸ lcDen A) := by
  induction js generalizing A with
  | nil => exact ⟨h,⟨LinearEquiv.refl F _⟩,Iff.rfl,rfl⟩
  | cons i js ih =>
    obtain ⟨g,⟨e⟩,s,d⟩ := ih (lc A i) (lc_simple A i h)
    exact ⟨g,⟨e.trans (lcQuotient A i h)⟩,s.trans (lc_complete A i h),d.trans (lc_gap A i h)⟩
end
end BooleanMinors
