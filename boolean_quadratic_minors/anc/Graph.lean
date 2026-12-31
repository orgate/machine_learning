import Cover
namespace FlagshipII
-- Undirected walks built by appending one edge. Each records its weight parity.
variable {V : Type} (E : V → V → Prop) (w : V → V → Bool)
inductive Walk : V → V → Bool → Prop where
  | empty (u : V) : Walk u u false
  | step {r u v : V} {s : Bool} : Walk r u s → E u v → Walk r v (s ^^ w u v)

theorem walk_join {r u v : V} {s t : Bool} (a : Walk E w r u s) (b : Walk E w u v t) :
    Walk E w r v (s ^^ t) := by
  induction b with
  | empty => simpa using a
  | step _ e ih => rw [← Bool.xor_assoc]; exact Walk.step ih e

theorem walk_rev (sym : ∀ u v, E u v → E v u) (sw : ∀ u v, E u v → w u v = w v u)
    {r u : V} {s : Bool} (a : Walk E w r u s) : Walk E w u r s := by
  induction a with
  | empty => exact Walk.empty _
  | @step u v s _ e ih =>
    have b := Walk.step (Walk.empty (E:=E) (w:=w) v) (sym u v e)
    have h := walk_join E w b ih
    rw [sw u v e,Bool.xor_comm]
    simpa using h

theorem walk_cut (sym : ∀ u v, E u v → E v u) (sw : ∀ u v, E u v → w u v = w v u)
    (closed : ∀ u s, Walk E w u u s → s = false) :
    ∃ p : V → Bool, ∀ u v, E u v → w u v = (p u ^^ p v) := by
  classical
  let roots := fun u r => ∃ s, Walk E w r u s
  have ex (u : V) : ∃ r, roots u r := ⟨u,false,Walk.empty u⟩
  let root := fun u => Classical.choose (ex u)
  have has (u : V) : ∃ s, Walk E w (root u) u s := Classical.choose_spec (ex u)
  let p := fun u => Classical.choose (has u)
  have hp (u : V) : Walk E w (root u) u (p u) := Classical.choose_spec (has u)
  refine ⟨p, ?_⟩
  intro u v e
  have he : roots u = roots v := by
    funext r
    apply propext
    constructor
    · rintro ⟨s,h⟩
      exact ⟨_, Walk.step h e⟩
    · rintro ⟨s,h⟩
      exact ⟨_, Walk.step h (sym u v e)⟩
  have hr : root u = root v := by
    exact congrArg (fun q : {q : V → Prop // ∃ r, q r} => Classical.choose q.property)
      (show (⟨roots u, ex u⟩ : {q : V → Prop // ∃ r, q r}) = ⟨roots v, ex v⟩ from Subtype.ext he)
  have a := Walk.step (hp u) e
  rw [hr] at a
  have z := closed _ _ (walk_join E w a (walk_rev E w sym sw (hp v)))
  cases hu : p u <;> cases hv : p v <;> cases hw : w u v <;> simp_all only [Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true,Bool.true_eq_false,not_false_eq_true]

-- Pointwise Boolean identities for static lifts. Variables A,B are endpoints of f.
theorem lift_shared (i a y : Bool) :
    ((!a) && i && y) = ((!a) && y && (i ^^ a)) := by
  cases i <;> cases a <;> cases y <;> decide

theorem lift_incident (i a b y z : Bool) :
    (z && (!a) && i && y) =
    ((z && (!a) && y && (i ^^ b)) ^^ ((!a) && y && z && (a ^^ b))) := by
  cases i <;> cases a <;> cases b <;> cases y <;> cases z <;> decide

theorem cancel_pair (a b y z : Bool) :
    ((a && y && z) ^^ (b && z && y)) =
    ((a && y && z && (!b)) ^^ (b && z && y && (!a))) := by
  cases a <;> cases b <;> cases y <;> cases z <;> decide
end FlagshipII
