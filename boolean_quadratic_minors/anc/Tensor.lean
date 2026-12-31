import Bridge
namespace FlagshipII
abbrev Four := Fin 4
abbrev Factor := Four → Bool
abbrev Tensor := List Four → Bool

def parity4 (a : Factor) : Bool := (a 0 ^^ a 1) ^^ (a 2 ^^ a 3)
def obs (i : Four) : Bool :=
  let c := sharpCases[i.val]!
  dot (c.2.2[0]?.getD 0) c.2.1 4
def entry (i j s : Four) : Bool := bit ((sharpCases[s.val]!).2.2[i.val]?.getD 0) j.val
theorem entry_even : ∀ i j : Four, parity4 (entry i j) = false := by decide +kernel
theorem obs_odd : parity4 obs = true := by decide +kernel
theorem const_even (b : Bool) : parity4 (fun _ => b) = false := by cases b <;> rfl

def total : Nat → Tensor → Bool
  | 0, f => f []
  | n+1, f => parity4 (fun i => total n (fun is => f (i :: is)))
def pureTensor : List Factor → Tensor
  | [], _ => true
  | _::_, [] => false
  | a::as, i::is => a i && pureTensor as is

theorem parity_add (a b : Factor) :
    parity4 (fun i => a i ^^ b i) = (parity4 a ^^ parity4 b) := by
  unfold parity4
  simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

theorem total_add (n : Nat) (f g : Tensor) :
    total n (fun x => f x ^^ g x) = (total n f ^^ total n g) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [total, ih, parity_add]

theorem total_zero (n : Nat) : total n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n h => simp only [total, h, const_even]

theorem total_scale (b : Bool) (n : Nat) (f : Tensor) :
    total n (fun x => b && f x) = (b && total n f) := by
  cases b <;> simp [total_zero]

theorem total_pure (l : List Factor) :
    total l.length (pureTensor l) = l.all parity4 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.length_cons, total, pureTensor, total_scale, ih, List.all_cons]
    cases l.all parity4 <;> simp [const_even]

-- A local factor of order zero or one must have even parity.
-- Higher-order factors can be arbitrary functions of their selector.
inductive Costs : List Factor → Nat → Prop where
  | nil : Costs [] 0
  | cons {a : Factor} {as : List Factor} {k m : Nat}
      (ha : k ≤ 1 → parity4 a = false) (hs : Costs as m) : Costs (a::as) (k+m)

theorem cost_bound {l : List Factor} {m : Nat} (h : Costs l m)
    (ho : l.all parity4 = true) : 2*l.length ≤ m := by
  induction h with
  | nil => simp
  | @cons a as k m ha _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ho
    have hk : ¬ k ≤ 1 := fun h => Bool.false_ne_true ((ha h).symm.trans ho.1)
    have hs := ih ho.2
    simp only [List.length_cons]
    omega

inductive Low (d : Nat) : Tensor → Prop where
  | zero : Low d (fun _ => false)
  | term {l : List Factor} {m : Nat} (len : l.length = d)
      (h : Costs l m) (small : m < 2*d) : Low d (pureTensor l)
  | add {f g : Tensor} : Low d f → Low d g → Low d (fun x => f x ^^ g x)

theorem low_even {d : Nat} {f : Tensor} (h : Low d f) : total d f = false := by
  induction h with
  | zero => exact total_zero _
  | term len hc small =>
    rw [← len, total_pure]
    apply Bool.eq_false_iff.mpr
    intro ho
    have := cost_bound hc ho
    omega
  | add _ _ hf hg => rw [total_add,hf,hg]; rfl

theorem total_congr (n : Nat) (f g : Tensor)
    (h : ∀ x, List.length x = n → f x = g x) : total n f = total n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    simp only [total]
    apply congrArg parity4
    funext i
    apply ih
    intro x hx
    exact h (i::x) (by simp [hx])

theorem tensor_sharp (d : Nat) (f : Tensor) (h : Low d f) :
    ¬ ∀ x, List.length x = d → f x = pureTensor (List.replicate d obs) x := by
  intro he
  have h1 := total_congr d _ _ he
  have h2 := total_pure (List.replicate d obs)
  rw [List.length_replicate] at h2
  have h3 : (List.replicate d obs).all parity4 = true := by
    apply List.all_eq_true.mpr
    intro a ha
    have : a = obs := (List.mem_replicate.mp ha).2
    rw [this, obs_odd]
  rw [low_even h,h2,h3] at h1
  contradiction
end FlagshipII
