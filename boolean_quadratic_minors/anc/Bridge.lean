import Kernel
namespace FlagshipII
-- A polynomial is represented by its parity pairing with arbitrary test weights.
-- Equality tests every coefficient (take weights supported on a single mask).
abbrev Vec := (Nat → Bool) → Bool
def target : Vec := fun w => Bool.xor (Bool.xor (w 521) (w 14)) (w 38)
def generator (t i : Nat) : Vec := fun w =>
  (List.range 10).foldl (fun a j =>
    if bit (m10[i]?.getD 0) j then Bool.xor a (w (unionN (unionN t (2^i) 10) (2^j) 10)) else a) false
inductive Static : Vec → Prop where
  | zero : Static (fun _ => false)
  | gen (i t : Nat) (hi : i < 10) (ht : t < 1024) (hd : weight t 10 ≤ 2) :
      Static (generator t i)
  | add {p q : Vec} : Static p → Static q → Static (fun w => Bool.xor (p w) (q w))

theorem annihilates {p : Vec} (h : Static p) : p lambda10 = false := by
  induction h with
  | zero => rfl
  | gen i t hi ht hd =>
    have h1 := List.all_eq_true.mp m10_separator i (List.mem_range.mpr hi)
    have hm : t ∈ (masks 10).filter (fun t => decide (weight t 10 ≤ 2)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr ht, decide_eq_true hd⟩
    have h2 : (!lambdaTimesQ t i) = true := List.all_eq_true.mp h1 t hm
    change lambdaTimesQ t i = false
    exact Bool.not_eq_true' _ |>.mp h2
  | add _ _ hp hq => simp [hp,hq]

theorem nonmember : ¬ Static target := by
  intro h
  have he : target lambda10 = true := m10_separatesP
  exact Bool.false_ne_true ((annihilates h).symm.trans he)

theorem vanishes (x : Nat) (hx : x < 1024) (he : evenSupport m10 x = true) :
    target (fun s => evalMon x s 10) = false := by
  have h := List.all_eq_true.mp m10_semantic x (List.mem_range.mpr hx)
  change (!evenSupport m10 x || !m10P x) = true at h
  simp [he] at h
  simpa [target, m10P, evalPoly, List.foldl] using h

#print axioms annihilates
#print axioms nonmember
#print axioms vanishes
end FlagshipII

namespace FlagshipII
-- Multiplicities of the columns outside T. The caller supplies the row budget.
def repeats : List Nat → Nat
  | [] => 0
  | a :: l => (if a ≥ 2 then 1 else 0) + repeats l

theorem cover_cost (l : List Nat) (h : ∀ a ∈ l, 1 ≤ a) :
    l.length + repeats l ≤ l.sum := by
  induction l with
  | nil => simp [repeats]
  | cons a l ih =>
    have ha := h a (by simp)
    have hb := ih (fun b hb => h b (by simp [hb]))
    simp only [List.length_cons, repeats, List.sum_cons]
    split <;> omega

theorem exception_bound (l : List Nat) (t : Nat) (h : ∀ a ∈ l, 1 ≤ a)
    (budget : l.sum ≤ l.length + t) : t + repeats l ≤ 2*t := by
  have hc := cover_cost l h
  omega

-- An order vector with total order below 2d has a small block.
theorem small_block (orders : List Nat) (h : orders.sum < 2*orders.length) :
    ∃ a ∈ orders, a ≤ 1 := by
  induction orders with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.sum_cons, List.length_cons] at h
    by_cases ha : a ≤ 1
    · exact ⟨a, by simp, ha⟩
    · obtain ⟨b,hb,hle⟩ := ih (by omega)
      exact ⟨b, by simp [hb], hle⟩

#print axioms cover_cost
#print axioms exception_bound
#print axioms small_block
end FlagshipII
