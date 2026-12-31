import Core
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations
namespace BooleanMinors
open MvPolynomial Finset
open scoped Classical
noncomputable section
variable {V : Type}
abbrev Pol (V : Type) := MvPolynomial V F
def relations (V : Type) : Ideal (Pol V) :=
  Ideal.span (Set.range fun i : V => (X i : Pol V) * X i - X i)
abbrev BR (V : Type) := Pol V ⧸ relations V
def reduceB (V : Type) := Ideal.Quotient.mk (relations V)
def table (V : Type) : Pol V →+* ((V → F) → F) := Pi.ringHom (fun x => eval x)
theorem table_zero (V : Type) : relations V ≤ RingHom.ker (table V) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply RingHom.mem_ker.mpr
  funext x
  change eval x _ = 0
  rcases dichotomy (x i) with h|h <;> simp [h]
def readB (V : Type) : BR V →+* ((V → F) → F) :=
  Ideal.Quotient.lift _ (table V) (fun _ h => RingHom.mem_ker.mp (table_zero V h))
theorem readB_eval (p : Pol V) (x : V → F) :
    readB V (reduceB V p) x = eval x p := rfl
theorem reduced_X (i : V) :
    reduceB V (X i) * reduceB V (X i) = reduceB V (X i) := by
  rw [← map_mul,← sub_eq_zero,← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
def literal (i : V) (a : F) : Pol V := if a = 0 then 1-X i else X i
variable [Fintype V]
def delta (x : V → F) : Pol V := ∏ i, literal i (x i)
theorem delta_sum (V : Type) [Fintype V] : (∑ x : V → F, delta x) = 1 := by
  classical
  unfold delta
  rw [← Fintype.prod_sum literal]
  apply prod_eq_one
  intro i _
  rw [show (univ : Finset F) = {0,1} by decide +kernel]
  simp [literal]
theorem delta_eval (x y : V → F) : eval y (delta x) = if y = x then 1 else 0 := by
  classical
  rw [delta,map_prod]
  split
  · subst y
    apply prod_eq_one
    intro i _
    rcases dichotomy (x i) with h|h <;> simp [literal,h]
  · rename_i ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    apply prod_eq_zero (mem_univ i)
    rcases dichotomy (x i) with h|h <;> rcases dichotomy (y i) with a|a <;>
      simp [literal,h,a] at hi ⊢
theorem delta_mult (p : Pol V) (x : V → F) :
    reduceB V (p * delta x) = reduceB V (C (eval x p) * delta x) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval_C]
  | add p q ih jh => rw [add_mul,map_add,ih,jh,map_add,map_add,add_mul,map_add]
  | mul_X p i ih =>
    have a : reduceB V (X i * delta x) = reduceB V (C (x i) * delta x) := by
      unfold delta
      rw [← mul_prod_erase univ (fun j => literal j (x j)) (mem_univ i),← mul_assoc,← mul_assoc,
        map_mul,map_mul (reduceB V) (C (x i) * literal i (x i))]
      congr 1
      rcases dichotomy (x i) with h|h <;> simp [literal,h,mul_sub,reduced_X]
    rw [mul_assoc,map_mul,a,map_mul (eval x),eval_X,map_mul C, mul_comm (C (eval x p)),mul_assoc,
      map_mul (reduceB V) (C (x i)) (C (eval x p) * delta x),← ih]
    simp only [map_mul]
    ring
theorem readB_bijective (V : Type) [Fintype V] : Function.Bijective (readB V) := by
  classical
  constructor
  · intro a b h
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective b
    have e (x : V → F) : eval x p = eval x q := congrFun h x
    have t : reduceB V (p * (∑ x, delta x)) = reduceB V (q * (∑ x, delta x)) := by
      simp only [mul_sum,map_sum]
      apply sum_congr rfl
      intro x _
      rw [delta_mult,delta_mult q,e]
    rw [delta_sum,mul_one,mul_one] at t
    exact t
  · intro f
    refine ⟨reduceB V (∑ x, C (f x) * delta x),?_⟩
    funext y
    rw [readB_eval]
    simp [map_sum,delta_eval,mul_ite]
def quotientEquiv (V : Type) [Fintype V] := RingEquiv.ofBijective (readB V) (readB_bijective V)
theorem quotient_poly (l : List (Finset V)) :
    quotientEquiv V (reduceB V (l.map (fun s => ∏ i ∈ s, X i)).sum) = poly l := by
  funext x
  change eval x _ = _
  induction l with
  | nil => simp [poly]
  | cons a l ih =>
    simp only [poly,List.map_cons,List.sum_cons,map_add,map_prod,eval_X,mono] at ih ⊢
    rw [ih]
end
end BooleanMinors
