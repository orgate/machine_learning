import Factor
namespace FlagshipII
-- Characteristic-two Laplace recursion. Rows and columns have local indices 0..3.
-- For genuine minors the column list has no duplicates. The low-cost bound
-- holds even without imposing this restriction.
def localDet : List Four → List Four → Factor
  | [], js, _ => js.isEmpty
  | i::is, js, s => paritySum js (fun j => entry i j s && localDet is (js.erase j) s)

theorem det_even_small (is js : List Four) (h : is.length ≤ 1) :
    parity4 (localDet is js) = false := by
  cases is with
  | nil => exact const_even js.isEmpty
  | cons i is =>
    cases is with
    | cons => simp at h
    | nil =>
      cases js with
      | nil => exact const_even false
      | cons j js =>
        cases js with
        | nil =>
          have he : localDet [i] [j] = entry i j := by
            funext s
            simp [localDet, paritySum]
          rw [he,entry_even]
        | cons k ks =>
          have aux (l : List Four) (s : Four) :
              paritySum l (fun b => entry i b s && localDet [] ((j::k::ks).erase b) s) = false := by
            induction l with
            | nil => rfl
            | cons b l ih =>
              have hn : ((j::k::ks).erase b).isEmpty = false := by
                by_cases hb : j = b
                · subst b; simp
                · simp [List.erase_cons, hb]
              rw [paritySum,ih]
              simp only [localDet, hn, Bool.and_false, Bool.false_xor]
          have he : localDet [i] (j::k::ks) = fun _ => false := by
            funext s
            exact aux _ s
          rw [he, const_even]

abbrev Block := List Four × List Four
def factors (bs : List Block) := bs.map (fun b => localDet b.1 b.2)
def order (bs : List Block) := (bs.map (fun b => b.1.length)).sum
theorem factor_costs (bs : List Block) : Costs (factors bs) (order bs) := by
  induction bs with
  | nil => exact Costs.nil
  | cons b bs ih =>
    simp only [order, List.map_cons, List.sum_cons, factors]
    exact Costs.cons (det_even_small b.1 b.2) ih

-- Imbalanced blocks give zero, exactly as in a block-diagonal minor.
def blockMinor (bs : List Block) : Tensor :=
  if bs.all (fun b => b.1.length == b.2.length) then pureTensor (factors bs)
  else fun _ => false

theorem block_low (d : Nat) (bs : List Block) (hd : bs.length = d)
    (hs : order bs < 2*d) : Low d (blockMinor bs) := by
  unfold blockMinor
  split
  · exact Low.term (by simp [factors,hd]) (factor_costs bs) hs
  · exact Low.zero

def combination (terms : List (List Block)) : Tensor :=
  fun x => paritySum terms (fun bs => blockMinor bs x)

theorem block_sharp (d : Nat) (terms : List (List Block))
    (h : ∀ bs ∈ terms, bs.length = d ∧ order bs < 2*d) :
    ¬ ∀ x, List.length x = d → combination terms x = pureTensor (List.replicate d obs) x := by
  apply tensor_sharp
  induction terms with
  | nil => exact Low.zero
  | cons bs l ih =>
    have hb := h bs (by simp)
    exact Low.add (block_low d bs hb.1 hb.2) (ih (fun b hm => h b (by simp [hm])))
end FlagshipII
