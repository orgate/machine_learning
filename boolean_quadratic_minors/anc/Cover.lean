import Tensor
namespace FlagshipII
-- C lists the required columns outside T. A word w has one token per row.
-- Tokens outside C are unrestricted, including the constant symbol.
def singles (C w : List Nat) := C.filter (fun a => w.count a == 1)
def rest (C w : List Nat) := C.filter (fun a => !(w.count a == 1))
def exc (C w : List Nat) := w.filter (fun a => !(singles C w).contains a)
def regular (C w : List Nat) := w.filter (singles C w).contains

theorem count_unique {C : List Nat} (hn : C.Nodup) (a : Nat) (ha : a ∈ C) :
    C.count a = 1 := by
  induction C with
  | nil => simp at ha
  | cons b l ih =>
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp ha with h | h
    · subst b
      simp [List.count_cons, List.count_eq_zero_of_not_mem h1]
    · have hne : b ≠ a := fun e => h1 (e.symm ▸ h)
      simp [List.count_cons,hne,ih h2 h]

theorem regular_perm {C w : List Nat} (hn : C.Nodup) :
    (regular C w).Perm (singles C w) := by
  apply List.perm_iff_count.mpr
  intro a
  by_cases h : a ∈ singles C w
  · have hs : (singles C w).Nodup := hn.sublist List.filter_sublist
    rw [count_unique hs a h]
    unfold regular
    rw [List.count_filter (by simpa using h)]
    exact beq_iff_eq.mp (List.mem_filter.mp h).2
  · have hx : a ∉ regular C w := by simp [regular,h]
    rw [List.count_eq_zero_of_not_mem hx,List.count_eq_zero_of_not_mem h]

theorem heavy {C w : List Nat} (cov : ∀ a ∈ C, a ∈ w) (a : Nat) (h : a ∈ rest C w) :
    2 ≤ (exc C w).count a := by
  have ha := List.mem_filter.mp h
  have ne : w.count a ≠ 1 := by simpa using ha.2
  have pos := List.count_pos_iff.mpr (cov a ha.1)
  have ns : a ∉ singles C w := by simp [singles,ne]
  unfold exc
  rw [List.count_filter (by simp [ns])]
  omega

theorem mass {C : List Nat} (hn : C.Nodup) (w : List Nat) :
    (C.map (fun a => w.count a)).sum ≤ w.length := by
  induction C generalizing w with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hn
    let p := fun b : Nat => b == a
    let v := w.filter (fun b => !p b)
    have eq : l.map (fun b => v.count b) = l.map (fun b => w.count b) := by
      apply List.map_congr_left
      intro b hb
      have ne : b ≠ a := fun h => ha (h ▸ hb)
      exact List.count_filter (by simp [p,ne])
    have h := ih hl v
    rw [eq] at h
    have z := (List.filter_append_perm p w).length_eq
    rw [List.length_append] at z
    have zz : w.count a + v.length = w.length := by
      rw [List.count_eq_countP,List.countP_eq_length_filter]
      exact z
    simp only [List.map_cons,List.sum_cons]
    omega

theorem cover_partition {C w : List Nat} (hn : C.Nodup) (cov : ∀ a ∈ C, a ∈ w)
    (t : Nat) (hw : w.length = C.length + t) :
    (regular C w).Perm (singles C w) ∧
    (exc C w).length = t + (rest C w).length ∧ (exc C w).length ≤ 2*t := by
  have hp := regular_perm (w:=w) hn
  have h1 : (singles C w).length + (rest C w).length = C.length := by
    simpa only [List.length_append] using
      (List.filter_append_perm (fun a => w.count a == 1) C).length_eq
  have h2 : (regular C w).length + (exc C w).length = w.length := by
    simpa only [List.length_append] using
      (List.filter_append_perm (singles C w).contains w).length_eq
  have h3 := hp.length_eq
  have cost : 2*(rest C w).length ≤ (exc C w).length := by
    have aux (r : List Nat) (h : ∀ a ∈ r, 2 ≤ (exc C w).count a) :
        2*r.length ≤ (r.map (fun a => (exc C w).count a)).sum := by
      induction r with
      | nil => simp
      | cons a l ih =>
        have ha := h a (by simp)
        have hl := ih (fun b hb => h b (by simp [hb]))
        simp only [List.map_cons,List.sum_cons,List.length_cons]
        omega
    exact Nat.le_trans (aux _ (heavy cov)) (mass (hn.sublist List.filter_sublist) _)
  exact ⟨hp,by omega,by omega⟩

-- Sum the evaluations of one monomial over a Boolean cube by splitting each bit.
def cube (C w : List Nat) : Bool :=
  match C with
  | [] => true
  | a::l => ((!w.contains a && cube l w) ^^ cube l w)
theorem cube_cover (C w : List Nat) : cube C w = true ↔ ∀ a ∈ C, a ∈ w := by
  induction C with
  | nil => simp [cube]
  | cons a l ih =>
    by_cases h : a ∈ w <;> simp [cube,h,ih]
end FlagshipII
