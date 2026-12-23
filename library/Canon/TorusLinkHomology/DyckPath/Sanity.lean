/-
Tests for rational Dyck paths and the statistics of Mellit's formula.
-/
import Canon.TorusLinkHomology.DyckPath
import Canon.Lemmas.TorusLinkHomology.HogancampMellit
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Tactic

/-!
# Tests for `Canon.TorusLinkHomology.DyckPath`

Worked examples for the torus knots `T(2, 3)`, `T(3, 2)`, `T(3, 4)` and `T(4, 3)`, lists of steps
that are not Dyck paths, the values of the statistics on them, and general properties: the
description of `dyckPaths` by its defining conditions, the comparison with Mathlib's Dyck words
for `m = n`, uniqueness of the farthest outer vertex for coprime `m`, `n`, the two ways of
counting `k(v)`, its values at inner vertices and its vanishing exactly at the farthest outer
vertex, the count of the unit squares on the two sides of a path, the independence of `h₊` of the
end points of the steps, the Dyck paths in the boxes of height one and of height two with all their
statistics and the sum of Mellit's formula for the torus knots `T(2 r + 1, 2)`, and the agreement of
the sum over `(2, 3)`-Dyck paths with the value of the Hogancamp–Mellit recursion for the trefoil.
-/

namespace RationalDyck

/-! ### Levels and vertices -/

/-- A vertical step raises the level by `m`. -/
theorem level_add_up (m n : ℕ) (p : ℕ × ℕ) : level m n (p + (0, 1)) = level m n p + m := by
  simp [level]; ring

/-- A horizontal step lowers the level by `n`. -/
theorem level_add_right (m n : ℕ) (p : ℕ × ℕ) : level m n (p + (1, 0)) = level m n p - n := by
  simp [level]; ring

/-- Every path starts at the origin. -/
theorem vertex_zero (π : List (ℕ × ℕ)) : vertex π 0 = (0, 0) := by
  simp [vertex]; rfl

/-- After all the steps the path has reached its end point. -/
theorem vertex_of_length_le (π : List (ℕ × ℕ)) {i : ℕ} (h : π.length ≤ i) : vertex π i = π.sum := by
  simp [vertex, List.take_of_length_le h]

/-- Each vertex is the previous one moved by the step between them. -/
theorem vertex_succ (π : List (ℕ × ℕ)) {i : ℕ} (h : i < π.length) :
    vertex π (i + 1) = vertex π i + π[i] := by
  simp [vertex, List.sum_take_succ _ _ h]

/-- A path of unit steps has as many steps as the coordinates of its end point add up to. -/
theorem length_eq_sum (π : List (ℕ × ℕ)) (h : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) :
    π.length = π.sum.1 + π.sum.2 := by
  induction π with
  | nil => simp
  | cons a π ih =>
    have ha := h a (by simp)
    have := ih (fun s hs => h s (by simp [hs]))
    rcases ha with rfl | rfl <;> simp [this] <;> omega

/-- On a path made of unit steps the coordinates of the `i`-th vertex add up to `i`. -/
theorem vertex_fst_add_snd {π : List (ℕ × ℕ)} (hs : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) {i : ℕ}
    (hi : i ≤ π.length) : (vertex π i).1 + (vertex π i).2 = i := by
  have h := length_eq_sum (π.take i) (fun s hs' => hs s (List.mem_of_mem_take hs'))
  rw [List.length_take, min_eq_left hi] at h
  exact h.symm

/-- The coordinates of a vertex are bounded by those of the end point. -/
theorem vertex_le_sum (π : List (ℕ × ℕ)) (i : ℕ) :
    (vertex π i).1 ≤ π.sum.1 ∧ (vertex π i).2 ≤ π.sum.2 := by
  have h : π.sum = vertex π i + (π.drop i).sum := by
    rw [vertex, ← List.sum_append, List.take_append_drop]
  rw [h]
  simp

/-- Along a vertical step of a path the level goes up by `m`. -/
theorem level_vertex_succ_of_up (m n : ℕ) {π : List (ℕ × ℕ)} {i : ℕ} (h : π[i]? = some (0, 1)) :
    level m n (vertex π (i + 1)) = level m n (vertex π i) + m := by
  obtain ⟨hi, h⟩ := List.getElem?_eq_some_iff.1 h
  rw [vertex_succ π hi, h, level_add_up]

/-- Along a horizontal step of a path the level goes down by `n`. -/
theorem level_vertex_succ_of_right (m n : ℕ) {π : List (ℕ × ℕ)} {i : ℕ}
    (h : π[i]? = some (1, 0)) :
    level m n (vertex π (i + 1)) = level m n (vertex π i) - n := by
  obtain ⟨hi, h⟩ := List.getElem?_eq_some_iff.1 h
  rw [vertex_succ π hi, h, level_add_right]

/-- Every step of a path of unit steps is horizontal or vertical. -/
theorem step_cases {π : List (ℕ × ℕ)} (hs : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) {i : ℕ}
    (hi : i < π.length) : π[i]? = some (1, 0) ∨ π[i]? = some (0, 1) := by
  rw [List.getElem?_eq_getElem hi]
  rcases hs _ (List.getElem_mem hi) with h | h <;> simp [h]

/-- The level function separates lattice points whose first coordinate is less than `m`, when `m`
and `n` are coprime. -/
theorem level_injective {m n : ℕ} (hmn : Nat.Coprime m n) {p p' : ℕ × ℕ} (hp : p.1 < m)
    (hp' : p'.1 < m) (h : level m n p = level m n p') : p = p' := by
  have hm : 0 < m := by omega
  unfold level at h
  have h1 : (m : ℤ) ∣ (n : ℤ) * ((p.1 : ℤ) - p'.1) :=
    ⟨(p.2 : ℤ) - p'.2, by linarith⟩
  have h2 : (m : ℤ) ∣ (p.1 : ℤ) - p'.1 :=
    (Nat.isCoprime_iff_coprime.2 hmn).dvd_of_dvd_mul_left h1
  have h3 : (p.1 : ℤ) - p'.1 = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd h2
    rw [abs_lt]
    constructor <;> omega
  have h4 : p.1 = p'.1 := by omega
  have h5 : (m : ℤ) * ((p.2 : ℤ) - p'.2) = 0 := by
    have : (p.1 : ℤ) = p'.1 := by exact_mod_cast h4
    rw [this] at h
    linarith
  have h6 : (p.2 : ℤ) - p'.2 = 0 := by
    rcases mul_eq_zero.1 h5 with h | h
    · omega
    · exact h
  exact Prod.ext h4 (by omega)

/-- Both coordinates of the vertices grow along a path. -/
theorem vertex_mono (π : List (ℕ × ℕ)) {i j : ℕ} (h : i ≤ j) :
    (vertex π i).1 ≤ (vertex π j).1 ∧ (vertex π i).2 ≤ (vertex π j).2 := by
  have key : vertex π j = vertex π i + ((π.take j).drop i).sum := by
    unfold vertex
    rw [← List.sum_append]
    congr 1
    have := List.take_append_drop i (π.take j)
    rw [List.take_take, min_eq_left h] at this
    exact this.symm
  rw [key]
  simp

/-- A horizontal step moves the vertex one unit to the right. -/
theorem vertex_succ_of_right {π : List (ℕ × ℕ)} {i : ℕ} (h : π[i]? = some (1, 0)) :
    vertex π (i + 1) = ((vertex π i).1 + 1, (vertex π i).2) := by
  obtain ⟨hi, h⟩ := List.getElem?_eq_some_iff.1 h
  rw [vertex_succ π hi, h]
  rfl

/-- A vertical step moves the vertex one unit up. -/
theorem vertex_succ_of_up {π : List (ℕ × ℕ)} {i : ℕ} (h : π[i]? = some (0, 1)) :
    vertex π (i + 1) = ((vertex π i).1, (vertex π i).2 + 1) := by
  obtain ⟨hi, h⟩ := List.getElem?_eq_some_iff.1 h
  rw [vertex_succ π hi, h]
  rfl

/-- From a vertex that is not yet in the last column, the path reaches a horizontal step in the
column of that vertex. -/
theorem exists_right_step {π : List (ℕ × ℕ)} (hs : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) {i : ℕ}
    (hi : (vertex π i).1 < π.sum.1) :
    ∃ j, i ≤ j ∧ π[j]? = some (1, 0) ∧ (vertex π j).1 = (vertex π i).1 := by
  obtain ⟨k, hk⟩ : ∃ k, π.length - i = k := ⟨_, rfl⟩
  induction k generalizing i with
  | zero =>
    exfalso
    rw [vertex_of_length_le π (by omega)] at hi
    exact lt_irrefl _ hi
  | succ k ih =>
    have hlt : i < π.length := by omega
    rcases step_cases hs hlt with h | h
    · exact ⟨i, le_rfl, h, rfl⟩
    · have h1 := vertex_succ_of_up h
      have h2 : (vertex π (i + 1)).1 = (vertex π i).1 := by rw [h1]
      obtain ⟨j, hj, hj1, hj2⟩ := ih (i := i + 1) (by rw [h2]; exact hi) (by omega)
      exact ⟨j, by omega, hj1, by rw [hj2, h2]⟩

/-- Every column up to the last one contains a vertex of the path. -/
theorem exists_vertex_fst_eq {π : List (ℕ × ℕ)} (hs : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) {a : ℕ}
    (ha : a ≤ π.sum.1) : ∃ i, (vertex π i).1 = a := by
  induction a with
  | zero => exact ⟨0, by rw [vertex_zero]⟩
  | succ a ih =>
    obtain ⟨i, hi⟩ := ih (by omega)
    obtain ⟨j, -, hj1, hj2⟩ := exists_right_step hs (i := i) (by omega)
    exact ⟨j + 1, by rw [vertex_succ_of_right hj1]; simp [hj2, hi]⟩

/-- The second coordinate of a vertex counts the vertical steps before it. -/
theorem card_up_before {π : List (ℕ × ℕ)} (hs : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) {i : ℕ}
    (hi : i ≤ π.length) :
    ((Finset.range i).filter fun j => π[j]? = some (0, 1)).card = (vertex π i).2 := by
  induction i with
  | zero => simp [vertex_zero]
  | succ i ih =>
    have hlt : i < π.length := by omega
    rw [Finset.range_add_one, Finset.filter_insert]
    rcases step_cases hs hlt with h | h
    · have hne : ¬ π[i]? = some (0, 1) := by rw [h]; decide
      rw [if_neg hne, ih (by omega), vertex_succ_of_right h]
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp), ih (by omega), vertex_succ_of_up h]

/-- The first coordinate of a vertex counts the horizontal steps before it. -/
theorem card_right_before {π : List (ℕ × ℕ)} (hs : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) {i : ℕ}
    (hi : i ≤ π.length) :
    ((Finset.range i).filter fun j => π[j]? = some (1, 0)).card = (vertex π i).1 := by
  induction i with
  | zero => simp [vertex_zero]
  | succ i ih =>
    have hlt : i < π.length := by omega
    rw [Finset.range_add_one, Finset.filter_insert]
    rcases step_cases hs hlt with h | h
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp), ih (by omega), vertex_succ_of_right h]
    · have hne : ¬ π[i]? = some (1, 0) := by rw [h]; decide
      rw [if_neg hne, ih (by omega), vertex_succ_of_up h]

/-- Reflecting a lattice point of the open `m × n` box in its centre changes the sign of the level
of the lower right corner of its unit square. -/
theorem level_reflect {m n a b : ℕ} (ha : a + 2 ≤ m) (hb : b ≤ n) :
    level m n (m - 2 - a + 1, n - b) = -level m n (a + 1, b) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb
  have e1 : a + 2 + a' - 2 - a + 1 = a' + 1 := by omega
  have e2 : b + b' - b = b' := by omega
  rw [e1, e2]
  simp only [level]
  push_cast
  ring

/-- For coprime `m` and `n` no lattice point strictly inside the box lies on the diagonal. -/
theorem level_ne_zero_of_lt {m n : ℕ} (hmn : Nat.Coprime m n) {a b : ℕ} (ha : a + 2 ≤ m) :
    level m n (a + 1, b) ≠ 0 := by
  intro h
  simp only [level] at h
  have h1 : m * b = n * (a + 1) := by
    have : (m : ℤ) * b = n * ((a : ℤ) + 1) := by push_cast at h; linarith
    exact_mod_cast this
  have h2 : m ∣ a + 1 := hmn.dvd_of_dvd_mul_left ⟨b, h1.symm⟩
  have := Nat.le_of_dvd (by omega) h2
  omega

/-! ### The paths themselves -/

/-- There are exactly two `(2, 3)`-Dyck paths. -/
theorem dyckPaths_two_three :
    dyckPaths 2 3 =
      {[(0, 1), (0, 1), (0, 1), (1, 0), (1, 0)], [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0)]} := by
  decide

/-- There are exactly two `(3, 2)`-Dyck paths. -/
theorem dyckPaths_three_two :
    dyckPaths 3 2 =
      {[(0, 1), (0, 1), (1, 0), (1, 0), (1, 0)], [(0, 1), (1, 0), (0, 1), (1, 0), (1, 0)]} := by
  decide

/-- The only `(1, 1)`-Dyck path goes up and then right. -/
theorem dyckPaths_one_one : dyckPaths 1 1 = {[(0, 1), (1, 0)]} := by
  decide

/-- The number of `(3, 4)`-Dyck paths is `5`, the rational Catalan number `(3+4-1)!/(3! 4!)`. -/
theorem card_dyckPaths_three_four : (dyckPaths 3 4).card = 5 := by
  decide

/-- The number of `(3, 5)`-Dyck paths is `7`, the rational Catalan number `(3+5-1)!/(3! 5!)`. -/
theorem card_dyckPaths_three_five : (dyckPaths 3 5).card = 7 := by
  decide

/-- The number of `(2, 5)`-Dyck paths is `3`. -/
theorem card_dyckPaths_two_five : (dyckPaths 2 5).card = 3 := by
  decide

/-- For `m = n = 3` the count is the Catalan number `5`. -/
theorem card_dyckPaths_three_three : (dyckPaths 3 3).card = 5 := by
  decide

/-- A path that starts with a horizontal step dips below the diagonal. -/
theorem right_up_not_mem : [(1, 0), (0, 1)] ∉ dyckPaths 1 1 := by
  decide

/-- A path from the origin to `(2, 3)` through `(1, 1)` passes below the diagonal. -/
theorem dip_not_mem : [(0, 1), (1, 0), (0, 1), (0, 1), (1, 0)] ∉ dyckPaths 2 3 := by
  decide

/-- A `(2, 3)`-Dyck path is not a `(3, 2)`-Dyck path: the end point is part of the notion. -/
theorem wrong_end_not_mem : [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0)] ∉ dyckPaths 3 2 := by
  decide

/-- Diagonal steps are not allowed. -/
theorem diagonal_step_not_mem : [(1, 1)] ∉ dyckPaths 1 1 := by
  decide

/-- The five `(3, 4)`-Dyck paths, from the highest to the lowest. -/
theorem dyckPaths_three_four :
    dyckPaths 3 4 =
      {[(0, 1), (0, 1), (0, 1), (0, 1), (1, 0), (1, 0), (1, 0)],
        [(0, 1), (0, 1), (0, 1), (1, 0), (0, 1), (1, 0), (1, 0)],
        [(0, 1), (0, 1), (0, 1), (1, 0), (1, 0), (0, 1), (1, 0)],
        [(0, 1), (0, 1), (1, 0), (0, 1), (0, 1), (1, 0), (1, 0)],
        [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0), (0, 1), (1, 0)]} := by
  decide

/-- The lists from which `dyckPaths` selects are the lists of `k` unit steps. -/
theorem mem_sections_replicate (k : ℕ) (π : List (ℕ × ℕ)) :
    π ∈ (List.replicate k [((1 : ℕ), (0 : ℕ)), (0, 1)]).sections ↔
      π.length = k ∧ ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1) := by
  rw [List.mem_sections]
  induction π generalizing k with
  | nil =>
    cases k with
    | zero => simp
    | succ k => simp [List.replicate_succ]
  | cons a π ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.replicate_succ, List.forall₂_cons, ih, List.length_cons, List.mem_cons,
        List.not_mem_nil, or_false, forall_eq_or_imp, Nat.add_right_cancel_iff]
      tauto

/-- Membership in `dyckPaths m n` spelled out: unit steps to the right or upwards, end point
`(m, n)`, and every vertex on or above the diagonal. -/
theorem mem_dyckPaths_iff (m n : ℕ) (π : List (ℕ × ℕ)) :
    π ∈ dyckPaths m n ↔
      (∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) ∧ π.sum = (m, n) ∧
        ∀ i, 0 ≤ level m n (vertex π i) := by
  have key : (∀ p ∈ π.inits, 0 ≤ level m n p.sum) ↔ ∀ i, 0 ≤ level m n (vertex π i) := by
    constructor
    · intro h i
      exact h _ ((List.mem_inits _ _).2 (List.take_prefix i π))
    · intro h p hp
      rw [List.mem_inits, List.prefix_iff_eq_take] at hp
      rw [hp]
      exact h _
  unfold dyckPaths
  rw [List.mem_toFinset, List.mem_filter, mem_sections_replicate]
  simp only [decide_eq_true_eq, key]
  constructor
  · rintro ⟨⟨-, h1⟩, h2, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, h1⟩, h2, h3⟩
    rw [length_eq_sum π h1, h2]

/-- An `(m, n)`-Dyck path has `m + n` steps. -/
theorem length_of_mem {m n : ℕ} {π : List (ℕ × ℕ)} (hπ : π ∈ dyckPaths m n) :
    π.length = m + n := by
  obtain ⟨hs, hsum, -⟩ := (mem_dyckPaths_iff m n π).1 hπ
  rw [length_eq_sum π hs, hsum]

/-- A Dyck path in a box with positive sides starts with a vertical step. -/
theorem first_step_up {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {π : List (ℕ × ℕ)}
    (hπ : π ∈ dyckPaths m n) : π[0]? = some (0, 1) := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  have hlen := length_of_mem hπ
  rcases step_cases hs (i := 0) (by omega) with h | h
  · have h1 := level_vertex_succ_of_right m n h
    have h2 := hlev 1
    rw [vertex_zero] at h1
    simp only [zero_add] at h1
    rw [h1] at h2
    simp [level] at h2
    omega
  · exact h

/-- A Dyck path in a box with positive sides ends with a horizontal step. -/
theorem last_step_right {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {π : List (ℕ × ℕ)}
    (hπ : π ∈ dyckPaths m n) : π[m + n - 1]? = some (1, 0) := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  have hlen := length_of_mem hπ
  rcases step_cases hs (i := m + n - 1) (by omega) with h | h
  · exact h
  · have h1 := level_vertex_succ_of_up m n h
    have h2 := hlev (m + n - 1)
    have h3 : m + n - 1 + 1 = m + n := by omega
    rw [h3, vertex_of_length_le π (by omega), hsum] at h1
    have h0 : level m n (m, n) = 0 := by simp [level]; ring
    rw [h0] at h1
    have : (0 : ℤ) < m := by exact_mod_cast hm
    omega

/-- The end point of the lattice path spelled by a list of `DyckStep`s, `U` read as a step up and
`D` as a step to the right. -/
theorem sum_map_dyckStep (l : List DyckStep) :
    (l.map fun s => if s = DyckStep.U then ((0 : ℕ), (1 : ℕ)) else (1, 0)).sum =
      (l.count DyckStep.D, l.count DyckStep.U) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a <;> simp [ih, Prod.ext_iff] <;> omega

/-- For `m = n` the Dyck paths of this file are the Dyck words of Mathlib of semilength `n`, with
`U` read as a step up and `D` as a step to the right. -/
theorem mem_dyckPaths_diag_iff (n : ℕ) (π : List (ℕ × ℕ)) :
    π ∈ dyckPaths n n ↔
      ∃ w : DyckWord, w.semilength = n ∧
        (w.toList.map fun s => if s = DyckStep.U then ((0 : ℕ), (1 : ℕ)) else (1, 0)) = π := by
  rw [mem_dyckPaths_iff]
  constructor
  · rintro ⟨hs, hsum, hlev⟩
    -- read the path back as a word
    have hback : ∀ ρ : List (ℕ × ℕ), (∀ s ∈ ρ, s = (1, 0) ∨ s = (0, 1)) →
        ((ρ.map fun s => if s = ((0 : ℕ), (1 : ℕ)) then DyckStep.U else DyckStep.D).map
          fun s => if s = DyckStep.U then ((0 : ℕ), (1 : ℕ)) else (1, 0)) = ρ := by
      intro ρ hρ
      rw [List.map_map]
      conv_rhs => rw [← List.map_id ρ]
      apply List.map_congr_left
      intro s hs'
      rcases hρ s hs' with rfl | rfl <;> simp
    have hcount : ∀ ρ : List (ℕ × ℕ), (∀ s ∈ ρ, s = (1, 0) ∨ s = (0, 1)) →
        ρ.sum = ((ρ.map fun s => if s = ((0 : ℕ), (1 : ℕ)) then DyckStep.U
            else DyckStep.D).count DyckStep.D,
          (ρ.map fun s => if s = ((0 : ℕ), (1 : ℕ)) then DyckStep.U
            else DyckStep.D).count DyckStep.U) := by
      intro ρ hρ
      rw [← sum_map_dyckStep, hback ρ hρ]
    have htot := hcount π hs
    rw [hsum, Prod.ext_iff] at htot
    refine ⟨⟨π.map fun s => if s = ((0 : ℕ), (1 : ℕ)) then DyckStep.U else DyckStep.D, ?_, ?_⟩,
      ?_, hback π hs⟩
    · exact htot.2.symm.trans htot.1
    · intro i
      rw [← List.map_take]
      have hi := hcount (π.take i) (fun s hs' => hs s (List.mem_of_mem_take hs'))
      have hl := hlev i
      unfold vertex at hl
      rw [hi] at hl
      unfold level at hl
      simp only at hl
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have : π = [] := by
          have := length_eq_sum π hs
          rw [hsum] at this
          exact List.length_eq_zero_iff.1 this
        subst this
        simp
      · have hn' : (0 : ℤ) < n := by exact_mod_cast hn
        have : (0 : ℤ) ≤ n * ((List.count DyckStep.U (List.map (fun s => if s = ((0 : ℕ), (1 : ℕ))
            then DyckStep.U else DyckStep.D) (List.take i π)) : ℤ) -
            List.count DyckStep.D (List.map (fun s => if s = ((0 : ℕ), (1 : ℕ))
            then DyckStep.U else DyckStep.D) (List.take i π))) := by linarith
        have := nonneg_of_mul_nonneg_right this hn'
        omega
    · exact htot.2.symm
  · rintro ⟨w, hw, rfl⟩
    have hU : w.toList.count DyckStep.U = n := hw
    have hD : w.toList.count DyckStep.D = n := by rw [← w.count_U_eq_count_D]; exact hw
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      rw [List.mem_map] at hs
      obtain ⟨a, -, rfl⟩ := hs
      cases a <;> simp
    · rw [sum_map_dyckStep, hU, hD]
    · intro i
      unfold vertex
      rw [← List.map_take, sum_map_dyckStep]
      unfold level
      have := w.count_D_le_count_U i
      have h' : ((List.count DyckStep.D (List.take i w.toList) : ℕ) : ℤ) ≤
          List.count DyckStep.U (List.take i w.toList) := by exact_mod_cast this
      simp only
      nlinarith

/-! ### Area -/

/-- The highest `(2, 3)`-path encloses one unit square with the diagonal. -/
theorem area_two_three_top : area 2 3 [(0, 1), (0, 1), (0, 1), (1, 0), (1, 0)] = 1 := by
  decide

/-- The lowest `(2, 3)`-path encloses no unit square. -/
theorem area_two_three_bottom : area 2 3 [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0)] = 0 := by
  decide

/-- The highest `(3, 4)`-path has area `3 = (3 - 1) * (4 - 1) / 2`. -/
theorem area_three_four_top :
    area 3 4 [(0, 1), (0, 1), (0, 1), (0, 1), (1, 0), (1, 0), (1, 0)] = 3 := by
  decide

/-- A `(3, 4)`-path of area `2`. -/
theorem area_three_four_two :
    area 3 4 [(0, 1), (0, 1), (0, 1), (1, 0), (0, 1), (1, 0), (1, 0)] = 2 := by
  decide

/-- The two `(3, 4)`-paths of area `1`. -/
theorem area_three_four_one :
    area 3 4 [(0, 1), (0, 1), (0, 1), (1, 0), (1, 0), (0, 1), (1, 0)] = 1 ∧
      area 3 4 [(0, 1), (0, 1), (1, 0), (0, 1), (0, 1), (1, 0), (1, 0)] = 1 := by
  decide

/-- The lowest `(3, 4)`-path has area `0`. -/
theorem area_three_four_bottom :
    area 3 4 [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0), (0, 1), (1, 0)] = 0 := by
  decide

/-- The highest `(4, 3)`-path has area `3`, and the areas of the `(4, 3)`-paths add up to `7`. -/
theorem area_four_three :
    area 4 3 [(0, 1), (0, 1), (0, 1), (1, 0), (1, 0), (1, 0), (1, 0)] = 3 ∧
      ∑ π ∈ dyckPaths 4 3, area 4 3 π = 7 := by
  decide

/-- For `m = n = 2` squares touching the diagonal in a corner are counted: the path up, up,
right, right encloses one square. -/
theorem area_two_two : area 2 2 [(0, 1), (0, 1), (1, 0), (1, 0)] = 1 := by
  decide

/-- For coprime `m` and `n`, exactly `(m - 1) * (n - 1) / 2` unit squares of the `m × n` box have
their lower right corner on or above the diagonal: these are the squares between the diagonal and
the left and upper sides of the box. -/
theorem card_squares_above {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) :
    ((Finset.range m ×ˢ Finset.range n).filter
      fun c : ℕ × ℕ => 0 ≤ level m n (c.1 + 1, c.2)).card = (m - 1) * (n - 1) / 2 := by
  have h1 : (Finset.range m ×ˢ Finset.range n).filter
        (fun c : ℕ × ℕ => 0 ≤ level m n (c.1 + 1, c.2)) =
      (Finset.range (m - 1) ×ˢ Finset.Icc 1 (n - 1)).filter
        (fun c : ℕ × ℕ => 0 ≤ level m n (c.1 + 1, c.2)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨ha, hb⟩, hl⟩
      refine ⟨⟨?_, ?_, by omega⟩, hl⟩
      · by_contra hcon
        have ham : a + 1 = m := by omega
        simp only [level] at hl
        have hb' : (b : ℤ) + 1 ≤ n := by exact_mod_cast hb
        have hm' : (0 : ℤ) < m := by exact_mod_cast hm
        have ham' : ((a : ℤ) + 1) = m := by exact_mod_cast ham
        push_cast at hl
        rw [ham'] at hl
        nlinarith
      · by_contra hcon
        have hb0 : b = 0 := by omega
        subst hb0
        simp only [level] at hl
        have hn' : (0 : ℤ) < n := by exact_mod_cast hn
        push_cast at hl
        nlinarith
    · rintro ⟨⟨ha, hb1, hb2⟩, hl⟩
      exact ⟨⟨by omega, by omega⟩, hl⟩
  have h2 : ((Finset.range (m - 1) ×ˢ Finset.Icc 1 (n - 1)).filter
        (fun c : ℕ × ℕ => 0 ≤ level m n (c.1 + 1, c.2))).card =
      ((Finset.range (m - 1) ×ˢ Finset.Icc 1 (n - 1)).filter
        (fun c : ℕ × ℕ => ¬ 0 ≤ level m n (c.1 + 1, c.2))).card := by
    refine Finset.card_nbij' (fun c => (m - 2 - c.1, n - c.2)) (fun c => (m - 2 - c.1, n - c.2))
      ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hc
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
        Set.mem_ofPred_eq] at hc ⊢
      obtain ⟨⟨ha, hb1, hb2⟩, hl⟩ := hc
      refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
      rw [level_reflect (by omega) (by omega)]
      have := level_ne_zero_of_lt hmn (a := a) (b := b) (by omega)
      omega
    · rintro ⟨a, b⟩ hc
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
        Set.mem_ofPred_eq] at hc ⊢
      obtain ⟨⟨ha, hb1, hb2⟩, hl⟩ := hc
      refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
      rw [level_reflect (by omega) (by omega)]
      omega
    · rintro ⟨a, b⟩ hc
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
        Set.mem_ofPred_eq] at hc
      obtain ⟨⟨ha, hb1, hb2⟩, -⟩ := hc
      ext <;> simp <;> omega
    · rintro ⟨a, b⟩ hc
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
        Set.mem_ofPred_eq] at hc
      obtain ⟨⟨ha, hb1, hb2⟩, -⟩ := hc
      ext <;> simp <;> omega
  have h3 := Finset.card_filter_add_card_filter_not
    (s := Finset.range (m - 1) ×ˢ Finset.Icc 1 (n - 1))
    (fun c : ℕ × ℕ => 0 ≤ level m n (c.1 + 1, c.2))
  rw [Finset.card_product, Finset.card_range, Nat.card_Icc] at h3
  rw [h1]
  have h4 : n - 1 + 1 - 1 = n - 1 := by omega
  rw [h4] at h3
  omega

/-- The unit squares of the box below a path of unit steps from the origin to `(m, n)`, counted
through the horizontal steps over them: over each horizontal step there are as many squares as
its height. -/
theorem card_squares_below {π : List (ℕ × ℕ)} (hs : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) :
    ((Finset.range π.sum.1 ×ˢ Finset.range π.sum.2).filter fun c : ℕ × ℕ =>
        ∃ i ≤ π.length, (vertex π i).1 = c.1 ∧ c.2 + 1 ≤ (vertex π i).2).card =
      ∑ i ∈ (Finset.range π.length).filter (fun i => π[i]? = some (1, 0)), (vertex π i).2 := by
  have hsig : ∑ i ∈ (Finset.range π.length).filter (fun i => π[i]? = some (1, 0)),
      (vertex π i).2 = (((Finset.range π.length).filter (fun i => π[i]? = some (1, 0))).sigma
        fun i => Finset.range (vertex π i).2).card := by
    rw [Finset.card_sigma]
    simp
  rw [hsig]
  symm
  refine Finset.card_bij (fun x _ => ((vertex π x.1).1, x.2)) ?_ ?_ ?_
  · rintro ⟨i, b⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨⟨hi, hE⟩, hb⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    have h1 := vertex_succ_of_right hE
    have h2 := (vertex_le_sum π (i + 1)).1
    have h3 := (vertex_le_sum π i).2
    rw [h1] at h2
    exact ⟨⟨by simpa using h2, by omega⟩, i, hi.le, rfl, hb⟩
  · rintro ⟨i, b⟩ hx ⟨i', b'⟩ hx' heq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx hx'
    obtain ⟨⟨hi, hE⟩, hb⟩ := hx
    obtain ⟨⟨hi', hE'⟩, hb'⟩ := hx'
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, rfl⟩ := heq
    have hii : i = i' := by
      rcases lt_trichotomy i i' with h | h | h
      · have := (vertex_mono π (i := i + 1) (j := i') h).1
        rw [vertex_succ_of_right hE] at this
        simp only at this h1
        omega
      · exact h
      · have := (vertex_mono π (i := i' + 1) (j := i) h).1
        rw [vertex_succ_of_right hE'] at this
        simp only at this h1
        omega
    subst hii
    rfl
  · rintro ⟨a, b⟩ hc
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hc
    obtain ⟨⟨ha, hb⟩, i, hi, h1, h2⟩ := hc
    obtain ⟨j, hij, hE, hj⟩ := exists_right_step hs (i := i) (by rw [h1]; exact ha)
    refine ⟨⟨j, b⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range]
      have hjl := (List.getElem?_eq_some_iff.1 hE).1
      have := (vertex_mono π hij).2
      exact ⟨⟨hjl, hE⟩, by omega⟩
    · simp [hj, h1]

/-- The pairs formed by a horizontal step and a later vertical step, counted through the
horizontal step: after it there are as many vertical steps as the path still has to climb. -/
theorem card_right_up_pairs {π : List (ℕ × ℕ)} (hs : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) :
    ((Finset.range π.length ×ˢ Finset.range π.length).filter fun s : ℕ × ℕ =>
        s.1 < s.2 ∧ π[s.1]? = some (1, 0) ∧ π[s.2]? = some (0, 1)).card =
      ∑ i ∈ (Finset.range π.length).filter (fun i => π[i]? = some (1, 0)),
        (π.sum.2 - (vertex π i).2) := by
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  by_cases hE : π[i]? = some (1, 0)
  · rw [if_pos hE]
    have h1 : ∑ j ∈ Finset.range π.length,
        (if i < j ∧ π[i]? = some (1, 0) ∧ π[j]? = some (0, 1) then 1 else 0) =
        ((Finset.range π.length).filter fun j => i < j ∧ π[j]? = some (0, 1)).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [hE]
    rw [h1]
    have h2 := Finset.card_filter_add_card_filter_not
      (s := (Finset.range π.length).filter fun j => π[j]? = some (0, 1)) (fun j => j < i + 1)
    rw [card_up_before hs le_rfl, vertex_of_length_le π le_rfl] at h2
    have h3 : ((Finset.range π.length).filter fun j => π[j]? = some (0, 1)).filter
        (fun j => j < i + 1) = (Finset.range (i + 1)).filter fun j => π[j]? = some (0, 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨-, h⟩, h'⟩
        exact ⟨h', h⟩
      · rintro ⟨h', h⟩
        exact ⟨⟨by omega, h⟩, h'⟩
    have h4 : ((Finset.range π.length).filter fun j => π[j]? = some (0, 1)).filter
        (fun j => ¬ j < i + 1) =
        (Finset.range π.length).filter fun j => i < j ∧ π[j]? = some (0, 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨h0, h⟩, h'⟩
        exact ⟨h0, by omega, h⟩
      · rintro ⟨h0, h', h⟩
        exact ⟨⟨h0, h⟩, by omega⟩
    rw [h3, h4, card_up_before hs (by omega), vertex_succ_of_right hE] at h2
    simp only at h2
    omega
  · rw [if_neg hE]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hE]

/-- The squares of the box whose lower right corner is below the diagonal lie below every Dyck
path. -/
theorem exists_vertex_above_of_level_neg {m n : ℕ} (hm : 0 < m) {π : List (ℕ × ℕ)}
    (hπ : π ∈ dyckPaths m n) {a b : ℕ} (ha : a < m) (hl : ¬ 0 ≤ level m n (a + 1, b)) :
    ∃ i ≤ π.length, (vertex π i).1 = a ∧ b + 1 ≤ (vertex π i).2 := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  obtain ⟨i, hi⟩ := exists_vertex_fst_eq hs (a := a) (by rw [hsum]; exact ha.le)
  obtain ⟨j, -, hE, hj⟩ := exists_right_step hs (i := i) (by rw [hi, hsum]; exact ha)
  have hjl := (List.getElem?_eq_some_iff.1 hE).1
  refine ⟨j, hjl.le, by rw [hj, hi], ?_⟩
  have h1 := hlev (j + 1)
  rw [vertex_succ_of_right hE, hj, hi] at h1
  simp only [level] at h1 hl
  push_cast at h1 hl
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have : (b : ℤ) < (vertex π j).2 := by
    by_contra hcon
    have hcon' := not_lt.1 hcon
    nlinarith
  omega

/-- For coprime `m` and `n`, the area of an `(m, n)`-Dyck path and the number of pairs formed by a
horizontal step and a later vertical step add up to `(m - 1) * (n - 1) / 2`: each such pair is a
unit square between the path and the left and upper sides of the box. -/
theorem area_add_card_right_up_pairs {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n)
    {π : List (ℕ × ℕ)} (hπ : π ∈ dyckPaths m n) :
    area m n π + ((Finset.range π.length ×ˢ Finset.range π.length).filter fun s : ℕ × ℕ =>
        s.1 < s.2 ∧ π[s.1]? = some (1, 0) ∧ π[s.2]? = some (0, 1)).card =
      (m - 1) * (n - 1) / 2 := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  have hB := card_squares_below hs
  have hO := card_right_up_pairs hs
  rw [hsum] at hB hO
  simp only at hB hO
  have hE : ((Finset.range π.length).filter fun i => π[i]? = some (1, 0)).card = m := by
    rw [card_right_before hs le_rfl, vertex_of_length_le π le_rfl, hsum]
  have hsumE : ∑ i ∈ (Finset.range π.length).filter (fun i => π[i]? = some (1, 0)),
        (vertex π i).2 + ∑ i ∈ (Finset.range π.length).filter (fun i => π[i]? = some (1, 0)),
        (n - (vertex π i).2) = m * n := by
    rw [← Finset.sum_add_distrib, ← hE, Finset.card_eq_sum_ones, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (vertex_le_sum π i).2
    rw [hsum] at this
    simp only at this
    omega
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.range m ×ˢ Finset.range n).filter fun c : ℕ × ℕ =>
        ∃ i ≤ π.length, (vertex π i).1 = c.1 ∧ c.2 + 1 ≤ (vertex π i).2)
    (fun c : ℕ × ℕ => 0 ≤ level m n (c.1 + 1, c.2))
  have harea : ((Finset.range m ×ˢ Finset.range n).filter fun c : ℕ × ℕ =>
        ∃ i ≤ π.length, (vertex π i).1 = c.1 ∧ c.2 + 1 ≤ (vertex π i).2).filter
        (fun c : ℕ × ℕ => 0 ≤ level m n (c.1 + 1, c.2)) =
      (Finset.range m ×ˢ Finset.range n).filter fun c : ℕ × ℕ =>
        0 ≤ level m n (c.1 + 1, c.2) ∧
          ∃ i ≤ π.length, (vertex π i).1 = c.1 ∧ c.2 + 1 ≤ (vertex π i).2 := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun c _ => ?_
    exact and_comm
  have hneg : ((Finset.range m ×ˢ Finset.range n).filter fun c : ℕ × ℕ =>
        ∃ i ≤ π.length, (vertex π i).1 = c.1 ∧ c.2 + 1 ≤ (vertex π i).2).filter
        (fun c : ℕ × ℕ => ¬ 0 ≤ level m n (c.1 + 1, c.2)) =
      (Finset.range m ×ˢ Finset.range n).filter fun c : ℕ × ℕ =>
        ¬ 0 ≤ level m n (c.1 + 1, c.2) := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun c hc => ?_
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hc
    exact ⟨fun h => h.2, fun h => ⟨exists_vertex_above_of_level_neg hm hπ hc.1 h, h⟩⟩
  have hbox := Finset.card_filter_add_card_filter_not
    (s := Finset.range m ×ˢ Finset.range n) (fun c : ℕ × ℕ => 0 ≤ level m n (c.1 + 1, c.2))
  rw [Finset.card_product, Finset.card_range, Finset.card_range, card_squares_above hm hn hmn]
    at hbox
  rw [harea, hneg] at hsplit
  unfold area
  omega

/-! ### Outer vertices and `vStar` -/

/-- The lowest `(2, 3)`-path has the two outer vertices `(0, 2)` and `(1, 3)`. -/
theorem outerVertices_two_three_bottom :
    outerVertices [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0)] = {(0, 2), (1, 3)} := by
  decide

/-- The highest path has a single outer vertex, its corner. -/
theorem outerVertices_two_three_top :
    outerVertices [(0, 1), (0, 1), (0, 1), (1, 0), (1, 0)] = {(0, 3)} := by
  decide

/-- A corner where a horizontal step is followed by a vertical one is not an outer vertex. -/
theorem inner_corner_not_mem :
    (1, 2) ∉ outerVertices [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0)] := by
  decide

/-- The end points of a path are not outer vertices. -/
theorem end_points_not_mem :
    (0, 0) ∉ outerVertices [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0)] ∧
      (2, 3) ∉ outerVertices [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0)] := by
  decide

/-- On the lowest `(2, 3)`-path the vertex `(0, 2)` (level `4`) is farther from the diagonal than
`(1, 3)` (level `3`), so `vStar` keeps `(1, 3)` only. -/
theorem vStar_two_three_bottom :
    vStar 2 3 [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0)] = {(1, 3)} := by
  decide

/-- With a single outer vertex `vStar` is empty. -/
theorem vStar_two_three_top : vStar 2 3 [(0, 1), (0, 1), (0, 1), (1, 0), (1, 0)] = ∅ := by
  decide

/-- On the lowest `(3, 2)`-path the farthest outer vertex is the second one, `(1, 2)`. -/
theorem vStar_three_two_bottom :
    vStar 3 2 [(0, 1), (1, 0), (0, 1), (1, 0), (1, 0)] = {(0, 1)} := by
  decide

/-- The lowest `(3, 4)`-path has three outer vertices, of which `(0, 2)` is the farthest. -/
theorem vStar_three_four_bottom :
    outerVertices [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0), (0, 1), (1, 0)] =
        {(0, 2), (1, 3), (2, 4)} ∧
      vStar 3 4 [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0), (0, 1), (1, 0)] = {(1, 3), (2, 4)} := by
  decide

/-- On a `(3, 5)`-path the farthest outer vertex can be the middle one. -/
theorem vStar_three_five :
    vStar 3 5 [(0, 1), (0, 1), (1, 0), (0, 1), (0, 1), (1, 0), (0, 1), (1, 0)] =
      {(0, 2), (2, 5)} := by
  decide

/-- Membership in `outerVertices` spelled out. -/
theorem mem_outerVertices_iff (π : List (ℕ × ℕ)) (v : ℕ × ℕ) :
    v ∈ outerVertices π ↔
      ∃ i, π[i]? = some (0, 1) ∧ π[i + 1]? = some (1, 0) ∧ vertex π (i + 1) = v := by
  unfold outerVertices
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_filter] at hi
    exact ⟨i, hi.2.1, hi.2.2, rfl⟩
  · rintro ⟨i, h1, h2, rfl⟩
    refine ⟨i, ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨(List.getElem?_eq_some_iff.1 h1).1, h1, h2⟩

/-- A Dyck path in a box with positive sides has an outer vertex. -/
theorem outerVertices_nonempty {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {π : List (ℕ × ℕ)}
    (hπ : π ∈ dyckPaths m n) : (outerVertices π).Nonempty := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  have hlen := length_of_mem hπ
  have hex : ∃ j, π[j]? = some (1, 0) := ⟨_, last_step_right hm hn hπ⟩
  classical
  have hj := Nat.find_spec hex
  have hmin := fun k => Nat.find_min hex (m := k)
  set j := Nat.find hex with hjdef
  have hjlt : j < π.length := (List.getElem?_eq_some_iff.1 hj).1
  have hj0 : j ≠ 0 := by
    intro h0
    rw [h0, first_step_up hm hn hπ] at hj
    simp at hj
  have hprev : π[j - 1]? = some (0, 1) := by
    rcases step_cases hs (i := j - 1) (by omega) with h | h
    · exact absurd h (hmin (j - 1) (by omega))
    · exact h
  refine ⟨vertex π (j - 1 + 1), ?_⟩
  unfold outerVertices
  rw [Finset.mem_image]
  refine ⟨j - 1, ?_, rfl⟩
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, hprev, ?_⟩
  have : j - 1 + 1 = j := by omega
  rw [this]
  exact hj

/-- An outer vertex of a Dyck path lies strictly to the left of the right side of the box and
strictly above the diagonal. -/
theorem outerVertex_fst_lt {m n : ℕ} {π : List (ℕ × ℕ)} (hπ : π ∈ dyckPaths m n) {v : ℕ × ℕ}
    (hv : v ∈ outerVertices π) : v.1 < m := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  obtain ⟨i, h1, h2, rfl⟩ := (mem_outerVertices_iff π v).1 hv
  obtain ⟨hi, h2'⟩ := List.getElem?_eq_some_iff.1 h2
  have h3 := vertex_succ π hi
  rw [h2'] at h3
  have h4 := (vertex_le_sum π (i + 1 + 1)).1
  rw [h3, hsum] at h4
  simp at h4
  omega

/-- When `m` and `n` are coprime, the levels of the outer vertices of a Dyck path are pairwise
different. -/
theorem level_injOn_outerVertices {m n : ℕ} (hmn : Nat.Coprime m n) {π : List (ℕ × ℕ)}
    (hπ : π ∈ dyckPaths m n) {v w : ℕ × ℕ} (hv : v ∈ outerVertices π) (hw : w ∈ outerVertices π)
    (h : level m n v = level m n w) : v = w :=
  level_injective hmn (outerVertex_fst_lt hπ hv) (outerVertex_fst_lt hπ hw) h

/-- For coprime `m` and `n` exactly one outer vertex of a Dyck path is left out of `vStar`: the
farthest outer vertex is unique. -/
theorem card_vStar_add_one {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n)
    {π : List (ℕ × ℕ)} (hπ : π ∈ dyckPaths m n) :
    (vStar m n π).card + 1 = (outerVertices π).card := by
  obtain ⟨v₀, hv₀, hmax⟩ :=
    Finset.exists_max_image (outerVertices π) (level m n) (outerVertices_nonempty hm hn hπ)
  have h : vStar m n π = (outerVertices π).erase v₀ := by
    ext v
    unfold vStar
    rw [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hv, w, hw, hlt⟩
      refine ⟨?_, hv⟩
      rintro rfl
      exact absurd (hmax w hw) (not_le.2 hlt)
    · rintro ⟨hne, hv⟩
      refine ⟨hv, v₀, hv₀, lt_of_le_of_ne (hmax v hv) ?_⟩
      intro heq
      exact hne (level_injOn_outerVertices hmn hπ hv hv₀ heq)
  rw [h, Finset.card_erase_of_mem hv₀]
  have := Finset.card_pos.2 ⟨v₀, hv₀⟩
  omega

/-! ### The numbers `k(v)` -/

/-- On the lowest `(2, 3)`-path the line through `(1, 3)` crosses one vertical step, the one from
`(0, 1)` to `(0, 2)`; the step ending at `(1, 3)` itself does not count. -/
theorem kLine_two_three : kLine 2 3 [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0)] (1, 3) = 1 := by
  decide

/-- The line through the farthest outer vertex crosses no step. -/
theorem kLine_two_three_far : kLine 2 3 [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0)] (0, 2) = 0 := by
  decide

/-- The values of `k` at the three outer vertices of the lowest `(3, 4)`-path. -/
theorem kLine_three_four :
    kLine 3 4 [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0), (0, 1), (1, 0)] (0, 2) = 0 ∧
      kLine 3 4 [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0), (0, 1), (1, 0)] (1, 3) = 1 ∧
      kLine 3 4 [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0), (0, 1), (1, 0)] (2, 4) = 2 := by
  decide

/-- The values of `k` at the outer vertices of the lowest `(4, 3)`-path. -/
theorem kLine_four_three :
    kLine 4 3 [(0, 1), (1, 0), (0, 1), (1, 0), (0, 1), (1, 0), (1, 0)] (0, 1) = 2 ∧
      kLine 4 3 [(0, 1), (1, 0), (0, 1), (1, 0), (0, 1), (1, 0), (1, 0)] (1, 2) = 1 ∧
      kLine 4 3 [(0, 1), (1, 0), (0, 1), (1, 0), (0, 1), (1, 0), (1, 0)] (2, 3) = 0 := by
  decide

/-- `k` is also defined at lattice points off the path: the line through `(1, 2)`, a point
between the highest `(2, 3)`-path and the diagonal, crosses the first vertical step. -/
theorem kLine_interior_point :
    kLine 2 3 [(0, 1), (0, 1), (0, 1), (1, 0), (1, 0)] (1, 2) = 1 := by
  decide

/-- At an inner vertex, a corner where the path turns from right to up, the line through the
vertex crosses neither of the two steps that meet there: the vertical step starting at the inner
vertex does not count. -/
theorem kLine_inner_vertex :
    kLine 2 3 [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0)] (1, 2) = 1 ∧
      kLine 3 2 [(0, 1), (1, 0), (0, 1), (1, 0), (1, 0)] (1, 1) = 1 := by
  decide

/-- On every `(3, 4)`-Dyck path the numbers `k` of the vertices in `vStar` have the same sum as the
numbers `k` of the inner vertices, the ends of the horizontal steps that are followed by a vertical
step. -/
theorem sum_kLine_vStar_eq_sum_inner : ∀ π ∈ dyckPaths 3 4,
    ∑ v ∈ vStar 3 4 π, kLine 3 4 π v =
      ∑ v ∈ ((Finset.range π.length).filter fun i =>
        π[i]? = some (1, 0) ∧ π[i + 1]? = some (0, 1)).image fun i => vertex π (i + 1),
        kLine 3 4 π v := by
  decide

/-- On a Dyck path with `m`, `n` coprime, the only vertex on the line through an outer vertex
parallel to the diagonal is that outer vertex. -/
theorem index_of_level_eq {m n : ℕ} (hm : 0 < m) (hmn : Nat.Coprime m n) {π : List (ℕ × ℕ)}
    (hπ : π ∈ dyckPaths m n) {i : ℕ} (h1 : π[i]? = some (0, 1)) (h2 : π[i + 1]? = some (1, 0))
    {j : ℕ} (hj : j ≤ π.length)
    (h : level m n (vertex π j) = level m n (vertex π (i + 1))) : j = i + 1 := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  have hv : vertex π (i + 1) ∈ outerVertices π := (mem_outerVertices_iff π _).2 ⟨i, h1, h2, rfl⟩
  have hi : i + 1 < π.length := (List.getElem?_eq_some_iff.1 h2).1
  have hpos : 0 < level m n (vertex π (i + 1)) := by
    rw [level_vertex_succ_of_up m n h1]
    have := hlev i
    have : (0 : ℤ) < m := by exact_mod_cast hm
    omega
  have hle := vertex_le_sum π j
  rw [hsum] at hle
  have hlt : (vertex π j).1 < m := by
    by_contra hcon
    have hx : (vertex π j).1 = m := by have := hle.1; simp at this; omega
    have hy : ((vertex π j).2 : ℤ) ≤ n := by exact_mod_cast hle.2
    rw [← h] at hpos
    unfold level at hpos
    rw [hx] at hpos
    nlinarith
  have heq := level_injective hmn hlt (outerVertex_fst_lt hπ hv) h
  have e1 := vertex_fst_add_snd hs hj
  have e2 := vertex_fst_add_snd hs (i := i + 1) (by omega)
  rw [heq] at e1
  omega

/-- The number `k(v)` of an outer vertex can also be counted on the horizontal steps: for coprime
`m` and `n`, the line through an outer vertex `v` of a Dyck path parallel to the diagonal crosses
as many horizontal steps as vertical steps. -/
theorem kLine_eq_card_horizontal {m n : ℕ} (hm : 0 < m) (hmn : Nat.Coprime m n)
    {π : List (ℕ × ℕ)} (hπ : π ∈ dyckPaths m n) {v : ℕ × ℕ} (hv : v ∈ outerVertices π) :
    kLine m n π v =
      ((Finset.range π.length).filter fun i =>
        π[i]? = some (1, 0) ∧ level m n (vertex π (i + 1)) < level m n v ∧
          level m n v < level m n (vertex π i)).card := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  obtain ⟨i₀, h1, h2, rfl⟩ := (mem_outerVertices_iff π v).1 hv
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hpos : 0 < level m n (vertex π (i₀ + 1)) := by
    rw [level_vertex_succ_of_up m n h1]
    have := hlev i₀
    omega
  set c := level m n (vertex π (i₀ + 1)) with hc
  have hend : level m n (vertex π π.length) = 0 := by
    rw [vertex_of_length_le π le_rfl, hsum]
    simp [level]; ring
  have hstart : level m n (vertex π 0) = 0 := by
    rw [vertex_zero]; simp [level]
  -- the indicator of being strictly above the line
  let A : ℕ → ℤ := fun j => if c < level m n (vertex π j) then 1 else 0
  have hstep : ∀ j ∈ Finset.range π.length,
      A (j + 1) - A j =
        (if π[j]? = some (0, 1) ∧ level m n (vertex π j) < c ∧ c < level m n (vertex π (j + 1))
          then (1 : ℤ) else 0) -
        (if π[j]? = some (1, 0) ∧ level m n (vertex π (j + 1)) < c ∧ c < level m n (vertex π j)
          then (1 : ℤ) else 0) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hne1 : level m n (vertex π j) = c → j = i₀ + 1 :=
      index_of_level_eq hm hmn hπ h1 h2 (by omega)
    have hne2 : level m n (vertex π (j + 1)) = c → j + 1 = i₀ + 1 :=
      index_of_level_eq hm hmn hπ h1 h2 (by omega)
    have hn' : (0 : ℤ) ≤ n := by positivity
    rcases step_cases hs hj with h | h
    · have hL := level_vertex_succ_of_right m n h
      have hne : level m n (vertex π (j + 1)) ≠ c := by
        intro heq
        have := hne2 heq
        have hj' : j = i₀ := by omega
        rw [hj', h1] at h
        simp at h
      simp only [A, h, true_and]
      split_ifs <;> omega
    · have hL := level_vertex_succ_of_up m n h
      have hne : level m n (vertex π j) ≠ c := by
        intro heq
        have := hne1 heq
        rw [this, h2] at h
        simp at h
      simp only [A, h, true_and]
      split_ifs <;> omega
  have htel : ∑ j ∈ Finset.range π.length, (A (j + 1) - A j) = A π.length - A 0 :=
    Finset.sum_range_sub A π.length
  have hA : A π.length - A 0 = 0 := by
    simp only [A, hend, hstart]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, hA] at htel
  have key : ((kLine m n π (vertex π (i₀ + 1)) : ℕ) : ℤ) =
      (((Finset.range π.length).filter fun i =>
        π[i]? = some (1, 0) ∧ level m n (vertex π (i + 1)) < level m n (vertex π (i₀ + 1)) ∧
          level m n (vertex π (i₀ + 1)) < level m n (vertex π i)).card : ℤ) := by
    unfold kLine
    rw [Finset.card_filter, Finset.card_filter]
    push_cast
    linarith
  exact_mod_cast key

/-- The line through the outer vertex farthest from the diagonal crosses no vertical step: the
number `k` vanishes on the outer vertices that `vStar` leaves out. -/
theorem kLine_eq_zero_of_not_mem_vStar {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {π : List (ℕ × ℕ)}
    (hπ : π ∈ dyckPaths m n) {v : ℕ × ℕ} (hv : v ∈ outerVertices π) (hv' : v ∉ vStar m n π) :
    kLine m n π v = 0 := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hmax : ∀ w ∈ outerVertices π, level m n w ≤ level m n v := by
    intro w hw
    by_contra hcon
    exact hv' (by unfold vStar; exact Finset.mem_filter.2 ⟨hv, w, hw, not_le.1 hcon⟩)
  unfold kLine
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i hi ⟨h1, h2, h3⟩
  rw [Finset.mem_range] at hi
  -- a vertex of greatest level
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (Finset.range (π.length + 1))
    (fun j => level m n (vertex π j)) ⟨0, by simp⟩
  rw [Finset.mem_range] at hj
  have hbig : level m n v < level m n (vertex π j) :=
    lt_of_lt_of_le h3 (hjmax (i + 1) (by rw [Finset.mem_range]; omega))
  have hvpos : 0 < level m n v := lt_of_le_of_lt (hlev i) h2
  have hend : level m n (vertex π π.length) = 0 := by
    rw [vertex_of_length_le π le_rfl, hsum]
    simp [level]; ring
  have hstart : level m n (vertex π 0) = 0 := by
    rw [vertex_zero]; simp [level]
  have hj0 : j ≠ 0 := by rintro rfl; omega
  have hjN : j ≠ π.length := by rintro rfl; omega
  have hprev : π[j - 1]? = some (0, 1) := by
    rcases step_cases hs (i := j - 1) (by omega) with h | h
    · have hL := level_vertex_succ_of_right m n h
      have := hjmax (j - 1) (by rw [Finset.mem_range]; omega)
      have e : j - 1 + 1 = j := by omega
      rw [e] at hL
      omega
    · exact h
  have hnext : π[j]? = some (1, 0) := by
    rcases step_cases hs (i := j) (by omega) with h | h
    · exact h
    · have hL := level_vertex_succ_of_up m n h
      have := hjmax (j + 1) (by rw [Finset.mem_range]; omega)
      omega
  have hjout : vertex π j ∈ outerVertices π := by
    rw [mem_outerVertices_iff]
    refine ⟨j - 1, hprev, ?_, ?_⟩ <;> rw [show j - 1 + 1 = j by omega]
    exact hnext
  exact absurd (hmax _ hjout) (not_le.2 hbig)

/-- Between a vertex below a line parallel to the diagonal and a later vertex on or above it, a
path of unit steps has a vertical step that starts below the line and ends on or above it. -/
theorem exists_up_step_crossing (m n : ℕ) {π : List (ℕ × ℕ)}
    (hs : ∀ s ∈ π, s = (1, 0) ∨ s = (0, 1)) {L : ℤ} {s e : ℕ} (hse : s ≤ e) (he : e ≤ π.length)
    (h1 : level m n (vertex π s) < L) (h2 : L ≤ level m n (vertex π e)) :
    ∃ c, s ≤ c ∧ c < e ∧ π[c]? = some (0, 1) ∧ level m n (vertex π c) < L ∧
      L ≤ level m n (vertex π (c + 1)) := by
  induction e, hse using Nat.le_induction with
  | base => omega
  | succ e hse ih =>
    by_cases h : L ≤ level m n (vertex π e)
    · obtain ⟨c, hc1, hc2, hc3⟩ := ih (by omega) h
      exact ⟨c, hc1, by omega, hc3⟩
    · rcases step_cases hs (i := e) (by omega) with hr | hu
      · have hL := level_vertex_succ_of_right m n hr
        have hn' : (0 : ℤ) ≤ n := by positivity
        omega
      · exact ⟨e, hse, by omega, hu, not_le.1 h, h2⟩

/-- For coprime `m` and `n`, the line through a vertex of `vStar` parallel to the diagonal crosses
a vertical step of the Dyck path: the number `k` is positive on `vStar`. Together with
`kLine_eq_zero_of_not_mem_vStar`, the farthest outer vertex is the only one where it vanishes. -/
theorem kLine_pos_of_mem_vStar {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n)
    {π : List (ℕ × ℕ)} (hπ : π ∈ dyckPaths m n) {v : ℕ × ℕ} (hv : v ∈ vStar m n π) :
    0 < kLine m n π v := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  unfold vStar at hv
  rw [Finset.mem_filter] at hv
  obtain ⟨hvo, w, hw, hlt⟩ := hv
  obtain ⟨a, ha1, ha2, rfl⟩ := (mem_outerVertices_iff π v).1 hvo
  obtain ⟨b, hb1, hb2, rfl⟩ := (mem_outerVertices_iff π w).1 hw
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hblen : b + 1 < π.length := (List.getElem?_eq_some_iff.1 hb2).1
  have halen : a + 1 < π.length := (List.getElem?_eq_some_iff.1 ha2).1
  have hpos : 0 < level m n (vertex π (a + 1)) := by
    rw [level_vertex_succ_of_up m n ha1]
    have := hlev a
    omega
  have hab : a ≠ b := by
    rintro rfl
    exact lt_irrefl _ hlt
  have key : ∃ c, c ≠ a ∧ c < π.length ∧ π[c]? = some (0, 1) ∧
      level m n (vertex π c) < level m n (vertex π (a + 1)) ∧
      level m n (vertex π (a + 1)) ≤ level m n (vertex π (c + 1)) := by
    rcases lt_or_gt_of_ne hab with h | h
    · have hstart : level m n (vertex π (a + 2)) < level m n (vertex π (a + 1)) := by
        rw [level_vertex_succ_of_right m n ha2]
        omega
      obtain ⟨c, hc1, hc2, hc3, hc4, hc5⟩ :=
        exists_up_step_crossing m n hs (s := a + 2) (e := b + 1) (by omega) (by omega) hstart
          hlt.le
      exact ⟨c, by omega, by omega, hc3, hc4, hc5⟩
    · have hstart : level m n (vertex π 0) < level m n (vertex π (a + 1)) := by
        rw [vertex_zero]
        simpa [level] using hpos
      obtain ⟨c, hc1, hc2, hc3, hc4, hc5⟩ :=
        exists_up_step_crossing m n hs (s := 0) (e := b + 1) (by omega) (by omega) hstart hlt.le
      exact ⟨c, by omega, by omega, hc3, hc4, hc5⟩
  obtain ⟨c, hca, hclen, hc3, hc4, hc5⟩ := key
  have hne : level m n (vertex π (c + 1)) ≠ level m n (vertex π (a + 1)) := by
    intro heq
    have := index_of_level_eq hm hmn hπ ha1 ha2 (j := c + 1) (by omega) heq
    omega
  unfold kLine
  rw [Finset.card_pos]
  refine ⟨c, ?_⟩
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨hclen, hc3, hc4, lt_of_le_of_ne hc5 (Ne.symm hne)⟩

/-! ### The number `h₊` -/

/-- On the lowest `(2, 3)`-path the first horizontal step and the last vertical step are met by a
common line parallel to the diagonal. -/
theorem hPlus_two_three_bottom : hPlus 2 3 [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0)] = 1 := by
  decide

/-- When all vertical steps come first there is no pair to count. -/
theorem hPlus_two_three_top : hPlus 2 3 [(0, 1), (0, 1), (0, 1), (1, 0), (1, 0)] = 0 := by
  decide

/-- The values of `h₊` on the three highest of the five `(3, 4)`-paths, from the highest
down. -/
theorem hPlus_three_four :
    hPlus 3 4 [(0, 1), (0, 1), (0, 1), (0, 1), (1, 0), (1, 0), (1, 0)] = 0 ∧
      hPlus 3 4 [(0, 1), (0, 1), (0, 1), (1, 0), (0, 1), (1, 0), (1, 0)] = 1 ∧
      hPlus 3 4 [(0, 1), (0, 1), (0, 1), (1, 0), (1, 0), (0, 1), (1, 0)] = 1 := by
  decide

/-- The values of `h₊` on the two lowest `(3, 4)`-paths. -/
theorem hPlus_three_four_low :
    hPlus 3 4 [(0, 1), (0, 1), (1, 0), (0, 1), (0, 1), (1, 0), (1, 0)] = 2 ∧
      hPlus 3 4 [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0), (0, 1), (1, 0)] = 3 := by
  decide

/-- On the `(4, 3)`-path up, up, right, right, up, right, right both early horizontal steps pair
with the last vertical step. -/
theorem hPlus_four_three :
    hPlus 4 3 [(0, 1), (0, 1), (1, 0), (1, 0), (0, 1), (1, 0), (1, 0)] = 2 := by
  decide

/-- Steps are closed: for `m = n = 3` the horizontal step from `(0, 1)` to `(1, 1)` and the
vertical step from `(1, 2)` to `(1, 3)` share only the line through `(0, 1)` and `(1, 2)`, and the
pair is counted. -/
theorem hPlus_closed_steps : hPlus 3 3 [(0, 1), (1, 0), (0, 1), (0, 1), (1, 0), (1, 0)] = 2 := by
  decide

/-- The exponent `h₊ - (m - 1) * (n - 1) / 2` of Mellit's formula is never positive, and the area
and `h₊` of a Dyck path together are at most `(m - 1) * (n - 1) / 2`. -/
theorem hPlus_add_area_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n)
    {π : List (ℕ × ℕ)} (hπ : π ∈ dyckPaths m n) :
    hPlus m n π + area m n π ≤ (m - 1) * (n - 1) / 2 := by
  have h1 := area_add_card_right_up_pairs hm hn hmn hπ
  have h2 : hPlus m n π ≤ ((Finset.range π.length ×ˢ Finset.range π.length).filter
      fun s : ℕ × ℕ => s.1 < s.2 ∧ π[s.1]? = some (1, 0) ∧ π[s.2]? = some (0, 1)).card := by
    unfold hPlus
    refine Finset.card_le_card fun s hs => ?_
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  omega

/-- A vertical step of a Dyck path starts strictly to the left of the right side of the box. -/
theorem vertex_fst_lt_of_up {m n : ℕ} (hm : 0 < m) {π : List (ℕ × ℕ)} (hπ : π ∈ dyckPaths m n)
    {j : ℕ} (hj : π[j]? = some (0, 1)) : (vertex π j).1 < m := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  have hjlen : j < π.length := (List.getElem?_eq_some_iff.1 hj).1
  have h1 := vertex_le_sum π j
  have h2 := vertex_le_sum π (j + 1)
  rw [hsum] at h1 h2
  have h3 := vertex_succ_of_up hj
  have h4 := hlev j
  by_contra hcon
  have hx : (vertex π j).1 = m := by have := h1.1; simp at this; omega
  have hy : (vertex π j).2 + 1 ≤ n := by
    have := h2.2
    rw [h3] at this
    simpa using this
  unfold level at h4
  rw [hx] at h4
  have hy' : ((vertex π j).2 : ℤ) + 1 ≤ n := by exact_mod_cast hy
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  nlinarith

/-- For coprime `m` and `n` it makes no difference to `h₊` of a Dyck path whether steps are taken
with or without their end points: no line parallel to the diagonal meets a horizontal step and a
later vertical step only at end points, so `h₊` is also the number of pairs whose open steps are
met by a common line. -/
theorem hPlus_eq_card_open {m n : ℕ} (hm : 0 < m) (hmn : Nat.Coprime m n) {π : List (ℕ × ℕ)}
    (hπ : π ∈ dyckPaths m n) :
    hPlus m n π =
      ((Finset.range π.length ×ˢ Finset.range π.length).filter fun s =>
        s.1 < s.2 ∧ π[s.1]? = some (1, 0) ∧ π[s.2]? = some (0, 1) ∧
          level m n (vertex π s.2) < level m n (vertex π s.1) ∧
          level m n (vertex π (s.1 + 1)) < level m n (vertex π (s.2 + 1))).card := by
  obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m n π).1 hπ
  unfold hPlus
  congr 1
  refine Finset.filter_congr fun s _ => ?_
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hx := vertex_fst_lt_of_up hm hπ h3
    have e1 := vertex_succ_of_right h2
    have e2 := vertex_succ_of_up h3
    have hmono := vertex_mono π (i := s.1 + 1) (j := s.2) (by omega)
    refine ⟨h1, h2, h3, lt_of_le_of_ne h4 ?_, lt_of_le_of_ne h5 ?_⟩
    · intro heq
      have := level_injective hmn hx (by rw [e1] at hmono; simp at hmono; omega) heq
      rw [this] at hmono
      rw [e1] at hmono
      simp at hmono
    · intro heq
      have := level_injective hmn (by omega) (by rw [e2]; simpa using hx) heq
      rw [this, e2] at hmono
      simp at hmono
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4.le, h5.le⟩

/-! ### Boxes of height one and two -/

/-- A path of horizontal and vertical unit steps that does not rise consists of horizontal
steps. -/
theorem eq_replicate_of_sum_snd {L : List (ℕ × ℕ)} (hs : ∀ s ∈ L, s = (1, 0) ∨ s = (0, 1))
    (h : L.sum.2 = 0) : L = List.replicate L.sum.1 (1, 0) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ha := hs a (by simp)
    have hL : ∀ s ∈ L, s = (1, 0) ∨ s = (0, 1) := fun s hs' => hs s (by simp [hs'])
    rcases ha with rfl | rfl
    · have h' : L.sum.2 = 0 := by simpa using h
      have := ih hL h'
      rw [List.sum_cons, Prod.fst_add, Nat.add_comm, List.replicate_succ]
      exact congrArg _ this
    · simp at h

/-- The vertices of the path that goes up once and then `m` times to the right. -/
theorem vertex_up_right (m i : ℕ) :
    vertex ((0, 1) :: List.replicate m (1, 0)) (i + 1) = (min i m, 1) := by
  rw [vertex, List.take_succ_cons, List.sum_cons, List.take_replicate, List.sum_replicate]
  ext <;> simp

/-- In a box of height one there is exactly one Dyck path: up once, then to the right. -/
theorem dyckPaths_height_one {m : ℕ} (hm : 1 ≤ m) :
    dyckPaths m 1 = {(0, 1) :: List.replicate m (1, 0)} := by
  ext π
  rw [Finset.mem_singleton]
  constructor
  · intro hπ
    obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff m 1 π).1 hπ
    have h0 := first_step_up (by omega) (by omega) hπ
    cases π with
    | nil => simp at h0
    | cons a L =>
      have ha : a = (0, 1) := by simpa using h0
      subst ha
      have hL : ∀ s ∈ L, s = (1, 0) ∨ s = (0, 1) := fun s hs' => hs s (by simp [hs'])
      rw [List.sum_cons] at hsum
      have h1 : L.sum.1 = m := by simpa using congrArg Prod.fst hsum
      have h2 : L.sum.2 = 0 := by simpa using congrArg Prod.snd hsum
      rw [eq_replicate_of_sum_snd hL h2, h1]
  · rintro rfl
    rw [mem_dyckPaths_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      rw [List.mem_cons, List.mem_replicate] at hs
      rcases hs with rfl | ⟨-, rfl⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rw [List.sum_cons, List.sum_replicate]
      ext <;> simp
    · intro i
      cases i with
      | zero => rw [vertex_zero]; simp [level]
      | succ i =>
        rw [vertex_up_right]
        simp only [level, Nat.cast_one, mul_one, one_mul, sub_nonneg, Nat.cast_le]
        exact min_le_right i m

/-- The path in a box of height one encloses no square, has no pair counted by `h₊`, and has
only one outer vertex. -/
theorem statistics_height_one (m : ℕ) :
    area m 1 ((0, 1) :: List.replicate m (1, 0)) = 0 ∧
      hPlus m 1 ((0, 1) :: List.replicate m (1, 0)) = 0 ∧
      vStar m 1 ((0, 1) :: List.replicate m (1, 0)) = ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [area, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hc ⟨h, -⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hc
    have hy : y = 0 := by omega
    subst hy
    simp only [level, Nat.cast_zero, mul_zero, one_mul, Nat.cast_one, zero_sub] at h
    have : (0 : ℤ) ≤ ((x + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
    omega
  · rw [hPlus, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ - ⟨hxy, -, hy, -⟩
    cases y with
    | zero => exact absurd hxy (Nat.not_lt_zero _)
    | succ y =>
      rw [List.getElem?_cons_succ, List.getElem?_replicate] at hy
      split_ifs at hy
      simp at hy
  · rw [vStar, Finset.filter_eq_empty_iff]
    rintro v hv ⟨w, hw, hvw⟩
    have key : ∀ u ∈ outerVertices ((0, 1) :: List.replicate m (1, 0)),
        u = vertex ((0, 1) :: List.replicate m (1, 0)) 1 := by
      intro u hu
      obtain ⟨i, h1, -, rfl⟩ := (mem_outerVertices_iff _ _).1 hu
      cases i with
      | zero => rfl
      | succ i =>
        rw [List.getElem?_cons_succ, List.getElem?_replicate] at h1
        split_ifs at h1
        simp at h1
    rw [key v hv, key w hw] at hvw
    exact lt_irrefl _ hvw

/-- A path of horizontal and vertical unit steps that rises by one consists of horizontal steps
around a single vertical step. -/
theorem eq_replicate_append_of_sum_snd {L : List (ℕ × ℕ)}
    (hs : ∀ s ∈ L, s = (1, 0) ∨ s = (0, 1)) (h : L.sum.2 = 1) :
    ∃ s c, s + c = L.sum.1 ∧
      L = List.replicate s (1, 0) ++ (0, 1) :: List.replicate c (1, 0) := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    have ha := hs a (by simp)
    have hL : ∀ s ∈ L, s = (1, 0) ∨ s = (0, 1) := fun s hs' => hs s (by simp [hs'])
    rcases ha with rfl | rfl
    · have h' : L.sum.2 = 1 := by simpa using h
      obtain ⟨s, c, hsc, hL'⟩ := ih hL h'
      refine ⟨s + 1, c, ?_, ?_⟩
      · simp; omega
      · rw [List.replicate_succ, List.cons_append, ← hL']
    · have h' : L.sum.2 = 0 := by simpa using h
      refine ⟨0, L.sum.1, ?_, ?_⟩
      · simp
      · rw [List.replicate_zero, List.nil_append, ← eq_replicate_of_sum_snd hL h']

/-- The steps of the path that goes up, `s` times to the right, up again and `c` times to the
right. -/
theorem getElem?_up_right_up_right (s c i : ℕ) :
    ((0, 1) :: (List.replicate s (1, 0) ++ (0, 1) :: List.replicate c (1, 0)))[i]? =
      if i = 0 ∨ i = s + 1 then some ((0 : ℕ), (1 : ℕ))
      else if i ≤ s + c + 1 then some (1, 0) else none := by
  cases i with
  | zero => simp
  | succ i =>
    rw [List.getElem?_cons_succ, List.getElem?_append]
    simp only [List.length_replicate, List.getElem?_replicate]
    by_cases h1 : i < s
    · have h2 : i ≠ s := by omega
      have h3 : i ≤ s + c := by omega
      simp [h1, h2, h3]
    · rw [if_neg h1]
      by_cases h2 : i = s
      · subst h2; simp
      · obtain ⟨d, rfl⟩ : ∃ d, i = s + (d + 1) := ⟨i - s - 1, by omega⟩
        have : s + (d + 1) - s = d + 1 := by omega
        rw [this, List.getElem?_cons_succ, List.getElem?_replicate]
        by_cases h3 : d < c
        · have h5 : s + (d + 1) + 1 ≤ s + c + 1 := by omega
          simp [h3, h5]
        · have h5 : ¬(s + (d + 1) + 1 ≤ s + c + 1) := by omega
          simp [h3, h5]

/-- The vertices of the path that goes up, `s` times to the right, up again and `c` times to the
right. -/
theorem vertex_up_right_up_right (s c i : ℕ) :
    vertex ((0, 1) :: (List.replicate s (1, 0) ++ (0, 1) :: List.replicate c (1, 0))) i =
      if i = 0 then (0, 0) else if i ≤ s + 1 then (i - 1, 1) else (min (i - 2) (s + c), 2) := by
  cases i with
  | zero => simp [vertex_zero]
  | succ i =>
    rw [vertex, List.take_succ_cons, List.sum_cons, List.take_append, List.sum_append,
      List.take_replicate, List.sum_replicate, List.length_replicate]
    by_cases h1 : i ≤ s
    · have h2 : i - s = 0 := by omega
      rw [h2, List.take_zero, List.sum_nil]
      simp [h1]
    · obtain ⟨d, rfl⟩ : ∃ d, i = s + (d + 1) := ⟨i - s - 1, by omega⟩
      have h2 : s + (d + 1) - s = d + 1 := by omega
      rw [h2, List.take_succ_cons, List.sum_cons, List.take_replicate, List.sum_replicate]
      have h3 : ¬(s + (d + 1) + 1 ≤ s + 1) := by omega
      have h4 : s + (d + 1) + 1 - 2 = s + d := by omega
      rw [if_neg (by omega), if_neg h3, h4]
      ext
      · simp only [Prod.fst_add, smul_eq_mul, Prod.smul_fst, mul_one, zero_add]
        omega
      · simp

/-- The vertical steps of that path are the first one and the one after the first `s` horizontal
steps. -/
theorem getElem?_up_right_up_right_eq_up (s c i : ℕ) :
    ((0, 1) :: (List.replicate s (1, 0) ++ (0, 1) :: List.replicate c (1, 0)))[i]? =
        some ((0 : ℕ), (1 : ℕ)) ↔ i = 0 ∨ i = s + 1 := by
  rw [getElem?_up_right_up_right]
  by_cases h : i = 0 ∨ i = s + 1
  · simp [h]
  · rw [if_neg h]
    by_cases h' : i ≤ s + c + 1
    · simp [h, h']
    · simp [h, h']

/-- The horizontal steps of that path are all the others. -/
theorem getElem?_up_right_up_right_eq_right (s c i : ℕ) :
    ((0, 1) :: (List.replicate s (1, 0) ++ (0, 1) :: List.replicate c (1, 0)))[i]? =
        some ((1 : ℕ), (0 : ℕ)) ↔ i ≠ 0 ∧ i ≠ s + 1 ∧ i ≤ s + c + 1 := by
  rw [getElem?_up_right_up_right]
  by_cases h : i = 0 ∨ i = s + 1
  · rw [if_pos h]
    simp only [Option.some.injEq, Prod.mk.injEq, zero_ne_one, one_ne_zero, and_self, false_iff]
    omega
  · rw [if_neg h]
    by_cases h' : i ≤ s + c + 1
    · simp only [if_pos h', true_iff]
      omega
    · simp only [if_neg h']
      constructor
      · intro h''
        exact absurd h'' (by simp)
      · intro h''
        omega

/-- In a box of height two and width `2 r + 1` the Dyck paths go up, `s ≤ r` times to the right,
up again, and to the right up to the end. -/
theorem dyckPaths_height_two (r : ℕ) :
    dyckPaths (2 * r + 1) 2 = (Finset.range (r + 1)).image fun s =>
      (0, 1) :: (List.replicate s (1, 0) ++ (0, 1) :: List.replicate (2 * r + 1 - s) (1, 0)) := by
  ext π
  rw [Finset.mem_image]
  constructor
  · intro hπ
    obtain ⟨hs, hsum, hlev⟩ := (mem_dyckPaths_iff _ 2 π).1 hπ
    have h0 := first_step_up (by omega) (by omega) hπ
    cases π with
    | nil => simp at h0
    | cons a L =>
      have ha : a = (0, 1) := by simpa using h0
      subst ha
      have hL : ∀ s ∈ L, s = (1, 0) ∨ s = (0, 1) := fun s hs' => hs s (by simp [hs'])
      rw [List.sum_cons] at hsum
      have h1 : L.sum.1 = 2 * r + 1 := by simpa using congrArg Prod.fst hsum
      have h2 : L.sum.2 = 1 := by
        have := congrArg Prod.snd hsum
        simp only [Prod.snd_add] at this
        omega
      obtain ⟨s, c, hsc, rfl⟩ := eq_replicate_append_of_sum_snd hL h2
      have h3 := hlev (s + 1)
      rw [vertex_up_right_up_right, if_neg (by omega), if_pos le_rfl] at h3
      simp only [level, Nat.add_sub_cancel] at h3
      push_cast at h3
      refine ⟨s, Finset.mem_range.2 (by omega), ?_⟩
      have : c = 2 * r + 1 - s := by omega
      rw [this]
  · rintro ⟨s, hs, rfl⟩
    rw [Finset.mem_range] at hs
    rw [mem_dyckPaths_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hx
      rcases hx with rfl | ⟨-, rfl⟩ | rfl | ⟨-, rfl⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rw [List.sum_cons, List.sum_append, List.sum_cons, List.sum_replicate, List.sum_replicate]
      ext
      · simp only [Prod.fst_add, smul_eq_mul, Prod.smul_fst, mul_one, zero_add]
        omega
      · simp
    · intro i
      rw [vertex_up_right_up_right]
      split_ifs with h1 h2
      · simp [level]
      · simp only [level]
        push_cast
        omega
      · simp only [level]
        push_cast
        omega

/-- The pairs formed by a horizontal step and a later vertical step of that path: the first `s`
horizontal steps, each with the second vertical step. -/
theorem right_up_pairs_height_two (s c : ℕ) :
    ((Finset.range ((0, 1) :: (List.replicate s (1, 0) ++
          (0, 1) :: List.replicate c (1, 0))).length ×ˢ
        Finset.range ((0, 1) :: (List.replicate s (1, 0) ++
          (0, 1) :: List.replicate c (1, 0))).length).filter fun x : ℕ × ℕ =>
        x.1 < x.2 ∧
          ((0, 1) :: (List.replicate s (1, 0) ++ (0, 1) :: List.replicate c (1, 0)))[x.1]? =
            some ((1 : ℕ), (0 : ℕ)) ∧
          ((0, 1) :: (List.replicate s (1, 0) ++ (0, 1) :: List.replicate c (1, 0)))[x.2]? =
            some ((0 : ℕ), (1 : ℕ))) =
      (Finset.Icc 1 s).image fun i => (i, s + 1) := by
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
    Finset.mem_Icc, Prod.mk.injEq, getElem?_up_right_up_right_eq_up,
    getElem?_up_right_up_right_eq_right, List.length_cons, List.length_append,
    List.length_replicate]
  constructor
  · rintro ⟨-, hxy, ⟨h1, h2, -⟩, h3⟩
    exact ⟨x, by omega, rfl, by omega⟩
  · rintro ⟨i, hi, rfl, rfl⟩
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- The number `h₊` of the Dyck path with the second vertical step after `s ≤ r` horizontal
ones is `s`. -/
theorem hPlus_height_two {r s : ℕ} (hs : s ≤ r) :
    hPlus (2 * r + 1) 2 ((0, 1) :: (List.replicate s (1, 0) ++
      (0, 1) :: List.replicate (2 * r + 1 - s) (1, 0))) = s := by
  have h : ∀ x ∈ Finset.range ((0, 1) :: (List.replicate s (1, 0) ++
          (0, 1) :: List.replicate (2 * r + 1 - s) (1, 0))).length ×ˢ
        Finset.range ((0, 1) :: (List.replicate s (1, 0) ++
          (0, 1) :: List.replicate (2 * r + 1 - s) (1, 0))).length,
      (x.1 < x.2 ∧
        ((0, 1) :: (List.replicate s (1, 0) ++
          (0, 1) :: List.replicate (2 * r + 1 - s) (1, 0)))[x.1]? = some ((1 : ℕ), (0 : ℕ)) ∧
        ((0, 1) :: (List.replicate s (1, 0) ++
          (0, 1) :: List.replicate (2 * r + 1 - s) (1, 0)))[x.2]? = some ((0 : ℕ), (1 : ℕ)) ∧
        level (2 * r + 1) 2 (vertex ((0, 1) :: (List.replicate s (1, 0) ++
            (0, 1) :: List.replicate (2 * r + 1 - s) (1, 0))) x.2) ≤
          level (2 * r + 1) 2 (vertex ((0, 1) :: (List.replicate s (1, 0) ++
            (0, 1) :: List.replicate (2 * r + 1 - s) (1, 0))) x.1) ∧
        level (2 * r + 1) 2 (vertex ((0, 1) :: (List.replicate s (1, 0) ++
            (0, 1) :: List.replicate (2 * r + 1 - s) (1, 0))) (x.1 + 1)) ≤
          level (2 * r + 1) 2 (vertex ((0, 1) :: (List.replicate s (1, 0) ++
            (0, 1) :: List.replicate (2 * r + 1 - s) (1, 0))) (x.2 + 1))) ↔
      (x.1 < x.2 ∧
        ((0, 1) :: (List.replicate s (1, 0) ++
          (0, 1) :: List.replicate (2 * r + 1 - s) (1, 0)))[x.1]? = some ((1 : ℕ), (0 : ℕ)) ∧
        ((0, 1) :: (List.replicate s (1, 0) ++
          (0, 1) :: List.replicate (2 * r + 1 - s) (1, 0)))[x.2]? = some ((0 : ℕ), (1 : ℕ))) := by
    rintro ⟨x, y⟩ -
    constructor
    · rintro ⟨h1, h2, h3, -⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, h3, ?_, ?_⟩
      · rw [getElem?_up_right_up_right_eq_up] at h3
        rw [getElem?_up_right_up_right_eq_right] at h2
        have hy : y = s + 1 := by omega
        subst hy
        rw [vertex_up_right_up_right, vertex_up_right_up_right, if_neg (by omega),
          if_pos le_rfl, if_neg h2.1, if_pos (by omega)]
        simp only [level]
        push_cast
        omega
      · rw [getElem?_up_right_up_right_eq_up] at h3
        rw [getElem?_up_right_up_right_eq_right] at h2
        have hy : y = s + 1 := by omega
        subst hy
        rw [vertex_up_right_up_right, vertex_up_right_up_right, if_neg (by omega),
          if_pos (by omega), if_neg (by omega), if_neg (by omega)]
        simp only [level]
        push_cast
        omega
  rw [hPlus, Finset.filter_congr h, right_up_pairs_height_two, Finset.card_image_of_injective _
    fun i j hij => (Prod.mk.inj hij).1, Nat.card_Icc]
  omega

/-- The area of the Dyck path with the second vertical step after `s ≤ r` horizontal ones is
`r - s`. -/
theorem area_height_two {r s : ℕ} (hs : s ≤ r) :
    area (2 * r + 1) 2 ((0, 1) :: (List.replicate s (1, 0) ++
      (0, 1) :: List.replicate (2 * r + 1 - s) (1, 0))) = r - s := by
  have hmem : ((0, 1) :: (List.replicate s (1, 0) ++
      (0, 1) :: List.replicate (2 * r + 1 - s) (1, 0))) ∈ dyckPaths (2 * r + 1) 2 := by
    rw [dyckPaths_height_two]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))
  have h := area_add_card_right_up_pairs (by omega) (by omega) (by simp) hmem
  rw [right_up_pairs_height_two, Finset.card_image_of_injective _
    fun i j hij => (Prod.mk.inj hij).1, Nat.card_Icc] at h
  have h2 : (2 * r + 1 - 1) * (2 - 1) / 2 = r := by
    rw [Nat.add_sub_cancel, Nat.mul_one, Nat.mul_div_cancel_left _ (by omega)]
  omega

/-- The set `v*` of the Dyck path with the second vertical step after `s ≤ r` horizontal ones:
empty for `s = 0`, when the path has one outer vertex, and otherwise the outer vertex `(0, 1)`,
the other outer vertex `(s, 2)` being farther from the diagonal. -/
theorem vStar_height_two {r s : ℕ} (hs : s ≤ r) :
    vStar (2 * r + 1) 2 ((0, 1) :: (List.replicate s (1, 0) ++
      (0, 1) :: List.replicate (2 * r + 1 - s) (1, 0))) = if s = 0 then ∅ else {(0, 1)} := by
  ext v
  rw [vStar, Finset.mem_filter, mem_outerVertices_iff]
  constructor
  · rintro ⟨⟨i, h1, h2, rfl⟩, w, hw, hlt⟩
    obtain ⟨i', h1', h2', rfl⟩ := (mem_outerVertices_iff _ _).1 hw
    rw [getElem?_up_right_up_right_eq_up] at h1 h1'
    rw [getElem?_up_right_up_right_eq_right] at h2 h2'
    rcases h1 with rfl | rfl
    · have hs0 : s ≠ 0 := by omega
      rw [if_neg hs0, Finset.mem_singleton, vertex_up_right_up_right, if_neg (by omega),
        if_pos (by omega)]
    · exfalso
      rcases h1' with rfl | rfl
      · rw [vertex_up_right_up_right, vertex_up_right_up_right, if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_pos (by omega)] at hlt
        simp only [level] at hlt
        push_cast at hlt
        omega
      · exact lt_irrefl _ hlt
  · intro hv
    have hs0 : s ≠ 0 := by
      rintro rfl
      simp at hv
    rw [if_neg hs0, Finset.mem_singleton] at hv
    subst hv
    refine ⟨⟨0, ?_, ?_, ?_⟩, (s, 2), ?_, ?_⟩
    · rw [getElem?_up_right_up_right_eq_up]
      exact Or.inl rfl
    · rw [getElem?_up_right_up_right_eq_right]
      omega
    · rw [vertex_up_right_up_right, if_neg (by omega), if_pos (by omega)]
    · rw [mem_outerVertices_iff]
      refine ⟨s + 1, ?_, ?_, ?_⟩
      · rw [getElem?_up_right_up_right_eq_up]
        exact Or.inr rfl
      · rw [getElem?_up_right_up_right_eq_right]
        omega
      · rw [vertex_up_right_up_right, if_neg (by omega), if_neg (by omega), Prod.mk.injEq]
        exact ⟨by omega, rfl⟩
    · simp only [level]
      push_cast
      omega

/-- The line through the outer vertex `(0, 1)` parallel to the diagonal crosses one vertical
step of the Dyck path with the second vertical step after `s` horizontal ones, `1 ≤ s ≤ r`:
the second vertical step. -/
theorem kLine_height_two {r s : ℕ} (hs : s ≤ r) (hs0 : s ≠ 0) :
    kLine (2 * r + 1) 2 ((0, 1) :: (List.replicate s (1, 0) ++
      (0, 1) :: List.replicate (2 * r + 1 - s) (1, 0))) (0, 1) = 1 := by
  have h : ((Finset.range ((0, 1) :: (List.replicate s (1, 0) ++
        (0, 1) :: List.replicate (2 * r + 1 - s) (1, 0))).length).filter fun i =>
      ((0, 1) :: (List.replicate s (1, 0) ++
        (0, 1) :: List.replicate (2 * r + 1 - s) (1, 0)))[i]? = some ((0 : ℕ), (1 : ℕ)) ∧
      level (2 * r + 1) 2 (vertex ((0, 1) :: (List.replicate s (1, 0) ++
        (0, 1) :: List.replicate (2 * r + 1 - s) (1, 0))) i) < level (2 * r + 1) 2 (0, 1) ∧
      level (2 * r + 1) 2 (0, 1) < level (2 * r + 1) 2 (vertex ((0, 1) ::
        (List.replicate s (1, 0) ++ (0, 1) :: List.replicate (2 * r + 1 - s) (1, 0))) (i + 1))) =
      {s + 1} := by
    ext i
    rw [Finset.mem_filter, Finset.mem_singleton, Finset.mem_range,
      getElem?_up_right_up_right_eq_up]
    constructor
    · rintro ⟨-, h1 | h1, h2, h3⟩
      · exfalso
        subst h1
        rw [vertex_up_right_up_right, if_neg (by omega), if_pos (by omega)] at h3
        exact lt_irrefl _ h3
      · exact h1
    · rintro rfl
      refine ⟨?_, Or.inr rfl, ?_, ?_⟩
      · simp only [List.length_cons, List.length_append, List.length_replicate]
        omega
      · rw [vertex_up_right_up_right, if_neg (by omega), if_pos (by omega)]
        simp only [level]
        push_cast
        omega
      · rw [vertex_up_right_up_right, if_neg (by omega), if_neg (by omega)]
        simp only [level]
        push_cast
        omega
  rw [kLine, h, Finset.card_singleton]

/-- Different numbers of horizontal steps between the two vertical ones give different paths. -/
theorem up_right_up_right_injective (m : ℕ) :
    Function.Injective fun s => ((0 : ℕ), (1 : ℕ)) :: (List.replicate s (1, 0) ++
      (0, 1) :: List.replicate (m - s) (1, 0)) := by
  intro s s' h
  have h1 := (getElem?_up_right_up_right_eq_up s (m - s) (s + 1)).2 (Or.inr rfl)
  simp only at h
  rw [h, getElem?_up_right_up_right_eq_up] at h1
  omega

/-- In a box of height two and width `2 r + 1` there are `r + 1` Dyck paths, the rational
Catalan number of `2 r + 1` and `2`. -/
theorem card_dyckPaths_height_two (r : ℕ) : (dyckPaths (2 * r + 1) 2).card = r + 1 := by
  rw [dyckPaths_height_two, Finset.card_image_of_injective _ (up_right_up_right_injective _),
    Finset.card_range]

/-! ### The sum over Dyck paths in Mellit's formula -/

/-- The sum in Mellit's formula for the trefoil `T(2, 3)`: `q + t - a`. -/
theorem mellit_sum_two_three {K : Type*} [Field K] (q t a : K) (hq : q ≠ 0) :
    ∑ π ∈ dyckPaths 2 3, t ^ area 2 3 π * q ^ hPlus 2 3 π *
        ∏ v ∈ vStar 2 3 π, (1 - a * q ^ (-(kLine 2 3 π v : ℤ))) = q + t - a := by
  rw [dyckPaths_two_three, Finset.sum_insert (by decide), Finset.sum_singleton]
  have e1 : area 2 3 [(0, 1), (0, 1), (0, 1), (1, 0), (1, 0)] = 1 := by decide
  have e2 : area 2 3 [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0)] = 0 := by decide
  have e3 : hPlus 2 3 [(0, 1), (0, 1), (0, 1), (1, 0), (1, 0)] = 0 := by decide
  have e4 : hPlus 2 3 [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0)] = 1 := by decide
  have e5 : vStar 2 3 [(0, 1), (0, 1), (0, 1), (1, 0), (1, 0)] = ∅ := by decide
  have e6 : vStar 2 3 [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0)] = {(1, 3)} := by decide
  have e7 : kLine 2 3 [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0)] (1, 3) = 1 := by decide
  rw [e1, e2, e3, e4, e5, e6, Finset.prod_empty, Finset.prod_singleton, e7]
  simp only [Nat.cast_one, zpow_neg, zpow_one, pow_one, pow_zero]
  field_simp
  ring

/-- The sum in Mellit's formula for the torus knot `T(3, 4)`. -/
theorem mellit_sum_three_four {K : Type*} [Field K] (q t a : K) (hq : q ≠ 0) :
    ∑ π ∈ dyckPaths 3 4, t ^ area 3 4 π * q ^ hPlus 3 4 π *
        ∏ v ∈ vStar 3 4 π, (1 - a * q ^ (-(kLine 3 4 π v : ℤ))) =
      q ^ 3 + q ^ 2 * t + q * t + q * t ^ 2 + t ^ 3
        - a * (q ^ 2 + q + q * t + t + t ^ 2) + a ^ 2 := by
  rw [dyckPaths_three_four, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have a1 : area 3 4 [(0, 1), (0, 1), (0, 1), (0, 1), (1, 0), (1, 0), (1, 0)] = 3 := by decide
  have a2 : area 3 4 [(0, 1), (0, 1), (0, 1), (1, 0), (0, 1), (1, 0), (1, 0)] = 2 := by decide
  have a3 : area 3 4 [(0, 1), (0, 1), (0, 1), (1, 0), (1, 0), (0, 1), (1, 0)] = 1 := by decide
  have a4 : area 3 4 [(0, 1), (0, 1), (1, 0), (0, 1), (0, 1), (1, 0), (1, 0)] = 1 := by decide
  have a5 : area 3 4 [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0), (0, 1), (1, 0)] = 0 := by decide
  have h1 : hPlus 3 4 [(0, 1), (0, 1), (0, 1), (0, 1), (1, 0), (1, 0), (1, 0)] = 0 := by decide
  have h2 : hPlus 3 4 [(0, 1), (0, 1), (0, 1), (1, 0), (0, 1), (1, 0), (1, 0)] = 1 := by decide
  have h3 : hPlus 3 4 [(0, 1), (0, 1), (0, 1), (1, 0), (1, 0), (0, 1), (1, 0)] = 1 := by decide
  have h4 : hPlus 3 4 [(0, 1), (0, 1), (1, 0), (0, 1), (0, 1), (1, 0), (1, 0)] = 2 := by decide
  have h5 : hPlus 3 4 [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0), (0, 1), (1, 0)] = 3 := by decide
  have v1 : vStar 3 4 [(0, 1), (0, 1), (0, 1), (0, 1), (1, 0), (1, 0), (1, 0)] = ∅ := by decide
  have v2 : vStar 3 4 [(0, 1), (0, 1), (0, 1), (1, 0), (0, 1), (1, 0), (1, 0)] = {(1, 4)} := by
    decide
  have v3 : vStar 3 4 [(0, 1), (0, 1), (0, 1), (1, 0), (1, 0), (0, 1), (1, 0)] = {(2, 4)} := by
    decide
  have v4 : vStar 3 4 [(0, 1), (0, 1), (1, 0), (0, 1), (0, 1), (1, 0), (1, 0)] = {(0, 2)} := by
    decide
  have v5 : vStar 3 4 [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0), (0, 1), (1, 0)] =
      {(1, 3), (2, 4)} := by decide
  have k2 : kLine 3 4 [(0, 1), (0, 1), (0, 1), (1, 0), (0, 1), (1, 0), (1, 0)] (1, 4) = 1 := by
    decide
  have k3 : kLine 3 4 [(0, 1), (0, 1), (0, 1), (1, 0), (1, 0), (0, 1), (1, 0)] (2, 4) = 1 := by
    decide
  have k4 : kLine 3 4 [(0, 1), (0, 1), (1, 0), (0, 1), (0, 1), (1, 0), (1, 0)] (0, 2) = 1 := by
    decide
  have k5 : kLine 3 4 [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0), (0, 1), (1, 0)] (1, 3) = 1 := by
    decide
  have k6 : kLine 3 4 [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0), (0, 1), (1, 0)] (2, 4) = 2 := by
    decide
  rw [a1, a2, a3, a4, a5, h1, h2, h3, h4, h5, v1, v2, v3, v4, v5, Finset.prod_empty,
    Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_singleton, k2, k3, k4, k5, k6]
  simp only [Nat.cast_one, Nat.cast_ofNat, zpow_neg, zpow_one, pow_one, pow_zero]
  field_simp
  ring

/-- The sum in Mellit's formula for the torus knot `T(2 r + 1, 2)`:
`t ^ r + t ^ (r - 1) q + ⋯ + q ^ r - a (t ^ (r - 1) + t ^ (r - 2) q + ⋯ + q ^ (r - 1))`. -/
theorem mellit_sum_height_two {K : Type*} [Field K] (q t a : K) (hq : q ≠ 0) (r : ℕ) :
    ∑ π ∈ dyckPaths (2 * r + 1) 2, t ^ area (2 * r + 1) 2 π * q ^ hPlus (2 * r + 1) 2 π *
        ∏ v ∈ vStar (2 * r + 1) 2 π, (1 - a * q ^ (-(kLine (2 * r + 1) 2 π v : ℤ))) =
      ∑ s ∈ Finset.range (r + 1), t ^ (r - s) * q ^ s -
        a * ∑ s ∈ Finset.range r, t ^ (r - 1 - s) * q ^ s := by
  have hterm : ∀ s ∈ Finset.range (r + 1),
      t ^ area (2 * r + 1) 2 ((0, 1) :: (List.replicate s (1, 0) ++
            (0, 1) :: List.replicate (2 * r + 1 - s) (1, 0))) *
          q ^ hPlus (2 * r + 1) 2 ((0, 1) :: (List.replicate s (1, 0) ++
            (0, 1) :: List.replicate (2 * r + 1 - s) (1, 0))) *
        ∏ v ∈ vStar (2 * r + 1) 2 ((0, 1) :: (List.replicate s (1, 0) ++
            (0, 1) :: List.replicate (2 * r + 1 - s) (1, 0))),
          (1 - a * q ^ (-(kLine (2 * r + 1) 2 ((0, 1) :: (List.replicate s (1, 0) ++
            (0, 1) :: List.replicate (2 * r + 1 - s) (1, 0))) v : ℤ))) =
      t ^ (r - s) * q ^ s - a * if s = 0 then 0 else t ^ (r - s) * q ^ (s - 1) := by
    intro s hs
    rw [Finset.mem_range] at hs
    have hs' : s ≤ r := by omega
    rw [area_height_two hs', hPlus_height_two hs', vStar_height_two hs']
    by_cases hs0 : s = 0
    · rw [if_pos hs0, if_pos hs0, Finset.prod_empty, mul_one, mul_zero, sub_zero]
    · have h : q ^ s = q ^ (s - 1) * q := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [if_neg hs0, if_neg hs0, Finset.prod_singleton, kLine_height_two hs' hs0, Nat.cast_one,
        zpow_neg_one, h]
      field_simp
  rw [dyckPaths_height_two, Finset.sum_image fun s _ s' _ h => up_right_up_right_injective _ h,
    Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 2
  rw [Finset.sum_range_succ', if_pos rfl, add_zero]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [if_neg (Nat.succ_ne_zero s), Nat.add_sub_cancel, Nat.sub_sub, Nat.add_comm 1 s]

/-! ### Comparison with the recursion of Hogancamp and Mellit -/

/-- The trefoil: the value `p(00, 000)` of the Hogancamp–Mellit recursion is `(1 + a) / (1 - q)`
times the sum over the `(2, 3)`-Dyck paths of Mellit's formula, written in the variables of the
recursion (Mellit's `q`, `t`, `a` are `t`, `q`, `-a` there). -/
theorem poly_trefoil_eq_sum_dyckPaths :
    HogancampMellit.poly [false, false] [false, false, false] =
      (1 + HogancampMellit.a) * (1 - HogancampMellit.q)⁻¹ *
        ∑ π ∈ dyckPaths 2 3, HogancampMellit.q ^ area 2 3 π * HogancampMellit.t ^ hPlus 2 3 π *
          HogancampMellit.t⁻¹ ^ ((2 - 1) * (3 - 1) / 2) *
            ∏ v ∈ vStar 2 3 π, (1 + HogancampMellit.a * HogancampMellit.t⁻¹ ^ kLine 2 3 π v) := by
  have p1 : HogancampMellit.poly [true] [true] = 1 + HogancampMellit.a := by
    simpa [HogancampMellit.poly_nil_left] using HogancampMellit.poly_append_true_true [] []
  have p2 : HogancampMellit.poly [true, true] [true, true] =
      (HogancampMellit.t + HogancampMellit.a) * (1 + HogancampMellit.a) := by
    simpa [p1] using HogancampMellit.poly_append_true_true [true] [true]
  have p3 : HogancampMellit.poly [true, true] [true, true, false] =
      (HogancampMellit.t + HogancampMellit.a) * (1 + HogancampMellit.a) :=
    (HogancampMellit.poly_append_true_false [true] [true, true]).trans p2
  have p4 : HogancampMellit.poly [true] [true, false] = 1 + HogancampMellit.a :=
    (HogancampMellit.poly_append_true_false [] [true]).trans p1
  have p5 : HogancampMellit.poly [true, false] [false, true] = 1 + HogancampMellit.a :=
    (HogancampMellit.poly_append_false_true [true] [false]).trans p4
  have p6 : HogancampMellit.poly [false, true] [false, true, false] = 1 + HogancampMellit.a :=
    (HogancampMellit.poly_append_true_false [false] [false, true]).trans p5
  have p7 := HogancampMellit.poly_append_false_false_of_ne [true] [true, false] (by decide)
  rw [p3, p6] at p7
  have p8 := HogancampMellit.poly_append_false_false_of_eq [false] [false, false] rfl
  have e1 : area 2 3 [(0, 1), (0, 1), (0, 1), (1, 0), (1, 0)] = 1 := by decide
  have e2 : area 2 3 [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0)] = 0 := by decide
  have e3 : hPlus 2 3 [(0, 1), (0, 1), (0, 1), (1, 0), (1, 0)] = 0 := by decide
  have e4 : hPlus 2 3 [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0)] = 1 := by decide
  have e5 : vStar 2 3 [(0, 1), (0, 1), (0, 1), (1, 0), (1, 0)] = ∅ := by decide
  have e6 : vStar 2 3 [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0)] = {(1, 3)} := by decide
  have e7 : kLine 2 3 [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0)] (1, 3) = 1 := by decide
  have e8 : (2 - 1) * (3 - 1) / 2 = 1 := by decide
  rw [dyckPaths_two_three, Finset.sum_insert (by decide), Finset.sum_singleton, e1, e2, e3, e4,
    e5, e6, Finset.prod_empty, Finset.prod_singleton, e7]
  refine p8.trans ?_
  simp only [List.cons_append, List.nil_append] at p7
  rw [p7]
  have ht := HogancampMellit.t_ne_zero
  have hq := HogancampMellit.one_sub_q_ne_zero
  simp only [List.count_singleton_self, pow_one, pow_zero, e8]
  field_simp
  ring

end RationalDyck
