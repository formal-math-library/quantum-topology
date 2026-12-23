import Canon.Topology.Knot.TriplyGraded.DyckPath
import Canon.TorusLinkHomology.DyckPath.Sanity
import Mathlib.Data.Real.Basic

/-!
# Tests for rational Dyck paths and their statistics

* The Dyck paths of the torus knots `T(2, 3)` and `T(3, 4)`, lists of steps that are not Dyck
  paths, and the number of paths in small boxes.
* The values of `area`, `vStar`, `k` and `hPlus` on these paths, and on them the identities
  `area π = |i(π)|` and `h₊(π) + ∑ k(p) = (m - 1) (n - 1) / 2`, the sum being over the set
  `i(π)` of lattice points strictly between `π` and the diagonal.
* General facts: the number of steps, the end points, the reading of the condition `d ≥ 0` as
  lying weakly above the line `y = (n / m) x`, and the reading of the condition in `hPlus` through
  a real level.
* The comparison with `RationalDyck`: the steps of the paths are the elements of
  `RationalDyck.dyckPaths m n`, and the four statistics agree with `RationalDyck.area`,
  `RationalDyck.vStar`, `RationalDyck.kLine` and, for coprime positive `m` and `n`,
  `RationalDyck.hPlus`.
* Consequences for coprime `m` and `n`: exactly one outer vertex is left out of `vStar`, the
  number `k(v)` of an outer vertex also counts horizontal steps, it vanishes at the outer vertex
  left out and is positive on `vStar`, and the squares under and over a path add up to
  `(m - 1) (n - 1) / 2`.
-/

namespace TriplyGraded.Sanity

open DyckPath

variable {m n : ℕ}

/-! ### Lists of steps -/

/-- Of the `32` lists of five unit steps, exactly UUURR and UURUR are the steps of a
`(2, 3)`-Dyck path. Their number, `2`, is the rational Catalan number `4! / (2! 3!)`. -/
theorem isWord_two_three_iff :
    ∀ w ∈ (List.replicate 5 [((1 : ℤ), (0 : ℤ)), (0, 1)]).sections,
      DyckPath.IsWord 2 3 w ↔
        w = [(0, 1), (0, 1), (0, 1), (1, 0), (1, 0)] ∨
          w = [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0)] := by
  decide

/-- There are `5 = 6! / (3! 4!)` lists of steps of `(3, 4)`-Dyck paths. -/
theorem length_filter_isWord_three_four :
    ((List.replicate 7 [((1 : ℤ), (0 : ℤ)), (0, 1)]).sections.filter
      fun w => DyckPath.IsWord 3 4 w).length = 5 := by
  decide

/-- There are `7 = 7! / (3! 5!)` lists of steps of `(3, 5)`-Dyck paths. -/
theorem length_filter_isWord_three_five :
    ((List.replicate 8 [((1 : ℤ), (0 : ℤ)), (0, 1)]).sections.filter
      fun w => DyckPath.IsWord 3 5 w).length = 7 := by
  decide

/-- Off the coprime case: for `m = n = 3` the count is the Catalan number `5`. -/
theorem length_filter_isWord_three_three :
    ((List.replicate 6 [((1 : ℤ), (0 : ℤ)), (0, 1)]).sections.filter
      fun w => DyckPath.IsWord 3 3 w).length = 5 := by
  decide

/-- RUUUR is not a `(2, 3)`-Dyck path: after the first step it is at `(1, 0)`, where
`d = 2 * 0 - 3 * 1 = -3`. -/
theorem not_isWord_ruuur : ¬ DyckPath.IsWord 2 3 [(1, 0), (0, 1), (0, 1), (0, 1), (1, 0)] := by
  decide

/-- URUUR is not a `(2, 3)`-Dyck path: at `(1, 1)` one has `d = 2 * 1 - 3 * 1 = -1`. With the
roles of `m` and `n` exchanged in `d` the value would be `3 * 1 - 2 * 1 = 1`. -/
theorem not_isWord_uruur : ¬ DyckPath.IsWord 2 3 [(0, 1), (1, 0), (0, 1), (0, 1), (1, 0)] := by
  decide

/-- UURUR ends at `(2, 3)` and not at `(3, 2)`, so it is not a `(3, 2)`-Dyck path. -/
theorem not_isWord_three_two : ¬ DyckPath.IsWord 3 2 [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0)] := by
  decide

/-- A path may not take a diagonal step: `(0, 1), (1, 1), (0, 1), (1, 0)` leads from `(0, 0)` to
`(2, 3)` through points with `d ≥ 0` but is not a Dyck path. -/
theorem not_isWord_diagonal_step : ¬ DyckPath.IsWord 2 3 [(0, 1), (1, 1), (0, 1), (1, 0)] := by
  decide

/-- A path may not take a step of length three. -/
theorem not_isWord_long_step : ¬ DyckPath.IsWord 2 3 [(0, 3), (1, 0), (1, 0)] := by
  decide

/-- UURUR is the list of steps of a `(2, 3)`-Dyck path. -/
theorem exists_steps_eq_uurur :
    ∃ π : DyckPath 2 3, π.steps = [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0)] :=
  ⟨⟨_, by decide⟩, rfl⟩

/-- UURRR, a `(3, 2)`-Dyck path, is not the list of steps of a `(2, 3)`-Dyck path. -/
theorem not_exists_steps_eq_uurrr :
    ¬ ∃ π : DyckPath 2 3, π.steps = [(0, 1), (0, 1), (1, 0), (1, 0), (1, 0)] := by
  rintro ⟨π, h⟩
  have h' := π.isWord_steps
  rw [h] at h'
  revert h'
  decide

/-! ### The paths of the examples -/

/-- The `(2, 3)`-Dyck path UURUR. The values of `d` at its vertices are `0, 2, 4, 1, 3, 0`. -/
def uurur : DyckPath 2 3 :=
  ⟨[(0, 1), (0, 1), (1, 0), (0, 1), (1, 0)], by decide⟩

/-- The `(2, 3)`-Dyck path UUURR. The values of `d` at its vertices are `0, 2, 4, 6, 3, 0`. -/
def uuurr : DyckPath 2 3 :=
  ⟨[(0, 1), (0, 1), (0, 1), (1, 0), (1, 0)], by decide⟩

/-- The `(3, 4)`-Dyck path UURURUR, with `d = 0, 3, 6, 2, 5, 1, 4, 0` at its vertices. -/
def uururur : DyckPath 3 4 :=
  ⟨[(0, 1), (0, 1), (1, 0), (0, 1), (1, 0), (0, 1), (1, 0)], by decide⟩

/-- The `(3, 4)`-Dyck path UUURRUR, with `d = 0, 3, 6, 9, 5, 1, 4, 0` at its vertices. -/
def uuurrur : DyckPath 3 4 :=
  ⟨[(0, 1), (0, 1), (0, 1), (1, 0), (1, 0), (0, 1), (1, 0)], by decide⟩

/-- The `(3, 4)`-Dyck path UURUURR, with `d = 0, 3, 6, 2, 5, 8, 4, 0` at its vertices. -/
def uuruurr : DyckPath 3 4 :=
  ⟨[(0, 1), (0, 1), (1, 0), (0, 1), (0, 1), (1, 0), (1, 0)], by decide⟩

/-- The `(3, 4)`-Dyck path UUURURR, with `d = 0, 3, 6, 9, 5, 8, 4, 0` at its vertices. -/
def uuururr : DyckPath 3 4 :=
  ⟨[(0, 1), (0, 1), (0, 1), (1, 0), (0, 1), (1, 0), (1, 0)], by decide⟩

/-- The `(3, 4)`-Dyck path UUUURRR, with `d = 0, 3, 6, 9, 12, 8, 4, 0` at its vertices. -/
def uuuurrr : DyckPath 3 4 :=
  ⟨[(0, 1), (0, 1), (0, 1), (0, 1), (1, 0), (1, 0), (1, 0)], by decide⟩

/-- The `(4, 3)`-Dyck path URURURR, with `d = 0, 4, 1, 5, 2, 6, 3, 0` at its vertices. -/
def urururr : DyckPath 4 3 :=
  ⟨[(0, 1), (1, 0), (0, 1), (1, 0), (0, 1), (1, 0), (1, 0)], by decide⟩

/-- Off the coprime case: the `(2, 2)`-Dyck path URUR, with `d = 0, 2, 0, 2, 0` at its
vertices. -/
def urur : DyckPath 2 2 :=
  ⟨[(0, 1), (1, 0), (0, 1), (1, 0)], by decide⟩

/-! ### Vertices and the ranges of `d` on the steps -/

/-- The vertices of UURUR; after the last step the vertex stays at the end point `(2, 3)`. -/
theorem uurur_vertex :
    (List.range 7).map uurur.vertex =
      [(0, 0), (0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (2, 3)] := by
  decide

/-- The values of `d` at the vertices of UURUR are `0, 2, 4, 1, 3, 0`: a vertical step raises `d`
by `m = 2` and a horizontal step lowers it by `n = 3`. -/
theorem uurur_slant_vertex :
    (List.range 6).map (fun i => slant 2 3 (uurur.vertex i)) = [0, 2, 4, 1, 3, 0] := by
  decide

/-- The ranges of `d` on the five steps of UURUR are `(0, 2)`, `(2, 4)`, `(1, 4)`, `(1, 3)` and
`(0, 3)`. -/
theorem uurur_stepLow_stepHigh :
    (List.range 5).map uurur.stepLow = [0, 2, 1, 1, 0] ∧
      (List.range 5).map uurur.stepHigh = [2, 4, 4, 3, 3] := by
  decide

/-! ### The area -/

/-- No unit square lies between UURUR and the diagonal. The square with bottom-right corner
`(1, 1)` is below the path, but `d(1, 1) = -1`; testing the bottom-left corner `(0, 1)` instead
would count it. -/
theorem uurur_area : uurur.area = 0 := by decide

/-- One unit square lies between UUURR and the diagonal, the one with bottom-right corner
`(1, 2)`, where `d = 1`. -/
theorem uuurr_area : uuurr.area = 1 := by decide

/-- The areas of the five `(3, 4)`-Dyck paths are `0, 1, 1, 2, 3`. The largest,
`3 = (3 - 1) (4 - 1) / 2`, belongs to UUUURRR: its squares have bottom-right corners `(1, 2)`,
`(1, 3)` and `(2, 3)`. -/
theorem area_three_four :
    uururur.area = 0 ∧ uuurrur.area = 1 ∧ uuruurr.area = 1 ∧ uuururr.area = 2 ∧
      uuuurrr.area = 3 := by
  decide

/-- The area of the `(4, 3)`-Dyck path URURURR is `0`, and the area of URUR is `0`. -/
theorem urururr_urur_area : urururr.area = 0 ∧ urur.area = 0 := by decide

/-! ### Outer vertices and `vStar` -/

/-- The outer vertices of UURUR are `(0, 2)` and `(1, 3)`. The vertex `(1, 2)`, where a
horizontal step is followed by a vertical one, is not outer, nor are the end points. -/
theorem uurur_outerVertices : uurur.outerVertices = {(0, 2), (1, 3)} := by decide

/-- `v*` of UURUR is `{(1, 3)}`: of the outer vertices `(0, 2)`, with `d = 4`, and `(1, 3)`,
with `d = 3`, the first is the farthest from the diagonal. -/
theorem uurur_vStar : uurur.vStar = {(1, 3)} := by decide

/-- `v*` of UUURR is empty: its only outer vertex is `(0, 3)`. -/
theorem uuurr_vStar : uuurr.outerVertices = {(0, 3)} ∧ uuurr.vStar = ∅ := by decide

/-- `v*` of UURUURR is `{(0, 2)}`: its outer vertices are `(0, 2)`, with `d = 6`, and `(1, 4)`,
with `d = 8`. The vertex left out is the second along the path, not the first. -/
theorem uuruurr_vStar : uuruurr.vStar = {(0, 2)} := by decide

/-- `v*` of UURURUR is `{(1, 3), (2, 4)}`, of UUURRUR it is `{(2, 4)}`, of UUURURR it is
`{(1, 4)}`, and of UUUURRR it is empty. -/
theorem vStar_three_four :
    uururur.vStar = {(1, 3), (2, 4)} ∧ uuurrur.vStar = {(2, 4)} ∧ uuururr.vStar = {(1, 4)} ∧
      uuuurrr.vStar = ∅ := by
  decide

/-- `v*` of the `(4, 3)`-Dyck path URURURR is `{(0, 1), (1, 2)}`; its farthest outer vertex is
the last one, `(2, 3)`, with `d = 6`. -/
theorem urururr_vStar : urururr.vStar = {(0, 1), (1, 2)} := by decide

/-- Off the coprime case: the outer vertices `(0, 1)` and `(1, 2)` of URUR both have the largest
value `d = 2`, and both are left out of `v*`. -/
theorem urur_vStar : urur.outerVertices = {(0, 1), (1, 2)} ∧ urur.vStar = ∅ := by decide

/-! ### The numbers `k` -/

/-- `k(1, 3) = 1` on UURUR: the line `d = 3` crosses the vertical step from `(0, 1)` to `(0, 2)`,
on which `d` runs from `2` to `4`. It meets the vertical step from `(1, 2)` to `(1, 3)` only at
its end, which does not count. -/
theorem uurur_k_one_three : uurur.k (1, 3) = 1 := by decide

/-- `k` vanishes at the farthest outer vertex `(0, 2)` of UURUR: no vertical step has points with
`d > 4`. -/
theorem uurur_k_zero_two : uurur.k (0, 2) = 0 := by decide

/-- `k(0, 1) = 1` on UURUR: the line `d = 2` crosses the vertical step from `(1, 2)` to `(1, 3)`
only. It also crosses both horizontal steps, so counting horizontal steps would give `2` at this
vertex, which is not an outer one. -/
theorem uurur_k_zero_one :
    uurur.k (0, 1) = 1 ∧
      ((Finset.range uurur.steps.length).filter fun i =>
        uurur.steps[i]? = some (1, 0) ∧ uurur.stepLow i < slant 2 3 (0, 1) ∧
          slant 2 3 (0, 1) < uurur.stepHigh i).card = 2 := by
  decide

/-- `k` depends on the point only through its line: `(-1, 0)`, which has a negative coordinate,
lies on the line `d = 3` through `(1, 3)`. -/
theorem uurur_k_neg_one_zero : uurur.k (-1, 0) = 1 := by decide

/-- `k(1, 2) = 1` on UUURR, at the lattice point `(1, 2)` that lies strictly between the path and
the diagonal. -/
theorem uuurr_k_one_two : uuurr.k (1, 2) = 1 := by decide

/-- On the points of `v*` of the `(3, 4)`-Dyck paths: `k = 1, 2` on UURURUR, `k = 1` on UUURRUR,
on UURUURR and on UUURURR. -/
theorem k_three_four :
    uururur.k (1, 3) = 1 ∧ uururur.k (2, 4) = 2 ∧ uuurrur.k (2, 4) = 1 ∧
      uuruurr.k (0, 2) = 1 ∧ uuururr.k (1, 4) = 1 := by
  decide

/-- On the `(4, 3)`-Dyck path URURURR: `k(0, 1) = 2` and `k(1, 2) = 1`. -/
theorem urururr_k : urururr.k (0, 1) = 2 ∧ urururr.k (1, 2) = 1 := by decide

/-! ### The numbers `h₊` -/

/-- `h₊ = 1` on UURUR: the horizontal step from `(0, 2)`, with `d` between `1` and `4`, and the
later vertical step from `(1, 2)`, with `d` between `1` and `3`. -/
theorem uurur_hPlus : uurur.hPlus = 1 := by decide

/-- `h₊ = 0` on UUURR: no vertical step comes after a horizontal one. Without the order of the
two steps the count would be positive. -/
theorem uuurr_hPlus : uuurr.hPlus = 0 := by decide

/-- `h₊ = 2` on UURUURR. The horizontal step from `(0, 2)` has `d` between `2` and `6`; the two
vertical steps after it have `d` between `2` and `5` and between `5` and `8`. The lines that cross
the first and the third of these steps have levels strictly between `5` and `6`, so none of them
has an integer level; counting integer levels only would give `1`. -/
theorem uuruurr_hPlus : uuruurr.hPlus = 2 := by decide

/-- `h₊` on the other `(3, 4)`-Dyck paths: `3` on UURURUR, `1` on UUURRUR and on UUURURR, `0` on
UUUURRR. On UUURRUR there are two pairs of a horizontal and a later vertical step, and one line
crosses both steps for one of them only. -/
theorem hPlus_three_four :
    uururur.hPlus = 3 ∧ uuurrur.hPlus = 1 ∧ uuururr.hPlus = 1 ∧ uuuurrr.hPlus = 0 := by
  decide

/-- `h₊ = 3` on the `(4, 3)`-Dyck path URURURR, and `h₊ = 1` on URUR. -/
theorem urururr_urur_hPlus : urururr.hPlus = 3 ∧ urur.hPlus = 1 := by decide

/-! ### Lattice points between a path and the diagonal -/

/-- The point of `ℤ × ℤ` with the coordinates of a point of `ℕ × ℕ`. -/
def toInt (p : ℕ × ℕ) : ℤ × ℤ :=
  ((p.1 : ℤ), (p.2 : ℤ))

/-- The lattice points strictly between a path and the diagonal: the points `p` with `d(p) > 0`
that lie strictly below a horizontal step of the path. -/
def pointsBetween (π : DyckPath m n) : Finset (ℤ × ℤ) :=
  ((Finset.Icc 1 m ×ˢ Finset.range n).image toInt).filter fun p =>
    0 < slant m n p ∧ ∃ i < π.steps.length, π.steps[i]? = some (1, 0) ∧
      (π.vertex (i + 1)).1 = p.1 ∧ p.2 < (π.vertex (i + 1)).2

/-- The lattice points strictly between UUUURRR and the diagonal are `(1, 2)`, `(1, 3)` and
`(2, 3)`, the bottom-right corners of the three squares that make up its area. -/
theorem uuuurrr_pointsBetween : pointsBetween uuuurrr = {(1, 2), (1, 3), (2, 3)} := by decide

/-- On the examples with coprime `m` and `n` the area is the number of lattice points strictly
between the path and the diagonal. -/
theorem card_pointsBetween_eq_area :
    (pointsBetween uurur).card = uurur.area ∧ (pointsBetween uuurr).card = uuurr.area ∧
      (pointsBetween uururur).card = uururur.area ∧
      (pointsBetween uuurrur).card = uuurrur.area ∧
      (pointsBetween uuruurr).card = uuruurr.area ∧
      (pointsBetween uuururr).card = uuururr.area ∧
      (pointsBetween uuuurrr).card = uuuurrr.area ∧
      (pointsBetween urururr).card = urururr.area := by
  decide

/-- On the two `(2, 3)`-Dyck paths, `h₊(π)` and the sum of `k(p)` over the lattice points `p`
strictly between `π` and the diagonal add up to `(2 - 1) (3 - 1) / 2 = 1`. -/
theorem hPlus_add_sum_k_two_three :
    uurur.hPlus + ∑ p ∈ pointsBetween uurur, uurur.k p = 1 ∧
      uuurr.hPlus + ∑ p ∈ pointsBetween uuurr, uuurr.k p = 1 := by
  decide

/-- On the five `(3, 4)`-Dyck paths and on the `(4, 3)`-Dyck path URURURR, `h₊(π)` and the sum of
`k(p)` over the lattice points `p` strictly between `π` and the diagonal add up to
`(3 - 1) (4 - 1) / 2 = 3`. -/
theorem hPlus_add_sum_k_three_four :
    uururur.hPlus + ∑ p ∈ pointsBetween uururur, uururur.k p = 3 ∧
      uuurrur.hPlus + ∑ p ∈ pointsBetween uuurrur, uuurrur.k p = 3 ∧
      uuruurr.hPlus + ∑ p ∈ pointsBetween uuruurr, uuruurr.k p = 3 ∧
      uuururr.hPlus + ∑ p ∈ pointsBetween uuururr, uuururr.k p = 3 ∧
      uuuurrr.hPlus + ∑ p ∈ pointsBetween uuuurrr, uuuurrr.k p = 3 ∧
      urururr.hPlus + ∑ p ∈ pointsBetween urururr, urururr.k p = 3 := by
  decide

/-! ### General facts -/

/-- Each step of a Dyck path is `(1, 0)` or `(0, 1)`. -/
theorem step_mem (π : DyckPath m n) {s : ℤ × ℤ} (hs : s ∈ π.steps) : s = (1, 0) ∨ s = (0, 1) :=
  π.isWord_steps.1 s hs

/-- A Dyck path starts at `(0, 0)`. -/
theorem vertex_zero (π : DyckPath m n) : π.vertex 0 = (0, 0) := by
  rw [vertex, List.take_zero, List.sum_nil]
  rfl

/-- After all its steps a Dyck path has reached `(m, n)`. -/
theorem vertex_of_length_le (π : DyckPath m n) {i : ℕ} (h : π.steps.length ≤ i) :
    π.vertex i = ((m : ℤ), (n : ℤ)) := by
  rw [vertex, List.take_of_length_le h, π.isWord_steps.2.1]

/-- Each vertex is the one before it moved by the step between them. -/
theorem vertex_succ (π : DyckPath m n) {i : ℕ} {s : ℤ × ℤ} (h : π.steps[i]? = some s) :
    π.vertex (i + 1) = π.vertex i + s := by
  obtain ⟨hi, h⟩ := List.getElem?_eq_some_iff.1 h
  rw [vertex, vertex, List.sum_take_succ _ _ hi, h]

/-- At every vertex of a Dyck path `d` is nonnegative. -/
theorem slant_vertex_nonneg (π : DyckPath m n) (i : ℕ) : 0 ≤ slant m n (π.vertex i) :=
  π.isWord_steps.2.2 _ ((List.mem_inits _ _).2 (List.take_prefix i π.steps))

/-- For `m > 0` the condition `d(x, y) ≥ 0` says that `(x, y)` lies on or above the line
`y = (n / m) x`. -/
theorem slant_nonneg_iff (hm : 0 < m) (p : ℤ × ℤ) :
    0 ≤ slant m n p ↔ (n : ℚ) / m * p.1 ≤ p.2 := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  rw [div_mul_eq_mul_div, div_le_iff₀ hm', slant]
  constructor
  · intro h
    have : (n : ℤ) * p.1 ≤ p.2 * m := by linarith
    exact_mod_cast this
  · intro h
    have : (n : ℤ) * p.1 ≤ p.2 * m := by exact_mod_cast h
    linarith

/-- A vertical step raises `d` by `m`. -/
theorem slant_add_up (p : ℤ × ℤ) : slant m n (p + (0, 1)) = slant m n p + m := by
  simp only [slant, Prod.fst_add, Prod.snd_add]
  ring

/-- A horizontal step lowers `d` by `n`. -/
theorem slant_add_right (p : ℤ × ℤ) : slant m n (p + (1, 0)) = slant m n p - n := by
  simp only [slant, Prod.fst_add, Prod.snd_add]
  ring

/-- On a vertical step `d` is smallest at the start. -/
theorem stepLow_of_up (π : DyckPath m n) {i : ℕ} (h : π.steps[i]? = some (0, 1)) :
    π.stepLow i = slant m n (π.vertex i) := by
  rw [stepLow, vertex_succ π h, slant_add_up]
  exact min_eq_left (by omega)

/-- On a vertical step `d` is largest at the end. -/
theorem stepHigh_of_up (π : DyckPath m n) {i : ℕ} (h : π.steps[i]? = some (0, 1)) :
    π.stepHigh i = slant m n (π.vertex (i + 1)) := by
  rw [stepHigh, vertex_succ π h, slant_add_up]
  exact max_eq_right (by omega)

/-- On a horizontal step `d` is smallest at the end. -/
theorem stepLow_of_right (π : DyckPath m n) {i : ℕ} (h : π.steps[i]? = some (1, 0)) :
    π.stepLow i = slant m n (π.vertex (i + 1)) := by
  rw [stepLow, vertex_succ π h, slant_add_right]
  exact min_eq_right (by omega)

/-- On a horizontal step `d` is largest at the start. -/
theorem stepHigh_of_right (π : DyckPath m n) {i : ℕ} (h : π.steps[i]? = some (1, 0)) :
    π.stepHigh i = slant m n (π.vertex i) := by
  rw [stepHigh, vertex_succ π h, slant_add_right]
  exact max_eq_left (by omega)

/-- The condition in `hPlus` on two steps says that some line `d = c`, with `c` a real number,
passes through the interiors of both: `c` lies strictly between the two values of `d` at the ends
of each of the two steps. -/
theorem exists_real_level_iff (π : DyckPath m n) (i j : ℕ) :
    (∃ c : ℝ, (π.stepLow i : ℝ) < c ∧ c < π.stepHigh i ∧ (π.stepLow j : ℝ) < c ∧
        c < π.stepHigh j) ↔
      max (π.stepLow i) (π.stepLow j) < min (π.stepHigh i) (π.stepHigh j) := by
  constructor
  · rintro ⟨c, h1, h2, h3, h4⟩
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by exact_mod_cast h1.trans h2, by exact_mod_cast h1.trans h4⟩,
      by exact_mod_cast h3.trans h2, by exact_mod_cast h3.trans h4⟩
  · intro h
    rw [max_lt_iff, lt_min_iff, lt_min_iff] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have h1' : (π.stepLow i : ℝ) < π.stepHigh i := by exact_mod_cast h1
    have h2' : (π.stepLow i : ℝ) < π.stepHigh j := by exact_mod_cast h2
    have h3' : (π.stepLow j : ℝ) < π.stepHigh i := by exact_mod_cast h3
    have h4' : (π.stepLow j : ℝ) < π.stepHigh j := by exact_mod_cast h4
    refine ⟨(max (π.stepLow i : ℝ) (π.stepLow j) + min (π.stepHigh i : ℝ) (π.stepHigh j)) / 2,
      ?_, ?_, ?_, ?_⟩
    all_goals
      rcases max_cases (π.stepLow i : ℝ) (π.stepLow j) with ⟨e, _⟩ | ⟨e, _⟩ <;>
      rcases min_cases (π.stepHigh i : ℝ) (π.stepHigh j) with ⟨e', _⟩ | ⟨e', _⟩ <;>
      rw [e, e'] <;> linarith

/-! ### Comparison with `RationalDyck` -/

/-- The steps of a Dyck path as a list of steps in `ℕ × ℕ`, the form that `RationalDyck` uses. -/
def natSteps (π : DyckPath m n) : List (ℕ × ℕ) :=
  π.steps.map fun s => (s.1.toNat, s.2.toNat)

/-- Points of `ℕ × ℕ` with the same image in `ℤ × ℤ` are equal. -/
theorem toInt_injective : Function.Injective toInt := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [toInt, Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext h.1 h.2

/-- `toInt` takes sums of lists to sums of lists. -/
theorem toInt_sum (l : List (ℕ × ℕ)) : toInt l.sum = (l.map toInt).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons, ← ih]
    simp [toInt]

/-- Read back in `ℤ × ℤ`, the steps in `ℕ × ℕ` are the steps of the path. -/
theorem map_toInt_natSteps (π : DyckPath m n) : (natSteps π).map toInt = π.steps := by
  rw [natSteps, List.map_map]
  conv_rhs => rw [← List.map_id π.steps]
  refine List.map_congr_left fun s hs => ?_
  rcases step_mem π hs with rfl | rfl <;> rfl

/-- The two lists of steps have the same length. -/
theorem length_natSteps (π : DyckPath m n) : (natSteps π).length = π.steps.length := by
  simp [natSteps]

/-- The vertices of the two lists of steps correspond. -/
theorem toInt_vertex (π : DyckPath m n) (i : ℕ) :
    toInt (RationalDyck.vertex (natSteps π) i) = π.vertex i := by
  rw [RationalDyck.vertex, toInt_sum, List.map_take, map_toInt_natSteps, vertex]

/-- `RationalDyck.level` is `d` on the points of `ℕ × ℕ`. -/
theorem level_eq_slant (p : ℕ × ℕ) : RationalDyck.level m n p = slant m n (toInt p) :=
  rfl

/-- The horizontal steps of the two lists are at the same places. -/
theorem natSteps_getElem?_right (π : DyckPath m n) (i : ℕ) :
    (natSteps π)[i]? = some (1, 0) ↔ π.steps[i]? = some (1, 0) := by
  rw [natSteps, List.getElem?_map]
  rcases h : π.steps[i]? with _ | s
  · simp
  · rcases step_mem π (List.mem_of_getElem? h) with rfl | rfl <;> simp

/-- The vertical steps of the two lists are at the same places. -/
theorem natSteps_getElem?_up (π : DyckPath m n) (i : ℕ) :
    (natSteps π)[i]? = some (0, 1) ↔ π.steps[i]? = some (0, 1) := by
  rw [natSteps, List.getElem?_map]
  rcases h : π.steps[i]? with _ | s
  · simp
  · rcases step_mem π (List.mem_of_getElem? h) with rfl | rfl <;> simp

/-- The steps in `ℕ × ℕ` are unit steps. -/
theorem natSteps_unit (π : DyckPath m n) : ∀ s ∈ natSteps π, s = (1, 0) ∨ s = (0, 1) := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  rcases step_mem π ht with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The steps of an `(m, n)`-Dyck path, read in `ℕ × ℕ`, form an element of the finite set
`RationalDyck.dyckPaths m n`. -/
theorem natSteps_mem_dyckPaths (π : DyckPath m n) : natSteps π ∈ RationalDyck.dyckPaths m n := by
  rw [RationalDyck.mem_dyckPaths_iff]
  refine ⟨natSteps_unit π, ?_, fun i => ?_⟩
  · apply toInt_injective
    rw [toInt_sum, map_toInt_natSteps, π.isWord_steps.2.1]
    rfl
  · rw [level_eq_slant, toInt_vertex]
    exact slant_vertex_nonneg π i

/-- Every element of `RationalDyck.dyckPaths m n` is the list of steps of a Dyck path. -/
theorem exists_natSteps_eq {l : List (ℕ × ℕ)} (hl : l ∈ RationalDyck.dyckPaths m n) :
    ∃ π : DyckPath m n, natSteps π = l := by
  obtain ⟨h1, h2, h3⟩ := (RationalDyck.mem_dyckPaths_iff m n l).1 hl
  refine ⟨⟨l.map toInt, ?_, ?_, ?_⟩, ?_⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    rcases h1 t ht with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [← toInt_sum, h2]
    rfl
  · intro u hu
    rw [List.mem_inits, List.prefix_iff_eq_take] at hu
    rw [hu, ← List.map_take, ← toInt_sum]
    exact h3 u.length
  · rw [natSteps, List.map_map]
    conv_rhs => rw [← List.map_id l]
    refine List.map_congr_left fun s hs => ?_
    rcases h1 s hs with rfl | rfl <;> rfl

/-- A Dyck path is determined by its steps read in `ℕ × ℕ`. So `natSteps` is a bijection from
the `(m, n)`-Dyck paths onto `RationalDyck.dyckPaths m n`. -/
theorem natSteps_injective : Function.Injective (natSteps (m := m) (n := n)) := by
  rintro ⟨s, hs⟩ ⟨t, ht⟩ h
  have h' := congrArg (List.map toInt) h
  rw [map_toInt_natSteps, map_toInt_natSteps] at h'
  simp only at h'
  subst h'
  rfl

/-- The steps in `ℕ × ℕ` add up to `(m, n)`. -/
theorem sum_natSteps (π : DyckPath m n) : (natSteps π).sum = (m, n) :=
  ((RationalDyck.mem_dyckPaths_iff m n _).1 (natSteps_mem_dyckPaths π)).2.1

/-- A Dyck path has `m + n` steps. -/
theorem length_steps (π : DyckPath m n) : π.steps.length = m + n := by
  rw [← length_natSteps]
  exact RationalDyck.length_of_mem (natSteps_mem_dyckPaths π)

/-- A unit square of the box lies below the path in the sense of `RationalDyck.area`, where the
path passes through a point above the left side of the square, exactly when it does in the sense
of `DyckPath.area`. -/
theorem below_iff (π : DyckPath m n) {a b : ℕ} (ha : a < m) :
    (∃ i ≤ (natSteps π).length, (RationalDyck.vertex (natSteps π) i).1 = a ∧
        b + 1 ≤ (RationalDyck.vertex (natSteps π) i).2) ↔
      ∃ i < π.steps.length, π.steps[i]? = some (1, 0) ∧
        (π.vertex (i + 1)).1 = ((a + 1 : ℕ) : ℤ) ∧ (b : ℤ) < (π.vertex (i + 1)).2 := by
  constructor
  · rintro ⟨i, -, h1, h2⟩
    have hlt : (RationalDyck.vertex (natSteps π) i).1 < (natSteps π).sum.1 := by
      rw [h1, sum_natSteps]
      exact ha
    obtain ⟨j, hij, hj, hj1⟩ := RationalDyck.exists_right_step (natSteps_unit π) hlt
    have hjlt : j < π.steps.length := by
      rw [← length_natSteps]
      exact (List.getElem?_eq_some_iff.1 hj).1
    have hmono := (RationalDyck.vertex_mono (natSteps π) hij).2
    have hv := toInt_vertex π (j + 1)
    rw [RationalDyck.vertex_succ_of_right hj] at hv
    refine ⟨j, hjlt, (natSteps_getElem?_right π j).1 hj, ?_, ?_⟩
    · rw [← hv, hj1, h1]
      rfl
    · rw [← hv]
      simp only [toInt]
      omega
  · rintro ⟨i, hi, hs, h1, h2⟩
    have hv := toInt_vertex π i
    have e := vertex_succ π hs
    rw [e] at h1 h2
    rw [← hv] at h1 h2
    simp only [toInt, Prod.fst_add, Prod.snd_add, add_zero] at h1 h2
    refine ⟨i, by rw [length_natSteps]; exact hi.le, by omega, by omega⟩

/-- The area of a Dyck path is the area that `RationalDyck` gives to its steps. -/
theorem area_natSteps (π : DyckPath m n) : RationalDyck.area m n (natSteps π) = π.area := by
  rw [RationalDyck.area, area]
  refine Finset.card_nbij' (fun c => (c.1 + 1, c.2)) (fun c => (c.1 - 1, c.2)) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_Icc] at hc ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hc
    exact ⟨⟨⟨by omega, by omega⟩, h2⟩, h3, (below_iff π h1).1 h4⟩
  · intro c hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_Icc] at hc ⊢
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3, h4⟩ := hc
    have e : c.1 - 1 + 1 = c.1 := by omega
    refine ⟨⟨by omega, h2⟩, ?_, (below_iff π (by omega)).2 (by rw [e]; exact h4)⟩
    rw [e]
    exact h3
  · intro c _
    simp
  · intro c hc
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hc
    have e : c.1 - 1 + 1 = c.1 := by omega
    simp [e]

/-- The outer vertices of a Dyck path are those that `RationalDyck` gives to its steps. -/
theorem image_toInt_outerVertices (π : DyckPath m n) :
    (RationalDyck.outerVertices (natSteps π)).image toInt = π.outerVertices := by
  rw [RationalDyck.outerVertices, Finset.image_image, outerVertices, length_natSteps]
  have hfilter : (Finset.range π.steps.length).filter (fun i =>
        (natSteps π)[i]? = some (0, 1) ∧ (natSteps π)[i + 1]? = some (1, 0)) =
      (Finset.range π.steps.length).filter (fun i =>
        π.steps[i]? = some (0, 1) ∧ π.steps[i + 1]? = some (1, 0)) := by
    refine Finset.filter_congr fun i _ => ?_
    rw [natSteps_getElem?_up, natSteps_getElem?_right]
  rw [hfilter]
  exact Finset.image_congr fun i _ => toInt_vertex π (i + 1)

/-- The set `v*` of a Dyck path is the one that `RationalDyck` gives to its steps. -/
theorem image_toInt_vStar (π : DyckPath m n) :
    (RationalDyck.vStar m n (natSteps π)).image toInt = π.vStar := by
  rw [RationalDyck.vStar, vStar, ← image_toInt_outerVertices, Finset.filter_image]
  congr 1
  refine Finset.filter_congr fun v _ => ?_
  simp only [Finset.mem_image, exists_exists_and_eq_and, level_eq_slant]

/-- At the lattice points with natural coordinates, `k` is the number `RationalDyck.kLine` of the
steps of the path. -/
theorem kLine_natSteps (π : DyckPath m n) (v : ℕ × ℕ) :
    RationalDyck.kLine m n (natSteps π) v = π.k (toInt v) := by
  rw [RationalDyck.kLine, k, length_natSteps]
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  rw [natSteps_getElem?_up]
  refine and_congr_right fun hi => ?_
  rw [stepLow_of_up π hi, stepHigh_of_up π hi, level_eq_slant, level_eq_slant, level_eq_slant,
    toInt_vertex, toInt_vertex]

/-- For coprime positive `m` and `n`, `h₊` of a Dyck path is the number `RationalDyck.hPlus` of
its steps. There the steps count with their end points, which makes no difference for such `m`
and `n`. -/
theorem hPlus_natSteps (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) (π : DyckPath m n) :
    RationalDyck.hPlus m n (natSteps π) = π.hPlus := by
  rw [RationalDyck.hPlus_eq_card_open hm hmn (natSteps_mem_dyckPaths π), hPlus, length_natSteps]
  congr 1
  refine Finset.filter_congr fun s _ => ?_
  rw [natSteps_getElem?_right, natSteps_getElem?_up]
  refine and_congr_right fun _ => and_congr_right fun h1 => and_congr_right fun h2 => ?_
  rw [stepLow_of_right π h1, stepHigh_of_right π h1, stepLow_of_up π h2, stepHigh_of_up π h2,
    level_eq_slant, level_eq_slant, level_eq_slant, level_eq_slant, toInt_vertex, toInt_vertex,
    toInt_vertex, toInt_vertex, max_lt_iff, lt_min_iff, lt_min_iff]
  have e1 := vertex_succ π h1
  have e2 := vertex_succ π h2
  rw [e1, e2, slant_add_right, slant_add_up]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨⟨by omega, h'⟩, h, by omega⟩
  · rintro ⟨⟨-, h'⟩, h, -⟩
    exact ⟨h, h'⟩

/-- The coordinates of the vertices of an `(m, n)`-Dyck path lie between `0` and `m` and between
`0` and `n`. -/
theorem vertex_mem_box (π : DyckPath m n) (i : ℕ) :
    0 ≤ (π.vertex i).1 ∧ (π.vertex i).1 ≤ m ∧ 0 ≤ (π.vertex i).2 ∧ (π.vertex i).2 ≤ n := by
  have h := RationalDyck.vertex_le_sum (natSteps π) i
  rw [sum_natSteps] at h
  rw [← toInt_vertex]
  simp only [toInt]
  omega

/-- The box of `area` loses no square: if a horizontal step of a Dyck path ends at `(x, h)` and
an integer `y < h` has `d(x, y) ≥ 0`, then `1 ≤ x ≤ m` and `0 ≤ y < n`. -/
theorem mem_box_of_below (π : DyckPath m n) {i : ℕ} (hs : π.steps[i]? = some (1, 0)) {y : ℤ}
    (hy : y < (π.vertex (i + 1)).2) (hd : 0 ≤ slant m n ((π.vertex (i + 1)).1, y)) :
    1 ≤ (π.vertex (i + 1)).1 ∧ (π.vertex (i + 1)).1 ≤ m ∧ 0 ≤ y ∧ y < n := by
  have h0 := vertex_mem_box π i
  have h1 := vertex_mem_box π (i + 1)
  have e := vertex_succ π hs
  have ex : (π.vertex (i + 1)).1 = (π.vertex i).1 + 1 := by rw [e]; simp
  refine ⟨by omega, h1.2.1, ?_, by omega⟩
  by_contra hneg
  simp only [slant] at hd
  have hm : (1 : ℤ) ≤ m := by omega
  have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  nlinarith

/-- At an outer vertex `d` has a local maximum along the path: the vertical step into it raises
`d` by `m` and the horizontal step out of it lowers `d` by `n`. -/
theorem slant_outer_vertex (π : DyckPath m n) {i : ℕ} (h1 : π.steps[i]? = some (0, 1))
    (h2 : π.steps[i + 1]? = some (1, 0)) :
    slant m n (π.vertex (i + 1)) = slant m n (π.vertex i) + m ∧
      slant m n (π.vertex (i + 2)) = slant m n (π.vertex (i + 1)) - n := by
  have e2 : π.vertex (i + 2) = π.vertex (i + 1) + (1, 0) := vertex_succ π h2
  rw [e2, slant_add_right, vertex_succ π h1, slant_add_up]
  exact ⟨rfl, rfl⟩

/-! ### Consequences -/

/-- The `(2, 3)`-Dyck paths are UUURR and UURUR. -/
theorem steps_eq_of_two_three (π : DyckPath 2 3) :
    π.steps = [(0, 1), (0, 1), (0, 1), (1, 0), (1, 0)] ∨
      π.steps = [(0, 1), (0, 1), (1, 0), (0, 1), (1, 0)] := by
  have h := natSteps_mem_dyckPaths π
  rw [RationalDyck.dyckPaths_two_three, Finset.mem_insert, Finset.mem_singleton] at h
  rw [← map_toInt_natSteps π]
  rcases h with h | h
  · exact Or.inl (by rw [h]; rfl)
  · exact Or.inr (by rw [h]; rfl)

/-- For coprime positive `m` and `n`, exactly one outer vertex of a Dyck path is left out of
`v*`: the farthest from the diagonal is unique. -/
theorem card_vStar_add_one (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) (π : DyckPath m n) :
    π.vStar.card + 1 = π.outerVertices.card := by
  rw [← image_toInt_vStar, ← image_toInt_outerVertices,
    Finset.card_image_of_injective _ toInt_injective,
    Finset.card_image_of_injective _ toInt_injective]
  exact RationalDyck.card_vStar_add_one hm hn hmn (natSteps_mem_dyckPaths π)

/-- For coprime `m` and `n` with `m > 0`, the number `k(v)` of an outer vertex `v`, and so of
each `v` in `v*`, is also the number of horizontal steps of the path that the line through `v`
parallel to the diagonal crosses. At other points the two counts can differ: see
`uurur_k_zero_one`. -/
theorem k_eq_card_horizontal (hm : 0 < m) (hmn : Nat.Coprime m n) (π : DyckPath m n)
    {v : ℤ × ℤ} (hv : v ∈ π.outerVertices) :
    π.k v =
      ((Finset.range π.steps.length).filter fun i =>
        π.steps[i]? = some (1, 0) ∧ π.stepLow i < slant m n v ∧
          slant m n v < π.stepHigh i).card := by
  rw [← image_toInt_outerVertices, Finset.mem_image] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  rw [← kLine_natSteps,
    RationalDyck.kLine_eq_card_horizontal hm hmn (natSteps_mem_dyckPaths π) hw, length_natSteps]
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  rw [natSteps_getElem?_right]
  refine and_congr_right fun hi => ?_
  rw [stepLow_of_right π hi, stepHigh_of_right π hi, level_eq_slant, level_eq_slant,
    level_eq_slant, toInt_vertex, toInt_vertex]

/-- For positive `m` and `n`, `k` vanishes at every outer vertex that is left out of `v*`. -/
theorem k_eq_zero_of_not_mem_vStar (hm : 0 < m) (hn : 0 < n) (π : DyckPath m n) {v : ℤ × ℤ}
    (hv : v ∈ π.outerVertices) (hv' : v ∉ π.vStar) : π.k v = 0 := by
  rw [← image_toInt_outerVertices, Finset.mem_image] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  rw [← kLine_natSteps]
  refine RationalDyck.kLine_eq_zero_of_not_mem_vStar hm hn (natSteps_mem_dyckPaths π) hw
    fun hw' => hv' ?_
  rw [← image_toInt_vStar]
  exact Finset.mem_image_of_mem _ hw'

/-- For coprime positive `m` and `n`, `k` is positive on `v*`. -/
theorem k_pos_of_mem_vStar (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) (π : DyckPath m n)
    {v : ℤ × ℤ} (hv : v ∈ π.vStar) : 0 < π.k v := by
  rw [← image_toInt_vStar, Finset.mem_image] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  rw [← kLine_natSteps]
  exact RationalDyck.kLine_pos_of_mem_vStar hm hn hmn (natSteps_mem_dyckPaths π) hw

/-- For coprime positive `m` and `n`, the area of a Dyck path and the number of pairs of a
horizontal step and a later vertical step add up to `(m - 1) (n - 1) / 2`: the pairs count the
unit squares of the box that lie above the path. -/
theorem area_add_card_pairs (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) (π : DyckPath m n) :
    π.area + ((Finset.range π.steps.length ×ˢ Finset.range π.steps.length).filter
        fun s : ℕ × ℕ =>
          s.1 < s.2 ∧ π.steps[s.1]? = some (1, 0) ∧ π.steps[s.2]? = some (0, 1)).card =
      (m - 1) * (n - 1) / 2 := by
  rw [← area_natSteps, ← length_natSteps,
    ← RationalDyck.area_add_card_right_up_pairs hm hn hmn (natSteps_mem_dyckPaths π)]
  congr 2
  refine Finset.filter_congr fun s _ => ?_
  rw [natSteps_getElem?_right, natSteps_getElem?_up]

/-- For coprime positive `m` and `n`, `h₊(π) + area(π) ≤ (m - 1) (n - 1) / 2`. -/
theorem hPlus_add_area_le (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) (π : DyckPath m n) :
    π.hPlus + π.area ≤ (m - 1) * (n - 1) / 2 := by
  rw [← hPlus_natSteps hm hn hmn, ← area_natSteps]
  exact RationalDyck.hPlus_add_area_le hm hn hmn (natSteps_mem_dyckPaths π)

end TriplyGraded.Sanity
