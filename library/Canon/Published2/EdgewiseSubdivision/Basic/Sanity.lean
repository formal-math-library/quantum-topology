import Canon.Lemmas.Links2.EdgewiseSubdivision.Midpoints
import Canon.Published2.EdgewiseSubdivision.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Order.Interval.Finset.Fin

/-!
# Tests for the edgewise subdivision

* Property: there are `k ^ d` simplices, and an edge is cut into `k` equal parts.
* Examples: the four triangles and the eight tetrahedra for `k = 2`.
* Non-example: no colour scheme cuts the octahedron of the midpoints along another diagonal.
* Property: for `k = 2` the pullback commutes with the coboundary of functions of triangles.
-/

namespace Published2.EdgewiseSubdivision

open Finset

/-- Property. The simplex of dimension `d` is cut into `k ^ d` simplices. -/
theorem card_isColorScheme (k d : ℕ) :
    Nat.card {χ : Fin k → Fin (d + 1) → Fin (d + 1) // IsColorScheme χ} = k ^ d := by
  rw [← Nat.card_congr (rowsEquiv k d), Nat.card_fun, Nat.card_fin, Nat.card_fin]

/-- Property. The simplices have equal volumes: the barycentric coordinates of the vertices,
multiplied by `k`, have the determinant `± k`. -/
theorem abs_det_of_isColorScheme {k d : ℕ} {χ : Fin k → Fin (d + 1) → Fin (d + 1)}
    (hχ : IsColorScheme χ) : |(Matrix.of fun j c => (#{i | χ i j = c} : ℤ)).det| = k := by
  obtain ⟨s, rfl⟩ := exists_eq_ofRows hχ
  exact abs_det_ofRows s

/-- Property. The orientation is `1` or `-1`. -/
theorem orientation_ne_zero {k d : ℕ} (hk : k ≠ 0) {χ : Fin k → Fin (d + 1) → Fin (d + 1)}
    (hχ : IsColorScheme χ) : orientation χ ≠ 0 := by
  have h := abs_det_of_isColorScheme hχ
  rw [orientation, sign_ne_zero]
  exact abs_ne_zero.1 (h ▸ Nat.cast_ne_zero.2 hk)

/-- Examples. The triangle at a corner has the orientation of the subdivided triangle, and the
triangle of the midpoints has the opposite one. -/
theorem orientation_triangle :
    orientation (![![0, 0, 0], ![0, 1, 2]] : Fin 2 → Fin 3 → Fin 3) = 1 ∧
      orientation (![![0, 0, 1], ![1, 2, 2]] : Fin 2 → Fin 3 → Fin 3) = -1 := by
  decide

/-- Non-example. The tetrahedron of the midpoints of the edges `0 1`, `0 2`, `0 3` and `1 2` is not
in the subdivision. -/
theorem not_isColorScheme :
    ¬ IsColorScheme (![![0, 0, 0, 1], ![1, 2, 3, 2]] : Fin 2 → Fin 4 → Fin 4) := by
  intro h
  exact absurd (h.monotone (a := toLex (1, 2)) (b := toLex (1, 3)) (by decide)) (by decide)

private theorem ofRows_one {k : ℕ} (r i : Fin k) (j : Fin 2) :
    ![(0 : ℝ), 1] (ofRows ![r] i j) = if toLex (r, (0 : Fin 2)) < toLex (i, j) then 1 else 0 := by
  have h : (ofRows ![r] i j : ℕ) = if toLex (r, (0 : Fin 2)) < toLex (i, j) then 1 else 0 := by
    change #{x : Fin 1 | toLex (![r] x, x.castSucc) < toLex (i, j)} = _
    rw [card_filter, Fin.sum_univ_one]
    rfl
  split_ifs at h ⊢
  · rw [show ofRows ![r] i j = 1 from Fin.ext h]
    rfl
  · rw [show ofRows ![r] i j = 0 from Fin.ext h]
    rfl

/-- Example. The unit interval is cut into the intervals between `i / k` and `(i + 1) / k`. -/
theorem exists_simplex_interval {k : ℕ} (i : Fin k) : ∃ χ : Fin k → Fin 2 → Fin 2,
    IsColorScheme χ ∧ simplex χ ![(0 : ℝ), 1] = ![(i / k : ℝ), (i + 1) / k] := by
  refine ⟨_, isColorScheme_ofRows ![i.rev], funext fun j => ?_⟩
  have hk : (univ : Finset (Fin k)).Nonempty := ⟨i, mem_univ i⟩
  rw [simplex, centroid_eq_centerMass _ hk,
    centerMass_eq_of_sum_1 _ _ (univ.sum_centroidWeights_eq_one_of_nonempty ℝ hk)]
  simp only [ofRows_one, centroidWeights_apply, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum,
    sum_boole]
  fin_cases j
  · have h : #{x : Fin k | toLex (i.rev, (0 : Fin 2)) < toLex (x, (0 : Fin 2))} = i := by
      rw [show ({x : Fin k | toLex (i.rev, (0 : Fin 2)) < toLex (x, (0 : Fin 2))} : Finset _) =
        Ioi i.rev by ext x; simp [Prod.Lex.toLex_lt_toLex], Fin.card_Ioi, Fin.val_rev]
      lia
    change (k : ℝ)⁻¹ * (#{x : Fin k | toLex (i.rev, (0 : Fin 2)) < toLex (x, (0 : Fin 2))} : ℝ) =
      i / k
    rw [h, div_eq_inv_mul]
  · have h : #{x : Fin k | toLex (i.rev, (0 : Fin 2)) < toLex (x, (1 : Fin 2))} = i + 1 := by
      rw [show ({x : Fin k | toLex (i.rev, (0 : Fin 2)) < toLex (x, (1 : Fin 2))} : Finset _) =
        Ici i.rev by ext x; simp [Prod.Lex.toLex_lt_toLex, le_iff_lt_or_eq], Fin.card_Ici,
        Fin.val_rev]
      lia
    change (k : ℝ)⁻¹ * (#{x : Fin k | toLex (i.rev, (0 : Fin 2)) < toLex (x, (1 : Fin 2))} : ℝ) =
      (i + 1) / k
    rw [h, div_eq_inv_mul, Nat.cast_add_one]

universe u v w

variable {V : Type u} {P : Type v} {A : Type w} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
  [AddCommGroup A]

/-- Example. A triangle is cut into the three triangles at its corners and the triangle of the
midpoints of its edges, which has the opposite orientation. -/
theorem pullback_triangle (f : (Fin 3 → P) → A) (x y z : P) :
    pullback 2 f ![x, y, z] = f ![x, midpoint ℝ x y, midpoint ℝ x z] +
      f ![midpoint ℝ x y, y, midpoint ℝ y z] + f ![midpoint ℝ x z, midpoint ℝ y z, z] -
      f ![midpoint ℝ x y, midpoint ℝ x z, midpoint ℝ y z] :=
  pullback_two_triangle f ![x, y, z] fun _ _ => rfl

/-- The coboundary of a function of ordered triangles. -/
private def coboundary (f : (Fin 3 → P) → A) (v : Fin 4 → P) : A :=
  ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • f (v ∘ i.succAbove)

private theorem coboundary_eq (f : (Fin 3 → P) → A) (a b c d : P) :
    coboundary f ![a, b, c, d] =
      f ![b, c, d] - f ![a, c, d] + f ![a, b, d] - f ![a, b, c] := by
  have h0 : ![a, b, c, d] ∘ Fin.succAbove 0 = ![b, c, d] := by
    funext j; fin_cases j <;> rfl
  have h1 : ![a, b, c, d] ∘ Fin.succAbove 1 = ![a, c, d] := by
    funext j; fin_cases j <;> rfl
  have h2 : ![a, b, c, d] ∘ Fin.succAbove 2 = ![a, b, d] := by
    funext j; fin_cases j <;> rfl
  have h3 : ![a, b, c, d] ∘ Fin.succAbove 3 = ![a, b, c] := by
    funext j; fin_cases j <;> rfl
  rw [coboundary, Fin.sum_univ_four, h0, h1, h2, h3]
  simp [pow_succ, sub_eq_add_neg]

/-- Property. The pullback commutes with the coboundary. -/
theorem pullback_coboundary (f : (Fin 3 → P) → A) (v : Fin 4 → P) :
    pullback 2 (fun w : Fin 4 → P => ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • f (w ∘ i.succAbove)) v =
      ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • pullback 2 f (v ∘ i.succAbove) := by
  change pullback 2 (coboundary f) v = coboundary (pullback 2 f) v
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, v = ![a, b, c, d] :=
    ⟨v 0, v 1, v 2, v 3, by funext j; fin_cases j <;> rfl⟩
  rw [pullback_two_tetrahedron _ _ fun _ _ => rfl]
  simp only [coboundary_eq, pullback_triangle]
  simp
  abel

end Published2.EdgewiseSubdivision
