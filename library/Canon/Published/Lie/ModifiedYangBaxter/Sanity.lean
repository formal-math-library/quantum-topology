import Canon.Published.Lie.ModifiedYangBaxter
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Tests for the modified classical Yang–Baxter equation

On traceless matrices with the trace form the difference of the strictly upper and the strictly
lower triangular part is a solution with constant `1`. The identity satisfies the equation and is not
skew-symmetric, the zero operator is skew-symmetric and does not satisfy the equation. The bracket
`[R x, y] + [x, R y]` of a solution satisfies the Jacobi identity.
-/

namespace Published.Lie.ModifiedYangBaxterSanity

section General

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] {B : LinearMap.BilinForm K L}
  {α : K} {R : L →ₗ[K] L}

/-- The zero operator is a solution exactly when `α` kills all brackets. -/
theorem isModifiedYangBaxter_zero_iff :
    IsModifiedYangBaxter B α (0 : L →ₗ[K] L) ↔ ∀ x y : L, α • ⁅x, y⁆ = 0 := by
  constructor
  · intro h x y
    have h1 := h.yangBaxter x y
    simpa using h1.symm
  · intro h
    refine ⟨fun x y => by simp, fun x y => by simp [h x y]⟩

/-- A skew-symmetric operator moves to the other argument of the form with a sign. -/
theorem skew_apply (h : IsModifiedYangBaxter B α R) (x y : L) : B (R x) y = -B x (R y) := by
  simpa using h.skew x y

/-- Multiplying a solution by a scalar `c` multiplies its constant by `c ^ 2`. -/
theorem isModifiedYangBaxter_smul (h : IsModifiedYangBaxter B α R) (c : K) :
    IsModifiedYangBaxter B (c ^ 2 * α) (c • R) := by
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · simp [skew_apply h]
  · have h1 := h.yangBaxter x y
    simp only [LinearMap.smul_apply, smul_lie, lie_smul, map_add, map_smul] at h1 ⊢
    linear_combination (norm := module) c ^ 2 • h1

/-- For a solution `R` the bracket `[R x, y] + [x, R y]` satisfies the Jacobi identity. -/
theorem jacobi_of_isModifiedYangBaxter (h : IsModifiedYangBaxter B α R) (x y z : L) :
    (⁅R (⁅R x, y⁆ + ⁅x, R y⁆), z⁆ + ⁅⁅R x, y⁆ + ⁅x, R y⁆, R z⁆) +
        (⁅R (⁅R y, z⁆ + ⁅y, R z⁆), x⁆ + ⁅⁅R y, z⁆ + ⁅y, R z⁆, R x⁆) +
      (⁅R (⁅R z, x⁆ + ⁅z, R x⁆), y⁆ + ⁅⁅R z, x⁆ + ⁅z, R x⁆, R y⁆) = 0 := by
  have h0 : ∀ u v : L, R (⁅R u, v⁆ + ⁅u, R v⁆) = ⁅R u, R v⁆ + α • ⁅u, v⁆ := fun u v => by
    linear_combination (norm := module) -h.yangBaxter u v
  have h1 : ∀ u v w : L, ⁅⁅u, v⁆, w⁆ + ⁅⁅v, w⁆, u⁆ + ⁅⁅w, u⁆, v⁆ = 0 := fun u v w => by
    have h2 := lie_jacobi u v w
    rw [← lie_skew u ⁅v, w⁆, ← lie_skew v ⁅w, u⁆, ← lie_skew w ⁅u, v⁆] at h2
    linear_combination (norm := module) -h2
  rw [h0, h0, h0]
  simp only [add_lie, smul_lie]
  linear_combination (norm := module) h1 (R x) (R y) z + h1 (R x) y (R z) + h1 x (R y) (R z) +
    α • h1 x y z

/-- For `R = 2 f - 1`, with `2` invertible: `R` is a solution with constant `1` exactly when `f` and
its adjoint add up to the identity and `f` is a Rota–Baxter operator of weight `-1`. -/
theorem isModifiedYangBaxter_one_iff [Invertible (2 : K)] {f : L →ₗ[K] L}
    (hf : ∀ x, R x = (2 : K) • f x - x) :
    IsModifiedYangBaxter B 1 R ↔ (∀ x y, B (f x) y + B x (f y) = B x y) ∧
      ∀ x y, ⁅f x, f y⁆ = f (⁅f x, y⁆ + ⁅x, f y⁆ - ⁅x, y⁆) := by
  have h2 : ∀ m : L, (2 : K) • m = 0 → m = 0 := fun m hm => by
    rw [← one_smul K m, ← invOf_mul_self (2 : K), mul_smul, hm, smul_zero]
  have h3 : ∀ x y : L, ⁅R x, R y⁆ - R (⁅R x, y⁆ + ⁅x, R y⁆) + (1 : K) • ⁅x, y⁆ =
      (2 : K) • (2 : K) • (⁅f x, f y⁆ - f (⁅f x, y⁆ + ⁅x, f y⁆ - ⁅x, y⁆)) := fun x y => by
    simp only [hf, sub_lie, lie_sub, smul_lie, lie_smul, map_add, map_sub, map_smul]
    module
  constructor
  · intro h
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · have h4 := skew_apply h x y
      simp only [hf, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul] at h4
      refine (isUnit_of_invertible (2 : K)).mul_left_cancel ?_
      linear_combination h4
    · refine sub_eq_zero.1 (h2 _ (h2 _ ?_))
      rw [← h3, h.yangBaxter]
      exact neg_add_cancel _
  · rintro ⟨h, h'⟩
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · simp only [Pi.neg_apply, hf, map_neg, map_sub, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul]
      linear_combination 2 * h x y
    · refine eq_neg_of_add_eq_zero_left ((h3 x y).trans ?_)
      rw [sub_eq_zero.2 (h' x y), smul_zero, smul_zero]

end General

section Matrices

open Matrix

variable (n : ℕ) (K : Type*) [CommRing K]

/-- The side of the diagonal on which a matrix entry lies: `1` above, `-1` below, `0` on it. -/
def side (i j : Fin n) : K :=
  if i < j then 1 else if j < i then -1 else 0

theorem side_swap (i j : Fin n) : side n K j i = -side n K i j := by
  rcases lt_trichotomy i j with h | h | h
  · simp [side, h, h.not_gt]
  · simp [side, h]
  · simp [side, h, h.not_gt]

theorem side_mul_side (i j l : Fin n) (h : ¬ (i = l ∧ l = j)) :
    side n K i l * side n K l j - side n K i j * (side n K i l + side n K l j) + 1 = 0 := by
  unfold side
  split_ifs <;> first | (exfalso; omega) | ring

/-- The difference of the strictly upper and the strictly lower triangular part of a traceless
matrix. -/
def upperSubLower : LieAlgebra.SpecialLinear.sl (Fin n) K →ₗ[K]
    LieAlgebra.SpecialLinear.sl (Fin n) K where
  toFun X := ⟨Matrix.of fun i j => side n K i j * X.1 i j, by
    change Matrix.trace (Matrix.of fun i j => side n K i j * X.1 i j) = 0
    simp [Matrix.trace, side]⟩
  map_add' _ _ := Subtype.ext (Matrix.ext fun _ _ => mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (Matrix.ext fun _ _ => mul_left_comm _ _ _)

/-- The trace form on traceless matrices. -/
def traceForm : LinearMap.BilinForm K (LieAlgebra.SpecialLinear.sl (Fin n) K) :=
  LinearMap.mk₂ K (fun X Y => Matrix.trace (X.1 * Y.1)) (fun X X' Y => by simp [add_mul])
    (fun c X Y => by simp) (fun X Y Y' => by simp [mul_add]) (fun c X Y => by simp)

/-- The difference of the triangular parts is a solution with constant `1`. -/
theorem isModifiedYangBaxter_upperSubLower :
    IsModifiedYangBaxter (traceForm n K) 1 (upperSubLower n K) := by
  refine ⟨fun X Y => ?_, fun X Y => Subtype.ext (Matrix.ext fun i j => ?_)⟩
  · change ∑ i, ∑ j, side n K i j * X.1 i j * Y.1 j i =
      ∑ i, ∑ j, X.1 i j * -(side n K j i * Y.1 j i)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [side_swap n K i j]
    ring
  · change (∑ l, side n K i l * X.1 i l * (side n K l j * Y.1 l j) -
          ∑ l, side n K i l * Y.1 i l * (side n K l j * X.1 l j)) -
        side n K i j * ((∑ l, side n K i l * X.1 i l * Y.1 l j -
            ∑ l, Y.1 i l * (side n K l j * X.1 l j)) +
          (∑ l, X.1 i l * (side n K l j * Y.1 l j) -
            ∑ l, side n K i l * Y.1 i l * X.1 l j)) =
      -(1 * (∑ l, X.1 i l * Y.1 l j - ∑ l, Y.1 i l * X.1 l j))
    rw [← sub_eq_zero]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h : i = l ∧ l = j
    · obtain ⟨rfl, rfl⟩ := h
      ring
    · linear_combination (X.1 i l * Y.1 l j - Y.1 i l * X.1 l j) * side_mul_side n K i j l h

end Matrices

/-! ### Operators that fail one of the conditions -/

/-- On the traceless matrices of size two the identity satisfies the equation with constant `1`, but
it is not skew-symmetric for a nonzero form. -/
theorem not_isModifiedYangBaxter_id
    {B : LinearMap.BilinForm ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)} (hB : B ≠ 0) :
    ¬ IsModifiedYangBaxter B 1 LinearMap.id := fun h =>
  hB (LinearMap.ext₂ fun X Y => self_eq_neg.1 (skew_apply h X Y))

/-- On the traceless matrices of size two the zero operator is skew-symmetric for the Killing form,
but it does not satisfy the equation with constant `1`. -/
theorem not_isModifiedYangBaxter_zero :
    ¬ IsModifiedYangBaxter (killingForm ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)) 1 0 :=
  fun h => LieAlgebra.SpecialLinear.sl_non_abelian (n := Fin 2) (R := ℚ) (by simp)
    ⟨fun X Y => by simpa using isModifiedYangBaxter_zero_iff.1 h X Y⟩

end Published.Lie.ModifiedYangBaxterSanity
