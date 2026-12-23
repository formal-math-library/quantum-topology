/-
Tests for the generators `x`, `y`, `z` of the skein algebra of the torus.
-/
import Canon.Skein.TorusGenerators
import Canon.Skein.TorusThreaded.Sanity
import Canon.Lemmas.Skein.TorusGenerators

/-!
# Tests for `Skein.torusX`, `Skein.torusY` and `Skein.torusZ`

* Values: `x`, `y` and `z` are the classes of the second circle factor, of the first circle
  factor and of the diagonal of the torus; they are the threaded elements `(0, 1)_T`, `(1, 0)_T`
  and `(1, 1)_T` of Frohman and Gelca; reversing a curve does not change them.
* Products: `y x = A z + A⁻¹ w` and `x y = A⁻¹ z + A w`, where `w` is the class of the curve of
  slope `(1, -1)`.
* The relations of Bullock and Przytycki.  With the orientation of the torus and the order of
  stacking of this library they read `A y x - A⁻¹ x y = (A² - A⁻²) z`,
  `A x z - A⁻¹ z x = (A² - A⁻²) y`, `A z y - A⁻¹ y z = (A² - A⁻²) x` and
  `A² y² + A⁻² x² + A² z² - A y x z = 2 (A² + A⁻²)`.
* Chebyshev polynomials: `T_n (x) = (0, n)_T`, `T_n (y) = (n, 0)_T` and `T_n (z) = (n, n)_T`.
* The elements `1`, `x`, `y`, `z` are linearly independent, and `x`, `y`, `z` generate the skein
  algebra of the torus.
* `x` and `y` commute exactly when `A = A⁻¹`.
* Non-examples: over a nontrivial ring the three elements are different from each other and
  from the unit, `z` is neither the class of the other diagonal nor the product `x y`.
-/

namespace Skein.TorusGeneratorsSanity

open Polynomial TorusProductToSum

variable (R : Type*) [CommRing R] (A : Rˣ)

/-! ### Values -/

/-- `x` is the class of the second circle factor `{1} × Circle` of the torus. -/
theorem torusX_eq_curveClass_range :
    torusX R A = curveClass Surface.torusOrientation R A
      (Set.range fun w : Circle => ((1 : Circle), w)) := by
  show curveClass Surface.torusOrientation R A
    (Set.range fun w : Circle => (w ^ (0 : ℤ), w ^ (1 : ℤ))) = _
  simp only [zpow_zero, zpow_one]

/-- `y` is the class of the first circle factor `Circle × {1}` of the torus. -/
theorem torusY_eq_curveClass_range :
    torusY R A = curveClass Surface.torusOrientation R A
      (Set.range fun w : Circle => (w, (1 : Circle))) := by
  show curveClass Surface.torusOrientation R A
    (Set.range fun w : Circle => (w ^ (1 : ℤ), w ^ (0 : ℤ))) = _
  simp only [zpow_zero, zpow_one]

/-- `z` is the class of the diagonal of the torus. -/
theorem torusZ_eq_curveClass_range :
    torusZ R A = curveClass Surface.torusOrientation R A
      (Set.range fun w : Circle => (w, w)) := by
  show curveClass Surface.torusOrientation R A
    (Set.range fun w : Circle => (w ^ (1 : ℤ), w ^ (1 : ℤ))) = _
  simp only [zpow_one]

/-- `x` is the threaded element `(0, 1)_T` of Frohman and Gelca. -/
theorem torusX_eq_torusThreaded : torusX R A = torusThreaded R A (0, 1) :=
  (torusThreaded_of_isCoprime R A isCoprime_one_right).symm

/-- `y` is the threaded element `(1, 0)_T` of Frohman and Gelca. -/
theorem torusY_eq_torusThreaded : torusY R A = torusThreaded R A (1, 0) :=
  (torusThreaded_of_isCoprime R A isCoprime_one_left).symm

/-- `z` is the threaded element `(1, 1)_T` of Frohman and Gelca. -/
theorem torusZ_eq_torusThreaded : torusZ R A = torusThreaded R A (1, 1) :=
  (torusThreaded_of_isCoprime R A isCoprime_one_left).symm

/-- The pairs `(p, q)` and `(-p, -q)` give the same link: `x = L_{0,-1}`, `y = L_{-1,0}` and
`z = L_{-1,-1}`. -/
theorem torus_eq_curveClass_neg :
    torusX R A = curveClass Surface.torusOrientation R A (torusCurve 0 (-1)) ∧
      torusY R A = curveClass Surface.torusOrientation R A (torusCurve (-1) 0) ∧
      torusZ R A = curveClass Surface.torusOrientation R A (torusCurve (-1) (-1)) := by
  have h1 := torusCurve_neg_neg 0 1
  have h2 := torusCurve_neg_neg 1 0
  have h3 := torusCurve_neg_neg 1 1
  rw [neg_zero] at h1 h2
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; rfl
  · rw [h2]; rfl
  · rw [h3]; rfl

/-- The three elements are the classes of the oriented curves `Skein.torusSlopeCurve` of slopes
`(0, 1)`, `(1, 0)` and `(1, 1)`. -/
theorem torus_eq_curveClass_range_torusSlopeCurve :
    torusX R A = curveClass Surface.torusOrientation R A
        (Set.range (torusSlopeCurve 0 1 isCoprime_one_right)) ∧
      torusY R A = curveClass Surface.torusOrientation R A
        (Set.range (torusSlopeCurve 1 0 isCoprime_one_left)) ∧
      torusZ R A = curveClass Surface.torusOrientation R A
        (Set.range (torusSlopeCurve 1 1 isCoprime_one_left)) :=
  ⟨rfl, rfl, rfl⟩

/-! ### Products and the relations of Bullock and Przytycki -/

/-- The product `y x`, in which `y` lies above `x`: the crossing of the two circle factors is
resolved into the two diagonals, `y x = A z + A⁻¹ w`, where `w` is the class of the curve of
slope `(1, -1)`. -/
theorem torusY_mul_torusX :
    torusY R A * torusX R A = (A : R) • torusZ R A +
      ((A⁻¹ : Rˣ) : R) • curveClass Surface.torusOrientation R A (torusCurve 1 (-1)) := by
  have h1 := torusThreaded_mul_eq R A 1 0 0 1
  have hw : torusThreaded R A (1, -1) =
      curveClass Surface.torusOrientation R A (torusCurve 1 (-1)) :=
    torusThreaded_of_isCoprime R A isCoprime_one_left
  norm_num at h1
  rw [torusY_eq_torusThreaded, torusX_eq_torusThreaded, torusZ_eq_torusThreaded, ← hw, h1]

/-- The product `x y`, in which `x` lies above `y`: `x y = A⁻¹ z + A w`, where `w` is the class
of the curve of slope `(1, -1)`. -/
theorem torusX_mul_torusY :
    torusX R A * torusY R A = ((A⁻¹ : Rˣ) : R) • torusZ R A +
      (A : R) • curveClass Surface.torusOrientation R A (torusCurve 1 (-1)) := by
  have h1 := torusThreaded_mul_eq R A 0 1 1 0
  have hn := torusThreaded_neg R A (1, -1)
  have hw : torusThreaded R A (1, -1) =
      curveClass Surface.torusOrientation R A (torusCurve 1 (-1)) :=
    torusThreaded_of_isCoprime R A isCoprime_one_left
  simp only [Prod.neg_mk, neg_neg] at hn
  norm_num at h1
  rw [hn] at h1
  rw [torusY_eq_torusThreaded, torusX_eq_torusThreaded, torusZ_eq_torusThreaded, ← hw, h1]

/-- The first relation of Bullock and Przytycki: `A y x - A⁻¹ x y = (A² - A⁻²) z`. -/
theorem smul_torusY_mul_torusX_sub :
    (A : R) • (torusY R A * torusX R A) - ((A⁻¹ : Rˣ) : R) • (torusX R A * torusY R A) =
      ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • torusZ R A := by
  rw [torusY_mul_torusX, torusX_mul_torusY]
  module

/-- The second relation of Bullock and Przytycki: `A x z - A⁻¹ z x = (A² - A⁻²) y`. -/
theorem smul_torusX_mul_torusZ_sub :
    (A : R) • (torusX R A * torusZ R A) - ((A⁻¹ : Rˣ) : R) • (torusZ R A * torusX R A) =
      ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • torusY R A := by
  have h1 := torusThreaded_mul_eq R A 0 1 1 1
  have h2 := torusThreaded_mul_eq R A 1 1 0 1
  have hn := torusThreaded_neg R A (1, 0)
  simp only [Prod.neg_mk, neg_zero] at hn
  norm_num at h1 h2
  rw [hn] at h1
  rw [torusY_eq_torusThreaded, torusX_eq_torusThreaded, torusZ_eq_torusThreaded, h1, h2]
  module

/-- The third relation of Bullock and Przytycki: `A z y - A⁻¹ y z = (A² - A⁻²) x`. -/
theorem smul_torusZ_mul_torusY_sub :
    (A : R) • (torusZ R A * torusY R A) - ((A⁻¹ : Rˣ) : R) • (torusY R A * torusZ R A) =
      ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) • torusX R A := by
  have h1 := torusThreaded_mul_eq R A 1 1 1 0
  have h2 := torusThreaded_mul_eq R A 1 0 1 1
  have hn := torusThreaded_neg R A (0, 1)
  simp only [Prod.neg_mk, neg_zero] at hn
  norm_num at h1 h2
  rw [hn] at h2
  rw [torusY_eq_torusThreaded, torusX_eq_torusThreaded, torusZ_eq_torusThreaded, h1, h2]
  module

/-- The cubic relation of Bullock and Przytycki:
`A² y² + A⁻² x² + A² z² - A y x z - 2 (A² + A⁻²) = 0`. -/
theorem torus_cubic_relation :
    (A : R) ^ 2 • torusY R A ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2 • torusX R A ^ 2 +
        (A : R) ^ 2 • torusZ R A ^ 2 -
        (A : R) • (torusY R A * torusX R A * torusZ R A) -
        (2 * (A : R) ^ 2 + 2 * ((A⁻¹ : Rˣ) : R) ^ 2) • 1 = 0 := by
  rw [torusY_eq_torusThreaded, torusX_eq_torusThreaded, torusZ_eq_torusThreaded]
  exact TorusThreadedSanity.torusThreaded_bullock_przytycki R A

/-- The square of `x` is the threaded element `(0, 2)_T` plus twice the unit: threading `x` by
the polynomial `T_2 = X ^ 2 - 2` gives `(0, 2)_T`. -/
theorem torusX_sq : torusX R A ^ 2 = torusThreaded R A (0, 2) + 2 := by
  have h1 := torusThreaded_mul_eq R A 0 1 0 1
  have h0 : torusThreaded R A (0, 0) = 2 := (torusThreaded_isThreadedFamily R A).1
  norm_num at h1
  rw [torusX_eq_torusThreaded, pow_two, h1, h0]

/-! ### Chebyshev polynomials of the generators -/

/-- The Chebyshev polynomial `T_n`, with `T_0 = 2` and `T_1 = X`, of each of the three generators
is a threaded element: `T_n (x) = (0, n)_T`, `T_n (y) = (n, 0)_T` and `T_n (z) = (n, n)_T`. -/
theorem aeval_torus_chebyshev (n : ℤ) :
    aeval (torusX R A) (Chebyshev.C R n) = torusThreaded R A (0, n) ∧
      aeval (torusY R A) (Chebyshev.C R n) = torusThreaded R A (n, 0) ∧
      aeval (torusZ R A) (Chebyshev.C R n) = torusThreaded R A (n, n) := by
  have h1 := torusThreaded_zsmul R A (u := (0, 1)) isCoprime_one_right n
  have h2 := torusThreaded_zsmul R A (u := (1, 0)) isCoprime_one_left n
  have h3 := torusThreaded_zsmul R A (u := (1, 1)) isCoprime_one_left n
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one] at h1 h2 h3
  exact ⟨h1.symm, h2.symm, h3.symm⟩

/-! ### Independence and generation -/

/-- The unit and the three generators are linearly independent, over every commutative ring and
at every unit. -/
theorem linearIndependent_one_torusX_torusY_torusZ :
    LinearIndependent R ![1, torusX R A, torusY R A, torusZ R A] := by
  obtain ⟨c, hc1, hc⟩ := exists_coord_torusThreaded R A
  obtain ⟨c₀, hc₀, hc₀'⟩ := exists_unitCoord_torusThreaded R A
  have hx : IsRep ((0, 1) : ℤ × ℤ) := Or.inr ⟨rfl, one_pos⟩
  have hy : IsRep ((1, 0) : ℤ × ℤ) := Or.inl one_pos
  have hz : IsRep ((1, 1) : ℤ × ℤ) := Or.inl one_pos
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_four, Matrix.cons_val] at hg
  rw [torusX_eq_torusThreaded, torusY_eq_torusThreaded, torusZ_eq_torusThreaded] at hg
  have e0 := congrArg c₀ hg
  have e1 := congrArg (c (0, 1)) hg
  have e2 := congrArg (c (1, 0)) hg
  have e3 := congrArg (c (1, 1)) hg
  simp only [map_add, map_smul, map_zero, hc₀, hc₀' _ hx, hc₀' _ hy, hc₀' _ hz, hc1,
    hc _ _ hx hx, hc _ _ hx hy, hc _ _ hx hz, hc _ _ hy hx, hc _ _ hy hy, hc _ _ hy hz,
    hc _ _ hz hx, hc _ _ hz hy, hc _ _ hz hz, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
    Prod.mk.injEq, zero_ne_one, one_ne_zero, and_false, false_and, and_self, if_true, if_false]
    at e0 e1 e2 e3
  intro i
  fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3

/-- The three elements generate the skein algebra of the torus, over every commutative ring and
at every unit. -/
theorem adjoin_torusX_torusY_torusZ :
    Algebra.adjoin R ({torusX R A, torusY R A, torusZ R A} :
      Set (SkeinAlgebra Surface.torusOrientation R A)) = ⊤ := by
  rw [torusX_eq_torusThreaded, torusY_eq_torusThreaded, torusZ_eq_torusThreaded]
  exact adjoin_torusThreaded_eq_top R A

/-! ### Commutation -/

/-- The generators `x` and `y` commute exactly when `A = A⁻¹`. -/
theorem commute_torusX_torusY_iff :
    Commute (torusX R A) (torusY R A) ↔ (A : R) = ((A⁻¹ : Rˣ) : R) := by
  have hw : torusThreaded R A (1, -1) =
      curveClass Surface.torusOrientation R A (torusCurve 1 (-1)) :=
    torusThreaded_of_isCoprime R A isCoprime_one_left
  constructor
  · intro h
    have h1 : torusX R A * torusY R A = torusY R A * torusX R A := h
    rw [torusX_mul_torusY, torusY_mul_torusX, torusZ_eq_torusThreaded, ← hw] at h1
    obtain ⟨c, hc1, hc⟩ := exists_coord_torusThreaded R A
    have hz : IsRep ((1, 1) : ℤ × ℤ) := Or.inl one_pos
    have hw' : IsRep ((1, -1) : ℤ × ℤ) := Or.inl one_pos
    have e := congrArg (c (1, -1)) h1
    simpa [hc _ _ hw' hz, hc _ _ hw' hw'] using e
  · intro h
    show torusX R A * torusY R A = torusY R A * torusX R A
    rw [torusX_mul_torusY, torusY_mul_torusX, h]

/-! ### Non-examples -/

/-- Over a nontrivial ring the three generators are different from each other and from the
unit. -/
theorem torus_ne [Nontrivial R] :
    torusX R A ≠ torusY R A ∧ torusX R A ≠ torusZ R A ∧ torusY R A ≠ torusZ R A ∧
      torusX R A ≠ 1 ∧ torusY R A ≠ 1 ∧ torusZ R A ≠ 1 := by
  have hx : IsRep ((0, 1) : ℤ × ℤ) := Or.inr ⟨rfl, one_pos⟩
  have hy : IsRep ((1, 0) : ℤ × ℤ) := Or.inl one_pos
  have hz : IsRep ((1, 1) : ℤ × ℤ) := Or.inl one_pos
  rw [torusX_eq_torusThreaded, torusY_eq_torusThreaded, torusZ_eq_torusThreaded]
  exact ⟨torusThreaded_ne_of_isRep R A hx hy (by simp),
    torusThreaded_ne_of_isRep R A hx hz (by simp),
    torusThreaded_ne_of_isRep R A hy hz (by simp), torusThreaded_ne_one_of_isRep R A hx,
    torusThreaded_ne_one_of_isRep R A hy, torusThreaded_ne_one_of_isRep R A hz⟩

/-- The class of the other diagonal, the curve of slope `(1, -1)`, is not `z`. -/
theorem curveClass_torusCurve_one_neg_one_ne_torusZ [Nontrivial R] :
    curveClass Surface.torusOrientation R A (torusCurve 1 (-1)) ≠ torusZ R A := by
  have hw : torusThreaded R A (1, -1) =
      curveClass Surface.torusOrientation R A (torusCurve 1 (-1)) :=
    torusThreaded_of_isCoprime R A isCoprime_one_left
  rw [← hw, torusZ_eq_torusThreaded]
  exact torusThreaded_ne_of_isRep R A (Or.inl one_pos) (Or.inl one_pos) (by simp)

/-- The element `z` is not the product `x y`: the union of two curves which cross is not the
curve obtained by resolving the crossing. -/
theorem torusX_mul_torusY_ne_torusZ [Nontrivial R] : torusX R A * torusY R A ≠ torusZ R A := by
  intro h
  have hw : torusThreaded R A (1, -1) =
      curveClass Surface.torusOrientation R A (torusCurve 1 (-1)) :=
    torusThreaded_of_isCoprime R A isCoprime_one_left
  rw [torusX_mul_torusY, torusZ_eq_torusThreaded, ← hw] at h
  obtain ⟨c, hc1, hc⟩ := exists_coord_torusThreaded R A
  have hz : IsRep ((1, 1) : ℤ × ℤ) := Or.inl one_pos
  have hw' : IsRep ((1, -1) : ℤ × ℤ) := Or.inl one_pos
  have e := congrArg (c (1, -1)) h
  simp [hc _ _ hw' hz, hc _ _ hw' hw'] at e

end Skein.TorusGeneratorsSanity
