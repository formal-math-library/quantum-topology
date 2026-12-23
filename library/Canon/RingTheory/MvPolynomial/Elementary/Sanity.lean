import Canon.RingTheory.MvPolynomial.Elementary

noncomputable section

open MvPolynomial
open scoped Polynomial

namespace MvPolynomialElementarySanity

variable {R σ : Type*} [CommSemiring R]

/-- Substituting `X = 2`, `Y = 3` into `X²Y + 1 ∈ ℤ[X,Y]` gives `13` (Shoup §7.2.4).
Catalogue: nt-def-polynomial-ring-in-several-variables. -/
theorem eval_X_sq_mul_Y_add_one :
    eval ![2, 3] (X 0 ^ 2 * X 1 + 1 : MvPolynomial (Fin 2) ℤ) = 13 := by
  norm_num

/-- The zero polynomial has total degree `−∞`.
Catalogue: nt-def-total-degree-of-a-polynomial. -/
theorem totalDegree'_zero : totalDegree' (0 : MvPolynomial σ R) = ⊥ :=
  weightedTotalDegree'_zero 1

/-- `Deg(X²Y) = 3` in `ℤ[X,Y]`.
Catalogue: nt-def-total-degree-of-a-polynomial. -/
theorem totalDegree'_X_sq_mul_Y : totalDegree' (X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) ℤ) = 3 := by
  have hne : (X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) ℤ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) (X_ne_zero _)
  rw [totalDegree', weightedTotalDegree_coe _ _ hne, weightedTotalDegree_one,
    ((isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) 2).mul
      (isHomogeneous_X (R := ℤ) (1 : Fin 2))).totalDegree hne]
  simp

/-- A non-zero constant has total degree `0`.
Catalogue: nt-def-total-degree-of-a-polynomial. -/
theorem totalDegree'_C {a : R} (ha : a ≠ 0) : totalDegree' (C a : MvPolynomial σ R) = 0 := by
  rw [totalDegree', weightedTotalDegree_coe _ _ (C_eq_zero.not.2 ha), weightedTotalDegree_one,
    totalDegree_C]
  simp

/-- The zero polynomial has degree `−∞` in every variable.
Catalogue: nt-not-partial-degree-of-a-multivariate-polynomial. -/
theorem degreeOf'_zero [DecidableEq σ] (i : σ) : degreeOf' i (0 : MvPolynomial σ R) = ⊥ := by
  simp [degreeOf']

/-- On non-zero polynomials the partial degree is Mathlib's `degreeOf`.
Catalogue: nt-not-partial-degree-of-a-multivariate-polynomial. -/
theorem degreeOf'_eq_degreeOf [DecidableEq σ] (i : σ) {p : MvPolynomial σ R} (hp : p ≠ 0) :
    degreeOf' i p = p.degreeOf i := by
  have h0 : optionEquivLeft R {j // j ≠ i} (rename (Equiv.optionSubtypeNe i).symm p) ≠ 0 := by
    intro h
    apply hp
    apply rename_injective _ (Equiv.optionSubtypeNe i).symm.injective
    apply (optionEquivLeft R {j // j ≠ i}).injective
    rw [h, map_zero, map_zero]
  rw [degreeOf', Polynomial.degree_eq_natDegree h0, degreeOf_eq_natDegree]

/-- The polynomial `(5Y + 2)X² + (−3Y)X + (4Y + 1) ∈ ℤ[X,Y]` of Shoup's Example 7.32. -/
def example732 : MvPolynomial (Fin 2) ℤ :=
  (C 5 * X 1 + C 2) * X 0 ^ 2 + C (-3) * X 1 * X 0 + (C 4 * X 1 + 1)

/-- Example 7.32: `deg_X g = 2` and `deg_Y g = 1` for `g = (5Y + 2)X² + (−3Y)X + (4Y + 1)`.
Catalogue: nt-not-partial-degree-of-a-multivariate-polynomial. -/
theorem degreeOf'_example732 : degreeOf' 0 example732 = 2 ∧ degreeOf' 1 example732 = 1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hne : example732 ≠ 0 := fun h => by
    have := congrArg (eval 0) h
    simp [example732] at this
  have hA : (C 5 * X 1 + C 2 : MvPolynomial (Fin 2) ℤ) ≠ 0 := fun h => by
    have := congrArg (eval 0) h
    simp only [map_add, map_mul, eval_C, eval_X, map_zero] at this
    norm_num at this
  have dA : degreeOf 0 (C 5 * X 1 + C 2 : MvPolynomial (Fin 2) ℤ) = 0 := by
    have := degreeOf_add_le 0 (C 5 * X 1 : MvPolynomial (Fin 2) ℤ) (C 2)
    rw [degreeOf_mul_X_of_ne _ h01, degreeOf_C, degreeOf_C, max_self] at this
    omega
  have dB : degreeOf 0 (C (-3) * X 1 * X 0 + (C 4 * X 1 + 1) : MvPolynomial (Fin 2) ℤ) < 2 := by
    have h1 := degreeOf_add_le 0 (C (-3) * X 1 * X 0 : MvPolynomial (Fin 2) ℤ) (C 4 * X 1 + 1)
    have h2 := degreeOf_mul_X_self 0 (C (-3) * X 1 : MvPolynomial (Fin 2) ℤ)
    have h3 := degreeOf_add_le 0 (C 4 * X 1 : MvPolynomial (Fin 2) ℤ) 1
    rw [degreeOf_mul_X_of_ne _ h01, degreeOf_C] at h2
    rw [degreeOf_mul_X_of_ne _ h01, degreeOf_C, degreeOf_one, max_self] at h3
    exact lt_of_le_of_lt h1 (max_lt (by omega) (by omega))
  have e0 : example732 = (C 5 * X 1 + C 2) * X 0 ^ 2 + (C (-3) * X 1 * X 0 + (C 4 * X 1 + 1)) := by
    rw [example732, add_assoc]
  have dX : degreeOf 0 example732 = 2 := by
    have hA2 := degreeOf_mul_X_self_pow_eq_add_of_ne_zero (0 : Fin 2) 2 hA
    have key := degreeOf_add_eq_of_degreeOf_lt (i := (0 : Fin 2))
      (p := ((C 5 * X 1 + C 2) * X 0 ^ 2 : MvPolynomial (Fin 2) ℤ))
      (q := C (-3) * X 1 * X 0 + (C 4 * X 1 + 1)) (by omega)
    rw [e0, key]
    omega
  have hP : (C 5 * X 0 ^ 2 + C (-3) * X 0 + C 4 : MvPolynomial (Fin 2) ℤ) ≠ 0 := fun h => by
    have := congrArg (eval 0) h
    simp only [map_add, map_mul, map_pow, eval_C, eval_X, map_zero] at this
    norm_num at this
  have dP : degreeOf 1 (C 5 * X 0 ^ 2 + C (-3) * X 0 + C 4 : MvPolynomial (Fin 2) ℤ) = 0 := by
    have h1 := degreeOf_add_le 1 (C 5 * X 0 ^ 2 + C (-3) * X 0 : MvPolynomial (Fin 2) ℤ) (C 4)
    have h2 := degreeOf_add_le 1 (C 5 * X 0 ^ 2 : MvPolynomial (Fin 2) ℤ) (C (-3) * X 0)
    rw [degreeOf_mul_X_pow_of_ne _ h10, degreeOf_mul_X_of_ne _ h10, degreeOf_C, degreeOf_C,
      max_self] at h2
    rw [degreeOf_C] at h1
    exact Nat.le_zero.1 (h1.trans (max_le h2 le_rfl))
  have dQ : degreeOf 1 (C 2 * X 0 ^ 2 + 1 : MvPolynomial (Fin 2) ℤ) = 0 := by
    have h := degreeOf_add_le 1 (C 2 * X 0 ^ 2 : MvPolynomial (Fin 2) ℤ) 1
    rw [degreeOf_mul_X_pow_of_ne _ h10, degreeOf_C, degreeOf_one, max_self] at h
    omega
  have e1 : example732 = (C 5 * X 0 ^ 2 + C (-3) * X 0 + C 4) * X 1 + (C 2 * X 0 ^ 2 + 1) := by
    rw [example732]; ring
  have dY : degreeOf 1 example732 = 1 := by
    have hP2 := (degreeOf_mul_X_eq_degreeOf_add_one_iff (1 : Fin 2)
      (C 5 * X 0 ^ 2 + C (-3) * X 0 + C 4 : MvPolynomial (Fin 2) ℤ)).2 hP
    have key := degreeOf_add_eq_of_degreeOf_lt (i := (1 : Fin 2))
      (p := ((C 5 * X 0 ^ 2 + C (-3) * X 0 + C 4) * X 1 : MvPolynomial (Fin 2) ℤ))
      (q := C 2 * X 0 ^ 2 + 1) (by omega)
    rw [e1, key]
    omega
  exact ⟨by simp [degreeOf'_eq_degreeOf 0 hne, dX], by simp [degreeOf'_eq_degreeOf 1 hne, dY]⟩

/-- `X² + Y²` lies in `H₂`; `X² + X` is homogeneous of no degree.
Catalogue: nt-def-homogeneous-polynomial-2. -/
theorem homogeneous_test :
    (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℤ) ∈ homogeneousSubmodule (Fin 2) ℤ 2 ∧
      ¬ ∃ m, (X 0 ^ 2 + X 0 : MvPolynomial (Fin 2) ℤ).IsHomogeneous m := by
  refine ⟨(mem_homogeneousSubmodule _ _).2
    ((isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) 2).add (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) 2)),
    ?_⟩
  rintro ⟨m, hm⟩
  have c1 : coeff (Finsupp.single 0 1) (X 0 ^ 2 + X 0 : MvPolynomial (Fin 2) ℤ) = 1 := by
    simp [coeff_X_pow, coeff_X, Finsupp.single_eq_single_iff]
  have c2 : coeff (Finsupp.single 0 2) (X 0 ^ 2 + X 0 : MvPolynomial (Fin 2) ℤ) = 1 := by
    simp [coeff_X_pow, coeff_X, Finsupp.single_eq_single_iff]
  have a := hm.coeff_eq_zero (d := Finsupp.single 0 1)
  have b := hm.coeff_eq_zero (d := Finsupp.single 0 2)
  rw [Finsupp.degree_single, c1] at a
  rw [Finsupp.degree_single, c2] at b
  rcases eq_or_ne m 1 with rfl | h
  · exact one_ne_zero (b (by decide))
  · exact one_ne_zero (a (Ne.symm h))

variable {F : Type*} [Field F]

/-- For `f = Y − X²` over any field, `(1, 1) ∈ V(f)` and `(1, 0) ∉ V(f)`.
Catalogue: nt-def-affine-plane-curve-2. -/
theorem planeZeroLocus_test :
    ((1, 1) : F × F) ∈ planeZeroLocus (X 1 - X 0 ^ 2 : MvPolynomial (Fin 2) F) ∧
      ((1, 0) : F × F) ∉ planeZeroLocus (X 1 - X 0 ^ 2 : MvPolynomial (Fin 2) F) := by
  simp [planeZeroLocus]

/-- Over `ℚ`, `(2, 4) ∈ V(Y − X²)` but `(4, 2) ∉ V(Y − X²)`: the first coordinate is `X`.
Catalogue: nt-def-affine-plane-curve-2. -/
theorem planeZeroLocus_coordinates :
    ((2, 4) : ℚ × ℚ) ∈ planeZeroLocus (X 1 - X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) ∧
      ((4, 2) : ℚ × ℚ) ∉ planeZeroLocus (X 1 - X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) := by
  norm_num [planeZeroLocus]

/-- The zero polynomial vanishes on the whole plane: `V(0) = F × F`.
Catalogue: nt-def-affine-plane-curve-2. -/
theorem planeZeroLocus_zero : planeZeroLocus (0 : MvPolynomial (Fin 2) F) = Set.univ := by
  ext P
  simp [planeZeroLocus]

/-- A non-zero constant vanishes nowhere: `V(c) = ∅`.
Catalogue: nt-def-affine-plane-curve-2. -/
theorem planeZeroLocus_C {c : F} (hc : c ≠ 0) :
    planeZeroLocus (C c : MvPolynomial (Fin 2) F) = ∅ := by
  ext P
  simp [planeZeroLocus, hc]

/-- `[f]_f = 0` in `E = F[X,Y]/(f)`.
Catalogue: nt-con-evaluation-of-a-coordinate-ring-element-at-a-point-of-a-vari. -/
theorem mk_self_eq_zero (f : MvPolynomial (Fin 2) F) :
    (Ideal.Quotient.mk _ f : PlaneCoordinateRing f) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton f))

/-- `[g]_f (P) = g(x, y)` for every representative `g` and `P = (x, y) ∈ V(f)`.
Catalogue: nt-con-evaluation-of-a-coordinate-ring-element-at-a-point-of-a-vari. -/
theorem evalAt_mk {f : MvPolynomial (Fin 2) F} (P : planeZeroLocus f) (g : MvPolynomial (Fin 2) F) :
    PlaneCoordinateRing.evalAt P (Ideal.Quotient.mk _ g : PlaneCoordinateRing f) =
      eval ![P.1.1, P.1.2] g :=
  Ideal.Quotient.lift_mk _ _ _

/-- `[X]_f (P) = x` and `[Y]_f (P) = y` at `P = (x, y) ∈ V(f)`.
Catalogue: nt-con-evaluation-of-a-coordinate-ring-element-at-a-point-of-a-vari. -/
theorem evalAt_X {f : MvPolynomial (Fin 2) F} (P : planeZeroLocus f) :
    PlaneCoordinateRing.evalAt P (Ideal.Quotient.mk _ (X 0) : PlaneCoordinateRing f) = P.1.1 ∧
      PlaneCoordinateRing.evalAt P (Ideal.Quotient.mk _ (X 1) : PlaneCoordinateRing f) = P.1.2 := by
  simp [PlaneCoordinateRing.evalAt]

/-- `M_P` is a maximal ideal of `E`.
Catalogue: nt-def-maximal-ideal-associated-to-a-point-of-an-affine-variety. -/
theorem pointIdeal_isMaximal {f : MvPolynomial (Fin 2) F} (P : planeZeroLocus f) :
    (PlaneCoordinateRing.pointIdeal P).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun a =>
    ⟨(Ideal.Quotient.mk _ (C a) : PlaneCoordinateRing f), by simp [PlaneCoordinateRing.evalAt]⟩

/-- `[X − x]_f` and `[Y − y]_f` lie in `M_P` for `P = (x, y)`.
Catalogue: nt-def-maximal-ideal-associated-to-a-point-of-an-affine-variety. -/
theorem sub_mem_pointIdeal {f : MvPolynomial (Fin 2) F} (P : planeZeroLocus f) :
    (Ideal.Quotient.mk _ (X 0 - C P.1.1) : PlaneCoordinateRing f) ∈
        PlaneCoordinateRing.pointIdeal P ∧
      (Ideal.Quotient.mk _ (X 1 - C P.1.2) : PlaneCoordinateRing f) ∈
        PlaneCoordinateRing.pointIdeal P := by
  simp [PlaneCoordinateRing.pointIdeal, PlaneCoordinateRing.evalAt]

/-- `1 ∉ M_P`: the ideal of a point is proper.
Catalogue: nt-def-maximal-ideal-associated-to-a-point-of-an-affine-variety. -/
theorem one_notMem_pointIdeal {f : MvPolynomial (Fin 2) F} (P : planeZeroLocus f) :
    (1 : PlaneCoordinateRing f) ∉ PlaneCoordinateRing.pointIdeal P := by
  simp [PlaneCoordinateRing.pointIdeal]

/-- `(x, y) ∈ V(Y² − φ)` iff `y² = φ(x)`.
Catalogue: nt-con-hyperelliptic-involution. -/
theorem mem_planeZeroLocus_hyperellipticPolynomial
    (φ : {φ : F[X] // φ ≠ 0 ∧ ∀ x : F, Polynomial.rootMultiplicity x φ ≤ 1}) (P : F × F) :
    P ∈ planeZeroLocus (hyperellipticPolynomial φ) ↔ P.2 ^ 2 = φ.1.eval P.1 := by
  have key (v : Fin 2 → F) : eval v (Polynomial.aeval (X 0) φ.1) = φ.1.eval (v 0) := by
    rw [← MvPolynomial.aeval_eq_eval, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X,
      Polynomial.coe_aeval_eq_eval]
  simp [planeZeroLocus, hyperellipticPolynomial, key, sub_eq_zero]

/-- **The bundled clause.** Over `ℚ`, no admissible `φ` gives `Y²` (that would be `φ = 0`) or
`Y² − X²` (that would be `φ = X²`, with the multiple root `0`): `φ` is non-zero and has no
multiple roots.
Catalogue: nt-con-hyperelliptic-involution. -/
theorem hyperellipticPolynomial_clause_rat :
    ∀ φ, hyperellipticPolynomial (F := ℚ) φ ≠ X 1 ^ 2 ∧
      hyperellipticPolynomial (F := ℚ) φ ≠ X 1 ^ 2 - X 0 ^ 2 := by
  intro φ
  have key (t : ℚ) (q : ℚ[X]) : eval ![t, 0] (Polynomial.aeval (X 0) q) = q.eval t := by
    rw [← MvPolynomial.aeval_eq_eval, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X,
      Polynomial.coe_aeval_eq_eval]
    rfl
  constructor
  · intro h
    apply φ.2.1
    apply Polynomial.funext
    intro t
    have e := congrArg (eval ![t, 0]) h
    simp only [hyperellipticPolynomial, map_sub, map_pow, eval_X, key] at e
    simpa using e
  · intro h
    have hX : φ.1 = Polynomial.X ^ 2 := by
      apply Polynomial.funext
      intro t
      have e := congrArg (eval ![t, 0]) h
      simp only [hyperellipticPolynomial, map_sub, map_pow, eval_X, key] at e
      simpa using e
    have m := φ.2.2 0
    rw [hX, ← sub_zero (Polynomial.X : ℚ[X]), ← map_zero Polynomial.C,
      Polynomial.rootMultiplicity_X_sub_C_pow] at m
    omega

/-- `Deg 0 = −∞` in `ℚ[X,Y]`: fails if `Deg` is Mathlib's `totalDegree` (`0` at `0`).
Catalogue: nt-def-total-degree-of-a-polynomial. -/
theorem totalDegree'_zero_rat : totalDegree' (0 : MvPolynomial (Fin 2) ℚ) = ⊥ :=
  totalDegree'_zero

/-- `deg_X 0 = −∞` in `ℚ[X,Y]`: fails if `deg_{Xᵢ}` is a `natDegree` (`0` at `0`).
Catalogue: nt-not-partial-degree-of-a-multivariate-polynomial. -/
theorem degreeOf'_zero_rat : degreeOf' 0 (0 : MvPolynomial (Fin 2) ℚ) = ⊥ :=
  degreeOf'_zero 0

/-- `deg_Y X = 0` in `ℚ[X,Y]`: fails if the partial degree forgets the variable (total degree).
Catalogue: nt-not-partial-degree-of-a-multivariate-polynomial. -/
theorem degreeOf'_one_X_zero : degreeOf' 1 (X 0 : MvPolynomial (Fin 2) ℚ) = 0 := by
  rw [degreeOf'_eq_degreeOf 1 (X_ne_zero 0), degreeOf_X]
  simp

/-- `(0, 0) ∈ V(0)` over `ℚ`: fails if `V` excludes the zero polynomial.
Catalogue: nt-def-affine-plane-curve-2. -/
theorem zero_mem_planeZeroLocus_zero_rat :
    ((0, 0) : ℚ × ℚ) ∈ planeZeroLocus (0 : MvPolynomial (Fin 2) ℚ) := by
  simp [planeZeroLocus]

/-- `[X]_f = 0` in `ℚ[X,Y]/(X)`: fails if the quotient is by `(f²)` instead of `(f)`.
Catalogue: nt-con-evaluation-of-a-coordinate-ring-element-at-a-point-of-a-vari. -/
theorem mk_X_zero_eq_zero_rat :
    (Ideal.Quotient.mk _ (X 0) : PlaneCoordinateRing (X 0 : MvPolynomial (Fin 2) ℚ)) = 0 :=
  mk_self_eq_zero _

/-- `[X]_0 (1, 2) = 1` on `V(0) = ℚ²`: fails if evaluation swaps the coordinates.
Catalogue: nt-con-evaluation-of-a-coordinate-ring-element-at-a-point-of-a-vari. -/
theorem evalAt_X_zero_one_two :
    ∀ h : ((1, 2) : ℚ × ℚ) ∈ planeZeroLocus (0 : MvPolynomial (Fin 2) ℚ),
      PlaneCoordinateRing.evalAt ⟨(1, 2), h⟩
        (Ideal.Quotient.mk _ (X 0) : PlaneCoordinateRing (0 : MvPolynomial (Fin 2) ℚ)) = 1 :=
  fun h => (evalAt_X ⟨(1, 2), h⟩).1

/-- `[Y]_0 ∈ M_{(0,0)}` in `ℚ[X,Y]/(0)`: fails if `M_P` forgets the generator `[Y − y]`.
Catalogue: nt-def-maximal-ideal-associated-to-a-point-of-an-affine-variety. -/
theorem X_one_mem_pointIdeal_origin_rat :
    ∀ h : ((0, 0) : ℚ × ℚ) ∈ planeZeroLocus (0 : MvPolynomial (Fin 2) ℚ),
      (Ideal.Quotient.mk _ (X 1) : PlaneCoordinateRing (0 : MvPolynomial (Fin 2) ℚ)) ∈
        PlaneCoordinateRing.pointIdeal ⟨(0, 0), h⟩ := by
  intro h
  simp [PlaneCoordinateRing.pointIdeal, PlaneCoordinateRing.evalAt]

/-- In `𝔽₂[X,Y]` (`𝔽₂ = ZMod 2`) the polynomials `X²` and `X` are distinct, although they take
the same value at every point of `𝔽₂ × 𝔽₂`.
Catalogue: nt-def-polynomial-ring-in-several-variables. -/
theorem X_sq_ne_X_zmod_two :
    (X 0 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)) ≠ X 0 ∧
      ∀ v : Fin 2 → ZMod 2,
        eval v (X 0 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)) = eval v (X 0) := by
  refine ⟨fun h => ?_, fun v => ?_⟩
  · have h' := congrArg totalDegree h
    rw [totalDegree_X_pow, totalDegree_X] at h'
    omega
  · have h2 : ∀ x : ZMod 2, x ^ 2 = x := by decide
    simp [h2]

/-- In `ℤ[X,Y]` the coefficient of the monomial `XY` in `(X + Y)²` is `2`.
Catalogue: nt-def-polynomial-ring-in-several-variables. -/
theorem coeff_X_mul_Y_add_sq :
    coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
      ((X 0 + X 1) ^ 2 : MvPolynomial (Fin 2) ℤ) = 2 := by
  have hm : (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [X, X, monomial_mul, one_mul]
  have e : ((X 0 + X 1) ^ 2 : MvPolynomial (Fin 2) ℤ) =
      X 0 ^ 2 + X 1 ^ 2 + C 2 * monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [← hm, show (C 2 : MvPolynomial (Fin 2) ℤ) = 2 from map_ofNat C 2]
    ring
  have h0 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 :=
    fun h => by
      have h' := DFunLike.congr_fun h 1
      simp at h'
  have h1 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 :=
    fun h => by
      have h' := DFunLike.congr_fun h 0
      simp at h'
  rw [e, coeff_add, coeff_add, coeff_X_pow, coeff_X_pow, coeff_C_mul, coeff_monomial,
    if_neg h0, if_neg h1]
  simp

/-- The zero polynomial of `ℤ[X,Y]` is homogeneous of degree `3` and of degree `5`.
Catalogue: nt-def-homogeneous-polynomial-2. -/
theorem zero_isHomogeneous_three_five :
    (0 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 3 ∧
      (0 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 5 :=
  ⟨isHomogeneous_zero _ _ 3, isHomogeneous_zero _ _ 5⟩

/-- `XY ∈ ℤ[X,Y]` is homogeneous of degree `2` and not of degree `1`.
Catalogue: nt-def-homogeneous-polynomial-2. -/
theorem X_mul_Y_isHomogeneous_two :
    (X 0 * X 1 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 2 ∧
      ¬ (X 0 * X 1 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 1 := by
  have h2 : (X 0 * X 1 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 2 :=
    (isHomogeneous_X (R := ℤ) (0 : Fin 2)).mul (isHomogeneous_X (R := ℤ) (1 : Fin 2))
  refine ⟨h2, fun h1 => ?_⟩
  have h := h2.inj_right h1 (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
  omega

end MvPolynomialElementarySanity
