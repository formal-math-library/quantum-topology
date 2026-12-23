/-
Tests for the quantum torus of the ideal triangle.
-/
import Canon.Skein.TriangleQuantumTorus
import Canon.Lemmas.Skein.TriangleQuantumTorus
import Canon.Lemmas.Skein.QuantumTorusGroupAlgebra
import Canon.Skein.Cluster.FockGoncharov.QuantumTorus
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the quantum torus of the ideal triangle

* The generators `α`, `β`, `γ` are invertible and satisfy `q αβ = βα`, `q βγ = γβ`, `q γα = αγ`;
  for all pairs, `x i * x j = q ^ a i j • (x j * x i)` with the skew-symmetric matrix
  `a = (0, -1, 1; 1, 0, -1; -1, 1, 0)`.
* The presentation: three units of an algebra with the three relations are the images of `α`,
  `β`, `γ` under exactly one map of algebras.
* There are no other relations: the ordered monomials `α ^ k₀ β ^ k₁ γ ^ k₂` form a basis, and
  the monomial `e k` of the model is `q ^ (k₀ k₁ + k₁ k₂) • α ^ k₀ β ^ k₁ γ ^ k₂`.
* Values over the rationals at `q = 2`: `2 αβ = βα`, `2 βγ = γβ`, `2 γα = αγ`, and the relations
  with the two generators exchanged fail; no two of the generators commute.
* At `q = 1` the algebra is commutative; a commutative algebra other than zero receives no map
  from the triangle torus over the rationals at `q = 2`.
* The rotation `α ↦ β ↦ γ ↦ α` is an automorphism of order three.
* The algebra is isomorphic to the triangle torus `LinearMap.BilinForm.QuantumTorus.Triangle`,
  a quotient of the free algebra on `ℤ³` that the library also holds, by an isomorphism that
  matches the generators.
-/

namespace Skein.TriangleQuantumTorusSanity

open Skein TriangleQuantumTorus

section General

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- Property. The three defining relations: `q αβ = βα`, `q βγ = γβ` and `q γα = αγ`. -/
theorem gen_relations :
    (q : R) • (gen q 0 * gen q 1) = gen q 1 * gen q 0 ∧
      (q : R) • (gen q 1 * gen q 2) = gen q 2 * gen q 1 ∧
      (q : R) • (gen q 2 * gen q 0) = gen q 0 * gen q 2 :=
  ⟨smul_e_single_mul_e_single 0, smul_e_single_mul_e_single 1, smul_e_single_mul_e_single 2⟩

/-- Property. The generators `α`, `β`, `γ` are invertible. -/
theorem isUnit_gen (i : Fin 3) : IsUnit (gen q i) :=
  QuantumTorus.isUnit_e _

/-- Property. The triangle torus is the quantum torus of a skew-symmetric matrix: its generators
satisfy `x i * x j = q ^ a i j • (x j * x i)` for the matrix `a` with rows `(0, -1, 1)`,
`(1, 0, -1)`, `(-1, 1, 0)`, which is skew-symmetric. -/
theorem gen_mul_gen (i j : Fin 3) :
    gen q i * gen q j =
        ((q ^ (!![0, -1, 1; 1, 0, -1; -1, 1, 0] : Matrix (Fin 3) (Fin 3) ℤ) i j : Rˣ) : R) •
          (gen q j * gen q i) ∧
      (!![0, -1, 1; 1, 0, -1; -1, 1, 0] : Matrix (Fin 3) (Fin 3) ℤ).transpose =
        -!![0, -1, 1; 1, 0, -1; -1, 1, 0] := by
  refine ⟨?_, by decide⟩
  have h : QuantumTorus.e q triangleTorusForm (Pi.single i 1) *
      QuantumTorus.e q triangleTorusForm (Pi.single j 1) =
      ((q ^ (triangleTorusForm (Pi.single i 1) (Pi.single j 1) -
        triangleTorusForm (Pi.single j 1) (Pi.single i 1)) : Rˣ) : R) •
        (QuantumTorus.e q triangleTorusForm (Pi.single j 1) *
          QuantumTorus.e q triangleTorusForm (Pi.single i 1)) :=
    QuantumTorus.e_mul_e_comm _ _
  rw [triangleTorusForm_single_single, triangleTorusForm_single_single] at h
  refine h.trans ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- Property. The presentation of the triangle torus: three units `a`, `b`, `c` of an algebra
with `q ab = ba`, `q bc = cb` and `q ca = ac` are the images of `α`, `β`, `γ` under exactly one
map of algebras. -/
theorem existsUnique_algHom {B : Type*} [Ring B] [Algebra R B] (a b c : Bˣ)
    (hab : (q : R) • ((a : B) * b) = b * a) (hbc : (q : R) • ((b : B) * c) = c * b)
    (hca : (q : R) • ((c : B) * a) = a * c) :
    ∃! φ : TriangleQuantumTorus R q →ₐ[R] B,
      φ (gen q 0) = a ∧ φ (gen q 1) = b ∧ φ (gen q 2) = c := by
  have h : ∀ i : Fin 3, (q : R) • (((![a, b, c] i : Bˣ) : B) * (![a, b, c] (i + 1) : Bˣ)) =
      ((![a, b, c] (i + 1) : Bˣ) : B) * (![a, b, c] i : Bˣ) := by
    intro i
    fin_cases i
    · exact hab
    · exact hbc
    · exact hca
  refine ⟨lift ![a, b, c] h, ⟨lift_e_single _ h 0, lift_e_single _ h 1, lift_e_single _ h 2⟩,
    fun ψ hψ => ?_⟩
  refine QuantumTorus.algHom_ext_single q triangleTorusForm fun i => ?_
  fin_cases i
  · exact hψ.1.trans (lift_e_single _ h 0).symm
  · exact hψ.2.1.trans (lift_e_single _ h 1).symm
  · exact hψ.2.2.trans (lift_e_single _ h 2).symm

/-- Property. There are no other relations: for units `u 0`, `u 1`, `u 2` of the triangle torus
whose underlying elements are `α`, `β`, `γ`, the ordered monomials
`u 0 ^ k₀ * u 1 ^ k₁ * u 2 ^ k₂`, `k ∈ ℤ³`, form a basis of the triangle torus over `R`. -/
theorem exists_basis_monomials (u : Fin 3 → (TriangleQuantumTorus R q)ˣ)
    (hu : ∀ i, (u i : TriangleQuantumTorus R q) = gen q i) :
    ∃ b : Module.Basis (Fin 3 → ℤ) R (TriangleQuantumTorus R q),
      ∀ k, b k = ((u 0 ^ k 0 * u 1 ^ k 1 * u 2 ^ k 2 : (TriangleQuantumTorus R q)ˣ) :
        TriangleQuantumTorus R q) := by
  have h : ∀ i, u i = QuantumTorus.eUnit q triangleTorusForm (Pi.single i 1) :=
    fun i => Units.ext (hu i)
  refine ⟨monomialBasis q, fun k => ?_⟩
  rw [h 0, h 1, h 2]
  exact monomialBasis_apply k

/-- Value. The monomial `e k` of the model `Skein.QuantumTorus` in the generators: for units
`u 0`, `u 1`, `u 2` whose underlying elements are `α`, `β`, `γ`,
`e k = q ^ (k₀ k₁ + k₁ k₂) • u 0 ^ k₀ * u 1 ^ k₁ * u 2 ^ k₂`. -/
theorem e_eq_smul_monomial (u : Fin 3 → (TriangleQuantumTorus R q)ˣ)
    (hu : ∀ i, (u i : TriangleQuantumTorus R q) = gen q i) (k : Fin 3 → ℤ) :
    (QuantumTorus.e q triangleTorusForm k : TriangleQuantumTorus R q) =
      ((q ^ (k 0 * k 1 + k 1 * k 2) : Rˣ) : R) •
        ((u 0 ^ k 0 * u 1 ^ k 1 * u 2 ^ k 2 : (TriangleQuantumTorus R q)ˣ) :
          TriangleQuantumTorus R q) := by
  have h : ∀ i, u i = QuantumTorus.eUnit q triangleTorusForm (Pi.single i 1) :=
    fun i => Units.ext (hu i)
  rw [h 0, h 1, h 2]
  exact e_eq_smul_zpow k

/-- Property. Over a nontrivial ring the triangle torus is not zero: the scalars embed in it. -/
theorem algebraMap_injective [Nontrivial R] :
    Function.Injective (algebraMap R (TriangleQuantumTorus R q)) := by
  intro r s h
  have h' : r • QuantumTorus.e q triangleTorusForm (0 : Fin 3 → ℤ) =
      s • QuantumTorus.e q triangleTorusForm (0 : Fin 3 → ℤ) := by
    rw [QuantumTorus.e_zero, ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one]
    exact h
  exact QuantumTorus.linearIndependent_e.smul_left_injective (i := (0 : Fin 3 → ℤ)) h'

/-- Non-example. Two different generators do not commute, unless `q = 1`. -/
theorem gen_mul_gen_ne (hq : (q : R) ≠ 1) {i j : Fin 3} (hij : i ≠ j) :
    gen q i * gen q j ≠ gen q j * gen q i :=
  e_single_mul_e_single_ne hq hij

/-- Example. At `q = 1` the triangle torus is commutative: it is the algebra of Laurent
polynomials in `α`, `β`, `γ`. -/
theorem mul_comm_of_one (x y : TriangleQuantumTorus R 1) : x * y = y * x :=
  QuantumTorus.mul_comm_of_symm (fun a b => by simp) x y

/-- Non-example. A commutative algebra receives a map from the triangle torus only if `q`
becomes `1` in it: three commuting units do not satisfy the three relations otherwise. -/
theorem algebraMap_eq_one_of_algHom {B : Type*} [CommRing B] [Algebra R B]
    (φ : TriangleQuantumTorus R q →ₐ[R] B) : algebraMap R B q = 1 := by
  have h := congrArg φ (gen_relations q).1
  rw [map_smul, map_mul, map_mul, mul_comm (φ (gen q 1)), Algebra.smul_def] at h
  have hu : IsUnit (φ (gen q 0) * φ (gen q 1)) :=
    ((isUnit_gen q 0).map φ).mul ((isUnit_gen q 1).map φ)
  exact hu.mul_left_injective (h.trans (one_mul _).symm)

/-- Property. The rotation of the triangle: there is a map of algebras of the triangle torus to
itself with `α ↦ β ↦ γ ↦ α`, and it is an automorphism of order three. -/
theorem exists_rotation :
    ∃ τ : TriangleQuantumTorus R q →ₐ[R] TriangleQuantumTorus R q,
      (∀ i, τ (gen q i) = gen q (i + 1)) ∧
        τ.comp (τ.comp τ) = AlgHom.id R (TriangleQuantumTorus R q) :=
  ⟨rotation q, rotation_e_single, rotation_comp_rotation_comp_rotation⟩

/-- Property. The triangle torus agrees with `LinearMap.BilinForm.QuantumTorus.Triangle`, the
quotient of the free algebra on `ℤ³` that the library also holds: there is an isomorphism of
algebras between the two that matches the generators `α`, `β`, `γ`. -/
theorem exists_algEquiv_triangle :
    ∃ φ : TriangleQuantumTorus R q ≃ₐ[R] LinearMap.BilinForm.QuantumTorus.Triangle R q,
      ∀ i, φ (gen q i) = LinearMap.BilinForm.QuantumTorus.monomial R q
        LinearMap.BilinForm.QuantumTorus.triangleForm (Pi.single i 1) := by
  have hform : ∀ k l : Fin 3 → ℤ,
      LinearMap.BilinForm.QuantumTorus.triangleForm k l = triangleTorusForm k l := fun k l => by
    simp [LinearMap.BilinForm.QuantumTorus.triangleForm, Fin.sum_univ_three,
      triangleTorusForm_apply]
  have hmul : ∀ k l : Fin 3 → ℤ,
      (LinearMap.BilinForm.QuantumTorus.monomial R q
          LinearMap.BilinForm.QuantumTorus.triangleForm k *
        LinearMap.BilinForm.QuantumTorus.monomial R q
          LinearMap.BilinForm.QuantumTorus.triangleForm l :
        LinearMap.BilinForm.QuantumTorus.Triangle R q) =
      ((q ^ triangleTorusForm k l : Rˣ) : R) • LinearMap.BilinForm.QuantumTorus.monomial R q
        LinearMap.BilinForm.QuantumTorus.triangleForm (k + l) := fun k l => by
    rw [← hform, Algebra.smul_def, LinearMap.BilinForm.QuantumTorus.monomial,
      LinearMap.BilinForm.QuantumTorus.monomial, LinearMap.BilinForm.QuantumTorus.monomial,
      ← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
    exact RingQuot.mkAlgHom_rel R (Or.inl ⟨k, l, rfl, rfl⟩)
  have hzero : (LinearMap.BilinForm.QuantumTorus.monomial R q
      LinearMap.BilinForm.QuantumTorus.triangleForm 0 :
      LinearMap.BilinForm.QuantumTorus.Triangle R q) = 1 :=
    Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)
  let f : QuantumTorus R q triangleTorusForm →ₐ[R]
      LinearMap.BilinForm.QuantumTorus.Triangle R q :=
    QuantumTorus.lift (fun k => LinearMap.BilinForm.QuantumTorus.monomial R q
      LinearMap.BilinForm.QuantumTorus.triangleForm k) hmul hzero
  let g : LinearMap.BilinForm.QuantumTorus.Triangle R q →ₐ[R]
      QuantumTorus R q triangleTorusForm :=
    RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun k => QuantumTorus.e q triangleTorusForm k, by
      rintro x y (⟨k, l, rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · simp only [map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply]
        rw [QuantumTorus.e_mul_e, hform, Algebra.smul_def]
      · simp only [FreeAlgebra.lift_ι_apply, map_one]
        exact QuantumTorus.e_zero⟩
  have hf : ∀ k, f (QuantumTorus.e q triangleTorusForm k) =
      LinearMap.BilinForm.QuantumTorus.monomial R q
        LinearMap.BilinForm.QuantumTorus.triangleForm k :=
    fun k => QuantumTorus.lift_e _ hmul hzero k
  have hg : ∀ k, g (LinearMap.BilinForm.QuantumTorus.monomial R q
      LinearMap.BilinForm.QuantumTorus.triangleForm k) = QuantumTorus.e q triangleTorusForm k :=
    fun k => by
      rw [LinearMap.BilinForm.QuantumTorus.monomial, RingQuot.liftAlgHom_mkAlgHom_apply,
        FreeAlgebra.lift_ι_apply]
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, fun i => hf _⟩
  · refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun k => ?_))
    exact (congrArg f (hg k)).trans (hf k)
  · exact QuantumTorus.algHom_ext fun k => (congrArg g (hf k)).trans (hg k)

end General

section Rational

/-- Value. Over the rationals at `q = 2`: `2 αβ = βα`, `2 βγ = γβ` and `2 γα = αγ`. -/
theorem gen_mul_gen_rat :
    (2 : ℚ) • (gen (Units.mk0 (2 : ℚ) two_ne_zero) 0 * gen (Units.mk0 (2 : ℚ) two_ne_zero) 1) =
        gen (Units.mk0 (2 : ℚ) two_ne_zero) 1 * gen (Units.mk0 (2 : ℚ) two_ne_zero) 0 ∧
      (2 : ℚ) • (gen (Units.mk0 (2 : ℚ) two_ne_zero) 1 * gen (Units.mk0 (2 : ℚ) two_ne_zero) 2) =
        gen (Units.mk0 (2 : ℚ) two_ne_zero) 2 * gen (Units.mk0 (2 : ℚ) two_ne_zero) 1 ∧
      (2 : ℚ) • (gen (Units.mk0 (2 : ℚ) two_ne_zero) 2 * gen (Units.mk0 (2 : ℚ) two_ne_zero) 0) =
        gen (Units.mk0 (2 : ℚ) two_ne_zero) 0 * gen (Units.mk0 (2 : ℚ) two_ne_zero) 2 :=
  gen_relations (Units.mk0 (2 : ℚ) two_ne_zero)

/-- Non-example. Over the rationals at `q = 2` no two of the generators commute. -/
theorem gen_mul_gen_ne_rat :
    gen (Units.mk0 (2 : ℚ) two_ne_zero) 0 * gen (Units.mk0 (2 : ℚ) two_ne_zero) 1 ≠
        gen (Units.mk0 (2 : ℚ) two_ne_zero) 1 * gen (Units.mk0 (2 : ℚ) two_ne_zero) 0 ∧
      gen (Units.mk0 (2 : ℚ) two_ne_zero) 1 * gen (Units.mk0 (2 : ℚ) two_ne_zero) 2 ≠
        gen (Units.mk0 (2 : ℚ) two_ne_zero) 2 * gen (Units.mk0 (2 : ℚ) two_ne_zero) 1 ∧
      gen (Units.mk0 (2 : ℚ) two_ne_zero) 2 * gen (Units.mk0 (2 : ℚ) two_ne_zero) 0 ≠
        gen (Units.mk0 (2 : ℚ) two_ne_zero) 0 * gen (Units.mk0 (2 : ℚ) two_ne_zero) 2 :=
  have hq : ((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ) ≠ 1 := by norm_num
  ⟨gen_mul_gen_ne _ hq (by decide), gen_mul_gen_ne _ hq (by decide),
    gen_mul_gen_ne _ hq (by decide)⟩

/-- Non-example. The side of `q` matters: over the rationals at `q = 2` the relations with the
two generators exchanged fail, `2 βα ≠ αβ`, `2 γβ ≠ βγ` and `2 αγ ≠ γα`. -/
theorem gen_mul_gen_swap_ne_rat :
    (2 : ℚ) • (gen (Units.mk0 (2 : ℚ) two_ne_zero) 1 * gen (Units.mk0 (2 : ℚ) two_ne_zero) 0) ≠
        gen (Units.mk0 (2 : ℚ) two_ne_zero) 0 * gen (Units.mk0 (2 : ℚ) two_ne_zero) 1 ∧
      (2 : ℚ) • (gen (Units.mk0 (2 : ℚ) two_ne_zero) 2 * gen (Units.mk0 (2 : ℚ) two_ne_zero) 1) ≠
        gen (Units.mk0 (2 : ℚ) two_ne_zero) 1 * gen (Units.mk0 (2 : ℚ) two_ne_zero) 2 ∧
      (2 : ℚ) • (gen (Units.mk0 (2 : ℚ) two_ne_zero) 0 * gen (Units.mk0 (2 : ℚ) two_ne_zero) 2) ≠
        gen (Units.mk0 (2 : ℚ) two_ne_zero) 2 * gen (Units.mk0 (2 : ℚ) two_ne_zero) 0 := by
  have key : ∀ i : Fin 3,
      (2 : ℚ) • (gen (Units.mk0 (2 : ℚ) two_ne_zero) (i + 1) *
          gen (Units.mk0 (2 : ℚ) two_ne_zero) i) ≠
        gen (Units.mk0 (2 : ℚ) two_ne_zero) i * gen (Units.mk0 (2 : ℚ) two_ne_zero) (i + 1) := by
    intro i h
    have h1 : (2 : ℚ) • (gen (Units.mk0 (2 : ℚ) two_ne_zero) i *
          gen (Units.mk0 (2 : ℚ) two_ne_zero) (i + 1)) =
        gen (Units.mk0 (2 : ℚ) two_ne_zero) (i + 1) * gen (Units.mk0 (2 : ℚ) two_ne_zero) i :=
      smul_e_single_mul_e_single i
    rw [← h1, smul_smul] at h
    have hu : IsUnit (gen (Units.mk0 (2 : ℚ) two_ne_zero) i *
        gen (Units.mk0 (2 : ℚ) two_ne_zero) (i + 1)) :=
      (isUnit_gen _ i).mul (isUnit_gen _ (i + 1))
    have h2 : algebraMap ℚ (TriangleQuantumTorus ℚ (Units.mk0 (2 : ℚ) two_ne_zero)) (2 * 2) =
        algebraMap ℚ _ 1 := by
      refine hu.mul_left_injective ?_
      show algebraMap ℚ _ (2 * 2) * _ = algebraMap ℚ _ 1 * _
      rw [← Algebra.smul_def, ← Algebra.smul_def, h, one_smul]
    have h3 := algebraMap_injective (Units.mk0 (2 : ℚ) two_ne_zero) h2
    norm_num at h3
  exact ⟨key 0, key 1, key 2⟩

/-- Non-example. The rationals receive no map of algebras from the triangle torus over the
rationals at `q = 2`: three non-zero rational numbers commute. -/
theorem isEmpty_algHom_rat :
    IsEmpty (TriangleQuantumTorus ℚ (Units.mk0 (2 : ℚ) two_ne_zero) →ₐ[ℚ] ℚ) :=
  ⟨fun φ => by
    have h := algebraMap_eq_one_of_algHom (Units.mk0 (2 : ℚ) two_ne_zero) φ
    norm_num at h⟩

end Rational

section Laurent

open LaurentPolynomial

/-- Example. The generic triangle torus: over the Laurent polynomials `ℤ[q, q⁻¹]`, with `q` the
variable `T 1`, the generators satisfy `q αβ = βα` and do not commute. -/
theorem gen_mul_gen_laurent (v : ℤ[T;T⁻¹]ˣ) (hv : (v : ℤ[T;T⁻¹]) = T 1) :
    (T 1 : ℤ[T;T⁻¹]) • (gen v 0 * gen v 1) = gen v 1 * gen v 0 ∧
      gen v 0 * gen v 1 ≠ gen v 1 * gen v 0 := by
  refine ⟨hv ▸ (gen_relations v).1, gen_mul_gen_ne v ?_ (by decide)⟩
  rw [hv]
  intro h
  have h1 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 0) h
  rw [← T_zero] at h1
  simp [T_apply] at h1

end Laurent

end Skein.TriangleQuantumTorusSanity
