import Canon.AlgebraicGeometry.IndScheme.Placid.Opers
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.Polynomial.AlgebraMap

open TensorProduct LaurentPolynomial Polynomial

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.IndScheme.Placid.Opers

variable (k : Type*) [Field k]

/-- The dilation coaction `k[X] → k[X] ⊗ k[T, T⁻¹]`, `X ↦ X ⊗ T`, of `𝔾_m` on `𝔸¹`. -/
def dilation : k[X] →ₐ[k] k[X] ⊗[k] k[T;T⁻¹] :=
  Polynomial.aeval (Polynomial.X ⊗ₜ[k] (T 1 : k[T;T⁻¹]))

variable {k}

theorem dilation_monomial (j : ℕ) (c : k) :
    dilation k (monomial j c) = monomial j c ⊗ₜ[k] (T j : k[T;T⁻¹]) := by
  rw [dilation, aeval_monomial, Algebra.TensorProduct.algebraMap_apply,
    Algebra.TensorProduct.tmul_pow, T_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    Polynomial.algebraMap_eq, C_mul_X_pow_eq_monomial]

/-- The coaction of `O(n)`: `p ↦ ρA(p) · (1 ⊗ Tⁿ)`. -/
def twistCoact (n : ℤ) : k[X] →ₗ[k] k[X] ⊗[k] k[T;T⁻¹] :=
  LinearMap.mulRight k (1 ⊗ₜ[k] (T n : k[T;T⁻¹])) ∘ₗ (dilation k).toLinearMap

theorem twistCoact_monomial (n : ℤ) (j : ℕ) (c : k) :
    twistCoact n (monomial j c) = monomial j c ⊗ₜ[k] (T (j + n) : k[T;T⁻¹]) := by
  rw [twistCoact, LinearMap.comp_apply, AlgHom.toLinearMap_apply, dilation_monomial,
    LinearMap.mulRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← T_add]

theorem twistCoact_smul (n : ℤ) (a m : k[X]) :
    twistCoact n (a • m) = homTensorHomMap (σ₁₂ := RingHom.id k) (M := k[X]) (N := k[T;T⁻¹])
      (M₂ := k[X]) (N₂ := k[T;T⁻¹])
      (TensorProduct.map (Algebra.lsmul k k k[X]).toLinearMap (LinearMap.mul k k[T;T⁻¹])
        (dilation k a)) (twistCoact n m) := by
  have key : ∀ x y : k[X] ⊗[k] k[T;T⁻¹], homTensorHomMap (σ₁₂ := RingHom.id k) (M := k[X])
      (N := k[T;T⁻¹]) (M₂ := k[X]) (N₂ := k[T;T⁻¹])
      (TensorProduct.map (Algebra.lsmul k k k[X]).toLinearMap (LinearMap.mul k k[T;T⁻¹]) x) y =
      x * y := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', add_mul]
    | tmul a h =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, hy, hy', mul_add]
      | tmul b h' => simp
  rw [key, twistCoact, LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, smul_eq_mul, map_mul, LinearMap.mulRight_apply,
    LinearMap.mulRight_apply, mul_assoc]

/-- The `𝔾_m`-equivariant line bundle `O(n)` on `𝔸¹` (dilation action): the free rank-one
`k[X]`-module with coaction `c Xʲ ↦ c Xʲ ⊗ T^{j+n}`. -/
def lineBundle (n : ℤ) :
    _root_.AlgebraicGeometry.EquivariantCoherentModule k k[T;T⁻¹] (dilation k) where
  M := k[X]
  coact := twistCoact n
  coassoc := by
    apply Polynomial.lhom_ext'
    intro j
    ext
    simp [twistCoact_monomial]
  counit := by
    apply Polynomial.lhom_ext'
    intro j
    ext
    simp [twistCoact_monomial]
  coact_smul := twistCoact_smul n

variable (k) in
/-- Multiplication by the coordinate `X` on `k[X]`, as a `k[X]`-linear map. -/
def xMul : k[X] →ₗ[k[X]] k[X] := (Polynomial.X : k[X]) • LinearMap.id

/-- Multiplication by the coordinate `X`, an equivariant map `O(n+1) → O(n)` of `𝔾_m`-equivariant
line bundles on `𝔸¹`. -/
def mulX (n : ℤ) :
    _root_.AlgebraicGeometry.EquivariantCoherentModule.Hom (lineBundle (k := k) (n + 1))
      (lineBundle n) where
  toLinearMap := xMul k
  comm m := by
    have h : ((xMul k).restrictScalars k).rTensor k[T;T⁻¹] ∘ₗ twistCoact (n + 1) =
        twistCoact n ∘ₗ (xMul k).restrictScalars k := by
      apply Polynomial.lhom_ext'
      intro j
      ext
      simp only [LinearMap.comp_apply, twistCoact_monomial, LinearMap.rTensor_tmul,
        xMul, LinearMap.restrictScalars_apply, LinearMap.smul_apply, LinearMap.id_apply,
        smul_eq_mul, X_mul_monomial]
      congr 2
      push_cast
      ring
    exact congrArg (· m) h

/-- An object of `Coh^{𝔾_m}(𝔸¹)` over `ℚ`: the twisted line bundle `O(1)` on the line with the
dilation action of `𝔾_m = Spec ℚ[T, T⁻¹]` — Bezrukavnikov–Finkelberg's `Coh^{Ǧ×𝔾_m}(ǧ*)` for
`Ǧ = 𝔾_m` (`ǧ* = 𝔸¹`, trivial coadjoint action), `O(1) = χ ⊗ O`, `χ` the weight-one character.
-/
def lineBundleOneRat :
    _root_.AlgebraicGeometry.EquivariantCoherentModule ℚ ℚ[T;T⁻¹] (dilation ℚ) :=
  lineBundle 1

/-- A morphism of `Coh^{𝔾_m}(𝔸¹)` over `ℚ`: multiplication by the coordinate `X`,
`O(1) → O(0)`, the inclusion of the ideal sheaf of the origin twisted to be equivariant. -/
def mulXRat :
    _root_.AlgebraicGeometry.EquivariantCoherentModule.Hom (lineBundle (k := ℚ) 1) (lineBundle 0) :=
  mulX 0

end RT.Witnesses.AlgebraicGeometry.IndScheme.Placid.Opers
