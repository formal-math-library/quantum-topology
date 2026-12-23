import Canon.RepresentationTheory.GeometricLanglands.Oper.DScheme
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

noncomputable section

open Polynomial TensorProduct AlgebraicGeometry DAlgCat

namespace OperDSchemeSanity

/-- The affine line `Spec ℚ[t]` with coordinate `t` and `∂ = d/dt`. -/
def lineCoord : CurveCoordinate ℚ ℚ[X] where
  coord := X
  deriv := derivative'
  deriv_coord := by simp
  eq_smul_deriv ξ := derivation_ext (by simp)

/-- The line as a `D_X`-algebra over itself, `Z = O_X` (the terminal D-scheme). -/
def line : DAlgCat lineCoord where
  ring := CommRingCat.of ℚ[X]
  structureMap := RingHom.id ℚ[X]
  deriv := (derivative' : Derivation ℚ ℚ[X] ℚ[X]).toLinearMap.toAddMonoidHom
  deriv_mul a b := derivative'.leibniz a b
  deriv_structureMap _ := rfl

section Jets

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A] {c : CurveCoordinate k A}

/-- Characterisation: in `Jets(O^ι)` the connection sends the jet coordinate `x_{i,n}` to
`x_{i,n+1}` (`x_{i,n}` is the `n`-th derivative of the `i`-th coordinate, not a Taylor
coefficient). -/
theorem jets_deriv_X {ι : Type} (i : ι) (n : ℕ) :
    (DAlgCat.jets c ι).deriv ((1 : A) ⊗ₜ[k] (MvPolynomial.X (i, n) : MvPolynomial (ι × ℕ) k)) =
      (1 : A) ⊗ₜ[k] (MvPolynomial.X (i, n + 1) : MvPolynomial (ι × ℕ) k) := by
  change c.deriv.toLinearMap.rTensor _ ((1 : A) ⊗ₜ[k] MvPolynomial.X (i, n)) +
    (MvPolynomial.mkDerivation k fun v : ι × ℕ =>
      (MvPolynomial.X (v.1, v.2 + 1) : MvPolynomial (ι × ℕ) k)).toLinearMap.lTensor A
        ((1 : A) ⊗ₜ[k] MvPolynomial.X (i, n)) = _
  rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, Derivation.coeFn_coe, Derivation.coeFn_coe,
    Derivation.map_one_eq_zero, TensorProduct.zero_tmul, zero_add, MvPolynomial.mkDerivation_X]

/-- Characterisation: `∇` extends `∂` by Leibniz, `∇(a x_{i,n}) = ∂a x_{i,n} + a x_{i,n+1}`. -/
theorem jets_deriv_tmul_X {ι : Type} (a : A) (i : ι) (n : ℕ) :
    (DAlgCat.jets c ι).deriv (a ⊗ₜ[k] (MvPolynomial.X (i, n) : MvPolynomial (ι × ℕ) k)) =
      c.deriv a ⊗ₜ[k] (MvPolynomial.X (i, n) : MvPolynomial (ι × ℕ) k) +
        a ⊗ₜ[k] (MvPolynomial.X (i, n + 1) : MvPolynomial (ι × ℕ) k) := by
  change c.deriv.toLinearMap.rTensor _ (a ⊗ₜ[k] MvPolynomial.X (i, n)) +
    (MvPolynomial.mkDerivation k fun v : ι × ℕ =>
      (MvPolynomial.X (v.1, v.2 + 1) : MvPolynomial (ι × ℕ) k)).toLinearMap.lTensor A
        (a ⊗ₜ[k] MvPolynomial.X (i, n)) = _
  rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, Derivation.coeFn_coe, Derivation.coeFn_coe,
    MvPolynomial.mkDerivation_X]

end Jets

section Opers

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A] {c : CurveCoordinate k A}

/-- Non-instance: `∂ + 2f` (with `c(∇) = 2` a unit, an oper in the sense of BD 3.1.3) is not an
oper on the line in the `ε`-normalised sense, which fixes `-α(∇ mod 𝔟) = 1`. -/
theorem not_exists_slTwoOper_two : ¬ ∃ O : line.SlTwoOper, O.form = !![0, 0; 2, 0] := by
  rintro ⟨O, hO⟩
  have h := O.form_one_zero
  rw [hO] at h
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at h
  have h2 : (2 : ℚ[X]) = 1 := h
  have h3 := congrArg (Polynomial.eval 0) h2
  norm_num at h3

/-- Test (`Y = X`, `Ǧ = PGL₂`: projective connections): every oper `∇ + [[a, b], [1, -a]]` on
`Spec Z` is gauge equivalent to the Sturm–Liouville form `∇ + f + q e`, `q = b + a² + ∇a`. -/
theorem exists_relGauge_canonical (Z : DAlgCat c) (O : Z.SlTwoOper) :
    Nonempty (SlTwoOperForm.RelGauge Z O.toSlTwoOperForm
      (SlTwoOper.canonical Z
        (O.form 0 1 + O.form 0 0 ^ 2 + Z.deriv (O.form 0 0))).toSlTwoOperForm) := by
  have h1 : Z.deriv 1 = 0 := by
    have h := Z.deriv_mul 1 1
    simp only [one_mul] at h
    exact left_eq_add.mp h
  have htr : O.form 1 1 = -O.form 0 0 := by
    have h := O.trace_form
    rw [Matrix.trace_fin_two] at h
    linear_combination h
  refine ⟨⟨!![1, -O.form 0 0; 0, 1], by simp, by simp [Matrix.det_fin_two], ?_⟩⟩
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [SlTwoOper.canonical, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two, O.form_one_zero, htr, h1]
  all_goals ring

/-- Characterisation (freeness / injectivity of `(1.3)`): over `Z` with `2` invertible, two
Sturm–Liouville forms `∇ + f + q e`, `∇ + f + q' e` are isomorphic only if `q = q'`. -/
theorem canonical_eq_of_relGauge (Z : DAlgCat c) (h2 : IsUnit (2 : Z.ring)) {q q' : Z.ring}
    (g : SlTwoOperForm.RelGauge Z (SlTwoOper.canonical Z q).toSlTwoOperForm
      (SlTwoOper.canonical Z q').toSlTwoOperForm) : q = q' := by
  have e (i j : Fin 2) := congrFun (congrFun g.conj i) j
  have f00 : g.mat 0 1 = Z.deriv (g.mat 0 0) := by
    have h := e 0 0
    simp [SlTwoOper.canonical, Matrix.mul_apply, Fin.sum_univ_two] at h
    linear_combination -h + q' * g.mat_one_zero
  have f10 : g.mat 0 0 = g.mat 1 1 := by
    have h := e 1 0
    simpa [SlTwoOper.canonical, Matrix.mul_apply, Fin.sum_univ_two, g.mat_one_zero] using h
  have f11 : g.mat 0 1 = -Z.deriv (g.mat 1 1) := by
    have h := e 1 1
    simp [SlTwoOper.canonical, Matrix.mul_apply, Fin.sum_univ_two] at h
    linear_combination h + q * g.mat_one_zero
  have f01 : q' * g.mat 1 1 = g.mat 0 0 * q - Z.deriv (g.mat 0 1) := by
    have h := e 0 1
    simp [SlTwoOper.canonical, Matrix.mul_apply, Fin.sum_univ_two] at h
    linear_combination h
  have hdet : g.mat 0 0 * g.mat 1 1 = 1 := by
    have h := g.det_mat
    rwa [Matrix.det_fin_two, g.mat_one_zero, mul_zero, sub_zero] at h
  have hd : Z.deriv (g.mat 1 1) = Z.deriv (g.mat 0 0) := by rw [f10]
  have h2d : 2 * Z.deriv (g.mat 0 0) = 0 := by linear_combination -f00 + f11 - hd
  have hd0 : Z.deriv (g.mat 0 0) = 0 := (h2.mul_right_eq_zero).mp h2d
  have hdg01 : Z.deriv (g.mat 0 1) = 0 := by rw [f00, hd0, map_zero]
  linear_combination -(g.mat 0 0) * f01 + q' * hdet + g.mat 0 0 * hdg01 -
    q * g.mat 0 0 * f10 - q * hdet

/-- Test (the jet action is translation of `q`): `μ +ᵥ (∇ + f + q e) = ∇ + f + (q + μ) e`. -/
theorem vadd_canonical (Z : DAlgCat c) (μ q : Z.ring) :
    μ +ᵥ SlTwoOper.canonical Z q = SlTwoOper.canonical Z (q + μ) := by
  show (⟨(μ +ᵥ SlTwoOper.canonical Z q).toSlTwoOperForm,
    (μ +ᵥ SlTwoOper.canonical Z q).form_one_zero⟩ : Z.SlTwoOper) =
      ⟨(SlTwoOper.canonical Z (q + μ)).toSlTwoOperForm,
        (SlTwoOper.canonical Z (q + μ)).form_one_zero⟩
  rw [SlTwoOper.mk.injEq]
  apply SlTwoOperForm.ext
  change !![0, q; 1, 0] + Matrix.single (0 : Fin 2) (1 : Fin 2) (μ * Ring.inverse (1 : Z.ring)) =
    !![0, q + μ; 1, 0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Characterisation (transitivity of the `Jets(a(ǧ)_ω)`-action on classes): every oper on
`Spec Z` is translated by some `μ` into the class of any given `∇ + f + q' e`. -/
theorem exists_vadd_relGauge_canonical (Z : DAlgCat c) (O : Z.SlTwoOper) (q' : Z.ring) :
    ∃ μ : Z.ring, Nonempty (SlTwoOperForm.RelGauge Z (μ +ᵥ O).toSlTwoOperForm
      (SlTwoOper.canonical Z q').toSlTwoOperForm) := by
  refine ⟨q' - (O.form 0 1 + O.form 0 0 ^ 2 + Z.deriv (O.form 0 0)), ?_⟩
  obtain ⟨g⟩ := exists_relGauge_canonical Z
    ((q' - (O.form 0 1 + O.form 0 0 ^ 2 + Z.deriv (O.form 0 0))) +ᵥ O)
  have hv : ((q' - (O.form 0 1 + O.form 0 0 ^ 2 + Z.deriv (O.form 0 0))) +ᵥ O).form =
      O.form + Matrix.single 0 1 (q' - (O.form 0 1 + O.form 0 0 ^ 2 + Z.deriv (O.form 0 0))) := by
    change O.form + Matrix.single (0 : Fin 2) (1 : Fin 2) (_ * Ring.inverse (O.form 1 0)) = _
    rw [O.form_one_zero, Ring.inverse_one, mul_one]
  rw [hv] at g
  convert (⟨g⟩ : Nonempty _) using 4
  simp
  ring

end Opers

section Universal

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A] {c : CurveCoordinate k A}

/-- Test (the identification (1.3)): a map `φ : Op_D → Spec T`-point of `D_X`-algebras pulls the
universal oper back to the Sturm–Liouville oper `∇ + f + φ(x₀) e`. -/
theorem universalOper_map (T : DAlgCat c) (φ : DAlgCat.jets c PUnit ⟶ T) :
    (DAlgCat.universalOper c).toSlTwoOperForm.map φ.toRingHom =
      (SlTwoOper.canonical T (φ.toRingHom
        ((1 : A) ⊗ₜ[k] (MvPolynomial.X (PUnit.unit, 0) : MvPolynomial (PUnit × ℕ) k)))
        ).toSlTwoOperForm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SlTwoOperForm.map, DAlgCat.universalOper, SlTwoOper.canonical]

/-- The projective-connection coordinate `b + a² + ∇a` of the universal oper is the
jet coordinate `x₀` of `Jets(ω^{⊗2})`. -/
theorem universalOper_coordinate :
    (DAlgCat.universalOper c).form 0 1 + (DAlgCat.universalOper c).form 0 0 ^ 2 +
      (DAlgCat.jets c PUnit).deriv ((DAlgCat.universalOper c).form 0 0) =
      (1 : A) ⊗ₜ[k] (MvPolynomial.X (PUnit.unit, 0) : MvPolynomial (PUnit × ℕ) k) := by
  simp [DAlgCat.universalOper, SlTwoOper.canonical]
  erw [add_zero, add_zero]

end Universal

section Classical

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A] {c : CurveCoordinate k A}

/-- The Chevalley coordinate of the classical oper `f + q e` is `q`
(`-det(f + q e) = q`). -/
theorem chevalley_canonical (Z : DAlgCat c) (q : Z.ring) :
    (SlTwoOper.canonical Z q).chevalley = q := by
  simp [SlTwoOper.chevalley, SlTwoOper.canonical, Matrix.det_fin_two]

/-- Characterisation: the Chevalley map is invariant under classical (`ℏ = 0`) gauge
transformations `M ↦ g M g⁻¹`, so it is a function on `Op^cl`. -/
theorem chevalley_eq_of_classicalGauge (Z : DAlgCat c) {O O' : Z.SlTwoOper}
    (g : O.ClassicalGauge O') : O.chevalley = O'.chevalley := by
  have h := congrArg Matrix.det g.conj
  rw [Matrix.det_mul, Matrix.det_mul, g.det_mat, mul_one, one_mul] at h
  simp only [SlTwoOper.chevalley, h]

/-- Test (Kostant slice, `Op^cl = Jets((𝔰𝔩₂//SL₂)_ω)`): every classical oper `[[a, b], [1, -a]]`
is classically gauge equivalent to `f + q e` with `q = -det = b + a²` (no `∇a` term). -/
theorem nonempty_classicalGauge_canonical (Z : DAlgCat c) (O : Z.SlTwoOper) :
    Nonempty (O.ClassicalGauge (SlTwoOper.canonical Z O.chevalley)) := by
  have htr : O.form 1 1 = -O.form 0 0 := by
    have h := O.trace_form
    rw [Matrix.trace_fin_two] at h
    linear_combination h
  refine ⟨⟨!![1, -O.form 0 0; 0, 1], by simp, by simp [Matrix.det_fin_two], ?_⟩⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SlTwoOper.canonical, SlTwoOper.chevalley, Matrix.det_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, O.form_one_zero, htr]

/-- The Airy connection form `f + t e = [[0, t], [1, 0]]` over `ℚ[t]`. -/
def airyForm : SlTwoOperForm ℚ[X] where
  form := !![0, X; 1, 0]
  trace_form := by simp [Matrix.trace_fin_two]
  isUnit_form := by simp

/-- The Airy oper `∇ + f + t e` (Sturm–Liouville operator `∂² - t`) on the affine line
`Y = X = Spec ℚ[t]`; this is the case where `Y` is the terminal D-scheme (a projective
connection). -/
def airyOper : line.SlTwoOper where
  toSlTwoOperForm := airyForm
  form_one_zero := rfl

/-- The connection form `f + t h = [[t, 0], [1, -t]]` over `ℚ[t]` (not Kostant form). -/
def higgsForm : SlTwoOperForm ℚ[X] where
  form := !![X, 0; 1, -X]
  trace_form := by simp [Matrix.trace_fin_two]
  isUnit_form := by simp

/-- The oper `∇ + f + t h` on the line. -/
def higgsOper : line.SlTwoOper where
  toSlTwoOperForm := higgsForm
  form_one_zero := rfl

/-- The Kostant-slice isomorphism of classical opers on the line from `f + t h` to `f + t² e`
(`-det = t²`), given by the unipotent `g = [[1, -t], [0, 1]] ∈ N(ℚ[t])` with `M' g = g M`. -/
def kostantGauge :
    higgsOper.ClassicalGauge (SlTwoOper.canonical line (X ^ 2 : ℚ[X])) where
  mat := (!![1, -X; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ[X])
  mat_one_zero := rfl
  det_mat := by
    have h : Matrix.det (!![1, -X; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ[X]) = 1 := by
      rw [Matrix.det_fin_two_of]; ring
    exact h
  conj := by
    have h : (!![0, X ^ 2; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ[X]) * !![1, -X; 0, 1] =
        !![1, -X; 0, 1] * !![X, 0; 1, -X] := by
      rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
      ring_nf
    exact h

end Classical

section Plucker

variable {R : Type} [CommRing R]

/-- Agreement: `V^ϖ` is the standard representation, spanned by `X₀, X₁`. -/
theorem X_mem_assocBundle_one (i : Fin 2) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) R) ∈ SlTwoOperForm.assocBundle R 1 := by
  rw [SlTwoOperForm.assocBundle, MvPolynomial.mem_homogeneousSubmodule]
  exact MvPolynomial.isHomogeneous_X _ _

/-- Non-instance: the trivial representation does not lie in `V^ϖ` (`V^λ` is the weight-`λ`
piece, not everything up to `λ`). -/
theorem one_not_mem_assocBundle_one [Nontrivial R] :
    (1 : MvPolynomial (Fin 2) R) ∉ SlTwoOperForm.assocBundle R 1 := by
  rw [SlTwoOperForm.assocBundle, MvPolynomial.mem_homogeneousSubmodule]
  intro h
  exact absurd (h.inj_right (MvPolynomial.isHomogeneous_one _ _) one_ne_zero) (by norm_num)

/-- Characterisation: the Plücker map `L^λ → V^λ` lands in `V^λ`. -/
theorem pluckerMap_mem (n : ℕ) (a : R) :
    SlTwoOperForm.pluckerMap R n a ∈ SlTwoOperForm.assocBundle R n := by
  rw [SlTwoOperForm.assocBundle, MvPolynomial.mem_homogeneousSubmodule,
    SlTwoOperForm.pluckerMap, LinearMap.toSpanSingleton_apply, MvPolynomial.smul_eq_C_mul]
  exact MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _

/-- Characterisation (Plücker relations): `κ_m(a) κ_n(b) = κ_{m+n}(ab)` under
`V^{mϖ} ⊗ V^{nϖ} → V^{(m+n)ϖ}`. -/
theorem pluckerMap_mul (m n : ℕ) (a b : R) :
    SlTwoOperForm.pluckerMap R m a * SlTwoOperForm.pluckerMap R n b =
      SlTwoOperForm.pluckerMap R (m + n) (a * b) := by
  simp only [SlTwoOperForm.pluckerMap, LinearMap.toSpanSingleton_apply,
    MvPolynomial.smul_eq_C_mul, map_mul, pow_add]
  ring

/-- Test (`B̌`-equivariance): an upper triangular `g` acts on the image of `κ_n` by the
character `g₀₀ⁿ`, i.e. `X₀ⁿ` spans the `B̌`-stable (highest-weight) line. -/
theorem bind₁_pluckerMap (g : Matrix (Fin 2) (Fin 2) R) (hg : g 1 0 = 0) (n : ℕ) (a : R) :
    MvPolynomial.bind₁ (fun j => ∑ i, MvPolynomial.C (g i j) * MvPolynomial.X i)
        (SlTwoOperForm.pluckerMap R n a) =
      SlTwoOperForm.pluckerMap R n (g 0 0 ^ n * a) := by
  simp [SlTwoOperForm.pluckerMap, Fin.sum_univ_two, hg, MvPolynomial.smul_eq_C_mul, mul_pow]
  ring

end Plucker

section LocalSystem

/-- On a chart with coordinate `t`, `Θ_U = Derivation k A A` is free on `∂`: `ξ ↦ ξ t`. -/
def derivationEquiv {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (c : CurveCoordinate k A) : Derivation k A A ≃ₗ[A] A where
  toFun ξ := ξ c.coord
  map_add' _ _ := rfl
  map_smul' a ξ := by rw [Derivation.smul_apply, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
  invFun a := a • c.deriv
  left_inv ξ := (c.eq_smul_deriv ξ).symm
  right_inv a := by
    change (a • c.deriv) c.coord = a
    rw [Derivation.smul_apply, c.deriv_coord, smul_eq_mul, mul_one]

/-- The line's tangent sheaf is a line bundle (the curve hypothesis of `…Oper.Basic`). -/
instance lineInvertible : Module.Invertible ℚ[X] (Derivation ℚ ℚ[X] ℚ[X]) :=
  .congr (derivationEquiv lineCoord).symm

/-- The oper `∂ + f` on the line. -/
def fForm : SlTwoOperForm ℚ[X] where
  form := !![0, 0; 1, 0]
  trace_form := by simp [Matrix.trace_fin_two]
  isUnit_form := by simp

/-- Test (Sturm–Liouville): `(-1, t)` is a horizontal section of `E_χ` for `χ = ∂ + f`
(`∇ = ∂ + M` on column vectors: `v₁ = t` solves `∂² v₁ = 0`, `v₀ = -∂v₁`). -/
theorem localSystem_horizontal (ξ : Derivation ℚ ℚ[X] ℚ[X]) :
    (SlTwoOperForm.localSystem lineCoord fForm).toFun ξ ![-1, X] = 0 := by
  funext i
  fin_cases i <;>
    simp [SlTwoOperForm.localSystem, fForm, lineCoord, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Characterisation: a gauge isomorphism `g : χ → χ'` of opers is an isomorphism
`E_χ ≅ E_χ'`, `v ↦ g v`, of bundles with connection. -/
theorem localSystem_gauge {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    [Module.Invertible A (Derivation k A A)] (c : CurveCoordinate k A) {χ χ' : SlTwoOperForm A}
    (g : SlTwoOperForm.Gauge c χ χ') (ξ : Derivation k A A) (v : Fin 2 → A) :
    (SlTwoOperForm.localSystem c χ').toFun ξ (g.mat.mulVec v) =
      g.mat.mulVec ((SlTwoOperForm.localSystem c χ).toFun ξ v) := by
  have hξ (x : A) : ξ x = ξ c.coord * c.deriv x :=
    (congrArg (fun D : Derivation k A A => D x) (c.eq_smul_deriv ξ)).trans
      (by rw [Derivation.smul_apply, smul_eq_mul])
  have hM : χ'.form.mulVec (g.mat.mulVec v) =
      g.mat.mulVec (χ.form.mulVec v) - (g.mat.map c.deriv).mulVec v := by
    rw [Matrix.mulVec_mulVec, g.conj, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
  funext i
  change ξ (g.mat.mulVec v i) + ξ c.coord * χ'.form.mulVec (g.mat.mulVec v) i =
    g.mat.mulVec (fun j => ξ (v j) + ξ c.coord * χ.form.mulVec v j) i
  rw [hM]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Matrix.map_apply,
    map_add, Derivation.leibniz, smul_eq_mul]
  rw [hξ (g.mat i 0), hξ (g.mat i 1)]
  ring

end LocalSystem

end OperDSchemeSanity
