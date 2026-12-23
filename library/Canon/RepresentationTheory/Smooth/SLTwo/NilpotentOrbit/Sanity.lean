import Canon.RepresentationTheory.Smooth.SLTwo.NilpotentOrbit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

open LieAlgebra.SpecialLinear Matrix Real

noncomputable section

namespace NilpotentOrbitSanity

local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

/-- A traceless `2 × 2` matrix has `A₁₁ = -A₀₀`. -/
theorem apply_one_one (A : sl (Fin 2) ℝ) : (A : M₂) 1 1 = -(A : M₂) 0 0 := by
  have h : Matrix.trace (A : M₂) = 0 := A.2
  rw [Matrix.trace_fin_two] at h
  linarith

/-- Conjugation by an element of `SL₂(ℝ)` preserves the determinant. -/
theorem det_conj (g : SpecialLinearGroup (Fin 2) ℝ) (A : M₂) :
    ((g : M₂) * A * ((g⁻¹ : SpecialLinearGroup (Fin 2) ℝ) : M₂)).det = A.det := by
  rw [Matrix.det_mul, Matrix.det_mul, SpecialLinearGroup.det_coe, SpecialLinearGroup.det_coe,
    one_mul, mul_one]

/-- The traceless matrix `!![a, b; c, -a]`. -/
def mkSl (a b c : ℝ) : sl (Fin 2) ℝ :=
  ⟨!![a, b; c, -a], (by simp [Matrix.trace_fin_two] : Matrix.trace !![a, b; c, -a] = 0)⟩

/-- `E = E₁₂ = M(0, 1/2, 1/2)`. -/
def E : sl (Fin 2) ℝ := mkSl 0 1 0

/-- `H = diag(1, -1) = M(1, 0, 0)`. -/
def H : sl (Fin 2) ℝ := mkSl 1 0 0

/-- `J = !![0, 1; -1, 0] = M(0, 0, 1)`. -/
def J : sl (Fin 2) ℝ := mkSl 0 1 (-1)

/-- `d = diag(2, 1/2) ∈ SL₂(ℝ)`. -/
def d2 : SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![2, 0; 0, 1 / 2], by rw [Matrix.det_fin_two_of]; norm_num⟩

/-- `M(x, y, z)` has characteristic polynomial `t² - ((x² + y²) - z²)`.
Catalogue: nt-con-identification-of-sl2-r-with-r-3. -/
theorem charpoly_sl2Equiv (x y z : ℝ) :
    ((sl2Equiv (x, y, z) : sl (Fin 2) ℝ) : M₂).charpoly =
      Polynomial.X ^ 2 - Polynomial.C ((x ^ 2 + y ^ 2) - z ^ 2) := by
  have key : ((sl2Equiv (x, y, z) : sl (Fin 2) ℝ) : M₂) = !![x, y + z; y - z, -x] := rfl
  have htr : Matrix.trace !![x, y + z; y - z, -x] = 0 := by simp [Matrix.trace_fin_two]
  have hdet : Matrix.det !![x, y + z; y - z, -x] = -((x ^ 2 + y ^ 2) - z ^ 2) := by
    rw [Matrix.det_fin_two_of]; ring
  rw [key, Matrix.charpoly_fin_two, htr, hdet, map_zero, zero_mul, sub_zero, map_neg,
    ← sub_eq_add_neg]

/-- `E₁₂ = M(0, 1/2, 1/2)`: the coordinates of `E₁₂` are `(0, 1/2, 1/2)`.
Catalogue: nt-con-identification-of-sl2-r-with-r-3. -/
theorem sl2Equiv_symm_E : sl2Equiv.symm E = (0, 1 / 2, 1 / 2) := by
  rw [LinearEquiv.symm_apply_eq]
  apply Subtype.ext
  show !![(0 : ℝ), 1; 0, -0] = !![(0 : ℝ), 1 / 2 + 1 / 2; 1 / 2 - 1 / 2, -0]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- `Ad(diag(2, 1/2)) E₁₂ = 4 E₁₂`.
Catalogue: nt-con-circle-embedding-s-1-sl2-r-and-its-conjugation-action-on-sl2. -/
theorem slAdjoint_d2_E : SpecialLinearGroup.slAdjoint (Fin 2) ℝ d2 E = (4 : ℝ) • E := by
  apply Subtype.ext
  show !![(2 : ℝ), 0; 0, 1 / 2] * !![(0 : ℝ), 1; 0, -0] * adjugate !![(2 : ℝ), 0; 0, 1 / 2] =
    (4 : ℝ) • !![(0 : ℝ), 1; 0, -0]
  rw [Matrix.adjugate_fin_two_of, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- The form `(x² + y²) - z²` is `-det` (the constant term of `t² - ((x² + y²) - z²)`).
Catalogue: nt-def-classification-of-elements-of-sl2-r-as-nilpotent-split-or-el. -/
theorem sl2Form_eq_neg_det (X : sl (Fin 2) ℝ) : sl2Form X = -(X : M₂).det := by
  have h := apply_one_one X
  have key : sl2Equiv.symm X =
      ((X : M₂) 0 0, ((X : M₂) 0 1 + (X : M₂) 1 0) / 2, ((X : M₂) 0 1 - (X : M₂) 1 0) / 2) := rfl
  rw [sl2Form, key]
  dsimp only
  rw [Matrix.det_fin_two, h]
  ring

/-- The form `(x² + y²) - z²` is invariant under the adjoint action of `SL₂(ℝ)`.
Catalogue: nt-con-circle-embedding-s-1-sl2-r-and-its-conjugation-action-on-sl2. -/
theorem sl2Form_slAdjoint (g : SpecialLinearGroup (Fin 2) ℝ) (X : sl (Fin 2) ℝ) :
    sl2Form (SpecialLinearGroup.slAdjoint (Fin 2) ℝ g X) = sl2Form X := by
  rw [sl2Form_eq_neg_det, sl2Form_eq_neg_det]
  exact congrArg Neg.neg (det_conj g X)

/-- `s(e^{iθ}) = !![cos θ, sin θ; -sin θ, cos θ]`.
Catalogue: nt-con-circle-embedding-s-1-sl2-r-and-its-conjugation-action-on-sl2. -/
theorem toSL2_exp (θ : ℝ) :
    ((Circle.toSL2 (Circle.exp θ) : SpecialLinearGroup (Fin 2) ℝ) : M₂) =
      !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := by
  show !![(Circle.exp θ : ℂ).re, (Circle.exp θ : ℂ).im;
    -(Circle.exp θ : ℂ).im, (Circle.exp θ : ℂ).re] = _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- `s(π/2) = !![0, 1; -1, 0]`.
Catalogue: nt-con-circle-embedding-s-1-sl2-r-and-its-conjugation-action-on-sl2. -/
theorem toSL2_exp_pi_div_two :
    ((Circle.toSL2 (Circle.exp (π / 2)) : SpecialLinearGroup (Fin 2) ℝ) : M₂) = !![0, 1; -1, 0] := by
  show !![(Circle.exp (π / 2) : ℂ).re, (Circle.exp (π / 2) : ℂ).im;
    -(Circle.exp (π / 2) : ℂ).im, (Circle.exp (π / 2) : ℂ).re] = _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- `S¹ → SL₂(ℝ)` is injective (an embedding of groups).
Catalogue: nt-con-circle-embedding-s-1-sl2-r-and-its-conjugation-action-on-sl2. -/
theorem toSL2_injective : Function.Injective Circle.toSL2 := by
  intro z w h
  have h1 := congrArg (fun A : SpecialLinearGroup (Fin 2) ℝ => (A : M₂) 0 0) h
  have h2 := congrArg (fun A : SpecialLinearGroup (Fin 2) ℝ => (A : M₂) 0 1) h
  exact Circle.ext (Complex.ext h1 h2)

/-- The source's formula `s(θ)·M(x, y, z) = M(x cos 2θ + y sin 2θ, y cos 2θ - x sin 2θ, z)`.
Catalogue: nt-con-circle-embedding-s-1-sl2-r-and-its-conjugation-action-on-sl2. -/
theorem sl2Conj_exp (θ x y z : ℝ) :
    Circle.sl2Conj (Circle.exp θ) (sl2Equiv (x, y, z)) =
      sl2Equiv (x * Real.cos (2 * θ) + y * Real.sin (2 * θ),
        y * Real.cos (2 * θ) - x * Real.sin (2 * θ), z) := by
  have key : ∀ v : ℝ × ℝ × ℝ,
      ((sl2Equiv v : sl (Fin 2) ℝ) : M₂) = !![v.1, v.2.1 + v.2.2; v.2.1 - v.2.2, -v.1] :=
    fun v => rfl
  have hx : x * (Real.sin θ ^ 2 + Real.cos θ ^ 2) = x := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hy : y * (Real.sin θ ^ 2 + Real.cos θ ^ 2) = y := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hz : z * (Real.sin θ ^ 2 + Real.cos θ ^ 2) = z := by rw [Real.sin_sq_add_cos_sq, mul_one]
  apply Subtype.ext
  show ((Circle.toSL2 (Circle.exp θ) : SpecialLinearGroup (Fin 2) ℝ) : M₂) *
      ((sl2Equiv (x, y, z) : sl (Fin 2) ℝ) : M₂) *
      adjugate ((Circle.toSL2 (Circle.exp θ) : SpecialLinearGroup (Fin 2) ℝ) : M₂) =
    ((sl2Equiv (x * Real.cos (2 * θ) + y * Real.sin (2 * θ),
      y * Real.cos (2 * θ) - x * Real.sin (2 * θ), z) : sl (Fin 2) ℝ) : M₂)
  rw [toSL2_exp, key, key, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two, Matrix.mul_fin_two,
    Real.cos_two_mul, Real.sin_two_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith [hx, hy, hz]

/-- `s(π/4)·M(1, 0, 0) = M(0, -1, 0)`: rotation by `π/2` in the `(x, y)`-plane, clockwise.
Catalogue: nt-con-circle-embedding-s-1-sl2-r-and-its-conjugation-action-on-sl2. -/
theorem sl2Conj_exp_pi_div_four :
    Circle.sl2Conj (Circle.exp (π / 4)) (sl2Equiv (1, 0, 0)) = sl2Equiv (0, -1, 0) := by
  rw [sl2Conj_exp, show 2 * (π / 4) = π / 2 by ring, Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

/-- `(x² + y²) - z²` at `H = M(1, 0, 0)` is `1`.
Catalogue: nt-def-classification-of-elements-of-sl2-r-as-nilpotent-split-or-el. -/
theorem sl2Form_H : sl2Form H = 1 := by
  show (1 : ℝ) ^ 2 + ((0 + 0) / 2) ^ 2 - ((0 - 0) / 2) ^ 2 = 1
  norm_num

/-- `(x² + y²) - z²` at `J = M(0, 0, 1)` is `-1`.
Catalogue: nt-def-classification-of-elements-of-sl2-r-as-nilpotent-split-or-el. -/
theorem sl2Form_J : sl2Form J = -1 := by
  show (0 : ℝ) ^ 2 + ((1 + -1) / 2) ^ 2 - ((1 - -1) / 2) ^ 2 = -1
  norm_num

/-- `(x² + y²) - z²` at `E = M(0, 1/2, 1/2)` is `0`.
Catalogue: nt-def-classification-of-elements-of-sl2-r-as-nilpotent-split-or-el. -/
theorem sl2Form_E : sl2Form E = 0 := by
  show (0 : ℝ) ^ 2 + ((1 + 0) / 2) ^ 2 - ((1 - 0) / 2) ^ 2 = 0
  norm_num

/-- The zero element is nilpotent, and neither split nor elliptic.
Catalogue: nt-def-classification-of-elements-of-sl2-r-as-nilpotent-split-or-el. -/
theorem zero_classification : IsSL2Nilpotent 0 ∧ ¬ IsSL2Split 0 ∧ ¬ IsSL2Elliptic 0 := by
  have h0 : sl2Form 0 = 0 := by
    rw [sl2Form, map_zero]
    simp
  refine ⟨h0, ?_, ?_⟩
  · rw [IsSL2Split, h0]; exact lt_irrefl 0
  · rw [IsSL2Elliptic, h0]; exact lt_irrefl 0

/-- `E₁₂` is nilpotent and `diag(1, -1)` is not.
Catalogue: nt-def-classification-of-elements-of-sl2-r-as-nilpotent-split-or-el. -/
theorem isSL2Nilpotent_E : IsSL2Nilpotent E ∧ ¬ IsSL2Nilpotent H := by
  refine ⟨sl2Form_E, ?_⟩
  rw [IsSL2Nilpotent, sl2Form_H]; norm_num

/-- `diag(1, -1)` is split and `!![0, 1; -1, 0]` is not.
Catalogue: nt-def-classification-of-elements-of-sl2-r-as-nilpotent-split-or-el. -/
theorem isSL2Split_H : IsSL2Split H ∧ ¬ IsSL2Split J := by
  refine ⟨?_, ?_⟩
  · rw [IsSL2Split, sl2Form_H]; norm_num
  · rw [IsSL2Split, sl2Form_J]; norm_num

/-- `!![0, 1; -1, 0]` is elliptic and not nilpotent; `diag(1, -1)` is not elliptic.
Catalogue: nt-def-classification-of-elements-of-sl2-r-as-nilpotent-split-or-el. -/
theorem isSL2Elliptic_J : IsSL2Elliptic J ∧ ¬ IsSL2Nilpotent J ∧ ¬ IsSL2Elliptic H := by
  refine ⟨?_, ?_, ?_⟩
  · rw [IsSL2Elliptic, sl2Form_J]; norm_num
  · rw [IsSL2Nilpotent, sl2Form_J]; norm_num
  · rw [IsSL2Elliptic, sl2Form_H]; norm_num

/-- The source's nilpotent elements are exactly the nilpotent matrices.
Catalogue: nt-def-classification-of-elements-of-sl2-r-as-nilpotent-split-or-el. -/
theorem isSL2Nilpotent_iff (X : sl (Fin 2) ℝ) : IsSL2Nilpotent X ↔ IsNilpotent (X : M₂) := by
  have h := apply_one_one X
  rw [IsSL2Nilpotent, sl2Form_eq_neg_det, neg_eq_zero]
  constructor
  · intro hd
    rw [Matrix.det_fin_two, h] at hd
    refine ⟨2, ?_⟩
    rw [pow_two, Matrix.eta_fin_two (X : M₂), Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h] <;> linarith
  · rintro ⟨n, hn⟩
    rcases n with _ | n
    · rw [pow_zero] at hn; exact absurd hn one_ne_zero
    · have h1 : (X : M₂).det ^ (n + 1) = 0 := by
        rw [← Matrix.det_pow, hn, Matrix.det_zero]
      exact (pow_eq_zero_iff n.succ_ne_zero).1 h1

/-- Every orbit in `O(0)` lies in the nilpotent cone.
Catalogue: nt-def-o-0-the-set-of-nilpotent-sl2-r-orbits. -/
theorem isSL2Nilpotent_of_mem_sl2NilpotentOrbits :
    ∀ O ∈ sl2NilpotentOrbits, ∀ Y ∈ O, IsSL2Nilpotent Y := by
  rintro O ⟨X, hX, rfl⟩ Y ⟨g, rfl⟩
  rw [IsSL2Nilpotent, sl2Form_slAdjoint]
  exact hX

/-- `{0} ∈ O(0)`, and the orbit of the split `diag(1, -1)` is not in `O(0)`.
Catalogue: nt-def-o-0-the-set-of-nilpotent-sl2-r-orbits. -/
theorem sl2NilpotentOrbits_zero_H :
    {0} ∈ sl2NilpotentOrbits ∧
      (Set.range fun g : SpecialLinearGroup (Fin 2) ℝ =>
        SpecialLinearGroup.slAdjoint (Fin 2) ℝ g H) ∉ sl2NilpotentOrbits := by
  refine ⟨⟨0, zero_classification.1, ?_⟩, fun hH => ?_⟩
  · simp
  · obtain ⟨X, hX, hO⟩ := hH
    have hmem : H ∈ Set.range fun g : SpecialLinearGroup (Fin 2) ℝ =>
        SpecialLinearGroup.slAdjoint (Fin 2) ℝ g X := by
      rw [← hO]; exact ⟨1, by simp⟩
    obtain ⟨g, hg⟩ := hmem
    have hg' : SpecialLinearGroup.slAdjoint (Fin 2) ℝ g X = H := hg
    have hinv := sl2Form_slAdjoint g X
    rw [hg', sl2Form_H] at hinv
    rw [IsSL2Nilpotent] at hX
    linarith

/-- The orbit of `E₁₂` is in `O(0)` and contains `4 E₁₂` (the orbits are `SL₂(ℝ)`-orbits, not
orbits of the circle, which preserves the norm).
Catalogue: nt-def-o-0-the-set-of-nilpotent-sl2-r-orbits. -/
theorem E_orbit_mem : ∃ O ∈ sl2NilpotentOrbits, E ∈ O ∧ (4 : ℝ) • E ∈ O :=
  ⟨_, ⟨E, sl2Form_E, rfl⟩, ⟨1, by simp⟩, ⟨d2, slAdjoint_d2_E⟩⟩

end NilpotentOrbitSanity
