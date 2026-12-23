import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RepresentationTheory.Basic

open Matrix

noncomputable section

namespace LieAlgebra.SpecialLinear

/-- The identification `ℝ³ ≅ 𝔰𝔩₂(ℝ)`, `(x, y, z) ↦ M(x, y, z) = !![x, y + z; y - z, -x]`. It is
normalised so that `M(x, y, z)` has characteristic polynomial `t² - ((x² + y²) - z²)`
(trace `0`, determinant `z² - x² - y²`). The inverse is `x = X₀₀`, `y = (X₀₁ + X₁₀)/2`,
`z = (X₀₁ - X₁₀)/2`.
See more: clay-harmonic-analysis-trace-formula, §2.3, prose.
Catalogue: nt-con-identification-of-sl2-r-with-r-3. -/
def sl2Equiv : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] sl (Fin 2) ℝ where
  toFun v := ⟨!![v.1, v.2.1 + v.2.2; v.2.1 - v.2.2, -v.1],
    (by simp [Matrix.trace_fin_two] :
      Matrix.trace !![v.1, v.2.1 + v.2.2; v.2.1 - v.2.2, -v.1] = 0)⟩
  invFun X := ((X : Matrix (Fin 2) (Fin 2) ℝ) 0 0,
    ((X : Matrix (Fin 2) (Fin 2) ℝ) 0 1 + (X : Matrix (Fin 2) (Fin 2) ℝ) 1 0) / 2,
    ((X : Matrix (Fin 2) (Fin 2) ℝ) 0 1 - (X : Matrix (Fin 2) (Fin 2) ℝ) 1 0) / 2)
  map_add' v w := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c v := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  left_inv v := by
    obtain ⟨x, y, z⟩ := v
    simp only [Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> simp
  right_inv X := by
    have h : Matrix.trace (X : Matrix (Fin 2) (Fin 2) ℝ) = 0 := X.2
    rw [Matrix.trace_fin_two] at h
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linarith

end LieAlgebra.SpecialLinear

namespace Matrix.SpecialLinearGroup

open LieAlgebra.SpecialLinear

variable (n : Type*) [DecidableEq n] [Fintype n] (R : Type*) [CommRing R]

/-- The adjoint (conjugation) action `Ad(g) X = g X g⁻¹` of `SL_n(R)` on `𝔰𝔩_n(R)`. For `n = 2`,
`R = ℝ` it is the action of `SL₂(ℝ)` on `𝔰𝔩₂(ℝ)` whose orbits make up `O(0)` and which the circle
`s(θ)` acts through.
See more: clay-harmonic-analysis-trace-formula, §2.3.1, prose.
Catalogue: nt-con-circle-embedding-s-1-sl2-r-and-its-conjugation-action-on-sl2. -/
def slAdjoint : Representation R (SpecialLinearGroup n R) (sl n R) where
  toFun g :=
    { toFun := fun X =>
        ⟨(g : Matrix n n R) * (X : Matrix n n R) * ((g⁻¹ : SpecialLinearGroup n R) : Matrix n n R),
        by
          have hX : Matrix.trace (X : Matrix n n R) = 0 := X.2
          have h : Matrix.trace ((g : Matrix n n R) * (X : Matrix n n R) *
              ((g⁻¹ : SpecialLinearGroup n R) : Matrix n n R)) = 0 := by
            rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul,
              inv_mul_cancel, SpecialLinearGroup.coe_one, Matrix.one_mul, hX]
          exact h⟩
      map_add' := fun X Y => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun c X => Subtype.ext (by simp) }
  map_one' := LinearMap.ext fun X => Subtype.ext (by simp)
  map_mul' g h := LinearMap.ext fun X => Subtype.ext (by simp [Matrix.mul_assoc])

end Matrix.SpecialLinearGroup

namespace Circle

open LieAlgebra.SpecialLinear

/-- The embedding `S¹ ↪ SL₂(ℝ)`, `z ↦ !![Re z, Im z; -Im z, Re z]`. On `z = e^{iθ}` it is the
rotation matrix `s(θ) = !![cos θ, sin θ; -sin θ, cos θ]`.
See more: clay-harmonic-analysis-trace-formula, §2.3.1, prose.
Catalogue: nt-con-circle-embedding-s-1-sl2-r-and-its-conjugation-action-on-sl2. -/
def toSL2 : Circle →* SpecialLinearGroup (Fin 2) ℝ where
  toFun z := ⟨!![(z : ℂ).re, (z : ℂ).im; -(z : ℂ).im, (z : ℂ).re], by
    have h := z.normSq_coe
    rw [Complex.normSq_apply] at h
    rw [Matrix.det_fin_two_of]; linarith⟩
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' z w := by
    apply Subtype.ext
    show !![((z * w : Circle) : ℂ).re, ((z * w : Circle) : ℂ).im;
        -((z * w : Circle) : ℂ).im, ((z * w : Circle) : ℂ).re] =
      !![(z : ℂ).re, (z : ℂ).im; -(z : ℂ).im, (z : ℂ).re] *
        !![(w : ℂ).re, (w : ℂ).im; -(w : ℂ).im, (w : ℂ).re]
    rw [Matrix.mul_fin_two, Circle.coe_mul, Complex.mul_re, Complex.mul_im]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The conjugation action of the circle on `𝔰𝔩₂(ℝ)`, `z · X = s(z) X s(z)⁻¹`. In coordinates
`s(θ)·M(x, y, z) = M(x cos 2θ + y sin 2θ, y cos 2θ - x sin 2θ, z)`, fixing `z`.
See more: clay-harmonic-analysis-trace-formula, §2.3.1, prose.
Catalogue: nt-con-circle-embedding-s-1-sl2-r-and-its-conjugation-action-on-sl2. -/
def sl2Conj : Representation ℝ Circle (sl (Fin 2) ℝ) :=
  (Matrix.SpecialLinearGroup.slAdjoint (Fin 2) ℝ).comp toSL2

end Circle

namespace LieAlgebra.SpecialLinear

/-- The form `(x² + y²) - z²` on `𝔰𝔩₂(ℝ)` read through `M(x, y, z)`. The characteristic
polynomial of `M(x, y, z)` is `t² - ((x² + y²) - z²)`, so this is `-det`.
See more: clay-harmonic-analysis-trace-formula, §2.3, Table 1.
Catalogue: nt-def-classification-of-elements-of-sl2-r-as-nilpotent-split-or-el. -/
def sl2Form (X : sl (Fin 2) ℝ) : ℝ :=
  (sl2Equiv.symm X).1 ^ 2 + (sl2Equiv.symm X).2.1 ^ 2 - (sl2Equiv.symm X).2.2 ^ 2

/-- `M(x, y, z)` is nilpotent: `(x² + y²) - z² = 0`. The nilpotent cone `N` is the quadric cone
`z² = x² + y²`.
See more: clay-harmonic-analysis-trace-formula, §2.3, Table 1.
Catalogue: nt-def-classification-of-elements-of-sl2-r-as-nilpotent-split-or-el. -/
def IsSL2Nilpotent (X : sl (Fin 2) ℝ) : Prop :=
  sl2Form X = 0

/-- `M(x, y, z)` is split: `(x² + y²) - z² > 0` (real eigenvalues `±√((x² + y²) - z²)`).
See more: clay-harmonic-analysis-trace-formula, §2.3, Table 1.
Catalogue: nt-def-classification-of-elements-of-sl2-r-as-nilpotent-split-or-el. -/
def IsSL2Split (X : sl (Fin 2) ℝ) : Prop :=
  0 < sl2Form X

/-- `M(x, y, z)` is elliptic: `(x² + y²) - z² < 0` (purely imaginary eigenvalues).
See more: clay-harmonic-analysis-trace-formula, §2.3, Table 1.
Catalogue: nt-def-classification-of-elements-of-sl2-r-as-nilpotent-split-or-el. -/
def IsSL2Elliptic (X : sl (Fin 2) ℝ) : Prop :=
  sl2Form X < 0

/-- `O(0)`: the set of `SL₂(ℝ)`-orbits `{g X g⁻¹ | g ∈ SL₂(ℝ)}` in `𝔰𝔩₂(ℝ)` of nilpotent
elements `X` under the adjoint action. These are the orbits contained in the nilpotent cone `N`.
See more: clay-harmonic-analysis-trace-formula, §2.3.1, prose.
Catalogue: nt-def-o-0-the-set-of-nilpotent-sl2-r-orbits. -/
def sl2NilpotentOrbits : Set (Set (sl (Fin 2) ℝ)) :=
  {O | ∃ X, IsSL2Nilpotent X ∧
    O = Set.range fun g : SpecialLinearGroup (Fin 2) ℝ =>
      Matrix.SpecialLinearGroup.slAdjoint (Fin 2) ℝ g X}

end LieAlgebra.SpecialLinear
