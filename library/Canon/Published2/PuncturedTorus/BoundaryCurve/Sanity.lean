/-
Tests for the boundary curve of the once-punctured torus.
-/
import Canon.Published.Skein.CubicRelator
import Canon.Published2.PuncturedTorus.BoundaryCurve
import Canon.Published2.SkeinAlgebraMap
import Canon.Lemmas.Skein.Punctured.Central
import Canon.Lemmas.Skein.Punctured.Peripheral
import Canon.Lemmas.Skein.Punctured.Relator
import Canon.Lemmas.Skein.TorusMulticurve

/-!
# Tests for the boundary curve

The curve is peripheral.  Its class `∂` in the skein algebra is central, becomes the value
`-(A² + A⁻²)` of a trivial curve when the puncture is filled, and is given by the cubic relator of
three curves that cross pairwise once.
-/

namespace Published2.PuncturedTorus.BoundaryCurveSanity

open Skein Skein.Punctured Set
open scoped Manifold

/-- The curve is the one that the lemmas on the skein algebra of the punctured torus use. -/
theorem boundaryCurve_eq : boundaryCurve = pSet ![punctureLoop] := by
  have hz : ∀ s : ℝ, (proj (punctureLoop s) : Circle × Circle) =
      (Circle.exp (Circle.exp (2 * Real.pi * s) : ℂ).re,
        Circle.exp (Circle.exp (2 * Real.pi * s) : ℂ).im) := fun s => by
    rw [coe_proj_punctureLoop, Circle.coe_exp]
    rfl
  ext p
  simp only [pSet, mem_iUnion, mem_range, Matrix.cons_val_fin_one, exists_const]
  constructor
  · rintro ⟨z, hp⟩
    refine ⟨Complex.arg z / (2 * Real.pi), Subtype.ext ?_⟩
    rw [hz, mul_div_cancel₀ _ (by positivity), Circle.exp_arg, hp]
  · rintro ⟨s, rfl⟩
    exact ⟨_, hz s⟩

/-- Example. The curve is a peripheral loop of the punctured torus. -/
theorem isPeripheralLoop_boundaryCurve : Surface.IsPeripheralLoop boundaryCurve :=
  boundaryCurve_eq ▸ isPeripheralLoop_pSet_punctureLoop

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- Property. The class of the boundary curve is central in the skein algebra. -/
theorem curveClass_boundaryCurve_mem_center :
    curveClass o R A boundaryCurve ∈ Subalgebra.center R (SkeinAlgebra o R A) :=
  boundaryCurve_eq ▸ punctureClass_mem_center o R A

/-- Value. When the puncture is filled the boundary curve becomes trivial, with the value
`-(A² + A⁻²)`. -/
theorem map_curveClass_boundaryCurve
    {o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)}
    (ho : o.Preserves o' (Subtype.val : Surface.puncturedTorus → Circle × Circle)) :
    SkeinAlgebra.map contMDiff_subtype_val Subtype.val_injective ho R A
        (curveClass o R A boundaryCurve) =
      -(((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • (1 : Skein.SkeinAlgebra o' R A)) := by
  rw [boundaryCurve_eq, pow_two, pow_two]
  exact mapAlgHom_val_punctureClass o R A ho

/-- Value. The boundary curve is a polynomial in three curves that cross pairwise once: for the
curves of slopes `(1, 0)`, `(0, 1)` and `(1, ε)`, where the sign `ε` depends on the orientation, the
cubic relator is a unit multiple of `∂ + A² + A⁻²`. -/
theorem exists_cubicRelator_eq :
    ∃ (ε : ℤ) (c : Rˣ), (ε = 1 ∨ ε = -1) ∧
      Published.Skein.cubicRelator A ![curveClass o R A (puncturedTorusMulticurve (1, 0)),
          curveClass o R A (puncturedTorusMulticurve (0, 1)),
          curveClass o R A (puncturedTorusMulticurve (1, ε))] =
        (c : R) • (curveClass o R A boundaryCurve +
          ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • (1 : Skein.SkeinAlgebra o R A)) := by
  obtain ⟨ε, c, hε, -, h⟩ := exists_sign_unit_slopeClass_relations o R A
  refine ⟨ε, -c, hε, ?_⟩
  have h₁ := h (1, 0) (0, 1) (by simp)
  have h₂ : ((1, 0) + ε • (0, 1) : ℤ × ℤ) = (1, ε) := by simp
  rw [h₂, ← curveClass_puncturedTorusMulticurve_of_isCoprime o R A isCoprime_one_left,
    ← curveClass_puncturedTorusMulticurve_of_isCoprime o R A isCoprime_one_right,
    ← curveClass_puncturedTorusMulticurve_of_isCoprime o R A isCoprime_one_left] at h₁
  rw [boundaryCurve_eq, Units.val_neg, neg_smul]
  exact h₁

end Published2.PuncturedTorus.BoundaryCurveSanity
