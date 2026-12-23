import Canon.AlgebraicTopology.TQFT.Extended.Basic
import Canon.AlgebraicTopology.TQFT.Extended.Basic.Sanity
import Mathlib.Algebra.DualNumber

open CategoryTheory MonoidalCategory

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.Extended.Basic

/-- The trace `a + b ε ↦ b` on the dual numbers `ℚ[ε]/(ε²) ≅ H*(S²; ℚ)`: integration over `S²`. -/
def dualTrace : DualNumber ℚ →ₗ[ℚ] ℚ :=
  TrivSqZeroExt.sndHom ℚ ℚ

/-- The pairing `tr (x y)` vanishes against `1` and `ε` only at `x = 0`. -/
theorem eq_zero_of_dualTrace {x : DualNumber ℚ} (h : ∀ y, dualTrace (x * y) = 0) : x = 0 := by
  have h1 := h 1
  have h2 := h DualNumber.eps
  simp [dualTrace] at h1 h2
  ext
  · simpa using h2
  · simpa using h1

/-- The dual numbers `ℚ[ε]/(ε²) = H*(S²; ℚ)` with the trace `a + b ε ↦ b` are a
commutative Frobenius algebra (the Frobenius algebra of the cohomology of `S²`; not semisimple).
See more: Lurie, On the classification of topological field theories, Definition 1.1.12. -/
theorem dualNumber_isCommFrobenius : dualTrace.IsCommFrobenius ℚ where
  finite := inferInstanceAs (Module.Finite ℚ (ℚ × ℚ))
  nondegenerate :=
    ⟨fun x hx => eq_zero_of_dualTrace fun y => hx y,
      fun y hy => eq_zero_of_dualTrace fun x => by rw [mul_comm]; exact hy x⟩

/-- `Vect(ℚ)`: the cocomplete `ℚ`-linear category of `ℚ`-vector spaces, the unit object of
`Vect₂(ℚ)`.
See more: Lurie, On the classification of topological field theories, Example 1.2.4. -/
abbrev vectQ : Vect2.{0, 0} ℚ :=
  ⟨ModuleCat.{0} ℚ⟩

/-- The plane `ℚ²`. -/
abbrev plane : ModuleCat.{0} ℚ :=
  ModuleCat.of ℚ (Fin 2 → ℚ)

/-- `ℚ² ⊗ -` is cocontinuous and `ℚ`-linear.
See more: Lurie, On the classification of topological field theories, Example 1.2.4. -/
theorem tensorPlane_isCocontinuousLinear : (tensorLeft plane).IsCocontinuousLinear ℚ :=
  tensorLeft_isCocontinuousLinear ℚ plane

/-- `ℚ² ⊗ -`, a 1-morphism `Vect(ℚ) → Vect(ℚ)` of `Vect₂(ℚ)`.
See more: Lurie, On the classification of topological field theories, Example 1.2.4. -/
def tensorPlane : Vect2.Hom vectQ vectQ :=
  ⟨tensorLeft plane, tensorPlane_isCocontinuousLinear⟩

end QT.Witnesses.AlgebraicTopology.TQFT.Extended.Basic
