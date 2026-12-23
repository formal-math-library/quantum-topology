import Canon.RepresentationTheory.Algebraic.RepresentationRing
import Canon.AlgebraicGeometry.Perverse.Weil
import Canon.AlgebraicGeometry.Perverse.FourierDeligne
import Canon.RepresentationTheory.GeometricLanglands.Satake
import Canon.NumberTheory.ClassFieldTheory.IdeleClass
import Canon.Algebra.Homology.DerivedCategory.Complex
import Canon.AlgebraicGeometry.Variety.Basic
import Mathlib.FieldTheory.Relrank


universe u v w w'

open CategoryTheory
open scoped TensorProduct

variable (F : Type v) [Field F] in
abbrev IntermediateField.FiniteLevel : Type v :=
  {E : IntermediateField F (AlgebraicClosure F) // FiniteDimensional F E}

noncomputable def Rep.weilTrace {Λ : Type u} [Field Λ] (V : Rep.{u} Λ (Multiplicative ℤ)) : Λ :=
  LinearMap.trace Λ V.V (V.ρ (Multiplicative.ofAdd 1))

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)
  {Ξ : Type*} [CommGroup Ξ]

noncomputable def rootCharacter (α : ι) (l : M ⊗[ℤ] Additive Ξ) : Ξ :=
  Additive.toMul (TensorProduct.lid ℤ (Additive Ξ)
    (LinearMap.rTensor (Additive Ξ) (P.toLinearMap.flip (P.coroot α)) l))

end RootPairing

namespace FunctionField

noncomputable def unramifiedDiscriminant (Fq : Type*) [Field Fq] [Fintype Fq] (g : ℕ) : ℝ :=
  (Fintype.card Fq : ℝ) ^ (2 * (g : ℤ) - 2)

end FunctionField
