import Canon.Published2.LocalCoefficients.Tensor
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Tests for the tensor product of two systems of local coefficients

A path acts on both factors; the product with the constant system of rank one is the system itself,
and the units of two systems of rank one are multiplied.
-/

namespace Published2.LocalCoefficients.TensorTests

universe u v w w'

open CategoryTheory
open scoped TensorProduct

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]

/-- Value. The fibre over a point is the tensor product of the fibres. -/
theorem tensor_obj (L : LocalSystem.{u, v, w} R X) (M : LocalSystem.{u, v, w'} R X) (x : X) :
    (tensor L M).obj ⟨x⟩ = ModuleCat.of R (L.obj ⟨x⟩ ⊗[R] M.obj ⟨x⟩) :=
  rfl

/-- Value. A homotopy class of paths acts on both factors. -/
theorem tensor_map_tmul (L : LocalSystem.{u, v, w} R X) (M : LocalSystem.{u, v, w'} R X)
    {x y : FundamentalGroupoid X} (γ : x ⟶ y) (a : L.obj x) (b : M.obj x) :
    ((tensor L M).map γ).hom (a ⊗ₜ[R] b) = (L.map γ).hom a ⊗ₜ[R] (M.map γ).hom b :=
  rfl

/-- Property. The product of the constant system of rank one with a system is the system. -/
theorem nonempty_constant_tensor_iso (M : LocalSystem.{u, v, v} R X) :
    Nonempty (tensor (constant X (ModuleCat.of R R)) M ≅ M) :=
  ⟨NatIso.ofComponents (fun x => (TensorProduct.lid R (M.obj x)).toModuleIso) fun γ =>
    ModuleCat.hom_ext (TensorProduct.ext' fun r b => ((M.map γ).hom.map_smul r b).symm)⟩

/-- Example. In the product of two systems of rank one a path acts by the product of the two
units. -/
theorem tensor_ofUnits (χ ψ : FundamentalGroupoid X ⥤ SingleObj Rˣ) {x y : FundamentalGroupoid X}
    (γ : x ⟶ y) (t : R ⊗[R] R) :
    ((tensor (ofUnits χ) (ofUnits ψ)).map γ).hom t =
      (Units.val (χ.map γ) * Units.val (ψ.map γ)) • t := by
  induction t using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans (smul_zero _).symm
  | tmul a b =>
    refine (tensor_map_tmul (ofUnits χ) (ofUnits ψ) γ a b).trans ?_
    change (Units.val (χ.map γ) • a) ⊗ₜ[R] (Units.val (ψ.map γ) • b) = _
    rw [TensorProduct.smul_tmul_smul]
  | add s t hs ht => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hs ht).trans (smul_add _ _ _).symm)

end Published2.LocalCoefficients.TensorTests
