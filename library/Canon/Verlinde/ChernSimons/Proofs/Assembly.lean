/-
The Chern–Simons theory from a theory with the Reshetikhin–Turaev values on closed bordisms.
-/
import Canon.Lemmas.TensorCat.VerlindeGenus
import Canon.Verlinde.ChernSimons.Statements

/-!
# The Chern–Simons theory from a theory with the closed values

A theory on extended surfaces whose numbers of closed bordisms of weight zero are the
Reshetikhin–Turaev invariants has these invariants as the matrix coefficients of its maps, and
the numbers of the products of surfaces with the circle are the dimensions of its spaces.

## Main results

* `Verlinde.isInvariant_matrixCoefficient`: the matrix coefficients.
* `Verlinde.nonempty_linearEquiv_stateSpace`: spaces of the dimension of the state space.
-/

open QuantumGroup CategoryTheory CategoryTheory.Limits MonoidalCategory BordismB Module
open scoped Manifold ContDiff TensorProduct

universe w v u

namespace Verlinde

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [BraidedCategory Q] {θ : 𝟭 Q ≅ 𝟭 Q} {D : ℂ} {V : ExtendedSurface → Type w}
  [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)] {Z : ExtendedTQFTB V}

section Coefficient

variable [RightRigidCategory Q]

/-- If the numbers of the closed bordisms of weight zero are their invariants, so are the matrix
coefficients of the maps for gluings of weight zero. -/
theorem isInvariant_matrixCoefficient
    (hZ : ∀ X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty, X.weight = 0 →
      ReshetikhinTuraev.IsInvariant ℂ θ D X.toBordismB.carrier X.toBordismB.orientation
        (Z.unit (Z.map X (Z.unit.symm 1))))
    {S S' : ExtendedSurface} {Y : ExtendedBordismB ExtendedSurface.empty S}
    {X : ExtendedBordismB S S'} {Y' : ExtendedBordismB S' ExtendedSurface.empty}
    {W₁ : ExtendedBordismB ExtendedSurface.empty S'}
    {W : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty}
    {j₁ : Y.toBordismB.carrier → W₁.toBordismB.carrier}
    {j₂ : X.toBordismB.carrier → W₁.toBordismB.carrier}
    {j₃ : W₁.toBordismB.carrier → W.toBordismB.carrier}
    {j₄ : Y'.toBordismB.carrier → W.toBordismB.carrier}
    (h₁ : Y.IsGluing X W₁ j₁ j₂) (h₂ : W₁.IsGluing Y' W j₃ j₄) (hW : W.weight = 0) :
    ReshetikhinTuraev.IsInvariant ℂ θ D W.toBordismB.carrier W.toBordismB.orientation
      (Z.unit (Z.map Y' (Z.map X (Z.map Y (Z.unit.symm 1))))) := by
  have h := hZ W hW
  rwa [Z.map_gluing W₁ Y' W j₃ j₄ h₂, Z.map_gluing Y X W₁ j₁ j₂ h₁] at h

end Coefficient

section StateSpace

variable [RightRigidCategory Q] [HasFiniteBiproducts Q] [TensorCat.IsFusion ℂ Q]
  [Fintype (TensorCat.SimpleClass Q)]

/-- A finite-dimensional space whose dimension is `∑ (D / d) ^ (2 g - 2)` is isomorphic to the
state space of genus `g`. -/
theorem nonempty_linearEquiv_stateSpace (hθ : TensorCat.IsModular ℂ θ)
    (hD : D ^ 2 = TensorCat.premodularDim ℂ θ) (g : ℕ) {W : Type w} [AddCommGroup W] [Module ℂ W]
    [Module.Finite ℂ W]
    (hW : (finrank ℂ W : ℂ) =
      ∑ a : TensorCat.SimpleClass Q,
        (D / TensorCat.ribbonScalarDim ℂ θ a.out) ^ (2 * (g : ℤ) - 2)) :
    Nonempty (W ≃ₗ[ℂ] ReshetikhinTuraev.stateSpace ℂ Q g) := by
  have := TensorCat.IsLocallyFinite.finite_hom (k := ℂ) (C := Q)
  have : Module.Finite ℂ (ReshetikhinTuraev.stateSpace ℂ Q g) :=
    inferInstanceAs (Module.Finite ℂ
      (𝟙_ Q ⟶ BraidRep.tensorPow (ReshetikhinTuraev.handleObject Q) g))
  refine ⟨LinearEquiv.ofFinrankEq _ _ (Nat.cast_injective (R := ℂ) ?_)⟩
  rw [hW]
  exact (hθ.natCast_finrank_unit_hom_tensorPow ℂ hD g).symm

end StateSpace

end Verlinde
