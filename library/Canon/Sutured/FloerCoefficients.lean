/-
Sutured Floer homology with coefficients.
-/
import Canon.Sutured.Floer

/-!
# Sutured Floer homology with coefficients

The complex over `ℤ` of a balanced diagram can be taken with coefficients in any commutative ring.
Over the field with two elements signs do not matter, so the homology does not depend on the
coherent system of orientations.

## Main definitions

* `Sutured.SurfaceFloerData.homologyWithCoefficients T R J o G`: the homology over `R`.
-/

open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Sutured.SurfaceFloerData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  (T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper))

/-- The homology with coefficients in the commutative ring `R` of the complex spanned by the
generators in `G`, whose differential counts, with the signs of the coherent system `or`, the rigid
`J`-holomorphic disks of Maslov index one with multiplicity zero in the outer regions: the homology
of the complex over `ℤ` tensored with `R`.

See more: juhasz-holomorphic-discs-sutured p.17 ; ozsvath-szabo-holomorphic-disks p.33
Convention: for `R = ℤ` and all generators, or those of one Spin^c class, it is the source's group; classes of disks stand for domains; it is cycles modulo the boundaries that are cycles; infinite counts and undefined signs give zero; for admissible diagrams and generic `J` the source meets neither. -/
def homologyWithCoefficients (R : Type*) [CommRing R] (J : T.Path) (or : T.Orientations)
    (G : Set D.Generator) : ModuleCat R :=
  let δ : R ⊗[ℤ] (↥G →₀ ℤ) →ₗ[R] R ⊗[ℤ] (↥G →₀ ℤ) :=
    (or.signedDifferential J.1 D.IsCounted G).baseChange R
  ModuleCat.of R (↥(LinearMap.ker δ) ⧸ (LinearMap.range δ).submoduleOf (LinearMap.ker δ))

end Sutured.SurfaceFloerData

end
