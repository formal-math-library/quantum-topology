/-
Orientation systems induced through a holomorphic map of surfaces.
-/
import Canon.Sutured.Floer

/-!
# Induced orientation systems

A holomorphic map from the surface of one balanced diagram to that of another sends holomorphic
disks in the symmetric product of the first to holomorphic disks in that of the second.  A coherent
system of orientations of the first diagram is induced by one of the second when every rigid disk
has the sign of its image.

## Main definition

* `FurtherNotions.IsInducedOrientation p or or'`: the system `or'` is induced by `or` through `p`.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SymmetricProductSpace Sutured

namespace FurtherNotions

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o : Manifold.Orientation (𝓡∂ 3) M} {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {D' : BalancedDiagram γ'} [Nonempty D'.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
  {T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)}

/-- The coherent system of orientations `or'` of the balanced diagram `D'` is *induced* by the
system `or` of the balanced diagram `D` through the map `p` from the surface of `D'` to that of `D`:
whenever `p` carries a disk `u'`, holomorphic for the complex structure of the symmetric product of
the first surface, to a disk `u`, holomorphic for that of the second, and `u'` is rigid, that is, of
Maslov index one and with a sign under `or'`, then `u` has the same sign under `or`.

See more: juhasz-floer-homology-surface p.27 ; juhasz-floer-homology-surface p.28 ; ozsvath-szabo-holomorphic-disks p.29
Convention: the systems are compared on the disks holomorphic for the complex structures themselves, which for the nice diagrams of the source are the embedded bigons and squares that are counted; for any map of the surfaces. -/
def IsInducedOrientation (p : D'.Surface → D.Surface) (or : T.Orientations)
    (or' : T'.Orientations) : Prop :=
  ∀ (x y : D.Generator) (x' y' : D'.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y)
    (φ' : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) (x' : D'.SymProduct)
      y'),
    IsMaslovIndex (range ∘ D'.lower) (range ∘ D'.upper) φ' 1 →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.size → ℂ) (complexStructurePath D.SymProduct) _ _ _ _ φ,
    ∀ u' ∈ moduliSpace 𝓘(ℝ, Fin D'.size → ℂ) (complexStructurePath D'.SymProduct) _ _ _ _ φ',
      (∀ z, points (u z) = (points (u' z)).map p) →
        ∀ ε, or'.HasDiskSign (complexStructurePath D'.SymProduct) φ' {v | IsTranslate u' v} ε →
          or.HasDiskSign (complexStructurePath D.SymProduct) φ {v | IsTranslate u v} ε

end FurtherNotions
