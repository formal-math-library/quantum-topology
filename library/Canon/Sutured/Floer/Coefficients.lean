/-
The sutured Floer homology of a balanced diagram with coefficients in a ring.
-/
import Canon.Lemmas.FloerApplications.Sutured.EndomorphismHomology
import Canon.Sutured.Floer

/-!
# Sutured Floer homology with coefficients in a ring

The complex of a balanced diagram can be taken over any commutative ring: it is free on the
generators, and the signed counts of rigid disks are read in the ring.  Over the field with two
elements signs do not matter, so the homology does not depend on the system of orientations.

## Main definition

* `FurtherNotions.suturedFloerHomology R J o`: the homology over `R` of a balanced diagram.
-/

open scoped Manifold ContDiff
open Sutured

noncomputable section

namespace FurtherNotions

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {T : SurfaceFloerData (Set.range ∘ D.lower) (Set.range ∘ D.upper)}

/-- The sutured Floer homology `SFH(Σ, α, β; R)` of a balanced diagram with coefficients in the
commutative ring `R`: the homology of the complex that is free over `R` on the generators and whose
differential counts, with the signs of the coherent system `or`, the rigid `J`-holomorphic disks of
Maslov index one with multiplicity zero in the outer regions.

See more: juhasz-holomorphic-discs-sutured p.17 ; juhasz-holomorphic-discs-sutured p.18 ; ozsvath-szabo-holomorphic-disks p.33
Convention: R = ℤ gives the source's SFH(Σ, α, β), a field its SFH(·; 𝔽) of p.26; for admissible D and generic J, the source's case, counts are finite, signs defined and ∂² = 0; elsewhere infinite counts and undefined signs are 0, cycles taken modulo the boundaries among them; classes of disks stand for domains. -/
def suturedFloerHomology (R : Type*) [CommRing R] (J : T.Path) (or : T.Orientations) :
    ModuleCat R :=
  ModuleCat.of R (FarFloer.CyclesModBoundaries (Finsupp.linearCombination R fun x : D.Generator =>
    ∑ᶠ y : D.Generator, Finsupp.single y ((or.signedCount J.1 x y (D.IsCounted x y) : ℤ) : R)))

end FurtherNotions

end
