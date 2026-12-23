/-
The skein algebra of an unorientable surface at `A = ±1`.
-/
import Canon.Manifold.IBundle
import Canon.Skein.UnionProduct
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The skein algebra of an unorientable surface at `A = ±1`

The skein algebra of an oriented surface is the skein module of its product with an interval, and
two links are multiplied by placing the first above the second.  Over a closed unorientable
surface `F` the oriented 3-manifold which thickens `F` is the twisted bundle with fibre `[0, 1]`,
and in it there is no above and below.  For `A = 1` and `A = -1`, however, a crossing change does
not alter the class of a framed link, and the product of two links can be taken to be their
union, once they have been placed disjointly.  With this product the skein module of the twisted
bundle is the skein algebra of `F` at `A = ±1`.

## Main definitions

* `Skein.SkeinModule.IsUnorientableSurfaceProduct J p μ`: the bilinear map `μ` on the skein
  module of the oriented total space of the `[0, 1]`-bundle `p` over a closed unorientable
  surface is the product of the skein algebra of that surface at `A = ±1`.
-/

open scoped Manifold ContDiff

universe uM uR

namespace Skein

/-- The bilinear map `μ` is the product of the **skein algebra of a closed unorientable surface
at `A = ±1`**.  Here `R` is a commutative ring and the unit `A` of `R` is `1` or `-1`; the surface
`F` is a Hausdorff compact manifold of dimension two without boundary which is not orientable;
`p : M → F` is the projection of a smooth bundle with fibre `[0, 1]` whose total space `M`
carries the orientation `o`, the orientable twisted `[0, 1]`-bundle over `F`; and `μ` is a
bilinear map on the Kauffman bracket skein module of `M` over `R` at `A`, the product under
disjoint union (`Skein.SkeinModule.IsUnionProduct`): the product of the classes of two disjoint
framed links is the class of their union, and with this product the skein module is a
commutative algebra whose unit is the class of the empty link.  Isotopic framed links having the
same class, the product of the classes of two framed links is the class of the union of any two
disjoint framed links isotopic to them; neither is placed above the other along the fibres.

See more: przytycki-sikora-skein-algebras-surfaces p.4
Convention: the algebra is a property of a bilinear map `μ` on the skein module of a given oriented bundle `p : M → F` with fibre a closed interval and a middle section, not a type; a closed surface is compact, Hausdorff and without boundary, and need not be connected. That the product exists is a theorem. -/
structure SkeinModule.IsUnorientableSurfaceProduct
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
    {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] [IsManifold J ∞ F]
    {o : Manifold.Orientation I M} {R : Type uR} [CommRing R] {A : Rˣ} (p : M → F)
    (μ : SkeinModule o R A →ₗ[R] SkeinModule o R A →ₗ[R] SkeinModule o R A) : Prop where
  /-- The map `μ` is the product under disjoint union. -/
  isUnionProduct : SkeinModule.IsUnionProduct μ
  /-- The map `p` is the projection of a smooth bundle with fibre `[0, 1]`. -/
  exists_isIBundleWithZeroSection : ∃ s : F → M, Manifold.IsIBundleWithZeroSection I J p s
  /-- The surface is not orientable. -/
  not_isOrientable : ¬ Manifold.IsOrientableB J F
  /-- The base is a surface. -/
  finrank_eq_two : Module.finrank ℝ E' = 2
  /-- The surface is Hausdorff. -/
  t2Space : T2Space F
  /-- The surface is compact. -/
  compactSpace : CompactSpace F
  /-- The surface has no boundary. -/
  boundaryless : BoundarylessManifold J F
  /-- The parameter is `1` or `-1`. -/
  eq_one_or_eq_neg_one : A = 1 ∨ A = -1

end Skein
