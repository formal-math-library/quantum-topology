/-
Homomorphisms of skein algebras of marked surfaces induced by inclusions.
-/
import Canon.Lemmas.Links2.MarkedSkein.Inclusion

/-!
# Inclusions of marked surfaces and their skein algebras

An inclusion of marked surfaces carries the links of the first to links of the second, if it keeps
the marked components of the boundary on the boundary and adds no marked points to them. So it
induces homomorphisms of the skein algebras and of the reduced skein algebras.

## Main definitions

* `Published2.MarkedSkein.inclusionMap h hb R A`: the homomorphism of skein algebras.
* `Published2.MarkedSkein.reducedInclusionMap h hb R A`: the homomorphism of reduced skein algebras.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.MarkedSkein

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold I' ∞ F']
  {o : Manifold.Orientation I F} {o' : Manifold.Orientation I' F'} {B : Set F} {B' : Set F'}
  {j : F → F'} (h : IsMarkedInclusion o o' B B' j)
  (hb : ∀ b ∈ B, ∀ x ∈ connectedComponentIn (I.boundary F) b,
    j x ∈ I'.boundary F' ∧ (j x ∈ B' → x ∈ B))
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The **homomorphism of skein algebras induced by an inclusion** `j` of the marked surface
`(F, B)` into `(F', B')`: it sends the class of a link to the class of the image of this link under
`(x, t) ↦ (j x, t)`. The components of the boundary of `F` with marked points must go to the
boundary of `F'` and get no further marked points; other boundary points may go to the interior.

See more: bullock-przytycki-multiplicative p.2
See more: przytycki-sikora-skein-algebras-surfaces p.3
Convention: the sources have surfaces without marked points, and the inclusion of `(F, ∅)` into `(F, B)`; there the condition on the boundary is empty. -/
def inclusionMap : MarkedSkeinModule o B R A →ₐ[R] MarkedSkeinModule o' B' R A :=
  (exists_algHom_image h hb R A).choose

/-- Links with an arc parallel to the boundary go to combinations of such links. -/
theorem boundaryParallelIdeal_le_comap_inclusionMap : boundaryParallelIdeal o B R A ≤
    (boundaryParallelIdeal o' B' R A).comap (inclusionMap h hb R A) :=
  (exists_algHom_image h hb R A).choose_spec.2

/-- The **homomorphism of reduced skein algebras induced by an inclusion** of marked surfaces: the
class of a link goes to the class of its image. It comes from the homomorphism of skein algebras, as
an arc parallel to the boundary remains one in the larger surface.

See more: przytycki-sikora-skein-algebras-surfaces p.3
See more: bullock-przytycki-multiplicative p.2
Convention: the source has the inclusion of `(F, ∅)` into `(F, B)`; the marked components of the boundary must go to the boundary and get no further marked points. -/
def reducedInclusionMap : ReducedSkeinAlgebra o B R A →ₐ[R] ReducedSkeinAlgebra o' B' R A :=
  Ideal.quotientMapₐ (boundaryParallelIdeal o' B' R A) (inclusionMap h hb R A)
    (boundaryParallelIdeal_le_comap_inclusionMap h hb R A)

end Published2.MarkedSkein
