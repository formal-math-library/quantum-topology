/-
The homomorphism of skein algebras of marked surfaces induced by an inclusion of marked surfaces.
-/
import Canon.Lemmas.Skein.MullerInclusion

/-!
# Functoriality of the skein algebra of a marked surface

Let `(S, P)` and `(S', P')` be marked surfaces: oriented surfaces, possibly with boundary, with
sets of marked points.  An inclusion of marked surfaces is a smooth injective
orientation-preserving map `j : S → S'` that sends marked points to marked points, for instance
the inclusion of a subsurface with the inherited orientation and with some of the marked points,
or the identity of a surface of which more points are marked.  The map `(x, t) ↦ (j x, t)` of
the thickened surfaces carries `P`-tangles to `P'`-tangles and respects isotopy, the defining
relations of the skein algebra and stacking.  The induced homomorphism of skein algebras sends
the class of a tangle to the class of its image.

## Main definitions

* `Skein.IsMarkedInclusion o o' P P' j`: `j` is an inclusion of marked surfaces.
* `Skein.MarkedTangle.image h T`: the image of a `P`-tangle.
* `Skein.MullerSkein.map h R q`: the induced homomorphism of skein algebras.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']

/-- The map `j : S → S'` is an *inclusion of marked surfaces* from `(S, P)` to `(S', P')`, for
the orientations `o` of `S` and `o'` of `S'`: it is smooth, injective and orientation
preserving, it sends the marked points of `S` to marked points of `S'`, those on the boundary of
`S` to boundary points of `S'`, and two marked points of `S` whose images lie in one connected
component of `P'` lie in one connected component of `P`.

The inclusion of a subsurface `S ⊆ S'` with the orientation inherited from `S'` and with
`P ⊆ P'` is of this kind.  The boundary points of `S` that are not marked may go to interior
points of `S'`.  When the marked points of `S'` lie on its boundary, the condition on boundary
points follows from the one on marked points, and when they are isolated, for instance
finite in number, the condition on connected components follows from injectivity. -/
def IsMarkedInclusion (o : Manifold.Orientation I S) (o' : Manifold.Orientation I' S')
    (P : Set S) (P' : Set S') (j : S → S') : Prop :=
  ContMDiff I I' ∞ j ∧ Function.Injective j ∧ o.Preserves o' j ∧ (∀ x ∈ P, j x ∈ P') ∧
    (∀ x ∈ P, x ∈ I.boundary S → j x ∈ I'.boundary S') ∧
    ∀ x ∈ P, ∀ y ∈ P,
      connectedComponentIn P' (j x) = connectedComponentIn P' (j y) →
        connectedComponentIn P x = connectedComponentIn P y

variable {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'} {P : Set S}
  {P' : Set S'} {j : S → S'}

namespace IsMarkedInclusion

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- An inclusion of marked surfaces is smooth. -/
theorem contMDiff (h : IsMarkedInclusion o o' P P' j) : ContMDiff I I' ∞ j :=
  h.1

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- An inclusion of marked surfaces is injective. -/
theorem injective (h : IsMarkedInclusion o o' P P' j) : Function.Injective j :=
  h.2.1

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- An inclusion of marked surfaces preserves the orientations; in particular its differentials
are invertible. -/
theorem preserves (h : IsMarkedInclusion o o' P P' j) : o.Preserves o' j :=
  h.2.2.1

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- An inclusion of marked surfaces sends marked points to marked points. -/
theorem mapsTo (h : IsMarkedInclusion o o' P P' j) : ∀ x ∈ P, j x ∈ P' :=
  h.2.2.2.1

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- An inclusion of marked surfaces sends marked points on the boundary to boundary points. -/
theorem boundary (h : IsMarkedInclusion o o' P P' j) :
    ∀ x ∈ P, x ∈ I.boundary S → j x ∈ I'.boundary S' :=
  h.2.2.2.2.1

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Under an inclusion of marked surfaces, marked points whose images lie in one component of
the marked set of the target lie in one component of the marked set of the source. -/
theorem component (h : IsMarkedInclusion o o' P P' j) :
    ∀ x ∈ P, ∀ y ∈ P,
      connectedComponentIn P' (j x) = connectedComponentIn P' (j y) →
        connectedComponentIn P x = connectedComponentIn P y :=
  h.2.2.2.2.2

end IsMarkedInclusion

/-- The image of a `P`-tangle of the marked surface `(S, P)` under an inclusion of marked
surfaces into `(S', P')`: the `P'`-tangle whose bands and ends are the images of the bands and
of the ends of the given tangle under the map `(x, t) ↦ (j x, t)` of the thickened surfaces. -/
def MarkedTangle.image (h : IsMarkedInclusion o o' P P' j) (T : MarkedTangle I P) :
    MarkedTangle I' P' :=
  ⟨tangleImage j T.1, IsStatedTangle.tangleImage h.contMDiff h.injective h.preserves h.mapsTo
    h.boundary h.component T.2⟩

namespace MullerSkein

/-- An inclusion of marked surfaces induces a homomorphism of skein algebras: there is a
homomorphism of algebras that sends the class of every tangle to the class of its image. -/
theorem exists_algHom_image (h : IsMarkedInclusion o o' P P' j) (R : Type*) [CommRing R]
    (q : Rˣ) :
    ∃ F : MullerSkein o P R q →ₐ[R] MullerSkein o' P' R q,
      ∀ T : MarkedTangle I P, F (mk o P R q T) = mk o' P' R q (T.image h) := by
  obtain ⟨F, hF⟩ := exists_algHom_tangleImage h.contMDiff h.injective h.preserves h.mapsTo
    h.boundary h.component R q
  exact ⟨F, fun T => hF T (T.image h) rfl⟩

/-- The functoriality homomorphism `ι_*` of the skein algebras of marked surfaces: for an
inclusion `j` of marked surfaces from `(S, P)` to `(S', P')`, the homomorphism of `R`-algebras
from the skein algebra of `(S, P)` to the skein algebra of `(S', P')` that sends the class of
every `P`-tangle to the class of its image, the `P'`-tangle obtained by carrying the tangle
together with its framing along `(x, t) ↦ (j x, t)`.  The classes of tangles span the skein
algebra, so there is only one such homomorphism, and there is one because the image of a tangle
is a tangle, isotopic tangles have isotopic images, and the skein relation, the trivial loop
relation, the trivial arc relation and stacking pass to the images.

See more: le-quantum-teichmuller-trace-map p.11
Convention: R is any commutative ring and q any unit, where the source has the Laurent polynomials over ℤ in an eighth root of q; the skein algebra is in Muller's form, with tangles in S × ℝ; S, S' are any oriented manifolds, P, P' any subsets, and j any inclusion of marked surfaces. -/
def map (h : IsMarkedInclusion o o' P P' j) (R : Type*) [CommRing R] (q : Rˣ) :
    MullerSkein o P R q →ₐ[R] MullerSkein o' P' R q :=
  Classical.choose
    (p := fun F : MullerSkein o P R q →ₐ[R] MullerSkein o' P' R q =>
      ∀ T : MarkedTangle I P, F (mk o P R q T) = mk o' P' R q (T.image h))
    (exists_algHom_image h R q)

end MullerSkein

end Skein
