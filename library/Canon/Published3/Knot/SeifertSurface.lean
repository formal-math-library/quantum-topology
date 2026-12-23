/-
Oriented Seifert surfaces of links in Euclidean 3-space, and their images.
-/
import Canon.Lemmas.Links3.Knot.SeifertSurfaceImage
import Canon.Published3.Knot.MovedLink

/-!
# Oriented Seifert surfaces and their images

An oriented Seifert surface of an oriented link in `ℝ³` is recorded as a subset of `ℝ³` with its
positive unit normal.  A diffeomorphism that preserves the orientation of `ℝ³` and is defined near
the surface carries it to an oriented Seifert surface of the image link.  So does an ambient
isotopy: while it moves the link, the surface is carried along.

The oriented Seifert surfaces of links in the 3-sphere are in `Canon.Topology.Knot.Seifert.Surface`.

## Main definitions

* `Published3.SeifertSurface L`: the oriented Seifert surfaces of the link `L` in `ℝ³`.
* `Published3.SeifertSurface.image`: the image under a diffeomorphism of open subsets of `ℝ³`.
* `Published3.SeifertSurface.isotope`: the image under an ambient isotopy of `ℝ³`.
-/

open Published2 (AmbientIsotopy)
open scoped Manifold ContDiff

noncomputable section

-- `ℝ³` is a manifold over itself in this way, not by way of the category of spaces.
attribute [local instance 2000] chartedSpaceSelf

namespace Published3

variable {n : ℕ}

/-- An oriented **Seifert surface** of the oriented link `L` in `ℝ³`: a compact connected surface
smoothly embedded in `ℝ³` whose boundary is `L`, together with an orientation that induces on the
boundary the direction of `L`.  The orientation is given by the positive unit normal: a tangent
frame of the surface is positive if, followed by the normal, it is a positive frame of `ℝ³`, and an
outward tangent vector followed by the velocity of the link is a positive frame of the surface.

See more: livingston-survey-knot-concordance p.4
Convention: the link lies in `ℝ³`, the 3-sphere minus a point, and has any number of components, the source's case being a knot; the surface is compact and connected, and closed if there is no component. -/
@[ext]
structure SeifertSurface (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) where
  /-- The surface, as a subset of `ℝ³`. -/
  carrier : Set (EuclideanSpace ℝ (Fin 3))
  /-- The positive unit normal at the points of the surface. -/
  normal : carrier → EuclideanSpace ℝ (Fin 3)
  /-- The surface has the oriented boundary `L`, and the normal is its positive unit normal. -/
  isOrientedSurface : ∃ ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
    Knot.IsSeifertMatrix.IsOrientedSurface L carrier ν ∧ ∀ p : carrier, ν p = normal p

namespace SeifertSurface

variable {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The **image of the Seifert surface** `S` of the link `L` under the diffeomorphism `φ` between
open subsets of `ℝ³`, which is defined on the surface and preserves the orientation there: a Seifert
surface of the image `L'` of the link.  Its positive unit normal at `φ p` is the unit vector in the
direction of the image of the normal at `p` under the inverse transpose of the derivative of `φ`.

Original citation: Lickorish, An Introduction to Knot Theory.
See more: standard notion (Conway, The Levine-Tristram signature, arXiv:1903.04477, Section 2.1; Martelli, An
Introduction to Geometric Topology, arXiv:1610.02592, Definition 11.3.3)
Convention: `φ` is an element of the maximal atlas of `ℝ³`, and `L'` is any link whose components are those of `L` followed by `φ`. -/
def image (S : SeifertSurface L)
    (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    (hS : S.carrier ⊆ φ.source) (hdet : ∀ p ∈ S.carrier, 0 < (fderiv ℝ φ p).det)
    (hL : ∀ i t, L' i t = φ (L i t)) : SeifertSurface L' where
  carrier := φ '' S.carrier
  normal q := NormedSpace.normalize (ContinuousLinearMap.adjoint (fderiv ℝ φ.symm q)
    (S.normal ((φ.homeomorphOfImageSubsetSource hS rfl).symm q)))
  isOrientedSurface := by
    obtain ⟨ν, hν, hνS⟩ := S.isOrientedSurface
    obtain ⟨ν', hν', h⟩ := SeifertImage.exists_isOrientedSurface hφ hL hν hS hdet
    refine ⟨ν', hν', fun q => ?_⟩
    rw [h q q.2, ← hνS]
    rfl

/-- The **image of the Seifert surface** `S` of the link `L` under the ambient isotopy `ψ` of `ℝ³`:
the Seifert surface, of the link to which `ψ` has carried `L` at the time `1`, to which `ψ` has
carried `S` at this time.

Original citation: Lickorish, An Introduction to Knot Theory.
See more: standard notion (Conway, The Levine-Tristram signature, arXiv:1903.04477, Section 2.1; Martelli, An
Introduction to Geometric Topology, arXiv:1610.02592, Definition 11.3.3) -/
def isotope (S : SeifertSurface L) (ψ : AmbientIsotopy (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    SeifertSurface (ψ.movedLink L) :=
  S.image (ψ.stage 1).toHomeomorph.toOpenPartialHomeomorph (SeifertImage.mem_maximalAtlas _)
    (Set.subset_univ _) (fun p _ => SeifertImage.det_stage_pos ψ 1 p) fun _ _ => rfl

end SeifertSurface

end Published3
