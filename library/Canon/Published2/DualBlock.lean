import Canon.DefectTQFT.Orbifold.DualStratification
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.Centroid

/-!
# Dual blocks

The barycentric subdivision of a simplicial complex has a simplex for each chain of faces, spanned
by the barycentres of these faces. Each face has a dual block in it: the union of the simplices
spanned by the chains that start with this face.

## Main definitions

* `Published2.DualBlock.spannedBy K S`: the part of the barycentric subdivision that the barycentres
  of the faces in `S` generate.
* `Published2.DualBlock.block K s`, `Published2.DualBlock.blockBoundary K s`: the block dual to `s`
  and its boundary.
-/

noncomputable section

namespace Published2.DualBlock

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (K : Geometry.SimplicialComplex ℝ E)

/-- The part of the barycentric subdivision of `K` that the barycentres of the faces in `S`
generate: the union of its simplices all of whose corners are such barycentres. The corners of a
simplex are the barycentres of a chain of faces `σ₀ ⊂ … ⊂ σₙ` of `K`. For the faces of codimension
at most `m` this is the dual `m`-skeleton.

See more: izmestiev-joswig-branched-coverings-triangulations p.14 -/
def spannedBy (S : Set (Finset E)) : Set E :=
  ⋃ c ∈ {c ∈ (DefectTQFT.barycentricSubdivision K.toPreAbstractSimplicialComplex).faces |
    ∀ s ∈ c, s ∈ S}, convexHull ℝ ((fun s => s.centroid ℝ id) '' (c : Set (Finset E)))

/-- The block dual to the face `s` of `K`: the union of the simplices of the barycentric subdivision
that belong to chains of faces whose first face is `s`. Their faces belong to chains of faces that
contain `s`.

See more: izmestiev-joswig-branched-coverings-triangulations p.31 -/
def block (s : Finset E) : Set E :=
  spannedBy K {t | s ⊆ t}

/-- The boundary of the block dual to `s`: the union of the simplices that belong to chains of faces
that contain `s` and are different from `s`.

See more: izmestiev-joswig-branched-coverings-triangulations p.31
Convention: the source prints the inclusion in this formula the other way round; as its statements that follow show, the faces of the chain contain `s`. -/
def blockBoundary (s : Finset E) : Set E :=
  spannedBy K {t | s ⊂ t}

end Published2.DualBlock
