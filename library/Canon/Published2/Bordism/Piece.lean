/-
Bordisms that are pieces of a given manifold.
-/
import Canon.Bordism.Unoriented.Basic

/-!
# Pieces of a manifold

Cutting a manifold `M` along closed hypersurfaces, for instance along regular levels of a Morse
function, gives pieces: compact parts of `M` of the same dimension with a smooth boundary.  If the
boundary of a piece is divided into an incoming part `A` and an outgoing part `B`, the piece is a
bordism from `A` to `B` inside `M`.

## Main definition

* `Published2.Bordism.Piece I M A B`: the pieces of `M` from `A` to `B`.
-/

namespace Published2.Bordism

open scoped Manifold ContDiff

/-- A **piece** of the smooth manifold `M` from the closed manifold `A` to `B`: a bordism from `A`
to `B`, with collars of its two ends, and a smooth embedding `incl` of it in `M`, of codimension
zero.  So the map `incl` is injective and smooth, and its differential at every point is an
isomorphism of tangent spaces.  The image is a compact part of `M` with smooth boundary, which
contains the collars.

Original citation: Milnor, Lectures on the h-cobordism theorem.
See more: standard notion (a cobordism as in Freed, Bordism: Old and New, Definition 1.19, that is a
submanifold of codimension zero of a given manifold)
Convention: the manifold may have a boundary, which the two ends may touch; the piece is an abstract bordism with an embedding, whose range is its set of points; `M` is meant to be Hausdorff, as manifolds are, for in another `M` the map `incl` is an injective immersion but need not be an embedding. -/
structure Piece {m : ℕ} {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (A B : Unoriented.BordismB.ClosedManifold m) extends
    Unoriented.BordismB A B where
  /-- The embedding of the bordism in the manifold. -/
  incl : carrier → M
  contMDiff_incl : ContMDiff (𝓡∂ (m + 1)) I ∞ incl
  injective_incl : Function.Injective incl
  bijective_mfderiv_incl : ∀ x, Function.Bijective (mfderiv (𝓡∂ (m + 1)) I incl x)

end Published2.Bordism
