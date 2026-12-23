import Canon.Other.Proofs.Manifold.Surface.IdealTriangulation

/-!
# Cutting and gluing of marked surfaces

A cutting of a surface is not constructed: it is the relation between a surface and finitely many
pieces that map onto it, doubling finitely many interior ideal arcs and nothing else. Read the
other way it glues boundary edges of the pieces in pairs.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon

/-- The punctured bordered surface `S` is obtained from finitely many pieces by gluing pairs of
their boundary edges; equivalently, cutting `S` along finitely many disjoint interior ideal arcs
gives the pieces. The projections are smooth orientation preserving immersions of the punctured
surfaces, together form a quotient map, are injective away from the cut, and over each point of a
cut arc have exactly two points, both on the boundary.



-/
structure SurfaceGluing (S : MarkedSurface) where
  /-- The number of pieces. -/
  numPieces : ℕ
  /-- The pieces. -/
  piece : Fin numPieces → MarkedSurface
  /-- The number of arcs along which `S` is cut. -/
  numCuts : ℕ
  /-- The arcs along which `S` is cut. -/
  cutArc : Fin numCuts → IdealArc S
  cutArc_isInterior : ∀ c, (cutArc c).IsInterior
  cutArc_disjoint : Pairwise fun c d => Disjoint (cutArc c).inner (cutArc d).inner
  /-- The projections of the pieces to the surface. -/
  proj : ∀ k, (piece k).punctured → S.punctured
  proj_contMDiff : ∀ k, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (proj k)
  proj_orientation : ∀ k,
    IsOrientationPreserving (piece k).puncturedOrientation S.puncturedOrientation (proj k)
  isQuotientMap : Topology.IsQuotientMap
    fun z : (Σ k, (piece k).punctured) => proj z.1 z.2
  injective_off_cut : ∀ x y : (Σ k, (piece k).punctured), proj x.1 x.2 = proj y.1 y.2 →
    (∀ c, (proj x.1 x.2 : S.carrier) ∉ (cutArc c).inner) → x = y
  fibre_cut : ∀ y : S.punctured, (∃ c, (y : S.carrier) ∈ (cutArc c).inner) →
    {x : (Σ k, (piece k).punctured) | proj x.1 x.2 = y}.ncard = 2 ∧
      ∀ x : (Σ k, (piece k).punctured), proj x.1 x.2 = y →
        (x.2 : (piece x.1).carrier) ∈ (piece x.1).boundary

namespace SurfaceGluing

variable {S : MarkedSurface}

/-- The image in `S` of a subset of a piece, marked points left out. -/
def projImage (G : SurfaceGluing S) (k : Fin G.numPieces) (A : Set (G.piece k).carrier) :
    Set S.carrier :=
  (fun x => (G.proj k x : S.carrier)) '' {x | (x : (G.piece k).carrier) ∈ A}

/-- Triangulations of the pieces assemble to a triangulation of the glued surface along the edge
map `π`: each edge of a piece goes onto the edge that `π` names, every edge of the surface is hit,
and every cut arc is an edge.

-/
def IsCompatible (G : SurfaceGluing S) (T : IdealTriangulation S)
    (Tp : ∀ k, IdealTriangulation (G.piece k))
    (π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges) : Prop :=
  (∀ k e, G.projImage k ((Tp k).edge e).inner = (T.edge (π k e)).inner) ∧
    (∀ i, ∃ k e, π k e = i) ∧
    ∀ c, ∃ i, (G.cutArc c).inner = (T.edge i).inner

end SurfaceGluing

end Canon
