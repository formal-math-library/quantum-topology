import Canon.Virtual.GaussDiagramOf

/-!
# Link diagrams that fill their surface

The projection of a link in a thickened surface `S × [0, 1]` is a link diagram on `S`.  The diagram
fills the surface when it cuts it into open discs.  The surface is then determined by the Gauss
diagram: it is made of a disc for each crossing, a band for each edge of the diagram and a disc for
each boundary circle of the union of these.  This surface is the Carter surface of the Gauss
diagram, and the link in its thickening is the canonical realization of the virtual link.

## Main definitions

* `Published3.SurfaceLink.shadow`: the union of the projected curves.
* `Published3.SurfaceLink.IsCellular`: the diagram is cellularly embedded.
* `Published3.SurfaceLink.IsCarterRealization`: the link in the thickened Carter surface of a Gauss
  diagram.
-/

namespace Published3.SurfaceLink

/-- The shadow of a link in a thickened surface: the set of the points of the surface over which
there is a point of the link. -/
def shadow (P : Virtual.SurfaceLink) : Set P.S :=
  {x | ∃ i t, P.proj i t = x}

/-- The diagram of a link on its surface is cellularly embedded: every connected component of the
complement of the projected curves is an open `2`-cell, that is, homeomorphic to the plane.

See more: standard textbooks
Convention: the diagram is the projection of a link in the thickened surface, which need not be regular; on the surface without points the condition is empty. -/
def IsCellular (P : Virtual.SurfaceLink) : Prop :=
  ∀ x ∈ (shadow P)ᶜ,
    Nonempty (connectedComponentIn (shadow P)ᶜ x ≃ₜ EuclideanSpace ℝ (Fin 2))

/-- The link `P` in a thickened surface is the canonical realization of the Gauss diagram `G`, the
link in the thickened Carter surface of `G`: the projection of `P` to the surface is regular with
Gauss diagram `G`, and it is cellularly embedded.

The Carter surface is the closed oriented surface obtained from a disc for each arrow of `G` and a
band for each arc between neighbouring arrow ends by gluing a disc to each boundary circle; a
circle of `G` without arrow ends contributes a sphere with its equator.  Both surfaces contain a
neighbourhood of the diagram that `G` determines, and a disc for each of its boundary circles, so
they agree up to a homeomorphism that keeps the diagrams.

See more: standard textbooks
Convention: the surface is characterised by its properties instead of being glued from discs and bands. -/
def IsCarterRealization (P : Virtual.SurfaceLink) (G : GaussDiagramB P.n) : Prop :=
  P.HasGaussDiagram G ∧ IsCellular P

end Published3.SurfaceLink
