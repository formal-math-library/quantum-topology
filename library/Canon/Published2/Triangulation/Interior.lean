/-
The interior of a manifold that is glued from truncated tetrahedra.
-/
import Canon.Lemmas.Links2.Triangulation.RadialStretch
import Mathlib.Topology.LocalAtTarget

/-!
# The interior of a space glued from truncated tetrahedra

An ideal triangulation of a compact 3-manifold cuts it into truncated tetrahedra, and the truncation
triangles make up its boundary. When each of these triangles is shrunk to a point, the truncated
tetrahedra become whole ones, and the manifold becomes a complex `K`. The interior of the manifold
is thus `K` without its ideal vertices, the space glued from ideal tetrahedra.

## Main definitions

* `Published2.Triangulation.collapse G`: the map that shrinks the truncation triangles to the ideal
  vertices.
* `Published2.Triangulation.interiorHomeomorph G`: the homeomorphism from the space glued from ideal
  tetrahedra to the complement of the truncation triangles.
-/

open Set

namespace Published2.Triangulation

variable (G : TruncatedTetrahedralGluing)

/-- The **collapse** of the space glued from truncated tetrahedra onto the complex `K` glued from
the whole ones, which shrinks every truncation triangle to its ideal vertex. In each tetrahedron a
point whose barycentric coordinate at a truncated corner is `s ≥ 1/2` moves on the ray from this
corner until the coordinate is `3 s - 1`, and the other points are fixed.

See more: standard textbooks -/
noncomputable def collapse : C(GluedSpace G, G.toTetrahedralGluing.space) :=
  ⟨stretch G, continuous_stretch G⟩

/-- The **interior** of a space glued from truncated tetrahedra: the homeomorphism from the space
glued from ideal tetrahedra, which is the complex `K` without its ideal vertices, to the complement
of the truncation triangles. It is the inverse of the collapse. For an ideal triangulation of a
compact 3-manifold whose boundary consists of tori, the complement of these tori is thus glued from
ideal tetrahedra.

See more: thurston-gt3m-notes p.59
See more: detcherry-kalfagianni-yang-tv-volume p.9 -/
noncomputable def interiorHomeomorph :
    {x : G.toTetrahedralGluing.space // ¬IsIdealVertex G x} ≃ₜ
      {x : GluedSpace G // x ∉ truncationTriangles G} :=
  have h : (truncationTriangles G)ᶜ = stretch G ⁻¹' {x | ¬IsIdealVertex G x} :=
    Set.ext fun x => not_congr (isIdealVertex_stretch_iff x).symm
  ((Homeomorph.setCongr h).trans
    ((Equiv.ofBijective ({x | ¬IsIdealVertex G x}.restrictPreimage (stretch G))
      ⟨fun x y e => Subtype.ext
          (bijOn_stretch.injOn (h.ge x.2) (h.ge y.2) (congrArg Subtype.val e)),
        fun y => have ⟨x, hx, e⟩ := bijOn_stretch.surjOn y.2; ⟨⟨x, h.le hx⟩, Subtype.ext e⟩⟩
      ).toHomeomorphOfContinuousClosed (continuous_stretch G).restrictPreimage
        (isClosedMap_stretch.restrictPreimage _))).symm

end Published2.Triangulation
