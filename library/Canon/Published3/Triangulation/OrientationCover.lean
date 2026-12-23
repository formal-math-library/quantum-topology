/-
The orientation double cover of a triangulated 3-manifold.
-/
import Canon.Topology.PiecewiseLinear.Pachner

/-!
# The orientation double cover of a triangulation

The points of the orientation double cover of a manifold are the points of the manifold with a local
orientation.  For a space glued from tetrahedra it is glued from oriented tetrahedra, two copies of
each, and so it is triangulated as well.

## Main definitions

* `Published3.orientationCover g`: the orientation double cover of the gluing `g`.
* `Published3.orientationCoverMap g`: its projection onto the space of `g`.
-/

namespace Published3

variable {τ : Type*} (g : TetrahedralGluing τ)

/-- The **orientation double cover** of a space glued from tetrahedra, as a gluing.  It consists of
the oriented tetrahedra `(t, s)`, the sign `s` being `1` for the orientation of `t` by the order
`0, 1, 2, 3` of its corners and `-1` for the other one.  Two oriented tetrahedra are glued where the
tetrahedra are, by the same maps, if their orientations fit together: if the map of the faces
reverses the orientations which they get from the two tetrahedra.

See more: standard textbooks
Convention: for any gluing; its space is a double covering where the glued space is a manifold, and may branch at other edges and vertices. -/
def orientationCover : TetrahedralGluing (τ × ℤˣ) where
  partner f := (((g.partner (f.1.1, f.2)).1, -Equiv.Perm.sign (g.vertexMap (f.1.1, f.2)) * f.1.2),
    (g.partner (f.1.1, f.2)).2)
  vertexMap f := g.vertexMap (f.1.1, f.2)
  partner_partner f := by
    simp only [Prod.mk.eta, g.partner_partner, g.vertexMap_partner, Equiv.Perm.sign_inv]
    rw [← mul_assoc, neg_mul_neg, Int.units_mul_self, one_mul]
  partner_ne f h := g.partner_ne (f.1.1, f.2)
    (Prod.ext (congrArg (fun x => x.1.1) h) (congrArg (fun x => x.2) h))
  vertexMap_self f := g.vertexMap_self _
  vertexMap_partner f := g.vertexMap_partner _

/-- The projection of the orientation double cover of a glued space onto that space: it forgets the
orientations.

See more: standard textbooks -/
def orientationCoverMap : (orientationCover g).space → g.space :=
  Quot.map (fun p => ⟨p.1.1, p.2⟩) fun _ _ ⟨a, ha, hq, hc⟩ => ⟨a, ha, congrArg Prod.fst hq, hc⟩

end Published3
