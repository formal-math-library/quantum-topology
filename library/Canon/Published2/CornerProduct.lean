import Canon.Lemmas.Links2.CornerPoint

/-!
# The product structure of glued tetrahedra

A tetrahedron is swept out from its four vertices: the triangle that cuts off a vertex moves away
from it and grows, until it meets the triangles at the other vertices in the dual spine.  So the
tetrahedron is the product of its corners with an interval, with identifications at one end.  When
tetrahedra are glued along their faces, the corners are glued along their sides to a surface.  So
the glued space is the product of this surface with an interval, with identifications at one end.

* `Published2.CornerProduct.productMap`: the map from the product with the identifications to the
  glued space.
-/

namespace Published2.CornerProduct

variable {τ : Type*} (g : TetrahedralGluing τ)

/-- The corners of the tetrahedra: a point is a tetrahedron with one of its vertices and a point of
the corner there. -/
abbrev Corners (τ : Type*) : Type _ := Σ v : τ × Fin 4, Face v.2

/-- The gluing of the corners along their sides by the face pairings. -/
def SideGlued (c d : Corners τ) : Prop :=
  ∃ j, j ≠ c.1.2 ∧ c.2.1 j = 0 ∧ (g.partner (c.1.1, j)).1 = d.1.1 ∧
    g.vertexMap (c.1.1, j) c.1.2 = d.1.2 ∧ ∀ i, d.2.1 (g.vertexMap (c.1.1, j) i) = c.2.1 i

/-- The surface made of the corners. -/
abbrev Surface : Type _ := Quot (SideGlued g)

/-- The identifications of the product of the surface with the unit interval, all at the height `1`:
a point of the corner `a` at which the coordinate `b` is the largest one is identified with the
point of the corner `b` of the same tetrahedron whose coordinates are the same with `a` and `b`
exchanged. -/
def Identified (p q : Surface g × unitInterval) : Prop :=
  p.2 = 1 ∧ q.2 = 1 ∧ ∃ c d : Corners τ, Quot.mk _ c = p.1 ∧ Quot.mk _ d = q.1 ∧ c.1.1 = d.1.1 ∧
    c.1.2 ≠ d.1.2 ∧ (∀ i, c.2.1 i ≤ c.2.1 d.1.2) ∧ ∀ i, d.2.1 i = c.2.1 (Equiv.swap c.1.2 d.1.2 i)

/-- The product of the surface with the unit interval, with the identifications. -/
abbrev Product : Type _ := Quot (Identified g)

/-- The **product structure** of glued tetrahedra: the map from the product of a surface with an
interval, with identifications at one end, to the glued space.  The surface is made of the corners
of the tetrahedra.  The map carries a point of a corner and a height to the point of the tetrahedron
at this height over it; it is a homeomorphism off the vertices, which are the points of height `0`.

See more: thurston-gt3m-notes p.85
See more: thurston-gt3m-notes p.86
See more: thurston-gt3m-notes p.85
See more: thurston-gt3m-notes p.86
Convention: any gluing of tetrahedra; the vertices, which the sources remove, are the points of height `0`. -/
noncomputable def productMap : Product g → g.space :=
  Quot.lift (fun p => Quot.lift (fun c => Quot.mk g.Glued ⟨c.1.1, cornerPoint c.1.2 c.2 p.2⟩)
    (fun _ _ ⟨_, h, h0, h1, h2, h3⟩ => Quot.sound (glued_cornerPoint h h0 h1 h2 h3 p.2)) p.1) <| by
  rintro ⟨-, -⟩ ⟨-, -⟩ ⟨rfl, rfl, ⟨⟨t, a⟩, y⟩, ⟨⟨-, b⟩, z⟩, rfl, rfl, rfl, h⟩
  exact congrArg (fun x => Quot.mk g.Glued ⟨t, x⟩) ((cornerPoint_one_eq_iff h.1).2 h.2)

end Published2.CornerProduct
