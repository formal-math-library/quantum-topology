/-
Stellar subdivisions of a gluing of tetrahedra at its tetrahedra and at its faces.
-/
import Canon.Topology.PiecewiseLinear.Pachner

/-!
# Stellar subdivisions of a gluing of tetrahedra

The barycentric subdivision of a triangulated 3-manifold can be made in three steps.  First a new
vertex is put into each tetrahedron, then one into each of the old faces, and at last one on each of
the old edges. After the first two steps there are four and twelve times as many tetrahedra as
before.

## Main definitions

* `Published2.StellarSubdivision.coneSubdivision`: the subdivision at all tetrahedra.
* `Published2.StellarSubdivision.faceSubdivision`: the subdivision at all tetrahedra and all faces.
-/

universe u

namespace Published2.StellarSubdivision

variable {τ : Type u} (g : TetrahedralGluing τ)

/-- The *cone subdivision* of a gluing of tetrahedra: a new vertex is put into each tetrahedron,
which divides it into four.  In other words, a 1-4 move is applied to each tetrahedron.

The new tetrahedron `(t, a)` is the cone from the centre of `t` over the face opposite to the vertex
`a`: the centre has the label `a` in it and the other vertices keep their labels.

See more: rst-traversing-three-manifold p.14
See more: rst-traversing-three-manifold p.13 -/
def coneSubdivision : TetrahedralGluing (τ × Fin 4) where
  partner
    | ((t, a), l) => if l = a then (g.partner (t, a), (g.partner (t, a)).2) else ((t, l), a)
  vertexMap
    | ((t, a), l) => if l = a then g.vertexMap (t, a) else Equiv.swap a l
  partner_partner := by
    rintro ⟨⟨t, a⟩, l⟩
    by_cases h : l = a
    · simp [h, g.partner_partner]
    · simp [h, Ne.symm h]
  partner_ne := by
    rintro ⟨⟨t, a⟩, l⟩ h'
    by_cases h : l = a
    · simp only [h, if_true, Prod.mk.injEq] at h'
      exact g.partner_ne (t, a) h'.1
    · simp only [h, if_false, Prod.mk.injEq] at h'
      exact h h'.2.symm
  vertexMap_self := by
    rintro ⟨⟨t, a⟩, l⟩
    by_cases h : l = a
    · simp [h, g.vertexMap_self (t, a)]
    · simp [h]
  vertexMap_partner := by
    rintro ⟨⟨t, a⟩, l⟩
    by_cases h : l = a
    · simp [h, g.vertexMap_partner]
    · simp [h, Ne.symm h, Equiv.swap_comm]

/-- The *face subdivision* of a gluing of tetrahedra: a new vertex is put into each tetrahedron and
into each face.  The four cones over the faces of a tetrahedron are divided into three by the
stellar moves on these faces, and so the tetrahedron into twelve.

The new tetrahedron `(t, a, b)` with `a ≠ b` has the centre of `t` as the vertex `a` and the centre
of the face opposite to `a` as the vertex `b`; the other two vertices are those of `t`.

See more: rst-traversing-three-manifold p.14
See more: rst-traversing-three-manifold p.13 -/
def faceSubdivision : TetrahedralGluing (τ × {p : Fin 4 × Fin 4 // p.1 ≠ p.2}) where
  partner
    | ((t, ⟨(a, b), h⟩), l) =>
      if hl : l = a then
        (((g.partner (t, a)).1, ⟨(g.vertexMap (t, a) a, g.vertexMap (t, a) b),
          (g.vertexMap (t, a)).injective.ne h⟩), g.vertexMap (t, a) a)
      else if l = b then ((t, ⟨(b, a), h.symm⟩), a) else ((t, ⟨(a, l), Ne.symm hl⟩), b)
  vertexMap
    | ((t, ⟨(a, b), _⟩), l) =>
      if l = a then g.vertexMap (t, a) else if l = b then Equiv.swap a b else Equiv.swap b l
  partner_partner := by
    rintro ⟨⟨t, ⟨⟨a, b⟩, h : a ≠ b⟩⟩, l⟩
    have h₁ : ((g.partner (t, a)).1, g.vertexMap (t, a) a) = g.partner (t, a) :=
      Prod.ext rfl (g.vertexMap_self (t, a))
    by_cases ha : l = a
    · simp [ha, h₁, g.partner_partner, g.vertexMap_partner]
    by_cases hb : l = b
    · simp [hb, h, h.symm]
    · simp [ha, hb, h.symm, Ne.symm hb]
  partner_ne := by
    rintro ⟨⟨t, ⟨⟨a, b⟩, h : a ≠ b⟩⟩, l⟩ h'
    by_cases ha : l = a
    · simp only [ha, dite_true, Prod.mk.injEq] at h'
      exact g.partner_ne (t, a) (Prod.ext h'.1.1 ((g.vertexMap_self (t, a)).symm.trans h'.2))
    by_cases hb : l = b
    · simp [hb, h, h.symm] at h'
    · simp [ha, hb, Ne.symm hb] at h'
  vertexMap_self := by
    rintro ⟨⟨t, ⟨⟨a, b⟩, h : a ≠ b⟩⟩, l⟩
    by_cases ha : l = a
    · simp [ha]
    by_cases hb : l = b
    · simp [hb, h.symm]
    · simp [ha, hb]
  vertexMap_partner := by
    rintro ⟨⟨t, ⟨⟨a, b⟩, h : a ≠ b⟩⟩, l⟩
    have h₁ : ((g.partner (t, a)).1, g.vertexMap (t, a) a) = g.partner (t, a) :=
      Prod.ext rfl (g.vertexMap_self (t, a))
    by_cases ha : l = a
    · simp [ha, h₁, g.vertexMap_partner]
    by_cases hb : l = b
    · simp [hb, h, h.symm, Equiv.swap_comm]
    · simp [ha, hb, h.symm, Ne.symm hb, Equiv.swap_comm]

end Published2.StellarSubdivision
