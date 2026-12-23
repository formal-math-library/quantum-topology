/-
Gluing triangulated punctured surfaces along boundary edges.
-/
import Canon.Surface.IdealTriangulation

/-!
# Gluing ideal triangulations along boundary edges

Two punctured surfaces with ideal triangulations can be glued along a boundary edge of each, and
a punctured surface with an ideal triangulation can be glued to itself along two distinct boundary
edges.  In both cases the triangulations fit together to an ideal triangulation of the glued
surface, in which the two glued edges have become one interior edge.  These are the two operations
under which the quantum trace of Bonahon and Wong is a state sum.

## Main definitions

* `Surface.IdealTriangulation.Gluing T₁ T₂ T`: the data exhibiting `(S, T)` as `(S₁, T₁)` and
  `(S₂, T₂)` glued along one boundary edge of each.
* `Surface.IdealTriangulation.SelfGluing T₁ T`: the data exhibiting `(S, T)` as `(S₁, T₁)` with
  two distinct boundary edges glued to each other.
-/

universe u v w

namespace Surface

namespace IdealTriangulation

section Gluing

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S]
  {F₁ F₂ F : Type v} {E₁ E₂ E : Type w}

/-- A *gluing* of two triangulated surfaces `(S₁, T₁)` and `(S₂, T₂)` into a triangulated surface
`(S, T)` along a boundary edge `edge₁` of `T₁` and a boundary edge `edge₂` of `T₂`.

The faces of `T` are the faces of `T₁` together with the faces of `T₂` (`faceMap₁`, `faceMap₂`),
and every face keeps the labels of its three sides (`edgeMap₁`, `edgeMap₂`).  The edges of `T₁`
stay distinct in `T`, and so do those of `T₂`; an edge of `T₁` and an edge of `T₂` become the
same edge of `T` exactly when they are `edge₁` and `edge₂`.  The maps `map₁ : S₁ → S` and
`map₂ : S₂ → S` carry each face of `S₁` and of `S₂` onto the corresponding face of `S`, a point
going to the point with the same barycentric coordinates.

Convention: this is the source's gluing of two separate surfaces; its self-gluing case, two boundary edges of one surface, is `Surface.IdealTriangulation.SelfGluing`, of which this is the case of a disjoint union; surfaces are topological spaces, and glued sides have opposite directions, so orientations match.

See more: bonahon-wong-quantum-traces p.13 ; bonahon-wong-representations-I p.15 -/
structure Gluing (T₁ : IdealTriangulation S₁ F₁ E₁) (T₂ : IdealTriangulation S₂ F₂ E₂)
    (T : IdealTriangulation S F E) where
  /-- The boundary edge of `T₁` along which the surfaces are glued. -/
  edge₁ : E₁
  /-- The boundary edge of `T₂` along which the surfaces are glued. -/
  edge₂ : E₂
  /-- The face of `T` that a face of `T₁` becomes. -/
  faceMap₁ (f : F₁) : F
  /-- The face of `T` that a face of `T₂` becomes. -/
  faceMap₂ (f : F₂) : F
  /-- The edge of `T` that an edge of `T₁` becomes. -/
  edgeMap₁ (a : E₁) : E
  /-- The edge of `T` that an edge of `T₂` becomes. -/
  edgeMap₂ (b : E₂) : E
  /-- The inclusion of the first surface in the glued surface. -/
  map₁ (x : S₁) : S
  /-- The inclusion of the second surface in the glued surface. -/
  map₂ (x : S₂) : S
  /-- Every face of `T` is a face of exactly one of `T₁`, `T₂`, in exactly one way. -/
  faceMap_bijective : Function.Bijective (Sum.elim faceMap₁ faceMap₂)
  /-- A face of `T₁` keeps the labels of its sides. -/
  side_faceMap₁ : ∀ f k, T.side (faceMap₁ f) k = edgeMap₁ (T₁.side f k)
  /-- A face of `T₂` keeps the labels of its sides. -/
  side_faceMap₂ : ∀ f k, T.side (faceMap₂ f) k = edgeMap₂ (T₂.side f k)
  /-- Distinct edges of `T₁` stay distinct. -/
  edgeMap₁_injective : Function.Injective edgeMap₁
  /-- Distinct edges of `T₂` stay distinct. -/
  edgeMap₂_injective : Function.Injective edgeMap₂
  /-- Only the two glued edges are identified. -/
  edgeMap_eq_iff : ∀ a b, edgeMap₁ a = edgeMap₂ b ↔ a = edge₁ ∧ b = edge₂
  /-- The glued edge of `T₁` is a boundary edge. -/
  isBoundaryEdge₁ : T₁.IsBoundaryEdge edge₁
  /-- The glued edge of `T₂` is a boundary edge. -/
  isBoundaryEdge₂ : T₂.IsBoundaryEdge edge₂
  /-- The first inclusion carries faces to faces, keeping barycentric coordinates. -/
  map₁_faceMap : ∀ f x, map₁ (T₁.faceMap f x) = T.faceMap (faceMap₁ f) x
  /-- The second inclusion carries faces to faces, keeping barycentric coordinates. -/
  map₂_faceMap : ∀ f x, map₂ (T₂.faceMap f x) = T.faceMap (faceMap₂ f) x

end Gluing

section SelfGluing

variable {S₁ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S]
  {F₁ F : Type v} {E₁ E : Type w}

/-- A *self-gluing* of a triangulated surface `(S₁, T₁)` into a triangulated surface `(S, T)`:
two distinct boundary edges `edge₁` and `edge₂` of `T₁` are glued to each other.

The faces of `T` are the faces of `T₁` (`faceMap`), and every face keeps the labels of its three
sides (`edgeMap`).  Two different edges of `T₁` become the same edge of `T` exactly when they are
`edge₁` and `edge₂`.  The map `map : S₁ → S` carries each face of `S₁` onto the corresponding
face of `S`, a point going to the point with the same barycentric coordinates.

Convention: the surface need not be connected, so the source's gluing of two separate surfaces is the case of a disjoint union, given on its own as `Surface.IdealTriangulation.Gluing`; surfaces are topological spaces, and glued sides have opposite directions, so `S` inherits the orientation of `S₁`.

See more: bonahon-wong-quantum-traces p.13 ; bonahon-wong-representations-I p.15 -/
structure SelfGluing (T₁ : IdealTriangulation S₁ F₁ E₁) (T : IdealTriangulation S F E) where
  /-- The first of the two boundary edges of `T₁` that are glued to each other. -/
  edge₁ : E₁
  /-- The second of the two boundary edges of `T₁` that are glued to each other. -/
  edge₂ : E₁
  /-- The face of `T` that a face of `T₁` becomes. -/
  faceMap (f : F₁) : F
  /-- The edge of `T` that an edge of `T₁` becomes. -/
  edgeMap (a : E₁) : E
  /-- The quotient map from the surface to the glued surface. -/
  map (x : S₁) : S
  /-- The two glued edges are different. -/
  edge_ne : edge₁ ≠ edge₂
  /-- Every face of `T` is a face of `T₁`, in exactly one way. -/
  faceMap_bijective : Function.Bijective faceMap
  /-- A face keeps the labels of its sides. -/
  side_faceMap : ∀ f k, T.side (faceMap f) k = edgeMap (T₁.side f k)
  /-- Only the two glued edges are identified. -/
  edgeMap_eq_iff : ∀ a b, edgeMap a = edgeMap b ↔
    a = b ∨ (a = edge₁ ∧ b = edge₂) ∨ (a = edge₂ ∧ b = edge₁)
  /-- The first glued edge is a boundary edge. -/
  isBoundaryEdge₁ : T₁.IsBoundaryEdge edge₁
  /-- The second glued edge is a boundary edge. -/
  isBoundaryEdge₂ : T₁.IsBoundaryEdge edge₂
  /-- The quotient map carries faces to faces, keeping barycentric coordinates. -/
  map_faceMap : ∀ f x, map (T₁.faceMap f x) = T.faceMap (faceMap f) x

end SelfGluing

end IdealTriangulation

end Surface
