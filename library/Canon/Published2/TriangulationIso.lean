/-
Isomorphisms of triangulations with distinguished edges.
-/
import Canon.RelativeModular.Spherical.HTriangulation

/-!
# Combinatorial isomorphisms of triangulated spaces

A homeomorphism of triangulated 3-manifolds is a combinatorial isomorphism if it maps tetrahedra
affinely onto tetrahedra.  When edges are distinguished in both triangulations, such as the edges
that form a link, it also has to respect them.

## Main definition

* `Published2.IsTriangulationIso f T H T' H'`: the homeomorphism `f` is an isomorphism of the
  triangulation `T` with the edges `H` onto `T'` with the edges `H'`.
-/

namespace Published2

open TuraevViro

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- The homeomorphism `f` of `M` onto `N` is a **combinatorial isomorphism** of the triangulation
`T` of `M` onto the triangulation `T'` of `N` that takes the set `H` of edges to the set `H'`: it
maps each tetrahedron `t` affinely onto a tetrahedron `e t`, the vertex `a` of `t` going to the
vertex `π t a`, and an edge lies in `H` exactly if its image lies in `H'`.  Ideal vertices go to
ideal vertices.

See more: coward-lackenby-upper-bound p.5
Convention: the source has no distinguished edges, the case `H = ∅`, `H' = ∅`; a map is affine if it keeps the barycentric coordinates. -/
def IsTriangulationIso (f : M ≃ₜ N) (T : GluedTetrahedra M) (H : Set T.Edge)
    (T' : GluedTetrahedra N) (H' : Set T'.Edge) : Prop :=
  ∃ (e : T.Tet ≃ T'.Tet) (π : T.Tet → Equiv.Perm (Fin 4)),
    (∀ t a, T'.ideal (e t) (π t a) ↔ T.ideal t a) ∧
      (∀ t (p : TuraevViro.truncatedTetrahedron (T.ideal t))
        (p' : TuraevViro.truncatedTetrahedron (T'.ideal (e t))),
        (∀ a, (p' : Fin 4 → ℝ) (π t a) = (p : Fin 4 → ℝ) a) →
          f (T.tetrahedronMap t p) = T'.tetrahedronMap (e t) p') ∧
        ∀ t (s s' : TetEdge), s'.1 = s.1.image (π t) → (T'.edge (e t) s' ∈ H' ↔ T.edge t s ∈ H)

end Published2
