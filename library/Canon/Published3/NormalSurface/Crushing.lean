import Canon.NormalSurface.Gluing
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Logic.Relation

/-!
# Crushing a triangulation along a normal surface

A normal sphere that is not the link of a vertex has a square in some tetrahedron.  When the
triangulation is crushed along it, each tetrahedron with squares is flattened across them: its four
faces are identified in pairs.  What is left is a triangulation by the tetrahedra without squares.

## Main definitions

* `Published3.IsNontrivialNormalSphere g S`: `S` is a normal sphere with a square.
* `Published3.polarization q`: the types of the squares of a normal surface.
* `Published3.uncrushed p`: the tetrahedra that are left when `p` gives the types of the squares.
* `Published3.IsCrushing g p g'`: `g'` arises from `g` by crushing along `p`.
-/

namespace Published3

open Equiv NormalSurface

variable {τ : Type*}

/-- The subset `S` of the space of the triangulation `g` is a **non-trivial normal sphere**: it is a
normal surface and homeomorphic to the 2-sphere, and in some tetrahedron one of its normal discs is
a square. A sphere around a vertex that meets the tetrahedra in triangles only is a trivial one.

See more: schleimer-sphere-recognition-lies p.8
Convention: a square separates the vertex 0 and one of the vertices 1, 2, 3 of its tetrahedron from the other two. -/
def IsNontrivialNormalSphere (g : TetrahedralGluing τ) (S : Set g.space) : Prop :=
  g.IsNormalSurface S ∧ Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    ∃ (t : τ) (k : Fin 3) (D A : Set (stdSimplex ℝ (Fin 4))), IsDiscSeparating {0, k.succ} D ∧
      IsNormalPieces A ∧ Disjoint D A ∧ g.tetrahedronPart t S = D ∪ A

/-- The **polarization** that comes from a normal surface with `q t k` squares of the type `k` in
the tetrahedron `t`: it gives the type of the squares of the surface in each tetrahedron, and `none`
for a tetrahedron without squares.

See more: schleimer-sphere-recognition-lies p.26
Convention: the types of squares are numbered 0, 1, 2 instead of 1, 2, 3, and `none` is the value 0 of the source; squares of two types in one tetrahedron would meet, so no surface has them. -/
def polarization (q : τ → Fin 3 → ℕ) (t : τ) : Option (Fin 3) :=
  (List.finRange 3).find? fun k => q t k ≠ 0

/-- The **tetrahedra that remain** when a triangulation is crushed along the polarization `p`: those
without squares.

See more: schleimer-sphere-recognition-lies p.26 -/
def uncrushed (p : τ → Option (Fin 3)) : Set τ := {t | p t = none}

/-- The pairs in which the faces of a tetrahedron are identified when it is crushed along its
squares of the type `k`: the face opposite a vertex is identified with the face opposite the other
vertex on the same side of the squares. -/
def crushedFace (k : Fin 3) : Perm (Fin 4) :=
  ![swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2] k

/-- A step through a crushed tetrahedron. The data `(f, σ)` stand for a face `f` to which a given
face is identified, with the bijection `σ` of the vertex labels; if `f` is a face of a crushed
tetrahedron, it is identified with another face of this tetrahedron by the rotation about their
common edge, and so with the partner of that face. -/
def CrushStep (g : TetrahedralGluing τ) (p : τ → Option (Fin 3))
    (x y : (τ × Fin 4) × Perm (Fin 4)) : Prop :=
  ∃ k, p x.1.1 = some k ∧ y = (g.partner (x.1.1, crushedFace k x.1.2),
    g.vertexMap (x.1.1, crushedFace k x.1.2) * swap x.1.2 (crushedFace k x.1.2) * x.2)

/-- The triangulation `g'` arises from the triangulation `g` by **crushing** along the polarization
`p`: its tetrahedra are those without squares. A face of such a tetrahedron is glued to the face
that is reached from it through the crushed tetrahedra: from the partner of the face in `g`, as long
as this belongs to a crushed tetrahedron, one goes on to the face that is identified with it in this
tetrahedron, and to the partner of that face. The bijection of the vertex labels is the composition
along the way.

See more: schleimer-sphere-recognition-lies p.25; schleimer-sphere-recognition-lies p.26
Convention: the tetrahedra are crushed all at once and not one after the other; gluings of any family of tetrahedra, which need not be oriented. -/
def IsCrushing (g : TetrahedralGluing τ) (p : τ → Option (Fin 3))
    (g' : TetrahedralGluing (uncrushed p)) : Prop :=
  ∀ (t : uncrushed p) (a : Fin 4), Relation.ReflTransGen (CrushStep g p)
    (g.partner (t, a), g.vertexMap (t, a))
    ((((g'.partner (t, a)).1 : τ), (g'.partner (t, a)).2), g'.vertexMap (t, a))

end Published3
