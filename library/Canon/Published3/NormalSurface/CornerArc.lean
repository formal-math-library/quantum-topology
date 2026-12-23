/-
Normal arcs in a face of a tetrahedron.
-/
import Canon.Published2.NormalArc

/-!
# Normal arcs in a face of a tetrahedron

A normal surface meets each face of a tetrahedron in disjoint normal arcs, of three types: each arc
cuts off one corner of the face. The arcs at a corner are numbered outwards from it.

## Main definitions

* `IsCornerArc`: the normal arcs of the type that cuts off a given corner of a face.
* `IsArcLayout`: the arcs of a normal curve in a face.
-/

namespace Published3

/-- The set `E` is a **normal arc** in the face of the tetrahedron opposite the vertex `a`, and of
the type that cuts off the corner `b` of this face.

The vertices of the standard triangle go in their order to the corners of the face, and `E` is the
image of a normal arc `A` of this triangle. The ends of such an arc are inside two different edges.
It cuts off `b` when these are the two edges which meet in `b`; so it has no point on the edge
opposite `b`, where the barycentric coordinate of `b` vanishes.

See more: lackenby-algorithms-3-manifold-theory p.11
See more: lackenby-algorithms-3-manifold-theory p.13 -/
def IsCornerArc (a b : Fin 4) (E : Set (stdSimplex ℝ (Fin 4))) : Prop :=
  (∃ A, Published2.NormalArc.IsNormalArc A ∧ stdSimplex.map a.succAbove '' A = E) ∧
    ∀ x ∈ E, x b ≠ 0

/-- The sets `E b k` are the arcs of a normal curve in the face of the tetrahedron opposite the
vertex `a`: pairwise disjoint normal arcs, `n b` of them at each corner `b` of the face, and those
at `b` are numbered outwards from `b` along both edges.

See more: standard textbooks
Convention: the corners of the face are the `b ≠ a`, and the arcs at `b` have the numbers `k < n b`; the values of `n` and `E` at `a` are not used. -/
structure IsArcLayout (a : Fin 4) (n : Fin 4 → ℕ)
    (E : (b : Fin 4) → Fin (n b) → Set (stdSimplex ℝ (Fin 4))) : Prop where
  /-- The set `E b k` is an arc that cuts off the corner `b`. -/
  isCornerArc : ∀ b, b ≠ a → ∀ k, IsCornerArc a b (E b k)
  /-- Two different arcs do not meet. -/
  disjoint : ∀ p q : Σ b, Fin (n b), p.1 ≠ a → q.1 ≠ a → p ≠ q → Disjoint (E p.1 p.2) (E q.1 q.2)
  /-- On each edge of the face at `b`, the one that lies opposite `c`, the arcs come in order: the
  first is the nearest to `b`. -/
  outward : ∀ b c, b ≠ a → c ≠ a → b ≠ c → ∀ k l, k < l → ∀ x ∈ E b k, ∀ y ∈ E b l,
    (x : Fin 4 → ℝ) c = 0 → (y : Fin 4 → ℝ) c = 0 → (y : Fin 4 → ℝ) b < (x : Fin 4 → ℝ) b

end Published3
