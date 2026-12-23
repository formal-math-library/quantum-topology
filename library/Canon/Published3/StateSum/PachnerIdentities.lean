/-
Weights for state sums on triangulated 3-manifolds, and the identities of the Pachner moves.
-/
import Canon.Lemmas.TuraevViro.Symmetry
import Canon.Published3.StateSum.Weights

/-!
# The identities of the Pachner moves

A state sum on a triangulated 3-manifold is a sum over the colourings of the edges.  Each colouring
contributes the product of the weights of the edges, the triangles and the tetrahedra, and every
vertex gives a factor `κ`.  The sum does not change under the two Pachner moves if the weights
satisfy one identity for each move.

## Main definitions

* `Published3.StateSumWeights.kauffmanLins A r c`: the weights of the Turaev–Viro state sum of the
  level `r`.
* `Published3.StateSumWeights.IsOneFour W κ`: the identity of the move that puts a new vertex into
  a tetrahedron.
* `Published3.StateSumWeights.IsMoveInvariant W κ`: the identities of both moves.
-/

namespace Published3

namespace StateSumWeights

/-- The weights of the **Turaev–Viro state sum** of the level `r`, in the form of Kauffman and Lins,
for colours `i` that stand for the natural numbers `c i`.  An edge has the weight
`(-1)^(c i) [c i + 1]`, a triangle with admissible colours the inverse of their trihedral
coefficient, a triangle with other colours the weight `0`, and a tetrahedron has its tetrahedral
coefficient.

See more: detcherry-kalfagianni-yang-tv-volume p.9
See more: detcherry-kalfagianni-yang-tv-volume p.10
Convention: the quantum integers are taken at `q = A ^ 2`; the sums over admissible colourings of the source become sums over all colourings, as the others have the weight `0`. -/
def kauffmanLins {K J : Type*} [Field K] (A : Kˣ) (r : ℕ) (c : J → ℕ) : StateSumWeights K J where
  edge i := (-1) ^ c i * QuantumGroup.qInt (A ^ 2) (c i + 1)
  triangle i j k :=
    if TuraevViro.Admissible r (c i) (c j) (c k) then (TuraevViro.theta A (c i) (c j) (c k))⁻¹
    else 0
  tetrahedron i j k l m n := TuraevViro.tet A (c i) (c j) (c k) (c l) (c m) (c n)
  triangle_swap i j k := by
    rw [TuraevViro.theta_congr A (Multiset.cons_swap (c j) (c i) {c k})]
    exact if_congr ⟨fun h => h.swap_right.rotate.rotate, fun h => h.swap_right.rotate.rotate⟩ rfl
      rfl
  triangle_swap' i j k := by
    rw [TuraevViro.theta_congr A (congrArg (c i ::ₘ ·) (Multiset.pair_comm (c k) (c j)))]
    exact if_congr ⟨fun h => h.swap_right, fun h => h.swap_right⟩ rfl rfl
  tetrahedron_swap _ _ _ _ _ _ := TuraevViro.tet_swap_columns ..
  tetrahedron_swap' _ _ _ _ _ _ := by
    rw [← TuraevViro.tet_cycle_columns, TuraevViro.tet_swap_columns, TuraevViro.tet_cycle_columns]
  tetrahedron_flip _ _ _ _ _ _ := by
    rw [← TuraevViro.tet_cycle_columns, TuraevViro.tet_swap_rows, TuraevViro.tet_cycle_columns]

variable {K J : Type*} [CommRing K]

/-- The identity of the **1–4 Pachner move** for the weights `W`, with the factor `κ` for a vertex.
The move replaces a tetrahedron by the four tetrahedra that join its faces to a new vertex inside.
The identity says that, when the faces of the old tetrahedron do not have the weight zero, its own
weight is `κ` times the sum over the colours `a`, `b`, `c`, `d` of the four new edges of the product
of the weights of these edges, of the six new triangles and of the four new tetrahedra.

See more: standard textbooks -/
def IsOneFour [Fintype J] (W : StateSumWeights K J) (κ : K) : Prop :=
  ∀ i j k l m n, W.triangle i j k ≠ 0 → W.triangle i m n ≠ 0 → W.triangle j l n ≠ 0 →
    W.triangle k l m ≠ 0 →
    W.tetrahedron i j k l m n =
      κ * ∑ a, ∑ b, ∑ c, ∑ d, W.edge a * W.edge b * W.edge c * W.edge d *
        (W.triangle i a b * W.triangle j a c * W.triangle k b c *
          W.triangle l c d * W.triangle m b d * W.triangle n a d) *
        (W.tetrahedron i j k c b a * W.tetrahedron i n m d b a *
          W.tetrahedron j n l d c a * W.tetrahedron k m l d c b)

/-- The weights `W`, with the factor `κ` for a vertex, are **invariant under the Pachner moves**:
the identities of the two moves hold.  By these conditions of Turaev and Viro the state sum of a
triangulated closed 3-manifold depends on the manifold alone.

See more: standard textbooks -/
structure IsMoveInvariant [Fintype J] (W : StateSumWeights K J) (κ : K) : Prop where
  /-- The **Biedenharn–Elliott identity** of the 2–3 Pachner move.  The move replaces two tetrahedra
  with a common face by three tetrahedra around a new edge, which joins the vertices opposite to
  the face.  The common face has the colours `i`, `j`, `k`, the new edge has the colour `s`, and the
  six triangles on the boundary do not have the weight zero. -/
  isTwoThree (i j k l m n l' m' n' : J) :
    W.triangle i m n ≠ 0 → W.triangle j l n ≠ 0 → W.triangle k l m ≠ 0 →
    W.triangle i m' n' ≠ 0 → W.triangle j l' n' ≠ 0 → W.triangle k l' m' ≠ 0 →
    W.triangle i j k * (W.tetrahedron i j k l m n * W.tetrahedron i j k l' m' n') =
      ∑ s, W.edge s * (W.triangle l l' s * W.triangle m m' s * W.triangle n n' s) *
        (W.tetrahedron i n m s m' n' * W.tetrahedron j n l s l' n' * W.tetrahedron k m l s l' m')
  /-- The identity of the 1–4 Pachner move. -/
  isOneFour : W.IsOneFour κ

end StateSumWeights

end Published3
