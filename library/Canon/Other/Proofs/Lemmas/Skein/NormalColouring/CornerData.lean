import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.Adjacency
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.CornerCoordinates
import Canon.Other.Proofs.Lemmas.Skein.SeedCompatibility

/-!
# Corner data of a triangle gluing

A corner datum is an integer at each corner, with equal sums along the two sides glued to one
edge; edges on the boundary are allowed. Corner data correspond to balanced exponents: the
exponent of an edge is the sum of the two corners along a side.

## Main results

* `Canon.TriangleGluing.corner_edgeSum`: a corner datum is recovered from its exponents.
* `Canon.TriangleGluing.isCornerData_corner`: the corner coordinates of balanced exponents are a
  corner datum.
-/

noncomputable section

namespace Canon.TriangleGluing

variable {E F : Type*} (G : TriangleGluing E F)

/-- An integer at each corner with equal sums along the sides glued to one edge. -/
def IsCornerData (t : F × Fin 3 → ℤ) : Prop :=
  ∀ h h' : F × Fin 3, G.side h.1 h.2 = G.side h'.1 h'.2 →
    t h + t (prevSide h) = t h' + t (prevSide h')

/-- Corner data are closed under addition. -/
theorem IsCornerData.add {G : TriangleGluing E F} {t t' : F × Fin 3 → ℤ} (ht : G.IsCornerData t)
    (ht' : G.IsCornerData t') : G.IsCornerData (t + t') := fun h h' e => by
  simp only [Pi.add_apply]
  linear_combination ht h h' e + ht' h h' e

/-- The exponents of a corner datum: on each edge the sum of the two corners along a side. -/
def edgeSum (t : F × Fin 3 → ℤ) (e : E) : ℤ :=
  t (G.exists_side_eq e).choose + t (prevSide (G.exists_side_eq e).choose)

variable {G}

/-- Any side of an edge gives its exponent. -/
theorem edgeSum_side {t : F × Fin 3 → ℤ} (ht : G.IsCornerData t) (h : F × Fin 3) :
    G.edgeSum t (G.side h.1 h.2) = t h + t (prevSide h) :=
  ht _ h (G.exists_side_eq (G.side h.1 h.2)).choose_spec

/-- The exponents of a corner datum are balanced. -/
theorem isBalanced_edgeSum {t : F × Fin 3 → ℤ} (ht : G.IsCornerData t) :
    G.IsBalanced (G.edgeSum t) := fun f => by
  rw [edgeSum_side ht (f, 0), edgeSum_side ht (f, 1), edgeSum_side ht (f, 2)]
  simp only [prevSide, show (0 : Fin 3) + 2 = 2 by decide, show (1 : Fin 3) + 2 = 0 by decide,
    show (2 : Fin 3) + 2 = 1 by decide]
  exact ⟨t (f, 0) + t (f, 1) + t (f, 2), by ring⟩

/-- The corner coordinates of the exponents of a corner datum are that datum. -/
theorem corner_edgeSum {t : F × Fin 3 → ℤ} (ht : G.IsCornerData t) (h : F × Fin 3) :
    G.corner (G.edgeSum t) h = t h :=
  corner_eq (isBalanced_edgeSum ht) (fun h => (edgeSum_side ht h).symm) h

/-- The corner coordinates of a balanced vector form a corner datum. -/
theorem isCornerData_corner {x : E → ℤ} (hx : G.IsBalanced x) :
    G.IsCornerData (G.corner x) := fun h h' e => by
  rw [corner_add_corner_prevSide hx, corner_add_corner_prevSide hx, e]

end Canon.TriangleGluing
