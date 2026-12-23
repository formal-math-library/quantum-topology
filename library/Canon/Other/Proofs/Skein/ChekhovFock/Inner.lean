import Canon.Other.Proofs.Skein.ChekhovFock.Algebra
import Canon.Other.Proofs.Skein.ChekhovFock.Seed
import Canon.Other.Proofs.Skein.BasedQuantumTorus.FractionRing

/-!
# The face matrix on the inner edges

For a marked surface Lê uses quantum tori on the inner edges alone of a triangulation. Their
matrix is the face matrix restricted to these edges.
-/

namespace Canon.TriangleGluing

variable {E F : Type*} [Fintype E]

/--
The face matrix `Q̊` of Lê restricted to the interior edges: a face with edges `a, b, c` in
anticlockwise order contributes `+1` at `(a, b)`, `(b, c)` and `(c, a)` and `-1` at the transposed
places, so the entry is `-σ a b`. The Chekhov–Fock algebra `Y^(2)` of Lê with parameter `q`, with
relations `Y_a Y_b = q ^ (-4 Q̊ a b) Y_b Y_a` between interior edges, is the based quantum torus
of this matrix at `(q ^ 2)⁻¹`.




-/
noncomputable def innerFaceMatrix (G : TriangleGluing E F) :
    Matrix G.interiorEdges G.interiorEdges ℤ :=
  (-G.skewAdjacency).submatrix Subtype.val Subtype.val

/--
The skew field `Ỹ^(2)` of fractions of the Chekhov–Fock algebra `Y^(2)` of Lê, the quantum torus
with an invertible generator `Y_a` for each interior edge and the relations
`Y_a Y_b = q ^ (-4 Q̊ a b) Y_b Y_a`, which is the based quantum torus of `Q̊` at `(q ^ 2)⁻¹`.




-/
noncomputable abbrev InnerChekhovFockField {R : Type*} [CommRing R] [IsDomain R]
    (G : TriangleGluing E F) (q : Rˣ) :=
  BasedQuantumTorus.FractionRing (q ^ 2)⁻¹ G.innerFaceMatrix

noncomputable instance {R : Type*} [CommRing R] [IsDomain R] (G : TriangleGluing E F) (q : Rˣ) :
    DivisionRing (G.InnerChekhovFockField q) :=
  inferInstanceAs (DivisionRing (BasedQuantumTorus.FractionRing _ G.innerFaceMatrix))

noncomputable instance {R : Type*} [CommRing R] [IsDomain R] (G : TriangleGluing E F) (q : Rˣ) :
    Algebra R (G.InnerChekhovFockField q) :=
  inferInstanceAs (Algebra R (BasedQuantumTorus.FractionRing _ G.innerFaceMatrix))

/--
The variable `Y_a` of an interior edge `a` in the skew field `Ỹ^(2)`.




-/
noncomputable def innerFractionGen {R : Type*} [CommRing R] [IsDomain R] [DecidableEq E]
    (G : TriangleGluing E F) (q : Rˣ) (a : G.interiorEdges) : G.InnerChekhovFockField q :=
  BasedQuantumTorus.toFractionRing _ _ (BasedQuantumTorus.gen _ _ a)

end Canon.TriangleGluing
