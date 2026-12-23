/-
The classical framed representation space of a quiver.
-/
import Canon.QuantumGroup.QuantumQuiver
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The coordinate ring of the locus quantised by `D_q(Mat(Q, d))°`

The framed representations of a quiver `Q` of dimension vector `d` are the representations of its
double, and `D_q(Mat(Q, d))°` quantises the open locus where, for every arrow between different
vertices, the two factors of the multiplicative moment map and, for every loop, both of its
matrices are invertible.  Its coordinate ring is a localisation of a polynomial ring.

## Main definitions

* `QuantumGroup.QuiverCoordinateRing k Q d`: the polynomial ring `O(M_fr(Q, d))`.
* `QuantumGroup.FramedCoordinateRing k Q d`: the coordinate ring of the quantised locus.
-/

noncomputable section

universe u v w

namespace QuantumGroup

open SourceTargetQuiver

variable (k : Type w) [CommRing k] (Q : SourceTargetQuiver.{u, v}) (d : Q.I₀ → ℕ)

-- The ring and algebra structures are those of the polynomial ring itself.
set_option backward.inferInstanceAs.wrap false in
/-- The coordinate ring **`O(M_fr(Q, d))`** of the space of framed representations of `Q`, the
representations of its double with dimension vector `d`: for one arrow from a vertex of dimension
`N` to one of dimension `M`, `O(Mat(e) × Mat(e^∨))`.  It is the polynomial ring on the entries of
the matrices of the doubled arrows.

See more: ganev-jordan-safronov p.45
Convention: the matrix of an arrow has its rows indexed at the source, the transpose of the linear map; any commutative ring of coefficients is allowed. -/
def QuiverCoordinateRing : Type _ := MvPolynomial (Q.Entry d) k
deriving CommRing, Algebra k

/-- The **coordinate functions** of `M_fr(Q, d)`: for an arrow of the doubled quiver, the matrix
of the entries of the linear map of that arrow.

See more: ganev-jordan-safronov p.45
Convention: rows are indexed at the vertex where the arrow starts, as for the quantum generators. -/
def QuiverCoordinateRing.gen : Q.MatrixFamily d (QuiverCoordinateRing k Q d) := fun x =>
  Matrix.of fun i j => (MvPolynomial.X ⟨x, (i, j)⟩ : MvPolynomial (Q.Entry d) k)

variable [DecidableEq Q.I₀] [Fintype Q.I₁]

/-- The product, over the arrows, of the determinants of the factors at the source and at the
target of the multiplicative moment map. -/
def framedDeterminant : MvPolynomial (Q.Entry d) k :=
  let G : Q.MatrixFamily d (MvPolynomial (Q.Entry d) k) :=
    fun x => Matrix.of fun i j => MvPolynomial.X ⟨x, (i, j)⟩
  ∏ e, (sourceFactor (1 : k) G e).det * (targetFactor (1 : k) G e).det

-- The ring and algebra structures are those of the localisation itself.
set_option backward.inferInstanceAs.wrap false in
/-- The coordinate ring of the **product over the arrows of the classical varieties of the edge
algebras** of `D_q(Mat(Q, d))°`: for an arrow between different vertices the pairs `(X_e, D_e)`
with `1 + X_e D_e` and `1 + D_e X_e` invertible, for a loop `GL_N × GL_N`.  Thus it is the
polynomial ring on the entries of the matrices, localised at the determinants of these factors.
By the chart `(A, D) ↦ (D⁻¹, D (A⁻¹ - 1))` it is the part of the locus of `FramedLocusRing` where
the matrices of the loops are invertible.

See more: ganev-jordan-safronov p.53
See more: ganev-jordan-safronov p.51
See more: ganev-jordan-safronov p.45
Convention: at a loop the paper has two loci: `GL_N × GL_N` (Theorem 5.21(2), proof of Theorem 5.23), taken here, and `det (1 + D X) ≠ 0` (p.45, `FramedLocusRing`), from which the `ℓ`-th powers of Theorem 5.31 define no map to `D_q(Mat(Q, d))°`; any commutative ring of coefficients is allowed. -/
def FramedCoordinateRing : Type _ := Localization.Away (framedDeterminant k Q d)
deriving CommRing, Algebra k

/-- The **coordinate functions** of that product: for an arrow of the doubled quiver, the matrix
of the entries of the linear map of that arrow, at a loop the two invertible matrices.

See more: ganev-jordan-safronov p.53
See more: ganev-jordan-safronov p.51
See more: ganev-jordan-safronov p.45
Convention: rows are indexed at the vertex where the arrow starts, as for the quantum generators; at a loop these are the coordinates of `GL_N × GL_N` (Theorem 5.21(2)), p.45's locus `det (1 + D X) ≠ 0` having no map to `D_q(Mat(Q, d))°` by `ℓ`-th powers, as Theorem 5.31 asks. -/
def FramedCoordinateRing.gen : Q.MatrixFamily d (FramedCoordinateRing k Q d) := fun x =>
  Matrix.of fun i j =>
    algebraMap (MvPolynomial (Q.Entry d) k) (Localization.Away (framedDeterminant k Q d))
      (MvPolynomial.X ⟨x, (i, j)⟩)

end QuantumGroup

end
