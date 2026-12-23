/-
The open locus of the multiplicative moment map of a quiver, and the pairs of invertible matrices.
-/
import Canon.QuantumGroup.QuantumQuiver
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The coordinate rings of `M_fr(Q, d)°` and of `GL_N × GL_N`

A framed representation of a quiver `Q` gives a matrix to every arrow of the double of `Q`.  Those
at which all the factors `1 + X_e D_e` and `1 + D_e X_e` of the multiplicative moment map are
invertible form the open locus `M_fr(Q, d)°`.  For one loop the pairs of invertible matrices form
another open subset of the pairs of matrices.

## Main definitions

* `QuantumGroup.FramedLocusRing k Q d`: the coordinate ring `O(M_fr(Q, d)°)`.
* `QuantumGroup.GlPairCoordinateRing k N`: the coordinate ring `O(GL_N × GL_N)`.
-/

noncomputable section

universe u v w

namespace QuantumGroup

open SourceTargetQuiver

variable (k : Type w) [CommRing k] (Q : SourceTargetQuiver.{u, v}) (d : Q.I₀ → ℕ) [Fintype Q.I₁]

/-- The product over the arrows `e` of the determinants of `1 + X_e D_e` and `1 + D_e X_e`. -/
def locusDeterminant : MvPolynomial (Q.Entry d) k :=
  ∏ e : Q.I₁,
    let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) (MvPolynomial (Q.Entry d) k) :=
      Matrix.of fun i j => MvPolynomial.X ⟨.inl e, (i, j)⟩
    let D : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) (MvPolynomial (Q.Entry d) k) :=
      Matrix.of fun i j => MvPolynomial.X ⟨.inr e, (i, j)⟩
    (1 + X * D).det * (1 + D * X).det

-- The ring and algebra structures are those of the localisation itself.
set_option backward.inferInstanceAs.wrap false in
/-- The coordinate ring **`O(M_fr(Q, d)°)`** of the open locus of the framed representations of `Q`
on which the determinants of `1 + X_e D_e` and `1 + D_e X_e` vanish for no arrow `e`, loops
included: the polynomial ring on the entries of the matrices of the doubled arrows, localised at
the product of these determinants.

See more: ganev-jordan-safronov p.45
Convention: the matrix of an arrow has its rows at the start, the transpose of the linear map, so `X_e D_e` is the composite at the start of `e`; any commutative ring of coefficients is allowed. -/
def FramedLocusRing : Type _ := Localization.Away (locusDeterminant k Q d)
deriving CommRing, Algebra k

/-- The **coordinate functions** `X_e`, `X_e^∨` of `M_fr(Q, d)°`: for an arrow of the doubled
quiver, the matrix of the entries of the linear map of that arrow.

See more: ganev-jordan-safronov p.45
Convention: rows are indexed at the vertex where the arrow starts. -/
def FramedLocusRing.gen : Q.MatrixFamily d (FramedLocusRing k Q d) := fun x =>
  Matrix.of fun i j =>
    algebraMap (MvPolynomial (Q.Entry d) k) (Localization.Away (locusDeterminant k Q d))
      (MvPolynomial.X ⟨x, (i, j)⟩)

/-- The product of the determinants of two generic `N × N` matrices, the matrices of the loop and
of its reverse. -/
def glPairDeterminant (N : ℕ) : MvPolynomial (oneLoop.Entry fun _ => N) k :=
  (Matrix.of fun i j : Fin N => MvPolynomial.X
    (⟨.inl 0, (i, j)⟩ : oneLoop.Entry fun _ => N)).det *
  (Matrix.of fun i j : Fin N => MvPolynomial.X
    (⟨.inr 0, (i, j)⟩ : oneLoop.Entry fun _ => N)).det

-- The ring and algebra structures are those of the localisation itself.
set_option backward.inferInstanceAs.wrap false in
/-- The coordinate ring **`O(GL_N × GL_N)`**: the polynomial ring on the entries of two `N × N`
matrices `A` and `D`, localised at `det A * det D`.

See more: ganev-jordan-safronov p.51
Convention: the two matrices are indexed as those of a loop and of its reverse, with rows at the start; any commutative ring of coefficients is allowed. -/
def GlPairCoordinateRing (N : ℕ) : Type _ := Localization.Away (glPairDeterminant k N)
deriving CommRing, Algebra k

/-- The **coordinate functions** of `GL_N × GL_N`: the matrices `A` and `D` of entries.

See more: ganev-jordan-safronov p.51
Convention: `A` is the matrix of the loop and `D` that of its reverse. -/
def GlPairCoordinateRing.gen (N : ℕ) :
    (SourceTargetQuiver.mk (Fin 1) (Fin 1) (fun _ => 0) fun _ => 0).MatrixFamily (fun _ => N)
      (GlPairCoordinateRing k N) := fun x =>
  Matrix.of fun i j =>
    algebraMap (MvPolynomial (oneLoop.Entry fun _ => N) k)
      (Localization.Away (glPairDeterminant k N)) (MvPolynomial.X ⟨x, (i, j)⟩)

end QuantumGroup

end
