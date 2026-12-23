import Canon.LinearAlgebra.Matrix.TraceIdentity
import Canon.Skein.CharacterVariety.Trace
import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.Topology.Knot.LinkingNumber
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Geometry.Manifold.Instances.Real
import Canon.Skein.MultiCurve.DehnThurston
import Mathlib.Algebra.RingQuot
import Canon.Skein.Curves
import Mathlib.LinearAlgebra.TensorAlgebra.Basic

open MvPolynomial Matrix
open scoped MatrixGroups

noncomputable section

universe u v w

section ArrowConj

variable {G : Type u} {X : Type v} {Y : Type w} [Group G] [MulAction G X] [MulAction G Y]

/-- The action of `G` on the set of functions `X → Y` induced by left actions of `G` on `X` and on
`Y`: `(g ∗ f)(x) = g · f(g⁻¹ · x)`. Its fixed points are the `G`-equivariant maps.
See more: Sikora, SL_n-character varieties as spaces of graphs, §2, unnumbered, p. 5.
Catalogue: qt-con-induced-conjugation-action-on-a-mapping-set. -/
@[instance_reducible]
def arrowConjAction : MulAction G (X → Y) where
  smul g f := fun x => g • f (g⁻¹ • x)
  one_smul f := funext fun x => show (1 : G) • f ((1 : G)⁻¹ • x) = f x by
    rw [inv_one, one_smul, one_smul]
  mul_smul g h f := funext fun x =>
    show (g * h) • f ((g * h)⁻¹ • x) = g • h • f (h⁻¹ • g⁻¹ • x) by
      rw [_root_.mul_inv_rev, mul_smul, mul_smul]

end ArrowConj

namespace Skein

section Poly

variable (R : Type u) [CommRing R] (n : ℕ) (I : Type v)

local notation "𝒫" => MvPolynomial (I × Fin n × Fin n) R

/-- The generic matrix `A_i = (x^i_{jk})_{j,k} ∈ M_n(P_n(I))`, `P_n(I) = R[x^i_{jk}]`: the
coordinate function `M_n(R)^I → M_n(R)`, `(M_l)_l ↦ M_i`. An abbreviation of
`TraceAlgebra.genericMatrix R I n` (`Canon.LinearAlgebra.Matrix.TraceIdentity`), with the
arguments in this module's order.
See more: Sikora, SL_n-character varieties as spaces of graphs, §2, unnumbered, pp. 4–5.
Catalogue: qt-def-conjugation-action-on-coordinate-rings-of-matrix-powers. -/
abbrev genericMatrix (i : I) : Matrix (Fin n) (Fin n) 𝒫 :=
  TraceAlgebra.genericMatrix R I n i

/-- The action `A ∗ p` of `A ∈ GL_n(R)` on `P_n(I) = R[x^i_{jk}]`, trivial on `R`: the `R`-algebra
endomorphism `x^i_{jk} ↦ (A⁻¹ A_i A)_{jk}`, so that `(A ∗ p)(M) = p(A⁻¹ M A)` for `M ∈ M_n(R)^I`
(the action induced on polynomial functions by simultaneous conjugation `M ↦ A M A⁻¹`).
See more: Sikora, SL_n-character varieties as spaces of graphs, §2, unnumbered, pp. 4–5.
Catalogue: qt-def-conjugation-action-on-coordinate-rings-of-matrix-powers. -/
def polyConjAction (A : GL (Fin n) R) : 𝒫 →ₐ[R] 𝒫 :=
  let B := GeneralLinearGroup.map (algebraMap R 𝒫) A
  aeval fun x => (((B⁻¹ : GL (Fin n) 𝒫) : Matrix (Fin n) (Fin n) 𝒫) * genericMatrix R n I x.1 *
    (B : Matrix (Fin n) (Fin n) 𝒫) : Matrix (Fin n) (Fin n) 𝒫) x.2.1 x.2.2

/-- The action `A ∗ F = A · (A ∗ F_{jk})_{jk} · A⁻¹` of `A ∈ GL_n(R)` on `M_n(P_n(I))`, the
polynomial maps `M_n(R)^I → M_n(R)`: `(A ∗ F)(M) = A F(A⁻¹ M A) A⁻¹`.
See more: Sikora, SL_n-character varieties as spaces of graphs, §2, unnumbered, pp. 4–5.
Catalogue: qt-def-conjugation-action-on-coordinate-rings-of-matrix-powers. -/
def polyMatrixConjAction (A : GL (Fin n) R) (F : Matrix (Fin n) (Fin n) 𝒫) :
    Matrix (Fin n) (Fin n) 𝒫 :=
  let B := GeneralLinearGroup.map (algebraMap R 𝒫) A
  (B : Matrix (Fin n) (Fin n) 𝒫) * F.map (polyConjAction R n I A) *
    ((B⁻¹ : GL (Fin n) 𝒫) : Matrix (Fin n) (Fin n) 𝒫)

end Poly

section Rep

variable (R : Type u) [CommRing R] (n : ℕ) (G : Type v) [Group G]

/-- The action `A ∗ M = A · (A ∗ m_{jk})_{jk} · A⁻¹` of `A ∈ GL_n(R)` on `M_n(Rep_n^R(G))`:
apply `f_A` (`Skein.conjAction`) entrywise, then conjugate by `A`.
See more: Sikora, SL_n-character varieties as spaces of graphs, §2, unnumbered formula (2.1), p. 4.
Catalogue: qt-def-conjugation-action-on-matrices-over-the-universal-representa. -/
def matrixConjAction (A : GL (Fin n) R) (M : Matrix (Fin n) (Fin n) (SLRepRing R n G)) :
    Matrix (Fin n) (Fin n) (SLRepRing R n G) :=
  let B := GeneralLinearGroup.map (algebraMap R (SLRepRing R n G)) A
  (B : Matrix (Fin n) (Fin n) (SLRepRing R n G)) * M.map (conjAction R n G A) *
    ((B⁻¹ : GL (Fin n) (SLRepRing R n G)) : Matrix (Fin n) (Fin n) (SLRepRing R n G))

/-- `X_n(G)`: the set of `R`-algebra maps `Rep_n^R(G)^{GL_n(R)} → R`. For `R` algebraically closed
of characteristic `0` and `G` finitely generated these are the `SL_n(R)`-characters of `G`, and
`X_n(G)` is the affine algebraic set of closed points of `𝒳_n(G)`, with coordinate ring
`Rep_n^R(G)^{GL_n(R)}/√0`.
See more: Sikora, SL_n-character varieties as spaces of graphs, §2, unnumbered, p. 4 (following
Proposition 2.1).
Catalogue: qt-def-character-variety-of-a-group-as-an-affine-algebraic-set. -/
abbrev SLnCharacterPoints : Type (max u v) := characterRing R n G →ₐ[R] R

variable {R n G} in
/-- The point `χ_ρ ∈ X_n(G)` of a representation `ρ : G → SL_n(R)`: `h_ρ` restricted to the
invariants, `f ↦ f(ρ)`.
See more: Sikora, SL_n-character varieties as spaces of graphs, §2, unnumbered, p. 4 (following
Proposition 2.1).
Catalogue: qt-def-character-variety-of-a-group-as-an-affine-algebraic-set. -/
def SLnCharacterPoints.mk (ρ : G →* SL(n, R)) : SLnCharacterPoints R n G :=
  (SLRepRing.lift ρ).comp (characterRing R n G).val

end Rep

end Skein
