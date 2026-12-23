import Canon.Skein.ChekhovFock.HiattFlip
import Canon.Surface.IdealTriangulation.Moves

/-!
# The Chekhov–Fock coordinate change of a diagonal exchange

Let two ideal triangulations of a surface differ by a diagonal exchange: two faces of the first
form a square, and the second triangulation has the other diagonal of this square in place of
their common side.  For a nonzero complex number `ω`, the fraction algebras of the balanced
Chekhov–Fock algebras of the two triangulations are then identified by an explicit isomorphism,
due to Chekhov and Fock for the parameter `q = ω ^ 4` and extended by Hiatt.  This file says
when an isomorphism between the two fraction algebras is this one.

## Main definitions

* `Skein.IsDiagonalExchangeCoordinateChange ω T T' f₁ k₁ f₂ k₂ θ`: the triangulation `T'` is the
  diagonal exchange of `T` in the square of the faces `f₁` and `f₂`, and `θ` is the coordinate
  change from the fraction algebra of `T'` onto that of `T`.
-/

namespace Skein

/-- The isomorphism `θ`, from the fraction algebra of the balanced Chekhov–Fock algebra of the
ideal triangulation `T'` onto that of the ideal triangulation `T` of the same surface, with the
nonzero complex parameter `ω`, is the *Chekhov–Fock coordinate change of the diagonal exchange*
which turns `T` into `T'`: the triangulation `T'` is obtained from `T` by the diagonal exchange
at the common side of the faces `f₁` and `f₂` (their sides number `k₁` and `k₂`), in the sense
of `Surface.IdealTriangulation.IsDiagonalExchange`, and `θ` takes on every balanced monomial
the value prescribed by `Skein.ChekhovFock.IsHiattFlip`.

Name the old diagonal `e₁` and the sides of the square `e₂, e₃, e₄, e₅` in clockwise order,
the faces of `T` in the square being `(e₁, e₂, e₅)` and `(e₁, e₃, e₄)`, and write `Z'`, `Z` for
the generators after and before the exchange.  When these four sides are distinct edges, `θ`
is determined by the images of five monomials: it sends `Z'₁ Z'₂ Z'₄` to
`ω ^ 4 Z₁ Z₂ Z₄ + Z₁⁻¹ Z₂ Z₄`, `Z'₂ Z'₃` to `ω Z₁ Z₂ Z₃`, `Z'₄ Z'₅` to `ω Z₁ Z₄ Z₅`, `Z'₂ ^ 2` to
`Z₂ ^ 2 + ω ^ 4 Z₁ ^ 2 Z₂ ^ 2`, `Z'₄ ^ 2` to `Z₄ ^ 2 + ω ^ 4 Z₁ ^ 2 Z₄ ^ 2`, and fixes the
generators of the edges away from the square.

See more: bonahon-wong-representations-III p.32
See more: bonahon-wong-representations-III p.33
Convention: the two triangulations have their faces and edges indexed by the same sets, the new diagonal keeping the label of the old one; the faces `f₁`, `f₂` must be different; when some sides of the square are the same edge, a case the page leaves out, the closed formula of `Skein.ChekhovFock.IsHiattFlip` is used. -/
def IsDiagonalExchangeCoordinateChange {S : Type*} [TopologicalSpace S] {F E : Type*}
    [Fintype F] [DecidableEq F] [DecidableEq E] (ω : ℂˣ)
    (T T' : Surface.IdealTriangulation S F E) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)
    (θ : ChekhovFock.balancedFraction ω T'.side ≃ₐ[ℂ] ChekhovFock.balancedFraction ω T.side) :
    Prop :=
  T.IsDiagonalExchange T' f₁ k₁ f₂ k₂ ∧ ChekhovFock.IsHiattFlip ω T.side T'.side f₁ k₁ f₂ k₂ θ

end Skein
