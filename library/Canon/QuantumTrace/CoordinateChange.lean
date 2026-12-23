import Canon.QuantumTrace.HiattChange

/-!
# The Chekhov–Fock coordinate changes of the balanced fraction algebras

Fix a nonzero complex number `ω`.  Every ideal triangulation of a surface has a balanced
Chekhov–Fock algebra with parameter `ω`, and this algebra has a fraction algebra.  The
coordinate changes compare the fraction algebras of two ideal triangulations of the same
surface.  They are known on two kinds of steps, a re-indexing of the edges and a diagonal
exchange, and they are multiplicative, so that the coordinate change between two arbitrary
triangulations is read off any chain of such steps joining them.

## Main definitions

* `Skein.IsChekhovFockCoordinateChange ω T T' θ`: the isomorphism `θ`, from the fraction algebra
  of `T'` onto that of `T`, is the coordinate change read off some chain of re-indexings and
  diagonal exchanges leading from `T` to `T'`.
-/

namespace Skein

/-- The isomorphism `θ` from the fraction algebra of the balanced Chekhov–Fock algebra of the
ideal triangulation `T'` onto that of the ideal triangulation `T` of the same surface, both with
the nonzero complex parameter `ω`, is the *Chekhov–Fock coordinate change* `Θ^ω_{T T'}`.

This is `Skein.IsHiattChange` over the complex numbers: `θ` is the composition, in the order
`Θ_{T T'} ∘ Θ_{T' T''} = Θ_{T T''}`, of the isomorphisms attached to the steps of a finite chain of
ideal triangulations going from `T` to `T'`, where a step is

* a re-indexing: if the edge `e` of the first triangulation is the edge `σ e` of the second, the
  Weyl ordered monomial of the second with a balanced exponent `k` goes to the Weyl ordered
  monomial of the first with exponent `k ∘ σ`;
* or a diagonal exchange in the square of two faces, whose isomorphism is the one singled out by
  `Skein.ChekhovFock.IsHiattFlip`, with `q = ω ^ 4`.

See more: standard textbooks
Convention: the family of all the coordinate changes is given by saying which isomorphisms belong to it; that the isomorphism does not depend on the chain, and that a chain joins any two triangulations, are theorems and are not built in; the triangulations of a chain have their faces and their edges indexed by the same two sets, and a re-indexing is taken up to isotopy of the surface. -/
def IsChekhovFockCoordinateChange {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F]
    [DecidableEq F] [DecidableEq E] (ω : ℂˣ) (T T' : Surface.IdealTriangulation S F E)
    (θ : ChekhovFock.balancedFraction ω T'.side ≃ₐ[ℂ] ChekhovFock.balancedFraction ω T.side) :
    Prop :=
  IsHiattChange ω T T' θ

end Skein
