import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.TwistComplex

/-!
# Half Tate twists

Fix a square root `r` of the number of elements of the finite field. The half Tate sheaf is the
constant sheaf of rank one on which the geometric Frobenius automorphism acts by `r⁻¹`. The twist
`K(d/2)` of a complex `K` is its tensor product with the `d`-th power of the half Tate sheaf.

## Main definitions

* `WebsterWilliamson.Weil.halfTwist S F r d`: the functor `K ↦ K(d/2)`.
* `WebsterWilliamson.Weil.twistShift S F r d`: the functor `⟨d⟩ = [d](d/2)`.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.Weil

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  (r : SquareRoot E k) (d : ℤ)

/-- The half Tate twist `K(d/2)` of a complex `K`: the tensor product with the `d`-th power of the
half Tate sheaf, on which the geometric Frobenius automorphism acts by the inverse of the fixed
square root `r` of the number of elements of the finite field.

See more: webster-williamson-geometric-construction-colored p.11
Convention: the isomorphism of a Weil sheaf is the isomorphism `F_q^*` of the geometric Frobenius map; its source is the inverse image under the inverse of the automorphism `a ↦ a ^ q` of the algebraic closure. -/
def halfTwist : RationalComplex S F E ⥤ RationalComplex S F E :=
  complexTwist S F (r.1 ^ (-d))

/-- The functor `⟨d⟩ = [d](d/2)` on complexes.

See more: webster-williamson-geometric-construction-colored p.11 -/
def twistShift : RationalComplex S F E ⥤ RationalComplex S F E :=
  halfTwist S F r d ⋙ shiftFunctor _ d

end WebsterWilliamson.Weil
