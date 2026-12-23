import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.AdicQuotients
import Canon.StatementNotions.WebsterWilliamson.ConstantSheaf
import Canon.StatementNotions.WebsterWilliamson.WeightsSystem.ExtSystem

/-!
# The dual of a complex on a smooth stack

The dual of a complex `K` on a smooth stack of dimension `d` is `RHom(K, Λ)` for the constant sheaf
`Λ`, shifted by `2 * d` and twisted by `d`.

## Main definitions

* `WebsterWilliamson.Weil.dualHomology S F R ℓ j`: the cohomology sheaf in degree `j` of the complex
  `RHom(K, Λ)`, for complexes `K` of projective systems of sheaves.
-/

open CategoryTheory StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Weil

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] (ℓ : ℕ) (j : ℤ)

/-- The cohomology sheaf in degree `j` of the complex `RHom(K, Λ)` of a complex `K`, for the
projective system `Λ` of the constant sheaves of the quotients of `R` by the powers of `ℓ`. The maps
of projective systems differ from those of `ℓ`-adic sheaves by torsion, which has no weights. -/
def dualHomology : (DerivedCategory.Plus (WeilSystem S F R))ᵒᵖ ⥤ WeilSystem S F R :=
  (extSystem S F R j).flip.obj ((DerivedCategory.Plus.singleFunctor _ 0).obj
    (constantSystem S F (1 : Aut (adicQuotients ℓ R))))

end WebsterWilliamson.Weil
