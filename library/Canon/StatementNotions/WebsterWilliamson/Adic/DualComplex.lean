import Canon.StatementNotions.WebsterWilliamson.Adic.ChartImage
import Canon.StatementNotions.WebsterWilliamson.Adic.ConstantSheaf
import Canon.StatementNotions.WebsterWilliamson.Adic.DerivedHomSystem

/-!
# The dual of a complex of `ℓ`-adic systems

On a smooth scheme, the dualising complex is the constant sheaf up to a shift and a twist. So the
Verdier dual of a complex is the complex of its maps to the constant sheaf, up to this shift and
twist. The Verdier dual commutes, again up to a shift and a twist, with inverse images along smooth
maps and with direct images from closed subschemes.

## Main definitions

* `WebsterWilliamson.Adic.dualComplex S F E`: the dual `RHom(K, Λ)` of a complex `K` for the constant
  sheaf `Λ`.
* `WebsterWilliamson.Adic.chartDual F E hx`: the Verdier dual on a chart, a smooth map to a quotient
  stack from a closed subscheme of a smooth affine scheme.
-/

open CategoryTheory DerivedCategory

noncomputable section

namespace WebsterWilliamson.Adic

open QuotientStack

variable {k : Type} [Field k] [Fintype k]

section

variable (S : QuotientStack k) (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ}
  [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

/-- The dual `RHom(K, Λ)` of a complex `K` for the constant sheaf `Λ`. On a smooth scheme, this is
the Verdier dual of `K` without the shift and the twist of the dualising complex. -/
def dualComplex : (Plus (ModuleSystem S F E))ᵒᵖ ⥤ DerivedCategory (ModuleSystem S F E) :=
  (Functor.curry.obj (derivedHomSystem S F E)).flip.obj
    ((Plus.singleFunctor _ 0).obj (constantSheaf S F E))

end

variable {S : QuotientStack k} (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ}
  [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) {B : Type} [CommRing B]
  [Algebra k B] {I : Ideal B} {x : S.Points (B ⧸ I)} (hx : IsSmooth x)

/-- Let `B` be smooth over `k`. The Verdier dual of a complex `K` on the chart `x`, as a complex on
the spectrum of `B`, without the shift and the twist of the dualising complex: the dual
`RHom(i_* x^* K, Λ)` for the inclusion `i` of the chart. -/
def chartDual : (Plus (ModuleSystem S F E))ᵒᵖ ⥤
    DerivedCategory (ModuleSystem (affineStack k B) F E) :=
  (chartImage F E hx).rightDerivedFunctorPlus.op ⋙ dualComplex (affineStack k B) F E

end WebsterWilliamson.Adic
