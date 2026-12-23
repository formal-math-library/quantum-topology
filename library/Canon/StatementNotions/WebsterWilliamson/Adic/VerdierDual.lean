import Canon.StatementNotions.WebsterWilliamson.Adic.ChartImage
import Canon.StatementNotions.WebsterWilliamson.Adic.ConstantSheaf
import Canon.StatementNotions.WebsterWilliamson.Adic.ExtSystem

/-!
# The Verdier dual on the charts of a quotient stack

A smooth map to a quotient stack from a closed subscheme of a smooth affine scheme is a chart of the
stack. The Verdier dual of a complex commutes with the inverse image on a chart and with the direct
image to the smooth scheme, up to a shift and a twist. On the smooth scheme, the dualising complex
is the constant sheaf up to a shift and a twist.

## Main definitions

* `WebsterWilliamson.Adic.verdierDual F E hx j`: the cohomology sheaf in degree `j` of the Verdier
  dual on a chart `x`.
-/

open CategoryTheory DerivedCategory

noncomputable section

namespace WebsterWilliamson.Adic

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
  {B : Type} [CommRing B] [Algebra k B] {I : Ideal B} {x : S.Points (B ⧸ I)} (hx : IsSmooth x)

/-- Let `B` be smooth over `k`. The cohomology sheaf in degree `j` of the Verdier dual of a complex
`K` on the chart `x`, as a sheaf on the spectrum of `B`, without the shift and the twist of the
dualising complex: the sheaf `Ext^j(i_* x^* K, Λ)` for the inclusion `i` of the chart and the
constant sheaf `Λ`. -/
def verdierDual (j : ℤ) : (Plus (ModuleSystem S F E))ᵒᵖ ⥤
    WeilSystem (affineStack k B) F (IntegerRing E) :=
  (chartImage F E hx).rightDerivedFunctorPlus.op ⋙ (extSystem (affineStack k B) F E j).flip.obj
    ((Plus.singleFunctor _ 0).obj (constantSheaf (affineStack k B) F E))

end WebsterWilliamson.Adic
