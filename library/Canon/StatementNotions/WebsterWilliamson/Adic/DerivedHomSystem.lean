import Canon.Lemmas.StatementNotions.WebsterWilliamson.DualComplex.Comparison
import Canon.StatementNotions.WebsterWilliamson.WeightsSystem.DerivedHom

/-!
# The complex `RHom(K, L)` of two complexes of `ℓ`-adic systems

The complex `Hom(K, L)` of the maps between two complexes of `ℓ`-adic systems has a right derived
functor `RHom(K, L)` in both variables.

## Main definitions

* `WebsterWilliamson.Adic.derivedHomSystem S F E`: the functor `RHom` of two complexes of `ℓ`-adic
  systems.
-/

open CategoryTheory DerivedCategory

noncomputable section

namespace WebsterWilliamson.Adic

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

/-- The functor `RHom` of two complexes `K` and `L` of modules over the projective system of the
rings `O / ℓ ^ m`: the right derived functor, in both variables, of the complex `Hom(K, L)` of the
maps. Both complexes are bounded below. -/
def derivedHomSystem : (Plus (ModuleSystem S F E))ᵒᵖ × Plus (ModuleSystem S F E) ⥤
    DerivedCategory (ModuleSystem S F E) :=
  derivedBifunctor (homSystem S F E)

end WebsterWilliamson.Adic
