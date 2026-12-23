import Canon.CategoryTheory.Bicategory.Coherence
import Canon.CategoryTheory.Bicategory.Coherence.Sanity
import Mathlib.CategoryTheory.Bicategory.SingleObj

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory

namespace QT.Witnesses.CategoryTheory.Bicategory.Coherence

/-- `B Vect_ℂ`: complex vector spaces as the 1-morphisms of a one-object bicategory. -/
abbrev BVect : Type := MonoidalSingleObj (ModuleCat.{0} ℂ)

/-- A vector space `V`, as a 1-morphism `∗ ⟶ ∗` of `B Vect_ℂ`. -/
abbrev letter (V : ModuleCat.{0} ℂ) : MonoidalSingleObj.star (ModuleCat.{0} ℂ) ⟶
    MonoidalSingleObj.star (ModuleCat.{0} ℂ) := V

/-- The word `(ℂ, ℂ², ℂ³)` of three composable 1-morphisms of `B Vect_ℂ`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §A.2, prose
(a word of composable 1-morphisms in a bicategory). -/
def vWord3 : ComposableWord BVect 3 :=
  Bracketing.word3 (letter (ModuleCat.of ℂ ℂ)) (letter (ModuleCat.of ℂ (Fin 2 → ℂ)))
    (letter (ModuleCat.of ℂ (Fin 3 → ℂ)))

/-- `((−−)−)(ℂ, ℂ², ℂ³) = (ℂ ⊗ ℂ²) ⊗ ℂ³` and `(−(−−))(ℂ, ℂ², ℂ³) = ℂ ⊗ (ℂ² ⊗ ℂ³)`. -/
theorem vWord3_eval :
    (Bracketing.comp (.comp .dash .dash) .dash).eval vWord3 rfl =
        ((ModuleCat.of ℂ ℂ ⊗ ModuleCat.of ℂ (Fin 2 → ℂ)) ⊗ ModuleCat.of ℂ (Fin 3 → ℂ) :
          ModuleCat.{0} ℂ) ∧
      (Bracketing.comp .dash (.comp .dash .dash)).eval vWord3 rfl =
        (ModuleCat.of ℂ ℂ ⊗ (ModuleCat.of ℂ (Fin 2 → ℂ) ⊗ ModuleCat.of ℂ (Fin 3 → ℂ)) :
          ModuleCat.{0} ℂ) :=
  ⟨rfl, rfl⟩

end QT.Witnesses.CategoryTheory.Bicategory.Coherence
