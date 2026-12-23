/-
Tests for the unit of the adjunction between Γ-spaces and spectra.
-/
import Canon.Lemmas.Links2.GammaAdjunction.HomEquiv
import Canon.Published2.GammaSpace.Unit

/-!
# Tests for the unit of the adjunction between Γ-spaces and spectra

* It is the unit of an adjunction (`exists_adjunction`).
* The identity of `⟨r⟩ = Sⁿ` goes to the given simplex (`value_generic`).
-/

namespace Published2.GammaSpace.UnitSanity

open CategoryTheory MonoidalCategory HigherCat Opposite Simplicial CobordismProgram RepresentableGamma
  functionSpectrum

universe u

/-- It is the unit of an adjunction between the spectrum of a Γ-space and the Γ-space of a
spectrum. -/
theorem exists_adjunction :
    ∃ adj : deloopingSpectrumSSetFunctor.{u} ⊣ ofSpectrum.{u}, adj.unit = unit :=
  ⟨GammaAdjunction.adjunction, GammaAdjunction.adjunction_unit⟩

/-- The map of spectra of a simplex `a` at `⟨r⟩ = Sⁿ` sends the identity of `⟨r⟩` to `a`. -/
theorem value_generic (A : SegalGamma ⥤ SSet.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (a : (A.obj ((sphereIndex n).obj k)).obj k) :
    (value (((unit.app A).app _).app k a) n).app k
        (SSet.stdSimplex.objEquiv.symm (𝟙 k.unop), generic n k) =
      (Quot.mk _ (some a) : ((deloopingSpectrumSSet A).X n).obj k) := by
  have h : act a ((sphereIndex n).obj k, k) ⟨𝟙 _⟩ (SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)) = a := by
    rw [act_generic, A.map_id]
    rfl
  exact (congrArg (fun t : SSet.stdSimplex.obj k.unop ⊗ (spectrum.obj _).X n ⟶
      (deloopingSpectrumSSet A).X n => t.app k
        (SSet.stdSimplex.objEquiv.symm (𝟙 k.unop), generic n k))
      (GammaAdjunction.value_classifyMap a n)).trans (congrArg (fun b => Quot.mk _ (some b)) h)

end Published2.GammaSpace.UnitSanity
