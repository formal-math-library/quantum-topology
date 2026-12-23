import Canon.Bordism.Higher.Structured
import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismLurie.Completion
import Canon.CobordismProgram.DeloopingSpectrum
import Canon.CobordismProgram.InfiniteLoop
import Canon.CobordismProgram.InvertibleTheories
import Canon.CobordismProgram.MadsenTillmann
import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.CobordismProgram.SpectrumMaps
import Canon.CobordismProgram.TangentialStructure
import Canon.StandardForms.AnySize.Spectra

/-!
# Invertible field theories as maps of spectra, for targets of any size

For a tangential structure `θ : X → BO(d)`, the ∞-groupoid of invertible fully extended
`θ`-structured theories with values in a target `C` of any universe is, naturally in `C`, the space
of maps of spectra from the `d`-fold suspension of the Madsen–Tillmann spectrum of `θ` to `pic C`.
The bordisms and the Madsen–Tillmann spectrum are small and are lifted to the universe of `C`.
-/

universe w

open CategoryTheory HigherCat HigherBord
open CobordismLurie (IsCompletionOfGamma liftGamma)
open CobordismProgram

namespace StandardForms.AnySize

/-- **Invertible fully extended field theories are maps out of a suspended Madsen–Tillmann
spectrum, for targets of any size.** Let `d ≥ 1` and let `θ : X → BO(d)` be a tangential structure
on a small space. The bordisms and the spectrum `Σ^d MTθ(d)` are small and are lifted, level by
level, to the universe of the targets. As functors of the symmetric monoidal `(∞, d)`-category `C`,
of whatever universe, the ∞-groupoid of invertible theories `Bord_d^θ → C` is weakly equivalent to
the space of maps of spectra `Map(Σ^d MTθ(d), pic C)`, the Γ-space `pic C` being taken as its
connective spectrum; so for every `C` the classes of invertible theories are in bijection with the
homotopy classes of maps of spectra. The functors send the weak equivalences of targets to weak
equivalences, so the equivalence is natural in the (∞,1)-category of targets. The structured
bordisms have small completions to complete `d`-fold Segal spaces, value by value, in the sense of
`CobordismLurie.IsCompletionOfGamma`; each completion is a symmetric monoidal `(∞, d)`-category,
the model of `Bord_d^θ`, and the assertions hold for its lift, as they do for the lifted spaces of
structured bordisms as they stand.

The source has a Picard target and states the bijection; a general target enters through
`pic C`.

Catalogue: qt-thm-w-std-anysize-invertible-theories

See more: schommer-pries-tori-detect-invertibility p.6

Convention: targets: complete d-fold Segal Γ-objects, strict maps, levelwise equivalences; Bord (Calaque–Scheimbauer), MTθ lifted; natural: a zigzag of natural equivalences of functors inverting these; θ any map, structures bundle maps to θ^*γ_d; spectrum maps coherent, derived as pic C gives an Ω-spectrum. -/
theorem invertible_theories {d : ℕ} (hd : 1 ≤ d)
    {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d)) :
    let T := liftSpectrum.{w} (spectrumShift (madsenTillmann θ) d)
    let Bord := PBordStrGamma (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d d
    let maps := picardGammaSpace d ⋙ deloopingSpectrum ⋙ spectrumMapsFunctor.obj (Opposite.op T)
    AreWeaklyEquivalent (invertibleTheoriesFunctor (liftGamma.{w} Bord)) maps ∧
      (∀ ⦃C C' : Target.{w} d⦄ (G : C ⟶ C'), (Target d).weakEquivalences G →
        IsWeakEquivalence ((invertibleTheoriesFunctor (liftGamma.{w} Bord)).map G) ∧
          IsWeakEquivalence (maps.map G)) ∧
      (∀ C : Target.{w} d,
        Nonempty (SSet.π₀ (invertibleTheories (liftGamma.{w} Bord) C.obj : SSet.{w}) ≃
          SSet.π₀ (spectrumMaps T (deloopingSpectrum.obj ((picardGammaSpace d).obj C))))) ∧
      (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (k : Bord ⟶ B), IsCompletionOfGamma k) ∧
      ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d) (k : Bord ⟶ B), IsCompletionOfGamma k →
        IsSymmetricMonoidalComplete B ∧
          AreWeaklyEquivalent (invertibleTheoriesFunctor (liftGamma.{w} B)) maps ∧
          (∀ ⦃C C' : Target.{w} d⦄ (G : C ⟶ C'), (Target d).weakEquivalences G →
            IsWeakEquivalence ((invertibleTheoriesFunctor (liftGamma.{w} B)).map G)) ∧
          ∀ C : Target.{w} d,
            Nonempty (SSet.π₀ (invertibleTheories (liftGamma.{w} B) C.obj : SSet.{w}) ≃
              SSet.π₀ (spectrumMaps T (deloopingSpectrum.obj ((picardGammaSpace d).obj C)))) :=
  sorry

end StandardForms.AnySize
