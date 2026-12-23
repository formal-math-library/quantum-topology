import Canon.CobordismProgram.InvertibleTheories.Proofs
import Canon.StandardForms.AnySize.InvertibleTheories.Proofs.Extension.Transfer
import Canon.StandardForms.AnySize.InvertibleTheories.Proofs.PicardMaps
import Canon.StandardForms.AnySize.InvertibleTheories.Proofs.Spectra.LiftMaps
import Canon.StandardForms.AnySize.InvertibleTheories.Proofs.Theories
import Canon.StandardForms.AnySize.InvertibleTheories.Statements

/-!
# Invertible field theories as maps of spectra, for targets of any size: proof

Invertible theories on a small source and maps out of a small spectrum are both decided on small
pieces of the target.  So the natural equivalence between them on small targets, lifted to the
universe of the large ones, extends to all targets.

## Main results

* `StandardForms.AnySize.areWeaklyEquivalent_spectrumMaps_of_small`: the extension.
* `StandardForms.AnySize.invertible_theories_proved`: the theorem.
-/

universe w

open CategoryTheory HigherCat HigherBord
open CobordismLurie (IsCompletionOfGamma liftGamma)
open CobordismLurie.AnyUniverse (isSmallDiagram_liftGamma)
open CobordismProgram

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- Natural weak equivalences stay such when the spaces are lifted to a larger universe. -/
theorem areWeaklyEquivalent_uliftFunctor {D : Type*} [Category D] {F G : D ⥤ SSet.{0}}
    (h : AreWeaklyEquivalent F G) :
    AreWeaklyEquivalent (F ⋙ SSet.uliftFunctor.{w, 0}) (G ⋙ SSet.uliftFunctor.{w, 0}) := by
  induction h with
  | rel F G h =>
    obtain ⟨τ, hτ⟩ := h
    exact .rel _ _ ⟨Functor.whiskerRight τ _, fun x =>
      CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map (hτ x)⟩
  | refl F => exact .refl _
  | symm F G _ ih => exact ih.symm
  | trans F G H _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- Naturally weakly equivalent diagrams of spaces have the same components at every object. -/
theorem nonempty_π₀_equiv {D : Type*} [Category D] {F G : D ⥤ SSet.{w}}
    (h : AreWeaklyEquivalent F G) (x : D) : Nonempty (SSet.π₀ (F.obj x) ≃ SSet.π₀ (G.obj x)) := by
  induction h with
  | rel F G h => exact ⟨Equiv.ofBijective _ (h.choose_spec x).bijective_mapπ₀⟩
  | refl F => exact ⟨Equiv.refl _⟩
  | symm F G _ ih => exact ih.map Equiv.symm
  | trans F G H _ _ ih ih' => exact ih.map2 Equiv.trans ih'

/-- **Invertible theories as maps of spectra extend from small targets**: a natural equivalence
between invertible theories on a small source and maps out of a small spectrum, for small targets,
gives one for the targets of any universe. -/
theorem areWeaklyEquivalent_spectrumMaps_of_small {d : ℕ} {T : SequentialSpectrum.{0}}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}
    (h : AreWeaklyEquivalent (invertibleTheoriesFunctor A)
      (picardGammaSpace d ⋙ deloopingSpectrum ⋙ spectrumMapsFunctor.obj (Opposite.op T))) :
    AreWeaklyEquivalent (invertibleTheoriesFunctor (liftGamma.{w} A))
      (picardGammaSpace d ⋙ deloopingSpectrum ⋙
        spectrumMapsFunctor.obj (Opposite.op (liftSpectrum.{w} T))) := by
  have hT : ∀ m k, Small.{0} (((singularSpectrum.obj (liftSpectrum.{w} T)).X m).obj k) :=
    fun m k => small_of_injective (β := stdSimplex ℝ (Fin (k.unop.len + 1)) → T.space m)
      (f := fun x z => (TopCat.toSSetObjEquiv _ k x z).down) fun x y h =>
        (TopCat.toSSetObjEquiv _ k).injective (ContinuousMap.ext fun z =>
          ULift.ext _ _ (congrFun h z))
  refine areWeaklyEquivalent_of_liftTarget
    (hasPieceSupport_invertibleTheoriesFunctor (isSmallDiagram_liftGamma A))
    (hasPieceSupport_spectrumMaps _) (fun _ => kanComplex_invertibleTheoriesFunctor_obj _ _)
    (fun _ => kanComplex_spectrumMaps _ _) ?_
  refine .trans _ _ _ (.symm _ _ (.rel _ _ ⟨invertibleTheoriesLift A, fun B =>
    @isWeakEquivalence_of_isIso _ _ _ (isIso_invertibleTheoriesLift_app A B)⟩)) ?_
  exact .trans _ _ _ (areWeaklyEquivalent_uliftFunctor h) (.rel _ _
    ⟨(spectrumMapsLiftIso d T).hom, fun C =>
      @isWeakEquivalence_of_isIso _ _ _ (((spectrumMapsLiftIso d T).app C).isIso_hom)⟩)

/-- **Invertible fully extended field theories are maps out of a suspended Madsen–Tillmann
spectrum, for targets of any size.**

Route: for small targets this is
`CobordismProgram.invertibleTheories_areWeaklyEquivalent_spectrumMaps_proved`, whose route is given
there.  The source says nothing of the size of the target.  Departure: both functors of the target
are decided on its small pieces (`StandardForms.AnySize.hasPieceSupport_invertibleTheoriesFunctor`,
`StandardForms.AnySize.hasPieceSupport_spectrumMaps`), and on small targets they are the lifted
functors of the small theorem (`StandardForms.AnySize.invertibleTheoriesLift`,
`StandardForms.AnySize.spectrumMapsLiftIso`).  So each is the left Kan extension of its restriction
to small targets, and the zigzag of natural equivalences of the small theorem extends to all targets
(`StandardForms.AnySize.areWeaklyEquivalent_of_liftTarget`).  That the functors invert the weak
equivalences of targets is `StandardForms.AnySize.isWeakEquivalence_invertibleTheoriesFunctor_map`
with `CobordismProgram.AreWeaklyEquivalent.isWeakEquivalence_map`; that completions exist is part of
the small theorem. -/
theorem invertible_theories_proved {d : ℕ} (hd : 1 ≤ d)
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
              SSet.π₀ (spectrumMaps T (deloopingSpectrum.obj ((picardGammaSpace d).obj C)))) := by
  obtain ⟨h, -, -, hB, hk⟩ := invertibleTheories_areWeaklyEquivalent_spectrumMaps_proved hd θ
  intro T Bord maps
  have h' : AreWeaklyEquivalent (invertibleTheoriesFunctor (liftGamma.{w} Bord)) maps :=
    areWeaklyEquivalent_spectrumMaps_of_small h
  refine ⟨h', fun C C' G hG => ?_, nonempty_π₀_equiv h', hB, fun B k hBk => ?_⟩
  · have hw := isWeakEquivalence_invertibleTheoriesFunctor_map (liftGamma.{w} Bord) G hG
    exact ⟨hw, (h'.isWeakEquivalence_map G).1 hw⟩
  · obtain ⟨hc, hw, -, -⟩ := hk B k hBk
    have hw' := areWeaklyEquivalent_spectrumMaps_of_small.{w} hw
    exact ⟨hc, hw', fun C C' G => isWeakEquivalence_invertibleTheoriesFunctor_map _ G,
      nonempty_π₀_equiv hw'⟩

end StandardForms.AnySize
