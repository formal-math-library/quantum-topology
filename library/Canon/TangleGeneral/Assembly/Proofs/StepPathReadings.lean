import Canon.Lemmas.TangleGeneral.Fibration.Anodyne
import Canon.TangleGeneral.Assembly.Proofs.StepValuesConfigurations
import Canon.TangleGeneral.Glued.Proofs.PathConfigurations

/-!
# Readings over parameters with paths

Over a fibration of configurations, those over parameters lie in those over the parameters with
paths by a monomorphism which is a weak equivalence.  So readings of configurations over
parameters, in a Kan complex, extend to those over the parameters with paths, and there read each
family at the starts of the paths.

## Main results

* `TangleGeneral.exists_reading_withPaths`: **readings over parameters with paths.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (lift)
open SSet.modelCategoryQuillen
open TangleGeneral.Glued (sectionSpace withPaths withPathsFst withConstPaths pathEndValue
  constPathCaps)
open TangleGeneral.DimensionOne (signedFamily)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral

variable {J : Type} [SmallCategory J] {Z V : J ⥤ SSet.{0}} {X T Q S M : SSet.{0}} (f : S ⟶ T)
  (π : Q ⟶ T) (q : X ⟶ sectionSpace π) (γ : mapSpace V Z ⟶ X)

/-- Configurations over parameters lie in those over parameters with paths. -/
instance mono_constPathCaps : Mono (constPathCaps f π) := by
  have : Mono (withConstPaths f) := mono_of_mono_fac (Glued.withConstPaths_fst f)
  refine ⟨fun {Y} g h e ↦ pullback.hom_ext ?_ ?_⟩
  · exact (cancel_mono (withConstPaths f)).1 (by
      simpa [constPathCaps, pullback.map, pullback.lift_fst] using e =≫ pullback.fst _ _)
  · simpa [constPathCaps, pullback.map, pullback.lift_snd] using e =≫ pullback.snd _ _

/-- The configurations of families over constant paths. -/
theorem whiskerRight_withConstPaths_signedFamily :
    withConstPaths f ▷ mapSpace V Z ≫ signedFamily (pathEndValue f) q γ =
      signedFamily f q γ ≫ constPathCaps f π := by
  refine pullback.hom_ext ?_ ?_
  · rw [signedFamily, signedFamily, constPathCaps, pullback.map, Category.assoc,
      Category.assoc, pullback.lift_fst, pullback.lift_fst, pullback.lift_fst_assoc,
      CartesianMonoidalCategory.whiskerRight_fst]
  · rw [signedFamily, signedFamily, constPathCaps, pullback.map, Category.assoc,
      Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd_assoc,
      Category.comp_id, ← Category.assoc, MonoidalCategory.tensorHom_def,
      ← comp_whiskerRight_assoc, Glued.withConstPaths_pathEndValue,
      ← MonoidalCategory.tensorHom_def]

variable [SSet.KanComplex S] [SSet.KanComplex T] [Fibration π] [SSet.KanComplex M]

/-- **Readings over parameters with paths**: readings of the families over parameters extend to
the parameters with paths, where their components are those at the starts of the paths. -/
theorem exists_reading_withPaths (r₀ : pullback f π ⟶ M) :
    ∃ r : pullback (pathEndValue f) π ⟶ M, constPathCaps f π ≫ r = r₀ ∧
      ∀ (a : (withPaths f) _⦋0⦌) (y : (mapSpace V Z) _⦋0⦌),
      SSet.π₀.mk (r.app (op ⦋0⦌) ((signedFamily (pathEndValue f) q γ).app (op ⦋0⦌) (a, y))) =
        SSet.π₀.mk (r₀.app (op ⦋0⦌)
          ((signedFamily f q γ).app (op ⦋0⦌) ((withPathsFst f).app (op ⦋0⦌) a, y))) := by
  have hp : Fibration (terminal.from M) := inferInstance
  rw [HomotopicalAlgebra.fibration_iff] at hp
  have := anodyneExtensions_of_isWeakEquivalence
    ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (Glued.isWeakEquivalence_constPathCaps f π)) _ hp
  have sq : CommSq r₀ (constPathCaps f π) (terminal.from M) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  refine ⟨sq.lift, sq.fac_left, fun a y ↦ ?_⟩
  have ha : SSet.π₀.mk a =
      SSet.π₀.mk ((withConstPaths f).app (op ⦋0⦌) ((withPathsFst f).app (op ⦋0⦌) a)) :=
    (Canon.IsWeakEquivalence.of_rlp (Glued.rlp_withPaths_fst f)).bijective_mapπ₀.1 (by
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk,
        ← NatTrans.comp_app_apply (withConstPaths f) (withPathsFst f), Glued.withConstPaths_fst]
      rfl)
  have h := congrArg (SSet.mapπ₀
    ((lift (𝟙 _) (SSet.const y) ≫ signedFamily (pathEndValue f) q γ) ≫ sq.lift)) ha
  have e (b : (withPaths f) _⦋0⦌) : ((lift (𝟙 (withPaths f)) (SSet.const y) ≫
      signedFamily (pathEndValue f) q γ) ≫ sq.lift).app (op ⦋0⦌) b =
        sq.lift.app (op ⦋0⦌) ((signedFamily (pathEndValue f) q γ).app (op ⦋0⦌) (b, y)) := by
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply]
    refine congrArg _ (congrArg _ (Prod.ext rfl ?_))
    change (SSet.const (X := withPaths f) y).app (op ⦋0⦌) b = y
    simp [SSet.const_app]
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, e, e] at h
  refine h.trans (congrArg SSet.π₀.mk ?_)
  let z : (S ⊗ mapSpace V Z : SSet.{0}) _⦋0⦌ := ((withPathsFst f).app (op ⦋0⦌) a, y)
  change ((withConstPaths f ▷ mapSpace V Z ≫ signedFamily (pathEndValue f) q γ) ≫
      sq.lift).app (op ⦋0⦌) z =
    (signedFamily f q γ ≫ r₀).app (op ⦋0⦌) z
  rw [whiskerRight_withConstPaths_signedFamily, Category.assoc, sq.fac_left]

end TangleGeneral

end
