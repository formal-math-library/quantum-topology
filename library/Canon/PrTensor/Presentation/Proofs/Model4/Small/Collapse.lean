import Canon.PrTensor.Presentation.Proofs.Model4.Small.Hull
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectiveReplacement
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Basic

/-!
# Collapse of a diagram onto a small one

A diagram of homotopically `w`-small Kan complexes on a small category maps by a levelwise weak
homotopy equivalence to the lift of a diagram of Kan complexes of the universe `w`. The small hull
has a cobar replacement with small sets of simplices, and that is injectively fibrant, so the
constant families extend from the hull to the whole diagram.

## Main results

* `BraidedDualizability.BrTensModel.Small.exists_collapse`
-/

universe w v

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat SSet.modelCategoryQuillen

namespace BraidedDualizability.BrTensModel.Small

variable {J : Type} [SmallCategory J]

/-- The cobar replacement of a diagram with small sets of simplices has small sets of
simplices. -/
theorem small_injectiveReplacement (E : J ⥤ SSet.{v})
    (hE : ∀ j m, _root_.Small.{w} ((E.obj j).obj m)) (j : J) (l : SimplexCategoryᵒᵖ) :
    _root_.Small.{w} (((Canon.InjectiveReplacement.obj E).obj j).obj l) := by
  have (m : ℕ) (σ : ComposableArrows J m) : _root_.Small.{w}
      (SSet.stdSimplex.obj l.unop ⊗ (Δ[m] : SSet.{v}) ⟶ E.obj σ.right) := by
    refine small_of_injective (β := ∀ k, (SSet.stdSimplex.obj l.unop ⊗ (Δ[m] : SSet.{v})).obj k →
      (E.obj σ.right).obj k) (f := fun g k x => g.app k x) fun g g' h => ?_
    ext k x
    exact congrFun (congrFun h k) x
  exact small_of_injective (f := fun y => (y.1 : ∀ ⦃m : ℕ⦄ (σ : ComposableArrows J m),
    (j ⟶ σ.left) → _)) Subtype.val_injective

/-- The levels of the cobar replacement of a diagram of Kan complexes are Kan complexes. -/
theorem kanComplex_injectiveReplacement (E : J ⥤ SSet.{v})
    (hE : ∀ j, SSet.KanComplex (E.obj j)) (j : J) :
    SSet.KanComplex ((Canon.InjectiveReplacement.obj E).obj j) :=
  Canon.IsInjectivelyFibrant.kanComplex_obj (Canon.InjectiveReplacement.isInjectivelyFibrant hE) j

/-- A diagram of homotopically small Kan complexes maps by a levelwise weak homotopy equivalence to
the lift of a diagram of Kan complexes in the smaller universe. -/
theorem exists_collapse (D : J ⥤ SSet.{max w v}) (hK : ∀ j, SSet.KanComplex (D.obj j))
    (hD : ∀ j, IsHoSmall.{w} (D.obj j)) :
    ∃ (B : J ⥤ SSet.{w}) (r : D ⟶ B ⋙ SSet.uliftFunctor.{v}),
      (∀ j, SSet.KanComplex (B.obj j)) ∧
        (∀ j, SSet.KanComplex (SSet.uliftFunctor.{v}.obj (B.obj j))) ∧
          ∀ j, IsWeakEquivalence (r.app j) := by
  obtain ⟨K, hKs, -, hKan, hι⟩ := exists_hull hD (fun _ _ => ∅) fun _ _ =>
    inferInstanceAs (_root_.Small.{w} (∅ : Set _))
  let R := Canon.InjectiveReplacement.obj K.diagram
  have : Mono K.ι := by
    have : ∀ j, Mono (K.ι.app j) := fun j => inferInstanceAs (Mono (K.sub j).ι)
    exact NatTrans.mono_of_mono_app _
  obtain ⟨s, hs⟩ := Canon.InjectiveReplacement.isInjectivelyFibrant
    (Y := K.diagram) hKan K.ι this
    (fun j => (HigherCat.Bridge.isWeakEquivalence_iff _).2 (hι j))
    (Canon.InjectiveReplacement.unit K.diagram)
  have hs' : ∀ j, IsWeakEquivalence (s.app j) := fun j => by
    refine (hι j).of_comp_left ?_
    rw [← NatTrans.comp_app, hs]
    exact (HigherCat.Bridge.isWeakEquivalence_iff _).1
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ j)
  have hRK : ∀ j, SSet.KanComplex (R.obj j) := kanComplex_injectiveReplacement _ hKan
  obtain ⟨B, e, hB⟩ := exists_shrink.{w, v} R fun j m =>
    small_injectiveReplacement _ (fun j m => hKs j m) j m
  refine ⟨B, s ≫ e.inv, fun j => hB j (hRK j), fun j => ?_, fun j => ?_⟩
  · have := hRK j
    exact HomotopicalAlgebra.isFibrant_of_fibration (e.app j).hom
  · rw [NatTrans.comp_app]
    exact (hs' j).comp (isWeakEquivalence_of_isIso _)

end BraidedDualizability.BrTensModel.Small
