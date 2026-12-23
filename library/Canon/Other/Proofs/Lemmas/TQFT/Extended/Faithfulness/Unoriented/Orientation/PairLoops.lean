import Canon.Other.Proofs.Lemmas.Category.Monoidal.NestedElbows
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.PastingLoops
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Reduction.DualClosure
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.Orientation.Thin

/-!
# The ends of a saddle have no loops

The pair of points is its own dual, by nested elbows. Through this duality the identity of the pair
and the composite of the two elbows, the two ends of a saddle, become two elbows side by side, so
neither has a pasting of cusps and symmetry cells to itself but the identity.

## Main definitions

* `Bord2.Unoriented.nestedSentence`, `Bord2.Unoriented.pairDualData`.

## Main results

* `Bord2.Unoriented.hasNoLoops_saddleEnds`.
-/

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory
  SymmetricMonoidalComputad SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free

/-- The two inner points are removed and then the outer ones, as a sentence. -/
abbrev nestedSentence : tensorObj pair pair ⟶ (unit : presentation.Free) :=
  (SymmetricMonoidalBicategoryData.associator point point pair).hom ≫
    tensorHom (𝟙 point) (SymmetricMonoidalBicategoryData.associator point point point).inv ≫
      tensorHom (𝟙 point) (tensorHom evHom (𝟙 point)) ≫
        tensorHom (𝟙 point) (SymmetricMonoidalBicategoryData.leftUnitor point).hom ≫ evHom

/-- The pair of points is its own dual, by nested elbows. -/
noncomputable def pairDualData : DualData pair :=
  letI : ExactPairing (⟨point⟩ : ClassCategory presentation.Free) ⟨point⟩ :=
    pointDualData.exactPairing
  DualData.ofExactPairing nestedSentence
    (ExactPairing.tensor (X₁ := (⟨point⟩ : ClassCategory presentation.Free))
      (X₂ := (⟨point⟩ : ClassCategory presentation.Free))
      (Y₁ := (⟨point⟩ : ClassCategory presentation.Free))
      (Y₂ := (⟨point⟩ : ClassCategory presentation.Free))) (by
    exact MonoidalElbows.evaluation_tensor (C := ClassCategory presentation.Free) (A := ⟨point⟩))

section Loops

/-- Two pairs removed separately have no loops. -/
theorem hasNoLoops_separate : HasNoLoops twists separateSentence := by
  let l := SymmetricMonoidalBicategoryData.leftUnitor (unit : presentation.Free)
  have := HomFunctor.isEquivalence_postcomp (tensorObj pair pair) (WeakInverse.ofEquivalence l).symm
  refine HasNoLoops.of_injective (g := separateSentence ≫ l.inv) ?_ (fun θ => θ ▷ l.inv)
    (fun θ θ' h => (postcomp (tensorObj pair pair) l.inv).map_injective h) (id_whiskerRight _ _)
    (fun θ h => h.whiskerRight _)
  exact HasNoLoops.of_iso (fun Y h => eq_id_of_isPastingOf_evEv h)
    ((isPastingIso_cohIso (.compAssoc _ _ _)).symm.trans
      (((isPastingIso_cohIso (.leftUnitorUnit .unit)).symm.whiskerLeft _).trans
        (isPastingIso_cohIso (.compId _))))

/-- Nested elbows have no loops. -/
theorem hasNoLoops_nested : HasNoLoops twists nestedSentence := by
  let π := MonoidalElbows.unnest (C := ClassCategory TwistFree) letter
  obtain ⟨k, hk⟩ := Quotient.exists_rep π.hom
  obtain ⟨k', hk'⟩ := Quotient.exists_rep π.inv
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls (p := twists) (f := nestedSentence)
    (g := (k : tensorObj pair pair ⟶ tensorObj pair pair) ≫ separateSentence) (by
      refine (MonoidalElbows.nested_eq evClass).trans ?_
      rw [← hk]
      rfl)
  obtain ⟨j, hj⟩ := exists_isPastingIso_of_cls (p := twists)
    (f := (k : tensorObj pair pair ⟶ tensorObj pair pair) ≫
      (k' : tensorObj pair pair ⟶ tensorObj pair pair))
    (g := 𝟙 (tensorObj pair pair)) (by
      refine Eq.trans ?_ π.hom_inv_id
      rw [← hk, ← hk']
      rfl)
  obtain ⟨j', hj'⟩ := exists_isPastingIso_of_cls (p := twists)
    (f := (k' : tensorObj pair pair ⟶ tensorObj pair pair) ≫
      (k : tensorObj pair pair ⟶ tensorObj pair pair))
    (g := 𝟙 (tensorObj pair pair)) (by
      refine Eq.trans ?_ π.inv_hom_id
      rw [← hk, ← hk']
      rfl)
  exact (hasNoLoops_separate.comp_left j hj').of_iso hi

/-- The two ends of a saddle have no loops. -/
theorem hasNoLoops_saddleEnds :
    HasNoLoops twists (𝟙 pair) ∧ HasNoLoops twists (evHom ≫ coevHom) := by
  have := pairDualData.isEquivalence_evFunctor pair
  have H : ∀ {u : pair ⟶ pair},
      HasNoLoops twists (tensorHom (𝟙 pair) u ≫ nestedSentence) → HasNoLoops twists u :=
    fun h => h.of_injective (fun θ => (pairDualData.evFunctor pair).map θ)
      (fun θ θ' e => (pairDualData.evFunctor pair).map_injective e)
      ((pairDualData.evFunctor pair).map_id _)
      (fun θ hθ => ((IsPastingOf.id _).tensor hθ).whiskerRight _)
  refine ⟨H (hasNoLoops_nested.of_iso
    (((isPastingIso_cohIso (.tensorId pair.word pair.word)).symm.whiskerRight nestedSentence).trans
      (isPastingIso_cohIso (.idComp _)))), ?_⟩
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls (p := twists)
    (f := tensorHom (𝟙 pair) (evHom ≫ coevHom) ≫ nestedSentence) (g := separateSentence)
    (isZigzag_classes.turned_nested turn_classes.2)
  exact H (hasNoLoops_separate.of_iso hi)

end Loops

end Canon.Bord2.Unoriented
