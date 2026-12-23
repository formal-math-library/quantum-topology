import Canon.TangleGeneral.Descent.Proofs.Reading
import Canon.TangleGeneral.Glued.Proofs.Twisted.Evaluation
import Canon.TangleGeneral.Glued.Proofs.Twisted.Sections

/-!
# Reading at a point over the planes

A point has one singular simplex in each dimension, so a section over its singular simplices is
its value at the point: reading at a point is a weak equivalence exactly when the theory at the
point gives a weak equivalence to the values over it.

## Main definitions

* `TangleGeneral.Descent.pointValue c π`: the value at the point of the section of a theory.

## Main results

* `TangleGeneral.Descent.isWeakEquivalence_reading_point_iff`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits
open HigherTangle TangleGeneral.Labels TangleGeneral.Local
open TangleGeneral.Glued (sectionSpace sectionSpaceι)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Descent

/-- The vertex of a point. -/
abbrev pointVertex : (singularSpace PUnit) _⦋0⦌ :=
  ((TopCat.of PUnit).toSSetObjEquiv (op ⦋0⦌)).symm (ContinuousMap.const _ PUnit.unit)

/-- The singular simplices of a point are a terminal simplicial set. -/
def isTerminalSingularPoint : IsTerminal (singularSpace PUnit) :=
  IsTerminal.ofUniqueHom (fun A ↦ SSet.const (X := A) pointVertex)
    fun _ _ ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
      ((TopCat.of PUnit).toSSetObjEquiv L).injective (ContinuousMap.ext fun _ ↦ rfl)

/-- Sections over a terminal base are their values at its point. -/
theorem isIso_sectionSpaceι_evalAt {W S : SSet.{0}} (h : IsTerminal S) (π : W ⟶ S)
    (y : S _⦋0⦌) : IsIso (sectionSpaceι π ≫ SSet.evalAt W y) := by
  obtain ⟨g, hg⟩ := Glued.exists_section_of_family π (snd S W) (h.hom_ext _ _)
  refine ⟨g, ?_, ?_⟩
  · refine (cancel_mono (sectionSpaceι π)).1 (uncurry_injective ?_)
    have e : snd S (sectionSpace π) ≫ lift (SSet.const y) (𝟙 (sectionSpace π)) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (h.hom_ext _ _) (by simp)
    rw [Category.assoc, uncurry_natural_left, hg, whiskerLeft_snd, Glued.comp_evalAt,
      reassoc_of% e, Category.id_comp]
  · rw [← Category.assoc, Glued.comp_evalAt, hg, lift_snd]

variable {r e n : ℕ} {Z : Diagram (e + n)} (c : HigherBord.IntN (e + n) ⟶ Z)
  (π : C(PUnit, Planes r e n))

/-- **The value of a theory at a point.** -/
def pointValue : theories c π ⟶ valueSpace c π :=
  lift (SSet.const pointVertex) (𝟙 _) ≫ readingValue c π

/-- The value at the point is that of the section. -/
theorem reading_evalAt :
    reading c π ≫ sectionSpaceι _ ≫ SSet.evalAt (valueSpace c π) pointVertex =
      pointValue c π := by
  rw [← Category.assoc, Glued.comp_evalAt, reading, pullback.lift_fst, uncurry_curry, pointValue]

/-- **Reading at a point is a weak equivalence exactly when its value there is one.** -/
theorem isWeakEquivalence_reading_point_iff :
    Canon.IsWeakEquivalence (reading c π) ↔ Canon.IsWeakEquivalence (pointValue c π) := by
  have := isIso_sectionSpaceι_evalAt isTerminalSingularPoint
    (pullback.snd (proj r c) (singPlanes π)) pointVertex
  rw [← reading_evalAt, Canon.IsWeakEquivalence.comp_iff_left (.of_isIso _)]

end TangleGeneral.Descent
