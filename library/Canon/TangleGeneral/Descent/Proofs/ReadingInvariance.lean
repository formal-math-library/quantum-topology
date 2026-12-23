import Canon.Bridge.Proofs.InfinityCat.SingularHomotopyEquiv
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.TangleGeneral.Descent.Proofs.Comparison
import Canon.TangleGeneral.Descent.Proofs.ValueSections
import Mathlib.Analysis.Convex.Contractible

/-!
# Reading on contractible spaces over the planes

A map of contractible spaces over the planes which changes labelled tangles only by levelwise weak
equivalences changes neither theories nor sections of their values.  As a contractible space over
the planes is joined by such maps to a point over one plane, reading is a weak equivalence on it
when it is one at every plane.

## Main results

* `TangleGeneral.Descent.isWeakEquivalence_reading_iff_of_contractible`: invariance.
* `TangleGeneral.Descent.isWeakEquivalence_reading_of_contractible`: reduction to points.
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra HigherCat unitInterval
open SSet.modelCategoryQuillen
open HigherTangle TangleGeneral.Labels TangleGeneral.Local
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Descent

variable {r e n : ℕ} {Z : Diagram (e + n)} (c : HigherBord.IntN (e + n) ⟶ Z)
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {π : C(X, Planes r e n)} {π' : C(Y, Planes r e n)}

/-- A map between contractible spaces is a weak equivalence on singular simplices. -/
theorem isWeakEquivalence_singularMap [ContractibleSpace X] [ContractibleSpace Y] (f : C(X, Y)) :
    Canon.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom f)) := by
  have h : ∀ (W : Type) [TopologicalSpace W] [ContractibleSpace W], Canon.IsWeakEquivalence
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const W PUnit.unit))) := fun W _ _ ↦ by
    let e : ContinuousMap.HomotopyEquiv W PUnit := (ContractibleSpace.hequiv W PUnit).some
    rw [show ContinuousMap.const W PUnit.unit = e.toFun from Subsingleton.elim _ _]
    exact Canon.IsWeakEquivalence.toSSet_map (X := TopCat.of W) (Y := TopCat.of PUnit) e
  refine (Canon.IsWeakEquivalence.comp_iff_left (h Y)).1 ?_
  rw [← Functor.map_comp]
  exact h X

/-- Restriction of theories along a levelwise weak equivalence of labelled tangles is a weak
equivalence. -/
theorem isWeakEquivalence_restrictTheories (hZ : Canon.IsInjectivelyFibrant Z) (f : C(X, Y))
    (hf : ∀ z, π' (f z) = π z) (h : ∀ K, HigherCat.IsWeakEquivalence
      ((Labelled.map (a := pathStart π) (a' := pathStart π') (pathMap f hf) fun _ ↦ rfl).app K)) :
    Canon.IsWeakEquivalence (restrictTheories c f hf) := by
  have := mapSpace.fibration_precomp (emptyLabelled (pathStart π)) hZ
  have := mapSpace.fibration_precomp (emptyLabelled (pathStart π')) hZ
  have := mapSpace.kanComplex (X := HigherBord.IntN (e + n)) hZ
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  unfold restrictTheories
  exact Canon.IsWeakEquivalence.pullback_map _ _
    (mapSpace.isWeakEquivalence_precomp_of_levelwise
      (fun K ↦ (Bridge.isWeakEquivalence_iff _).2 (h K)) hZ)
    (.of_isIso (𝟙 _)) (.of_isIso (𝟙 _))

/-- **Reading is invariant** under maps of contractible spaces over the planes which act as
levelwise weak equivalences on labelled tangles. -/
theorem isWeakEquivalence_reading_iff_of_contractible [Fibration (proj r c)]
    [ContractibleSpace X] [ContractibleSpace Y] (hZ : Canon.IsInjectivelyFibrant Z) (f : C(X, Y))
    (hf : ∀ z, π' (f z) = π z) (h : ∀ K, HigherCat.IsWeakEquivalence
      ((Labelled.map (a := pathStart π) (a' := pathStart π') (pathMap f hf) fun _ ↦ rfl).app K)) :
    Canon.IsWeakEquivalence (reading c π) ↔ Canon.IsWeakEquivalence (reading c π') := by
  have : Fibration (pullback.snd (proj r c) (singPlanes π')) := Canon.fibration_pullback_snd _ _
  have hT := isWeakEquivalence_restrictTheories c hZ f hf h
  have hS : Canon.IsWeakEquivalence (restrictSections c f hf) :=
    Glued.isWeakEquivalence_sectionSpaceRestrict _ (isWeakEquivalence_singularMap f)
  rw [← Canon.IsWeakEquivalence.comp_iff_right hT, reading_restrictSections,
    Canon.IsWeakEquivalence.comp_iff_left hS]

/-- **Contractible spaces over the planes.** Reading is a weak equivalence on a contractible
space over the planes when it is one on a point over every plane. -/
theorem isWeakEquivalence_reading_of_contractible [Fibration (proj r c)] [ContractibleSpace X]
    (hZ : Canon.IsInjectivelyFibrant Z) (π : C(X, Planes r e n))
    (h : ∀ Q : Planes r e n, Canon.IsWeakEquivalence (reading c (ContinuousMap.const PUnit Q))) :
    Canon.IsWeakEquivalence (reading c π) := by
  obtain ⟨x₀, ⟨h₀⟩⟩ := id_nullhomotopic X
  let m : C(I × X, X) := h₀.symm.toContinuousMap
  have hm₀ : ∀ y, m (0, y) = x₀ := ContinuousMap.Homotopy.apply_zero _
  have hm₁ : ∀ y, m (1, y) = y := ContinuousMap.Homotopy.apply_one _
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, Set.left_mem_Icc.2 zero_le_one⟩
  have : ContractibleSpace (I × X) :=
    ((ContractibleSpace.hequiv I PUnit.{1}).some.prodCongr
      (ContractibleSpace.hequiv X PUnit.{1}).some).contractibleSpace
  let H : C(I × X, Planes r e n) := π.comp m
  have hH₀ : ∀ y, H (0, y) = ContinuousMap.const X (π x₀) y := fun y ↦ congrArg π (hm₀ y)
  have hH₁ : ∀ y, H (1, y) = π y := fun y ↦ congrArg π (hm₁ y)
  rw [isWeakEquivalence_reading_iff_of_contractible c hZ (endIncl₁ X) hH₁
      (isWeakEquivalence_cylinder_one H hH₁),
    ← isWeakEquivalence_reading_iff_of_contractible c hZ (endIncl₀ X) hH₀
      (isWeakEquivalence_cylinder_zero H hH₀),
    isWeakEquivalence_reading_iff_of_contractible c hZ (ContinuousMap.const X PUnit.unit)
      (fun _ ↦ rfl) (isWeakEquivalence_collapse (π x₀) x₀ m hm₀ hm₁)]
  exact h _

end TangleGeneral.Descent
