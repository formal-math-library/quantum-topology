import Canon.TangleGeneral.Assembly.Proofs.BandValuesFibration
import Canon.TangleGeneral.Assembly.Proofs.StepBandCompareEquivalence
import Canon.TangleGeneral.Assembly.Proofs.StepRegularInputs

/-!
# The values of the configurations of a step on their band are a fibration

Over an object the configurations of a step are compared by a trivial fibration with those in the
truncation, and these are read as theories over the planes of the band by a fibration.

## Main results

* `TangleGeneral.fibration_timedBandValues`: reading the configurations of a step on their band.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (snd)
open HigherCat HigherTangle HigherBord
open TangleGeneral.Slices (labelPlane SlicedLabel)
open TangleGeneral.Glued
open TangleGeneral.Descent (Planes singularSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

section Along

variable {r e n : ℕ} {T E L Conf : SSet.{0}} {P B X : Type} [TopologicalSpace P]
  [TopologicalSpace B] [TopologicalSpace X] (q : T ⟶ singularSpace P)
  (π : C(P × B, Planes r e n)) (πX : C(X, Planes r e n)) (b : C(P × B, X))
  (hb : ∀ z, πX (b z) = π z) {Z : Local.Diagram (e + n)} (c : HigherBord.IntN (e + n) ⟶ Z)
  (θ : singularSpace B ⊗ T ≅ E) {p : E ⟶ T} (hθ : θ.hom ≫ p = snd (singularSpace B) T)
  (j : L ⟶ singularSpace X) (i : E ⟶ L) (hij : i ≫ j = θ.inv ≫ bandSimplices q b)
  {label : Conf ⟶ T} (g : Conf ⟶ bandFibre q π c) (hg : g ≫ bandFibreLabel q π c = label)

/-- Configurations compared by a fibration are read on the band by a fibration. -/
theorem fibration_alongBandValues (hg' : Fibration g) (hZ : Local.IsTarget Z) :
    Fibration (alongBandValues q π πX b hb c θ hθ j i hij g hg) :=
  @fibration_toBandValues _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hg hg'
    (fibration_bandValue_bandMembersAlong c q π πX b hb θ.inv (sphereBand_proj θ hθ) hij hZ)

end Along

variable {k n m : ℕ} {T : SSet.{0}} {B₀ : Type} [TopologicalSpace B₀]
  (q : T ⟶ ContinuousMap.yonedaPresheaf extSimplexTop B₀)
  (π : C(B₀ × Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1, Planes 0 k n))
  (b : C(B₀ × Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1, SlicedLabel 0 k n))
  (hb : ∀ z, labelPlane 0 k n (b z) = π z)
  (C : NUpleSimplicialSpace.{0} (k + (n + 1))) (x : C.Obj)
  {M : SSet.{0}} {Lab Disc Band : M.Subcomplex} (hBL : Band ≤ Lab) (hBD : Band ≤ Disc)
  (proj : (Disc : SSet.{0}) ⟶ T)
  (labelRead : (Lab : SSet.{0}) ⟶ singularSpace (SlicedLabel 0 k n))
  (θ : singularSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) ⊗ T ≅ (Band : SSet.{0}))
  (hθ : θ.hom ≫ SSet.Subcomplex.homOfLE hBD ≫ proj = snd _ T)
  (hread : SSet.Subcomplex.homOfLE hBL ≫ labelRead =
    θ.inv ≫ bandSimplices (q ≫ extSing.toSing B₀) b)

/-- **The configurations of a step over an object are read on their band by a fibration.** -/
theorem fibration_timedBandValues (hC : IsNUpleSegal C) (hK : ∀ d, SSet.KanComplex (C.obj d)) :
    Fibration (timedBandValues q π b hb C x hBL hBD proj labelRead θ hθ hread) := by
  have hZ := (Local.isTarget_replacement hC hK).appendZero
  exact fibration_alongBandValues _ π (labelPlane 0 k n) b hb _ θ hθ labelRead _ hread _ _
    (fibration_bandCompare q π C x hC hK) hZ

end TangleGeneral
