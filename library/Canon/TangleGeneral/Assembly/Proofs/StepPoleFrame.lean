import Canon.TangleGeneral.Assembly.Proofs.StepPoleEnd
import Canon.TangleGeneral.Assembly.Proofs.StepPoleSphere
import Canon.TangleGeneral.Assembly.Proofs.StepPoleRound
import Canon.TangleGeneral.Assembly.Proofs.StepPoleStart
import Canon.TangleGeneral.Assembly.Proofs.StepCapDiscsValues

/-!
# The configurations at a pole over a round frame

Over a family of frames with a round start the slice of the band is the labelled sphere.  So
theories on the sphere are the configurations there, and their straight values move, along the
move of the members, to the boundaries of caps read from the theories.  Every component of the band
has a lower pole over such a frame.

## Main definitions

* `TangleGeneral.Values.roundHomeo e`: the parameters of the sphere as directions.
* `TangleGeneral.roundConfigurations`: theories on the sphere as configurations over a round frame.
* `TangleGeneral.roundHomotopy`: their straight values moved to the boundaries of caps.

## Main results

* `TangleGeneral.isWeakEquivalence_roundConfigurations`, `ι₀_roundHomotopy`, `ι₁_roundHomotopy`.
* `TangleGeneral.exists_lowerPole`: **every component has one, over sheared frames.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HigherBord HigherCat HigherTangle TangleGeneral.Labels
open TangleGeneral.Slices (forgetTime)
open TangleGeneral.Glued
open TangleGeneral.Descent (pointVertex)
open TangleGeneral.Local (Diagram prism)
open TangleGeneral.Values (roundMap IsRoundStart poleFrame)
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

namespace Values

variable {n : ℕ} (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))

/-- **The parameters of the sphere as directions.** -/
def roundHomeo : Higher.CapSphere n ≃ₜ RadiusSphere n where
  toFun := roundMap e
  invFun := roundMap e.symm
  left_inv w := Subtype.ext (e.symm_apply_apply w.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)
  continuous_toFun := (roundMap e).continuous
  continuous_invFun := (roundMap e.symm).continuous

end Values

/-- A map from the point carries its vertex to the vertex of its value. -/
theorem map_pointVertex {X : Type} [TopologicalSpace X] (y : X) :
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const PUnit y))).app _ pointVertex =
      (TopCat.toSSetObj₀Equiv (X := TopCat.of X)).symm y := by
  refine (TopCat.toSSetObj₀Equiv (X := TopCat.of X)).injective ?_
  rw [Equiv.apply_symm_apply]
  rfl

section Boundary

variable {c m : ℕ} {T : SSet.{0}} {P B : Type} [TopologicalSpace P] [TopologicalSpace B]
  (q : T ⟶ ContinuousMap.yonedaPresheaf extSimplexTop P)
  (π : C(P × B, Descent.Planes 0 (c + 1) (m + 1))) (t : T _⦋0⦌)
  (φ : B ≃ₜ Values.RadiusSphere (m + 1))
  (hφ : ∀ y, Values.spherePlane c (m + 1) (φ y) = extSlicePlanes q π t y)
  (C : NUpleSimplicialSpace.{0} (c + 1 + (m + 1 + 1))) (x : C.Obj)
  {A : Diagram (c + 1 + (m + 1 + 1))} (a : elementDegree T ⋙ prism A ⟶ timedBandLabels q π)

/-- **The straight values of theories on the sphere at a pole** are restrictions along the member
on the slice, carried to the sphere. -/
theorem sphereConfigurations_value :
    sphereConfigurations q π t φ hφ C x ≫ pullback.fst _ _ ≫ timedFibreι q π C x ≫
        straightValue q π a (Canon.InjectiveReplacement.obj C) =
      pullback.fst _ _ ≫ mapSpace.precomp (poleMember q π t a ≫
        Functor.whiskerLeft (forgetTime (c + 1) (m + 1))
          (Labelled.map (pathMap (π' := Values.spherePlane c (m + 1))
            (φ : C(B, Values.RadiusSphere (m + 1))) hφ) fun _ ↦ rfl))
        (Canon.InjectiveReplacement.obj C) := by
  refine ((Category.assoc _ _ _).trans (congrArg (sphereSlice q π t φ hφ C x ≫ ·)
    (poleConfigurations_value q π t a C x))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
    ((Category.assoc _ _ _).trans (congrArg (pullback.fst _ _ ≫ ·) ?_)))
  exact (mapSpace.precomp_comp _ _ _).symm

end Boundary

variable {c m : ℕ} {t : (Higher.smoothFrameSet (c + 1) (m + 1) : SSet.{0}) _⦋0⦌}
  {e : EuclideanSpace ℝ (Fin (m + 1 + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1 + 1))}
  (he : IsRoundStart (poleFrame t) e)

include he in
/-- **The slice over a round start is the sphere.** -/
theorem spherePlane_roundHomeo (y : Higher.CapSphere (m + 1)) :
    Values.spherePlane c (m + 1) (Values.roundHomeo e y) =
      extSlicePlanes (Higher.smoothFrameSet (c + 1) (m + 1)).ι Higher.capBandPlanes t y :=
  Values.spherePlane_roundMap he y

variable (C : NUpleSimplicialSpace.{0} (c + 1 + (m + 1 + 1))) (x : C.Obj)

/-- **Theories on the sphere as configurations over a round frame.** -/
abbrev roundConfigurations :=
  sphereConfigurations (Higher.smoothFrameSet (c + 1) (m + 1)).ι
    (Higher.capBandPlanes (k := c + 1) (n := m + 1)) t (Values.roundHomeo e)
    (spherePlane_roundHomeo he) C x

/-- **They are all the configurations there**, up to weak equivalence. -/
theorem isWeakEquivalence_roundConfigurations (hC : HigherCat.IsNUpleSegal C)
    (hK : ∀ d, SSet.KanComplex (C.obj d)) :
    Canon.IsWeakEquivalence (roundConfigurations he C x) :=
  isWeakEquivalence_sphereConfigurations _ _ _ _ _ C x hC hK

/-- **The straight values moved to the boundaries of caps.** -/
def roundHomotopy :
    Values.basedSphere c m (Canon.InjectiveReplacement.obj C)
        (imageObj (Canon.InjectiveReplacement.unit C) x) ⊗ Δ[1] ⟶
      mapSpace (representableBoundary.{0} (HigherCat.cellIndex (c + 1 + m + 2) (c + 1 + m + 2)))
        (Canon.InjectiveReplacement.obj C) :=
  pullback.fst _ _ ▷ Δ[1] ≫
    mapSpace.precompHomotopy (Values.poleMove c m) (Canon.InjectiveReplacement.obj C)

/-- **It starts at the straight values** of the configurations. -/
theorem ι₀_roundHomotopy :
    SSet.ι₀ ≫ roundHomotopy C x =
      roundConfigurations he C x ≫ pullback.fst _ _ ≫
        timedFibreι (Higher.smoothFrameSet (c + 1) (m + 1)).ι Higher.capBandPlanes C x ≫
        straightValue (Higher.smoothFrameSet (c + 1) (m + 1)).ι Higher.capBandPlanes
          (Higher.capBoundaryMembers (c + 1) (m + 1)) (Canon.InjectiveReplacement.obj C) := by
  refine Eq.trans ?_ (sphereConfigurations_value (Higher.smoothFrameSet (c + 1) (m + 1)).ι
    Higher.capBandPlanes t (Values.roundHomeo e) (spherePlane_roundHomeo he) C x
    (Higher.capBoundaryMembers (c + 1) (m + 1))).symm
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (pullback.fst _ _ ≫ ·)
    (mapSpace.ι₀_precompHomotopy (Values.poleMove_zero he) _)

/-- **It ends at the boundaries of caps.** -/
theorem ι₁_roundHomotopy :
    SSet.ι₁ ≫ roundHomotopy C x =
      Values.cellBoundary (Values.sphereBoundary c m (Canon.InjectiveReplacement.obj C)
          (imageObj (Canon.InjectiveReplacement.unit C) x))
        (Values.sphereBoundary_base c m _ _) := by
  refine Eq.trans ?_ (Values.cellBoundary_sphereBoundary c m _ _).symm
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg (pullback.fst _ _ ≫ ·)
    (mapSpace.ι₁_precompHomotopy (Values.poleMove_one (c := c) (m := m)) _)

variable (e) in
/-- **The lower pole over a frame.** -/
abbrev lowerPole (t : (Higher.smoothFrameSet (c + 1) (m + 1) : SSet.{0}) _⦋0⦌) :
    (capBandPart (c + 1) (m + 1) : SSet.{0}) _⦋0⦌ :=
  bandPole ((Values.roundHomeo e).symm (Values.southPole (m + 1))) t

/-- **Every component of the band has a lower pole over a round start of sheared frames.** -/
theorem exists_lowerPole (s : (capBandPart (c + 1) (m + 1) : SSet.{0}) _⦋0⦌) :
    ∃ (r : (Higher.rowFrameSet (c + 1) (m + 1) (0 : Fin (m + 2)) : SSet.{0}) _⦋0⦌)
      (e : EuclideanSpace ℝ (Fin (m + 1 + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1 + 1))),
      SSet.π₀.mk (lowerPole e ((Higher.shearedFrames 0).app (op ⦋0⦌) r)) = SSet.π₀.mk s ∧
        IsRoundStart (poleFrame ((Higher.shearedFrames 0).app (op ⦋0⦌) r)) e := by
  obtain ⟨r, hr, e, he⟩ := exists_bandPole_round ((Values.roundHomeo
    (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin (m + 1 + 1))))).symm
      (Values.southPole (m + 1))) s
  refine ⟨r, e, Eq.trans ?_ hr, he⟩
  conv_rhs => rw [← π₀_mk_bandPole ((Values.roundHomeo e).symm (Values.southPole (m + 1)))
    (bandPole _ _), bandPole_proj]

end TangleGeneral
