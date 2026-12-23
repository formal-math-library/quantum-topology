import Canon.TangleGeneral.Assembly.Proofs.StepPoleValues
import Canon.TangleGeneral.Descent.Proofs.ReadingDescent
import Canon.TangleGeneral.Values.Proofs.BaseStep.SphereStep
import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandUpperStrict
import Canon.TangleGeneral.Values.Proofs.Hemispheres.HalfFraming
import Canon.TangleGeneral.Values.Proofs.Hemispheres.HalfSub

/-!
# Values at a pole of theories on the sphere

When the slice at a vertex is the labelled sphere, theories on the sphere are configurations over
the vertex.  At a point off the upper pole the tangles labelled at the point are those labelled in
the lower half up to levelwise weak equivalence, so the values there are those of the restrictions
to this half.

## Main definitions

* `TangleGeneral.Values.pointInHalf`: the tangles labelled at a point of a half, in the half.
* `TangleGeneral.sphereConfigurations`: theories on the sphere as configurations over a vertex.
* `TangleGeneral.sphereTheories`, `halfToPoint`: theories on the sphere and a half, transposed.
* `TangleGeneral.halfValue`: values at a point of theories on the lower half.

## Main results

* `TangleGeneral.sphereConfigurations_bandValue`: **values are those of the lower half.**
* `TangleGeneral.isWeakEquivalence_halfValue`: **a weak equivalence.**
* `TangleGeneral.isWeakEquivalence_capPairs_bandValue`: **values at a pole of universal caps.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherBord HigherTangle HigherCat TangleGeneral.Labels
open TangleGeneral.Slices (forgetTime)
open TangleGeneral.Glued
open TangleGeneral.Descent (singularSpace singPlanes pointVertex)
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

namespace Values

variable {c m : ℕ} (v : RadiusSphere m) (p : offPole m v)

/-- The tangles labelled at a point of a half, in the tangles labelled in the half. -/
def pointInHalf {π₀ : C(PUnit.{1}, RealGrassmannian (0 + (c + 1)) (SliceSpace c m))}
    (h : ∀ u, spherePlane c m p.1 = π₀ u) :
    Labelled (pathStart π₀) ⟶ (halfSub c m v).toDiagram :=
  Labelled.map (pathMap (π' := spherePlaneOn c m (offPole m v)) (ContinuousMap.const PUnit p) h)
    (fun _ ↦ rfl) ≫ toHalfSub v c

variable {π₀ : C(PUnit.{1}, RealGrassmannian (0 + (c + 1)) (SliceSpace c m))}
  (h : ∀ u, spherePlane c m p.1 = π₀ u)

/-- In the sphere they are those labelled at the point. -/
theorem pointInHalf_ι :
    pointInHalf v p h ≫ (halfSub c m v).ι =
      Labelled.map (pathMap (π' := spherePlane c m) (ContinuousMap.const PUnit p.1) h)
        fun _ ↦ rfl :=
  (Category.assoc _ _ _).trans
    (diagram_hom_ext fun _ _ _ ↦ LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl)

/-- They keep the empty tangles. -/
theorem emptyLabelled_pointInHalf
    (hv : labelSub (pathStart (spherePlane c m)) (bandLabels c m) ≤ halfSub c m v) :
    emptyLabelled (pathStart π₀) ≫ pointInHalf v p h = emptyBand c m ≫ Local.Sub.homOfLE hv := by
  refine (cancel_mono (halfSub c m v).ι).1 ?_
  rw [Category.assoc, pointInHalf_ι, emptyBand_ι]
  exact emptyLabelled_map _ _

/-- **They are those of the half up to levelwise weak equivalence.** -/
theorem isWeakEquivalence_pointInHalf (K : (Fin ((c + 1) + m) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((pointInHalf v p h).app K) := by
  have := isIso_toHalfSub (c := c) v
  rw [pointInHalf, NatTrans.comp_app]
  exact (isWeakEquivalence_pathMap_of_retraction (π := spherePlaneOn c m (offPole m v))
    (π' := π₀) (ContinuousMap.const PUnit p) h (ContinuousMap.const _ PUnit.unit) (fun _ ↦ rfl)
    (poleRetraction v p) (fun y ↦ (poleRetraction_spec v p y 0).1)
    (fun y ↦ (poleRetraction_spec v p y 0).2.1)
    (fun u _ ↦ (poleRetraction_spec v p p u).2.2) K).comp
      (HigherCat.isWeakEquivalence_of_isIso ((toHalfSub v c).app K))

end Values

section Truncation

variable {c m : ℕ} (C : NUpleSimplicialSpace.{0} (c + 1 + (m + 1 + 1))) (x : C.Obj)

/-- **Theories on the sphere, in the truncation.** -/
def sphereTheories :
    Values.basedSphere c m (Canon.InjectiveReplacement.obj C)
        (imageObj (Canon.InjectiveReplacement.unit C) x) ⟶
      Descent.theories (truncatedBase (e := c + 1) (n := m + 1) C x)
        (Values.spherePlane c (m + 1)) :=
  Values.strictTranspose (emptyLabelled (pathStart (Values.spherePlane c (m + 1)))) _ _

/-- They are all the theories there. -/
instance isIso_sphereTheories : IsIso (sphereTheories C x) :=
  Values.isIso_strictTranspose (emptyLabelled (pathStart (Values.spherePlane c (m + 1))))
    (Canon.InjectiveReplacement.obj C) (imageObj (Canon.InjectiveReplacement.unit C) x)

variable (v : Values.RadiusSphere (m + 1))
  (hv : labelSub (pathStart (Values.spherePlane c (m + 1))) (Values.bandLabels c (m + 1)) ≤
    Values.halfSub c (m + 1) v)
  (p : Values.offPole (m + 1) v) {π₀ : C(PUnit.{1}, Descent.Planes 0 (c + 1) (m + 1))}
  (hp : ∀ u, Values.spherePlane c (m + 1) p.1 = π₀ u)

/-- **Theories on a half, at a point of it.** -/
def halfToPoint :
    Values.basedHalf c m (Canon.InjectiveReplacement.obj C)
        (imageObj (Canon.InjectiveReplacement.unit C) x) v hv ⟶
      Descent.theories (truncatedBase (e := c + 1) (n := m + 1) C x) π₀ :=
  Values.strictTranspose (Values.emptyBand c (m + 1) ≫ Local.Sub.homOfLE hv) _ _ ≫
    Values.strictRestrict (Values.pointInHalf v p hp)
      (Values.emptyLabelled_pointInHalf v p hp hv) _ _

/-- **Restriction to a half, then to its point, is restriction to the point.** -/
theorem restrictToHalf_halfToPoint :
    Values.restrictToHalf c m (Canon.InjectiveReplacement.obj C)
        (imageObj (Canon.InjectiveReplacement.unit C) x) v hv ≫ halfToPoint C x v hv p hp =
      sphereTheories C x ≫ Descent.restrictTheories _ (ContinuousMap.const PUnit p.1) hp := by
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (Values.strictRestrict_strictTranspose (Values.halfSub c (m + 1) v).ι
      (Values.emptyBand_ι c (m + 1) hv) (Values.emptyHalfSlices_ι c m v hv)
      (Canon.InjectiveReplacement.obj C) (imageObj (Canon.InjectiveReplacement.unit C) x)))).trans
    ((Category.assoc _ _ _).trans (congrArg (sphereTheories C x ≫ ·) ?_))
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans ?_)))
  refine Eq.trans ?_ (Descent.restrictTheories_ι _ _ hp).symm
  exact (Category.assoc _ _ _).trans (congrArg (pullback.fst _ _ ≫ ·)
    ((mapSpace.precomp_comp _ _ _).symm.trans
      (congrArg (mapSpace.precomp · _) (Values.pointInHalf_ι v p hp))))

/-- **It is a weak equivalence.** -/
theorem isWeakEquivalence_halfToPoint (hC : HigherCat.IsNUpleSegal C)
    (hK : ∀ d, SSet.KanComplex (C.obj d)) :
    Canon.IsWeakEquivalence (halfToPoint C x v hv p hp) := by
  have hZ := (Local.isTarget_replacement hC hK).appendZero
  let i := Values.emptyBand c (m + 1) ≫ Local.Sub.homOfLE hv
  have : Mono i := mono_of_mono_fac (Values.emptyBand_ι c (m + 1) hv)
  have : Fibration (mapSpace.precomp i ((NUpleSimplicialSpace.truncation (c + 1 + (m + 1)) 1).obj
      (Canon.InjectiveReplacement.obj C))) := mapSpace.fibration_precomp i hZ.fibrant
  have : Fibration (mapSpace.precomp (emptyLabelled (pathStart π₀))
      ((NUpleSimplicialSpace.truncation (c + 1 + (m + 1)) 1).obj
        (Canon.InjectiveReplacement.obj C))) := mapSpace.fibration_precomp _ hZ.fibrant
  have : SSet.KanComplex (mapSpace (IntN (c + 1 + (m + 1)))
      ((NUpleSimplicialSpace.truncation (c + 1 + (m + 1)) 1).obj
        (Canon.InjectiveReplacement.obj C))) := mapSpace.kanComplex hZ.fibrant
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := HigherCat.kanComplex_stdSimplex_zero
  unfold halfToPoint
  refine (@Canon.IsWeakEquivalence.of_isIso _ _ _ (Values.isIso_strictTranspose _ _ _)).comp ?_
  exact Canon.IsWeakEquivalence.pullback_map _ _
    (mapSpace.isWeakEquivalence_precomp_of_levelwise (fun K ↦
      (HigherCat.Bridge.isWeakEquivalence_iff _).2
        (Values.isWeakEquivalence_pointInHalf v p hp K)) hZ.fibrant)
    (.of_isIso (𝟙 _)) (.of_isIso (𝟙 _))

end Truncation

variable {c m : ℕ} {T : SSet.{0}} {P B : Type} [TopologicalSpace P] [TopologicalSpace B]
  (q : T ⟶ ContinuousMap.yonedaPresheaf extSimplexTop P)
  (π : C(P × B, Descent.Planes 0 (c + 1) (m + 1))) (t : T _⦋0⦌)
  (φ : B ≃ₜ Values.RadiusSphere (m + 1))
  (hφ : ∀ y, Values.spherePlane c (m + 1) (φ y) = extSlicePlanes q π t y)
  (C : NUpleSimplicialSpace.{0} (c + 1 + (m + 1 + 1))) (x : C.Obj)

/-- Maps of the slice to the sphere keep the empty tangles. -/
theorem sphereSlice_empty :
    Functor.whiskerLeft (forgetTime (c + 1) (m + 1))
        (emptyLabelled (pathStart (extSlicePlanes q π t))) ≫
      Functor.whiskerLeft (forgetTime (c + 1) (m + 1))
        (Labelled.map (a := pathStart (extSlicePlanes q π t))
          (a' := pathStart (Values.spherePlane c (m + 1)))
          (pathMap (φ : C(B, Values.RadiusSphere (m + 1))) hφ) fun _ ↦ rfl) =
      Values.emptySphereSlices c m :=
  (Functor.whiskerLeft_comp _ _ _).symm.trans
    (congrArg (Functor.whiskerLeft _) (emptyLabelled_map _ _))

/-- Theories on the sphere, as theories on the slice. -/
def sphereSlice :
    Values.basedSphere c m (Canon.InjectiveReplacement.obj C)
        (imageObj (Canon.InjectiveReplacement.unit C) x) ⟶
      Values.strictBased (Functor.whiskerLeft (forgetTime (c + 1) (m + 1))
          (emptyLabelled (pathStart (extSlicePlanes q π t))))
        (Canon.InjectiveReplacement.obj C) (imageObj (Canon.InjectiveReplacement.unit C) x) :=
  Values.strictRestrict (i := Values.emptySphereSlices c m)
    (i' := Functor.whiskerLeft (forgetTime (c + 1) (m + 1))
      (emptyLabelled (pathStart (extSlicePlanes q π t))))
    (Functor.whiskerLeft (forgetTime (c + 1) (m + 1))
      (Labelled.map (a := pathStart (extSlicePlanes q π t))
        (a' := pathStart (Values.spherePlane c (m + 1)))
        (pathMap (φ : C(B, Values.RadiusSphere (m + 1))) hφ) fun _ ↦ rfl))
    (sphereSlice_empty q π t φ hφ) _ _

/-- In the truncation they are restriction along the homeomorphism. -/
theorem sphereSlice_poleTheories :
    sphereSlice q π t φ hφ C x ≫ poleTheories q π t C x =
      sphereTheories C x ≫ Descent.restrictTheories _ (φ : C(B, Values.RadiusSphere (m + 1)))
        (π := slicePlanes (q ≫ extSing.toSing P) π t) hφ :=
  Values.strictRestrict_strictTranspose
    (Labelled.map (a := pathStart (extSlicePlanes q π t))
      (a' := pathStart (Values.spherePlane c (m + 1)))
      (pathMap (φ : C(B, Values.RadiusSphere (m + 1))) hφ) fun _ ↦ rfl)
    (emptyLabelled_map _ _) (sphereSlice_empty q π t φ hφ) _ _

/-- They are all the theories there. -/
instance isIso_sphereSlice : IsIso (sphereSlice q π t φ hφ C x) := by
  have := Descent.isIso_restrictTheories (truncatedBase (e := c + 1) (n := m + 1) C x)
    (π := slicePlanes (q ≫ extSing.toSing P) π t) φ hφ
  have : IsIso (sphereSlice q π t φ hφ C x ≫ poleTheories q π t C x) := by
    rw [sphereSlice_poleTheories]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (poleTheories q π t C x)

/-- **Theories on the sphere as configurations over a vertex.** -/
def sphereConfigurations :
    Values.basedSphere c m (Canon.InjectiveReplacement.obj C)
        (imageObj (Canon.InjectiveReplacement.unit C) x) ⟶
      pullback (timedFibreLabel q π C x) (SSet.const (X := Δ[0]) t) :=
  sphereSlice q π t φ hφ C x ≫ poleConfigurations q π t C x

/-- **It is a weak equivalence.** -/
theorem isWeakEquivalence_sphereConfigurations (hC : HigherCat.IsNUpleSegal C)
    (hK : ∀ d, SSet.KanComplex (C.obj d)) :
    Canon.IsWeakEquivalence (sphereConfigurations q π t φ hφ C x) :=
  (Canon.IsWeakEquivalence.of_isIso _).comp (isWeakEquivalence_poleConfigurations q π t C x hC hK)

omit t φ hφ

variable {E : SSet.{0}} {X : Type} [TopologicalSpace X]
  (πX : C(X, Descent.Planes 0 (c + 1) (m + 1))) (b : C(P × B, X)) (hb : ∀ z, πX (b z) = π z)
  (u : E ⟶ singularSpace B ⊗ T) {p : E ⟶ T} (hp : p = u ≫ snd (singularSpace B) T)
  {ψ : E ⟶ singularSpace X} (hψ : ψ = u ≫ bandSimplices (q ≫ extSing.toSing P) b)
  (a : E _⦋0⦌) (w : C(PUnit, B))
  (hw : (TopCat.toSSet.map (TopCat.ofHom w)).app _ pointVertex = (u.app _ a).1)
  (φ : B ≃ₜ Values.RadiusSphere (m + 1))
  (hφ : ∀ y, Values.spherePlane c (m + 1) (φ y) = extSlicePlanes q π (p.app _ a) y)
  (hpole : φ (w PUnit.unit) ∈ Values.offPole (m + 1) (Values.southPole (m + 1)))

/-- **The value at the point of theories on the lower half**, over the point of the band. -/
def halfValue :
    Values.basedHalf c m (Canon.InjectiveReplacement.obj C)
        (imageObj (Canon.InjectiveReplacement.unit C) x) _ (Values.bandSub_le_south c (m + 1)) ⟶
      pullback (pullback.snd (Descent.proj 0 (truncatedBase (e := c + 1) (n := m + 1) C x))
        (ψ ≫ singPlanes πX)) (SSet.const (X := Δ[0]) a) :=
  halfToPoint C x _ (Values.bandSub_le_south c (m + 1)) ⟨φ (w PUnit.unit), hpole⟩
      (π₀ := (slicePlanes (q ≫ extSing.toSing P) π (p.app _ a)).comp w) (fun _ ↦ hφ _) ≫
    Descent.pointValue _ _ ≫
      Descent.pointFibre _ _ a
        (band_point_planes (q ≫ extSing.toSing P) π πX b hb u hp hψ a w hw)

/-- **It is a weak equivalence.** -/
theorem isWeakEquivalence_halfValue (hC : HigherCat.IsNUpleSegal C)
    (hK : ∀ d, SSet.KanComplex (C.obj d)) :
    Canon.IsWeakEquivalence (halfValue q π C x πX b hb u hp hψ a w hw φ hφ hpole) :=
  (isWeakEquivalence_halfToPoint C x _ _ _ _ hC hK).comp
    ((Descent.isWeakEquivalence_pointValue _ _ (Local.isTarget_replacement hC hK).appendZero).comp
      (.of_isIso _))

/-- **Values of theories on the sphere at a pole are those of their restrictions to the lower
half.** -/
theorem sphereConfigurations_bandValue
    (v : pullback (timedFibreLabel q π C x) (SSet.const (X := Δ[0]) (p.app (op ⦋0⦌) a)) ⟶
      pullback (pullback.snd (Descent.proj 0 (truncatedBase (e := c + 1) (n := m + 1) C x))
        (ψ ≫ singPlanes πX)) (SSet.const (X := Δ[0]) a))
    (hv : Values.bandFibre (pullback.condition (f := timedFibreLabel q π C x) (g := p)).symm a ≫
        v =
      pullback.map _ _ _ _
        (toBandValues (truncatedBase (e := c + 1) (n := m + 1) C x)
          (baseOver (bandBase (q ≫ extSing.toSing P) π)) p (ψ ≫ singPlanes πX)
          (bandMembersAlong (q ≫ extSing.toSing P) π πX b hb u hp hψ)
          (membersBase_bandMembersAlong (q ≫ extSing.toSing P) π πX b hb u hp hψ)
          (bandCompare q π C x) (bandCompare_label q π C x))
        (𝟙 _) (𝟙 _) ((Category.comp_id _).trans (toBandValues_snd _ _ _ _ _ _ _ _).symm)
        (by simp)) :
    sphereConfigurations q π (p.app _ a) φ hφ C x ≫ v =
      Values.restrictToHalf c m (Canon.InjectiveReplacement.obj C)
          (imageObj (Canon.InjectiveReplacement.unit C) x) _
          (Values.bandSub_le_south c (m + 1)) ≫
        halfValue q π C x πX b hb u hp hψ a w hw φ hφ hpole := by
  rw [sphereConfigurations, Category.assoc,
    poleConfigurations_bandValue q π C x πX b hb u hp hψ a w hw v hv,
    ← Category.assoc, sphereSlice_poleTheories, halfValue,
    ← Category.assoc (Values.restrictToHalf ..)]
  refine Eq.trans ?_ (congrArg (· ≫ _) (restrictToHalf_halfToPoint C x _ _ _ _).symm)
  simp only [Category.assoc]
  refine congrArg (sphereTheories C x ≫ ·) ((Category.assoc _ _ _).symm.trans ?_)
  exact congrArg (· ≫ _) (Descent.restrictTheories_comp _ _ _ _ _ _)

include hb hp hψ hw hpole in
/-- **The value at a pole is a weak equivalence on boundaries with a universal cap**, as these are
the theories on the lower half. -/
theorem isWeakEquivalence_capPairs_bandValue (hQ : Values.SphereCaps c m)
    (hX : IsTangleTarget (c + 1) (N := c + 1 + m + 2) (Canon.InjectiveReplacement.obj C))
    (hC : HigherCat.IsNUpleSegal C) (hK : ∀ d, SSet.KanComplex (C.obj d))
    (hY : Values.IsPlane (Values.basedPlane (c + 1 + m) (Canon.InjectiveReplacement.obj C)
      (imageObj (Canon.InjectiveReplacement.unit C) x)))
    (v : pullback (timedFibreLabel q π C x) (SSet.const (X := Δ[0]) (p.app (op ⦋0⦌) a)) ⟶
      pullback (pullback.snd (Descent.proj 0 (truncatedBase (e := c + 1) (n := m + 1) C x))
        (ψ ≫ singPlanes πX)) (SSet.const (X := Δ[0]) a))
    (hv : Values.bandFibre (pullback.condition (f := timedFibreLabel q π C x) (g := p)).symm a ≫
        v =
      pullback.map _ _ _ _
        (toBandValues (truncatedBase (e := c + 1) (n := m + 1) C x)
          (baseOver (bandBase (q ≫ extSing.toSing P) π)) p (ψ ≫ singPlanes πX)
          (bandMembersAlong (q ≫ extSing.toSing P) π πX b hb u hp hψ)
          (membersBase_bandMembersAlong (q ≫ extSing.toSing P) π πX b hb u hp hψ)
          (bandCompare q π C x) (bandCompare_label q π C x))
        (𝟙 _) (𝟙 _) ((Category.comp_id _).trans (toBandValues_snd _ _ _ _ _ _ _ _).symm)
        (by simp)) :
    Canon.IsWeakEquivalence ((CobordismLow.Local.capPairs
      (Values.sphereBoundary c m (Canon.InjectiveReplacement.obj C)
        (imageObj (Canon.InjectiveReplacement.unit C) x))
      (mapSpace.precomp (Values.shapeMap CobordismLow.Local.cornerBoundary_le) _)
      (Values.capClasses hY)).ι ≫
        pullback.fst _ _ ≫ sphereConfigurations q π (p.app _ a) φ hφ C x ≫ v) := by
  rw [sphereConfigurations_bandValue q π C x πX b hb u hp hψ a w hw φ hφ hpole v hv]
  have h := (hQ _ hX (Canon.InjectiveReplacement.isInjectivelyFibrant hK) _ hY).comp
    (isWeakEquivalence_halfValue q π C x πX b hb u hp hψ a w hw φ hφ hpole hC hK)
  simpa only [Category.assoc] using h

end TangleGeneral
