/-
The sphere with four standard points as two glued spheres, cut along the circle between the pairs.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Separation.Points
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.StandardSpheres.Glueing

/-!
# The glueing which separates the first and last of four points from the middle ones

Two spheres with three standard points each, glued at the last point of the first and the first
point of the second, are the sphere with four standard points; the seam is the great circle
`x₁ = x₂`, and the collapse is given by formulas, so that the positions of all points are known.

## Main definitions and results

* `FarTopology.ConformalBlocks.Separation.glueing`: the glueing.
* `FarTopology.ConformalBlocks.Separation.range_seam_glueing`, `exists_collapse_eq_inl_iff`.
-/

open BordismB BordismB.MarkedSurface BordismB.SphereTorus AlgebraicTopology Manifold Set
open FarTopology.ConformalBlocks.StandardSpheres (Sphere2 E3 height fold)
open scoped Manifold ContDiff Topology

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace FarTopology.ConformalBlocks.Separation

/-- The two spheres with three points each. -/
abbrev twoSpheres : MarkedSurface := (standardSphere 3).union (standardSphere 3)

/-- The glued point of the first sphere. -/
abbrev glueFirst : twoSpheres.points :=
  sumInl (standardSphere 3) (standardSphere 3) (standardNumbering 3 2)

/-- The glued point of the second sphere. -/
abbrev glueSecond : twoSpheres.points :=
  sumInr (standardSphere 3) (standardSphere 3) (standardNumbering 3 0)

/-- The frame at the glued point of the first sphere. -/
def frameFirst : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  northFrame.trans
    (lowerTurn.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero north).toLinearEquiv

/-- The frame at the glued point of the second sphere. -/
def frameSecond : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  southFrame.trans
    (upperTurn.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero south).toLinearEquiv

/-- The linear map between the tangent planes at the glued points. -/
def glueEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (frameFirst.symm.trans planeReflection).trans frameSecond

/-- The glueing map. -/
def glueMap : Module.RaySpace (TangentSpace (𝓡 2) (glueFirst : twoSpheres.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (glueSecond : twoSpheres.surface.carrier)) :=
  fun r => Module.Ray.map glueEquiv r

/-- The collapse. -/
def collapseMap (x : Sphere2) : Sphere2 ⊕ Sphere2 :=
  Sum.map lowerTurn upperTurn (StandardSpheres.collapse (eighth x))

/-- The seam. -/
def seamMap (u : Module.RaySpace (EuclideanSpace ℝ (Fin 2))) : Sphere2 :=
  eighth.symm (StandardSpheres.seamAt frameFirst u)

/-- The frame at the first glued point is the differential of its coordinates. -/
theorem frameFirst_apply (v : EuclideanSpace ℝ (Fin 2)) :
    frameFirst v = mfderiv (𝓡 2) (𝓡 2) (lowerTurn ∘ northChart) 0 v := by
  have h := mfderiv_comp_apply (0 : EuclideanSpace ℝ (Fin 2))
    (lowerTurn.mdifferentiable Morphism.infty_ne_zero (northChart 0))
    (contMDiff_northChart.mdifferentiableAt (by simp)) v
  rw [northChart_zero] at h
  refine Eq.trans ?_ h.symm
  show lowerTurn.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero north (northFrame v) = _
  rw [northFrame_apply]
  rfl

/-- The frame at the second glued point is the differential of its coordinates. -/
theorem frameSecond_apply (v : EuclideanSpace ℝ (Fin 2)) :
    frameSecond v = mfderiv (𝓡 2) (𝓡 2) (upperTurn ∘ southChart) 0 v := by
  have h := mfderiv_comp_apply (0 : EuclideanSpace ℝ (Fin 2))
    (upperTurn.mdifferentiable Morphism.infty_ne_zero (southChart 0))
    (contMDiff_southChart.mdifferentiableAt (by simp)) v
  rw [southChart_zero] at h
  refine Eq.trans ?_ h.symm
  show upperTurn.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero south (southFrame v) = _
  rw [southFrame_apply]
  rfl

/-- The frames carry the first direction to the standard rays. -/
theorem rayMap_frames :
    Module.Ray.map frameFirst (planeRay 0) =
      rayOfNeZero ℝ (standardVector 3 2 : EuclideanSpace ℝ (Fin 2))
        (standardVector_ne_zero 3 2) ∧
    Module.Ray.map frameSecond (planeRay 0) =
      rayOfNeZero ℝ (standardVector 3 0 : EuclideanSpace ℝ (Fin 2))
        (standardVector_ne_zero 3 0) := by
  obtain ⟨a, ha, h₁⟩ := exists_mfderiv_lowerTurn_northChart
  obtain ⟨b, hb, h₂⟩ := exists_mfderiv_upperTurn_southChart
  constructor <;> rw [planeRay, Module.Ray.map_apply] <;> refine (ray_eq_iff _ _).2 ?_
  · rw [(frameFirst_apply (polar 1 0)).trans h₁]
    exact SameRay.sameRay_pos_smul_left (R := ℝ) (S := ℝ) _ ha
  · rw [(frameSecond_apply (polar 1 0)).trans h₂]
    exact SameRay.sameRay_pos_smul_left (R := ℝ) (S := ℝ) _ hb

/-- The ray at a standard point is the meridian towards the north. -/
theorem standardRay_standardNumbering (n : ℕ) (k : Fin n) :
    standardRay n (standardNumbering n k) =
      rayOfNeZero ℝ (standardVector n k : EuclideanSpace ℝ (Fin 2))
        (standardVector_ne_zero n k) := by
  have key : ∀ (p : standardPoints n) (i : Fin n), (standardNumbering n).symm p = i →
      standardRay n p = rayOfNeZero ℝ (standardVector n i : EuclideanSpace ℝ (Fin 2))
        (standardVector_ne_zero n i) := by
    intro p i h
    subst h
    rfl
  exact key _ k ((standardNumbering n).symm_apply_apply k)

/-- The glueing map in directions. -/
theorem glueMap_rayMap (θ : ℝ) :
    glueMap (Module.Ray.map frameFirst (planeRay θ)) =
      Module.Ray.map frameSecond (planeRay (-θ)) := by
  rw [← rayMap_planeRay_of_reflection planeReflection planeReflection_apply θ]
  obtain ⟨v, hv, hθ⟩ : ∃ (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0),
      planeRay θ = rayOfNeZero ℝ v hv := ⟨_, _, rfl⟩
  rw [hθ]
  simp only [glueMap, Module.Ray.map_apply, glueEquiv, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  rfl

/-- It is a glueing map. -/
theorem isGlueingMap_glueMap : twoSpheres.IsGlueingMap glueFirst glueSecond glueMap := by
  let oe : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := (Orientation.euclidean 2).toFun 0
  let oa : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    (sphereOrientation 2).toFun (standardPoint 3 2)
  let ob : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    (sphereOrientation 2).toFun (standardPoint 3 0)
  have ha : Orientation.map _ frameFirst oe = oa :=
    (StandardSpheres.map_trans_apply _ _ _).trans
      ((congrArg (Orientation.map _ _) map_northFrame).trans
        (StandardSpheres.map_orientation_of_preservesAt (preserves_turn _ _ north) lowerTurn_north
          _ fun v => rfl))
  have hb : Orientation.map _ frameSecond oe = ob :=
    (StandardSpheres.map_trans_apply _ _ _).trans
      ((congrArg (Orientation.map _ _) map_southFrame).trans
        (StandardSpheres.map_orientation_of_preservesAt (preserves_turn _ _ south) upperTurn_south
          _ fun v => rfl))
  have hr : Orientation.map _ planeReflection oe = -oe :=
    (LinearEquiv.orientationMap_ofPlaneMatrix_eq_neg_iff 1 0 0 (-1) (by norm_num) oe).2
      (by norm_num)
  have hmap : Orientation.map _ glueEquiv oa = -ob := by
    rw [← ha, ← StandardSpheres.map_trans_apply,
      show frameFirst.trans glueEquiv = planeReflection.trans frameSecond from
        LinearEquiv.ext fun v => by simp [glueEquiv],
      StandardSpheres.map_trans_apply, hr, Orientation.map_neg, hb]
  refine ⟨fun h => Sum.inl_ne_inr (congrArg Subtype.val h), glueEquiv, fun r => rfl, hmap, ?_⟩
  obtain ⟨h₁, h₂⟩ := rayMap_frames
  have h := glueMap_rayMap 0
  rw [neg_zero, h₁, h₂] at h
  exact ((congrArg glueMap (standardRay_standardNumbering 3 2)).trans h).trans
    (standardRay_standardNumbering 3 0).symm

/-- The collapse below the circle. -/
theorem collapseMap_of_nonpos {x : Sphere2} (h : height (eighth x) ≤ 0) :
    collapseMap x = Sum.inl (lowerMap x) := by
  rw [collapseMap, StandardSpheres.collapse_of_nonpos h]
  rfl

/-- The collapse above the circle. -/
theorem collapseMap_of_pos {x : Sphere2} (h : 0 < height (eighth x)) :
    collapseMap x = Sum.inr (upperMap x) := by
  rw [collapseMap, StandardSpheres.collapse_of_pos h]
  rfl

/-- The seam is the preimage of the equator. -/
theorem range_seamMap : range seamMap = {x | height (eighth x) = 0} := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    show height (eighth (eighth.symm _)) = 0
    rw [eighth.apply_symm_apply]
    exact (StandardSpheres.range_seamAt frameFirst).le (mem_range_self u)
  · intro hx
    obtain ⟨u, hu⟩ := (StandardSpheres.range_seamAt frameFirst).ge hx
    exact ⟨u, (congrArg eighth.symm hu).trans (eighth.symm_apply_apply x)⟩

/-- The values of the collapse at the four points. -/
theorem collapseMap_standardPoint :
    collapseMap (point 4 0) = Sum.inl (point 3 1) ∧
    collapseMap (point 4 1) = Sum.inr (point 3 1) ∧
    collapseMap (point 4 2) = Sum.inr (point 3 2) ∧
    collapseMap (point 4 3) = Sum.inl (point 3 0) := by
  obtain ⟨h0, h3, h1, h2⟩ := map_standardPoint_four
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [collapseMap_of_nonpos (((height_eighth_standardPoint 0).1.2 (Or.inl rfl)).le)]
    exact congrArg Sum.inl h0
  · rw [collapseMap_of_pos ((height_eighth_standardPoint 1).2.lt_or_gt.resolve_left
      fun h => by simpa using (height_eighth_standardPoint 1).1.1 h)]
    exact congrArg Sum.inr h1
  · rw [collapseMap_of_pos ((height_eighth_standardPoint 2).2.lt_or_gt.resolve_left
      fun h => by simpa using (height_eighth_standardPoint 2).1.1 h)]
    exact congrArg Sum.inr h2
  · rw [collapseMap_of_nonpos (((height_eighth_standardPoint 3).1.2 (Or.inr rfl)).le)]
    exact congrArg Sum.inl h3

/-- Off the seam the collapse is the collapse of the model moved by diffeomorphisms. -/
theorem bijOn_collapseMap : BijOn collapseMap (range seamMap)ᶜ
    {(glueFirst : twoSpheres.surface.carrier), (glueSecond : twoSpheres.surface.carrier)}ᶜ := by
  rw [range_seamMap]
  have h₁ : BijOn eighth {x | height (eighth x) = 0}ᶜ {x | height x = 0}ᶜ :=
    ⟨fun x hx => hx, eighth.injective.injOn, fun y hy =>
      ⟨eighth.symm y, fun h => hy (by simpa using h), eighth.apply_symm_apply y⟩⟩
  have hN : Sum.map lowerTurn upperTurn (Sum.inl north) =
      (Sum.inl (point 3 2) : Sphere2 ⊕ Sphere2) := congrArg Sum.inl lowerTurn_north
  have hS : Sum.map lowerTurn upperTurn (Sum.inr south) =
      (Sum.inr (point 3 0) : Sphere2 ⊕ Sphere2) := congrArg Sum.inr upperTurn_south
  have hψ : Function.Bijective (Sum.map lowerTurn upperTurn) :=
    (lowerTurn.toEquiv.sumCongr upperTurn.toEquiv).bijective
  have h₂ : BijOn (Sum.map lowerTurn upperTurn) {Sum.inl north, Sum.inr south}ᶜ
      ({Sum.inl (point 3 2), Sum.inr (point 3 0)} : Set (Sphere2 ⊕ Sphere2))ᶜ := by
    have h := (hψ.bijOn_univ).subset_left
      (r := ({Sum.inl north, Sum.inr south} : Set (Sphere2 ⊕ Sphere2))ᶜ) (subset_univ _)
    rwa [image_compl_eq hψ, image_pair, hN, hS] at h
  exact h₂.comp (StandardSpheres.bijOn_collapse.comp h₁)

/-- Off the seam the collapse is smooth and preserves the orientation. -/
theorem contMDiffAt_collapseMap {x : Sphere2} (hx : x ∉ range seamMap) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ collapseMap x ∧
      (sphereOrientation 2).PreservesAt ((sphereOrientation 2).sum (sphereOrientation 2))
        collapseMap x := by
  rw [range_seamMap] at hx
  let ψ : (Sphere2 ⊕ Sphere2) ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Sphere2 ⊕ Sphere2) :=
    Diffeomorph.sumCongr lowerTurn upperTurn
  have hd := (StandardSpheres.contMDiffAt_collapse hx).comp x (eighth.contMDiff x)
  refine ⟨(ψ.contMDiff _).comp x hd, ?_⟩
  exact ((Orientation.Preserves.sumMap (preserves_turn _ _) (preserves_turn _ _)) _).comp
    ((StandardSpheres.preservesAt_collapse hx).comp (preserves_rotate _ x)
      ((StandardSpheres.contMDiffAt_collapse hx).mdifferentiableAt (by simp))
      ((eighth.contMDiff x).mdifferentiableAt (by simp)))
    ((ψ.contMDiff _).mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))

/-- The polar coordinates about the seam. -/
theorem exists_polar_collapseMap : ∃ (P Q : EuclideanSpace ℝ (Fin 2) → twoSpheres.surface.carrier)
      (A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ]
        TangentSpace (𝓡 2) (glueFirst : twoSpheres.surface.carrier))
      (B : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ]
        TangentSpace (𝓡 2) (glueSecond : twoSpheres.surface.carrier))
      (Ψ : ℝ × ℝ → Sphere2) (ε : ℝ), 0 < ε ∧
    ContMDiff (𝓡 2) (𝓡 2) ∞ P ∧ P 0 = glueFirst ∧ (∀ v, A v = mfderiv (𝓡 2) (𝓡 2) P 0 v) ∧
    ContMDiff (𝓡 2) (𝓡 2) ∞ Q ∧ Q 0 = glueSecond ∧ (∀ v, B v = mfderiv (𝓡 2) (𝓡 2) Q 0 v) ∧
    (∀ θ, glueMap (Module.Ray.map A (planeRay θ)) = Module.Ray.map B (planeRay (-θ))) ∧
    (∀ θ, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ Ψ (0, θ)) ∧
    (∀ θ, Ψ (0, θ) = seamMap (Module.Ray.map A (planeRay θ))) ∧
    (∀ r θ, 0 < r → r < ε → collapseMap (Ψ (r, θ)) = P (polar r θ)) ∧
    ∀ r θ, -ε < r → r < 0 → collapseMap (Ψ (r, θ)) = Q (polar (-r) (-θ)) := by
  refine ⟨fun w => Sum.inl (lowerTurn (northChart w)), fun w => Sum.inr (upperTurn (southChart w)),
    frameFirst, frameSecond, fun w => eighth.symm (StandardSpheres.seamPolar w), 1, one_pos,
    ContMDiff.inl.comp (lowerTurn.contMDiff.comp contMDiff_northChart), ?_, fun v => ?_,
    ContMDiff.inr.comp (upperTurn.contMDiff.comp contMDiff_southChart), ?_, fun v => ?_,
    glueMap_rayMap, fun θ => ?_, fun θ => ?_, fun r θ hr _ => ?_, fun r θ _ hr => ?_⟩
  · exact congrArg Sum.inl ((congrArg lowerTurn northChart_zero).trans lowerTurn_north)
  · exact (frameFirst_apply v).trans (congrFun (congrArg DFunLike.coe
      (mfderiv_inl_comp (M' := Sphere2) (lowerTurn ∘ northChart) 0)) v).symm
  · exact congrArg Sum.inr ((congrArg upperTurn southChart_zero).trans upperTurn_south)
  · exact (frameSecond_apply v).trans (congrFun (congrArg DFunLike.coe
      (mfderiv_inr_comp (M := Sphere2) (upperTurn ∘ southChart) 0)) v).symm
  · exact (StandardSpheres.isLocalDiffeomorphAt_seamPolar θ).comp (𝓡 2) Sphere2
      (eighth.symm.isLocalDiffeomorph _)
  · exact congrArg eighth.symm (StandardSpheres.seamAt_map frameFirst θ).symm
  · show Sum.map lowerTurn upperTurn (StandardSpheres.collapse (eighth (eighth.symm _))) = _
    rw [eighth.apply_symm_apply, StandardSpheres.collapse_seamPolar_of_pos hr]
    rfl
  · show Sum.map lowerTurn upperTurn (StandardSpheres.collapse (eighth (eighth.symm _))) = _
    rw [eighth.apply_symm_apply, StandardSpheres.collapse_seamPolar_of_neg hr]
    rfl

/-- The collapse pinched at the glued points is continuous. -/
theorem continuous_pinch_collapseMap : Continuous fun x =>
    pinchMap (glueFirst : twoSpheres.surface.carrier) glueSecond (collapseMap x) := by
  refine (StandardSpheres.continuous_comp_collapse
    (h := fun z => pinchMap (glueFirst : twoSpheres.surface.carrier) glueSecond
      (Sum.map lowerTurn upperTurn z))
    ((map_continuous (pinchMap _ _)).comp
      (Continuous.sumMap lowerTurn.continuous upperTurn.continuous)) ?_).comp eighth.continuous
  show pinchMap _ _ (Sum.inl (lowerTurn north)) = pinchMap _ _ (Sum.inr (upperTurn south))
  rw [lowerTurn_north, upperTurn_south]
  exact pinchMap_left_eq_right _ _

/-- The four points are the points off the seam over the marked points. -/
theorem mem_points_collapseMap (y : Sphere2) :
    y ∈ standardPoints 4 ↔ y ∉ range seamMap ∧ collapseMap y ∈ twoSpheres.points := by
  obtain ⟨h0, h1, h2, h3⟩ := collapseMap_standardPoint
  constructor
  · intro hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hy
    refine ⟨fun h => (height_eighth_standardPoint j).2 (range_seamMap.le h), ?_⟩
    show collapseMap (point 4 j) ∈ _
    fin_cases j
    · exact h0 ▸ (sumInl (standardSphere 3) (standardSphere 3) (standardNumbering 3 1)).2
    · exact h1 ▸ (sumInr (standardSphere 3) (standardSphere 3) (standardNumbering 3 1)).2
    · exact h2 ▸ (sumInr (standardSphere 3) (standardSphere 3) (standardNumbering 3 2)).2
    · exact h3 ▸ (sumInl (standardSphere 3) (standardSphere 3) (standardNumbering 3 0)).2
  · rintro ⟨hy, hp⟩
    have hne := bijOn_collapseMap.mapsTo hy
    have hoff : ∀ j, point 4 j ∈ (range seamMap)ᶜ := fun j h =>
      (height_eighth_standardPoint j).2 (range_seamMap.le h)
    have hmem : ∀ j, collapseMap (point 4 j) = collapseMap y → y ∈ standardPoints 4 := fun j h =>
      Finset.mem_map.2 ⟨j, Finset.mem_univ j, bijOn_collapseMap.injOn (hoff j) hy h⟩
    rcases hz : collapseMap y with z | z <;> rw [hz] at hp hne
    · obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 (Finset.inl_mem_disjSum.1 hp)
      fin_cases k
      · exact hmem 3 (h3.trans hz.symm)
      · exact hmem 0 (h0.trans hz.symm)
      · exact absurd (Or.inl rfl) hne
    · obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 (Finset.inr_mem_disjSum.1 hp)
      fin_cases k
      · exact absurd (Or.inr rfl) hne
      · exact hmem 1 (h1.trans hz.symm)
      · exact hmem 2 (h2.trans hz.symm)

/-- At a standard point which a map of one piece takes to a standard point, the differential
carries ray to ray. -/
theorem rayMap_standardRay {F : Sphere2 → Sphere2} {m n : ℕ} {i : Fin m} {k : Fin n}
    (hF : IsAxialAt F (point m i)) (hk : F (point m i) = point n k)
    (hd : MDifferentiableAt (𝓡 2) (𝓡 2) F (point m i))
    (D : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hD : ∀ v, D v = mfderiv (𝓡 2) (𝓡 2) F (point m i) v) :
    Module.Ray.map D (standardRay m (standardNumbering m i)) =
      standardRay n (standardNumbering n k) := by
  obtain ⟨c, hc, hv⟩ := exists_mfderiv_eq_smul hF hk hd
  refine ((congrArg (Module.Ray.map D) (standardRay_standardNumbering m i)).trans ?_).trans
    (standardRay_standardNumbering n k).symm
  refine (Module.Ray.map_apply (M := EuclideanSpace ℝ (Fin 2)) D
    (standardVector m i : EuclideanSpace ℝ (Fin 2)) (standardVector_ne_zero m i)).trans
      ((ray_eq_iff _ _).2 ?_)
  rw [(hD _).trans hv]
  exact SameRay.sameRay_pos_smul_left (R := ℝ) (S := ℝ) _ hc

/-- The rays at the four points go to the rays of the two spheres. -/
theorem ray_eq_collapseMap (y : (standardSphere 4).points) (x : twoSpheres.points)
    (h : collapseMap y.1 = (x : twoSpheres.surface.carrier)) :
    ∃ D : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ v, D v = mfderiv (𝓡 2) (𝓡 2) (M := Sphere2) collapseMap y.1 v) ∧
      Module.Ray.map D ((standardSphere 4).ray y) = twoSpheres.ray x := by
  obtain ⟨h0, h1, h2, h3⟩ := collapseMap_standardPoint
  obtain ⟨m0, m3, m1, m2⟩ := map_standardPoint_four
  obtain ⟨j, rfl⟩ := (standardNumbering 4).surjective y
  have hn : point 4 j ∉ range seamMap := fun h' =>
    (height_eighth_standardPoint j).2 (range_seamMap.le h')
  obtain ⟨D, hD, -⟩ := (contMDiffAt_collapseMap hn).2
  refine ⟨D, hD, ?_⟩
  obtain ⟨x, hx⟩ := x
  change collapseMap (point 4 j) = x at h
  subst h
  have hlow : ∀ k : Fin 3, collapseMap (point 4 j) = Sum.inl (point 3 k) →
      height (eighth (point 4 j)) < 0 → lowerMap (point 4 j) = point 3 k →
      Module.Ray.map D (standardRay 4 (standardNumbering 4 j)) =
        standardRay 3 (standardNumbering 3 k) := fun k _ hneg hk => by
    refine rayMap_standardRay (isAxialAt_lowerMap hneg) hk
      (contMDiff_lowerMap.mdifferentiableAt (by simp)) D fun v => ?_
    have he : collapseMap =ᶠ[𝓝 (point 4 j)] Sum.inl ∘ lowerMap := by
      filter_upwards [(isOpen_lt (StandardSpheres.continuous_height.comp eighth.continuous)
        continuous_const).mem_nhds hneg] with z hz
      exact collapseMap_of_nonpos (le_of_lt hz)
    exact (hD v).trans ((congrFun (congrArg DFunLike.coe he.mfderiv_eq) v).trans
      (congrFun (congrArg DFunLike.coe (mfderiv_inl_comp (M' := Sphere2) lowerMap _)) v))
  have hup : ∀ k : Fin 3, collapseMap (point 4 j) = Sum.inr (point 3 k) →
      0 < height (eighth (point 4 j)) → upperMap (point 4 j) = point 3 k →
      Module.Ray.map D (standardRay 4 (standardNumbering 4 j)) =
        standardRay 3 (standardNumbering 3 k) := fun k _ hpos hk => by
    refine rayMap_standardRay (isAxialAt_upperMap hpos) hk
      (contMDiff_upperMap.mdifferentiableAt (by simp)) D fun v => ?_
    have he : collapseMap =ᶠ[𝓝 (point 4 j)] Sum.inr ∘ upperMap := by
      filter_upwards [(isOpen_lt continuous_const
        (StandardSpheres.continuous_height.comp eighth.continuous)).mem_nhds hpos] with z hz
      exact collapseMap_of_pos hz
    exact (hD v).trans ((congrFun (congrArg DFunLike.coe he.mfderiv_eq) v).trans
      (congrFun (congrArg DFunLike.coe (mfderiv_inr_comp (M := Sphere2) upperMap _)) v))
  have hr : ∀ (w : twoSpheres.points), (w : twoSpheres.surface.carrier) = collapseMap (point 4 j) →
      twoSpheres.ray ⟨collapseMap (point 4 j), hx⟩ = twoSpheres.ray w := fun w hw => by
    obtain ⟨w, hw'⟩ := w
    obtain rfl : w = collapseMap (point 4 j) := hw
    rfl
  fin_cases j
  · exact (hlow 1 h0 ((height_eighth_standardPoint 0).1.2 (Or.inl rfl)) m0).trans
      (hr (sumInl (standardSphere 3) (standardSphere 3) (standardNumbering 3 1)) h0.symm).symm
  · exact (hup 1 h1 ((height_eighth_standardPoint 1).2.lt_or_gt.resolve_left
      fun h => by simpa using (height_eighth_standardPoint 1).1.1 h) m1).trans
      (hr (sumInr (standardSphere 3) (standardSphere 3) (standardNumbering 3 1)) h1.symm).symm
  · exact (hup 2 h2 ((height_eighth_standardPoint 2).2.lt_or_gt.resolve_left
      fun h => by simpa using (height_eighth_standardPoint 2).1.1 h) m2).trans
      (hr (sumInr (standardSphere 3) (standardSphere 3) (standardNumbering 3 2)) h2.symm).symm
  · exact (hlow 0 h3 ((height_eighth_standardPoint 3).1.2 (Or.inr rfl)) m3).trans
      (hr (sumInl (standardSphere 3) (standardSphere 3) (standardNumbering 3 0)) h3.symm).symm

/-- **The glueing** of two spheres with three points along the circle `x₁ = x₂`. -/
def glueing : twoSpheres.Glueing glueFirst glueSecond glueMap (standardSphere 4) where
  isGlueingMap := isGlueingMap_glueMap
  seam := seamMap
  collapse := collapseMap
  injective_seam := eighth.symm.injective.comp (StandardSpheres.injective_seamAt _)
  collapse_seam u := (collapseMap_of_nonpos (range_seamMap.le (mem_range_self u)).le).trans (by
    refine congrArg Sum.inl ((congrArg lowerTurn (StandardSpheres.lowerFold_of_height_eq_zero
      (range_seamMap.le (mem_range_self u)))).trans lowerTurn_north))
  bijOn_collapse := bijOn_collapseMap
  contMDiffOn_collapse := fun y hy => (contMDiffAt_collapseMap hy).1.contMDiffWithinAt
  preservesAt_collapse := fun y hy => (contMDiffAt_collapseMap hy).2
  exists_polar := exists_polar_collapseMap
  continuous_pinch := continuous_pinch_collapseMap
  mem_points_iff := mem_points_collapseMap
  ray_eq := ray_eq_collapseMap
  lagrangian_eq := by
    have : Subsingleton (singularCohomologyB ℤ (ClosedOrientedManifold.sphere 2).carrier ℤ 1) :=
      subsingleton_singularCohomology_one_sphere ℤ ℤ le_rfl
    ext z
    rw [Subsingleton.elim (α := singularCohomologyB ℤ (ClosedOrientedManifold.sphere 2).carrier ℤ 1)
      z 0]
    exact iff_of_true (zero_mem _) (zero_mem _)

/-- The seam is the great circle `x₁ = x₂`. -/
theorem range_seam_glueing : range glueing.seam = {x | x.1 1 = x.1 2} := by
  refine range_seamMap.trans (Set.ext fun x => ?_)
  show height (eighth x) = 0 ↔ _
  rw [height_eighth, mul_eq_zero, sub_eq_zero, or_iff_right (by positivity)]
  exact eq_comm

/-- The first and the last of the four points go to the first sphere. -/
theorem exists_collapse_eq_inl_iff (j : Fin 4) :
    (∃ x, glueing.collapse (standardNumbering 4 j).1 = Sum.inl x) ↔ j = 0 ∨ j = 3 := by
  obtain ⟨hlt, hne⟩ := height_eighth_standardPoint j
  constructor
  · rintro ⟨x, hx⟩
    refine hlt.1 (hne.lt_or_gt.resolve_right fun h => ?_)
    exact Sum.inr_ne_inl ((collapseMap_of_pos h).symm.trans hx)
  · exact fun h => ⟨_, collapseMap_of_nonpos (hlt.2 h).le⟩

end FarTopology.ConformalBlocks.Separation

end
