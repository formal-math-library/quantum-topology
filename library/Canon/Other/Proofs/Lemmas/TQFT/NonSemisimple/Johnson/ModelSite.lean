import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Motion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.BoxDisc
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.BoxSlots
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Inside
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Sides
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.ModelTransfer

/-!
# The site of the sphere handle in the model

A decorated surface carried to the model, with the model graph read on its points and, at the end,
on those of a grading sphere, has a site for the handle of that sphere in the box round the last
legs, for every class compatible with the graph that restricts to those of the two surfaces.

## Main definitions

* `Canon.JohnsonModel.ModelPlacement`: a decorated surface in the place of the model.
* `Canon.JohnsonModel.ModelPlacement.disc`: the disc of the box in the decorated surface.

## Main results

* `Canon.JohnsonModel.ModelPlacement.isHandleSite`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Canon.JohnsonModel

open HandlebodyProfile (Surface)
open DecoratedSurface (gradingSlots gradingCoordinate gradingSphere)
open SphereHandle (slice slotSet IsHandleSite)
open StandardSurface (Space)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {r : ℕ} [r.AtLeastTwo]

/-- A decorated surface in the place of the model of layout `l`, which has after its points those of
the grading sphere of degree `k`: the points at the first crossings with their vectors along the
row, the base points at ends of the rim. -/
structure ModelPlacement (S : DecoratedSurface r) (l : Layout) (k : ℤ) where
  /-- The diffeomorphism to the model surface. -/
  toModel : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Surface l.genus
  isOrientationPreserving :
    IsOrientationPreserving S.surface.orientation (surface l.genus).orientation toModel
  points_eq : l.points = S.numPoints + (gradingSlots k).length
  apply_point : ∀ i : Fin S.numPoints,
    toModel (S.point i).proj = crossPoint l ⟨i, points_eq ▸ Nat.lt_add_right _ i.2⟩ ∧
      differential (𝓡 2) (𝓡 2) toModel (S.point i).proj (S.point i).2 =
        crossVec l ⟨i, points_eq ▸ Nat.lt_add_right _ i.2⟩
  apply_basePoint : ∀ j, ∃ β, toModel (S.basePoint j) = sideSpot l.genus β

namespace ModelPlacement

variable {S : DecoratedSurface r} {l : Layout} {k : ℤ} (M : ModelPlacement S l k)

/-- The place of a point of the surface in the layout. -/
def index (i : Fin S.numPoints) : Fin l.points := ⟨i, M.points_eq ▸ Nat.lt_add_right _ i.2⟩

/-- The place of a point of the sphere in the layout. -/
def slotIndex (i : Fin (gradingSlots k).length) : Fin l.points :=
  ⟨S.numPoints + i, M.points_eq ▸ Nat.add_lt_add_left i.2 _⟩

include M in
lemma onTopSheet : OnTopSheet l.genus (boxMid l k) (boxStep l k) :=
  ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) l.pair_lt, boxStep_pos l k, (boxMid_mem M.points_eq).1,
    (boxMid_mem M.points_eq).2⟩

/-- The disc of the box in the decorated surface. -/
def disc (x : E2) : S.surface.carrier := M.toModel.symm (boxDisc M.onTopSheet x)

lemma toModel_disc (x : E2) : M.toModel (M.disc x) = boxDisc M.onTopSheet x :=
  M.toModel.apply_symm_apply _

/-- The parametrisation at the disc is the slice of the box. -/
lemma param_disc (x : E2) : param l.genus (M.toModel (M.disc x)) =
    toSphereThree (boxMap (boxMid l k) (boxStep l k) (slice x)) := by
  rw [toModel_disc, param_boxDisc]

/-- The disc misses the points. -/
theorem disc_notMem_points (x : E2) : M.disc x ∉ S.points := by
  rintro ⟨i, hi⟩
  have h : boxDisc M.onTopSheet x = crossPoint l (M.index i) := by
    rw [← M.toModel_disc, ← hi]
    exact (M.apply_point i).1
  obtain ⟨h1, h0⟩ := (boxDisc_eq_crossPoint_iff M.onTopSheet (M.index i) x).1 h
  have hmem := (boxMap_mem (mid := boxMid l k) (boxStep_pos l k) (slice x)).1
  rw [show boxMap (boxMid l k) (boxStep l k) (slice x) 0 = l.pointTrack (M.index i) by
    simp [boxMap, SphereHandle.slice_apply, h0]] at hmem
  have hlt : (i : ℝ) + 1 ≤ S.numPoints := by exact_mod_cast i.2
  have hN : (l.points : ℝ) = S.numPoints + (gradingSlots k).length := by exact_mod_cast M.points_eq
  have h2 := hmem.1
  rw [boxMid, pointTrack_pred M.points_eq, boxStep, Layout.pointTrack] at h2
  simp only [index] at h2
  by_cases hk : k = 0 <;> simp only [gradingSlots, hk, if_true, if_false, List.length_cons,
    List.length_nil] at hN <;> push_cast at hN <;>
    simp only [hk, if_true, if_false, hN] at h2 <;> field_simp at h2 <;> linarith

/-- The disc misses the base points. -/
theorem disc_notMem_basePoint (x : E2) : M.disc x ∉ range S.basePoint := by
  rintro ⟨j, hj⟩
  obtain ⟨β, hβ⟩ := M.apply_basePoint j
  have h : boxDisc M.onTopSheet x = sideSpot l.genus β := by rw [← M.toModel_disc, ← hj, hβ]
  have e := congrArg (fun q : Space => q 1) (turn_incl_boxDisc M.onTopSheet x)
  rw [h] at e
  obtain ⟨h1, h2⟩ := (boxMap_mem (mid := boxMid l k) (boxStep_pos l k) (slice x)).2
  have hg : (1 : ℝ) ≤ l.genus := by exact_mod_cast M.onTopSheet.genus_pos
  simp [turn_apply, incl_sideSpot] at e
  cases β <;> simp [StandardSurface.sign] at e <;> linarith

/-- The vector of a point runs along the row of the legs. -/
lemma differential_param_point (i : Fin S.numPoints) (v : E2) (hv : v = (S.point i).2) :
    (differential (𝓡 2) (𝓡 3) (param l.genus ∘ M.toModel) (S.point i).proj v : Space) =
      differential (𝓡 3) (𝓡 3) toSphereThree (crossPlace l (M.index i))
        (EuclideanSpace.single 0 1) := by
  rw [differential_param_comp]
  have h := (M.apply_point i).2
  erw [← hv] at h
  erw [h]
  rw [(M.apply_point i).1]
  exact differential_param_crossVec l (M.index i)

variable {κC : Colouring l (UnrolledWeightModule r)}
  (B : Boxes κC (CouponColour (UnrolledWeightModule r)))

/-- A strand of the graph in the sphere at the crossing of a leg: the colour of its point, running
out exactly if it is read upwards, framed along the row against it exactly if it is read upwards. -/
lemma crossing_inSphere (j : Fin l.points) {s} {t : ℝ}
    (ht : t ∈ (SpaceRibbonGraph.inSphere (graph κC B)).domain s)
    (h : (SpaceRibbonGraph.inSphere (graph κC B)).curve s t = toSphereThree (crossPlace l j)) :
    (SpaceRibbonGraph.inSphere (graph κC B)).strandColour s = (κC.point j).1 ∧
      0 < (if (κC.point j).2 then (1 : ℝ) else -1) *
        differential (𝓡 3) 𝓘(ℝ, ℝ) (level l.genus) (toSphereThree (crossPlace l j))
          ((SpaceRibbonGraph.inSphere (graph κC B)).velocity s t) ∧
      ∃ a : ℝ, 0 < a ∧ (((SpaceRibbonGraph.inSphere (graph κC B)).band s t).2 : Space) =
        (a * if (κC.point j).2 then -1 else 1) •
          differential (𝓡 3) (𝓡 3) toSphereThree (crossPlace l j) (EuclideanSpace.single 0 1) := by
  have hc : (graph κC B).1.curve s t = crossPlace l j :=
    toSphereThree_injective
      ((EmbeddedRibbonGraph.curve_map (graph κC B).1 _ _ _ s t).symm.trans h)
  obtain ⟨hcol, hvel, a, ha, hband⟩ := crossing κC B j (s := s) ht hc
  refine ⟨by rcases s with i | i <;> exact hcol, ?_, a, ha, ?_⟩
  · rw [← param_crossPoint l j]
    refine lt_of_lt_of_eq hvel ?_
    congr 2
    refine Eq.symm (Eq.trans (EmbeddedRibbonGraph.velocity_map (graph κC B).1 _ _ _ s ht) ?_)
    rw [hc]
    rfl
  · have hb := EmbeddedRibbonGraph.band_map (graph κC B).1 contMDiff_toSphereThree
      toSphereThree_injective mfderiv_toSphereThree_injective s t
    refine (congrArg (fun q : TangentBundle (𝓡 3) SphereThree => (q.2 : Space)) hb).trans ?_
    show (mfderiv (𝓡 3) (𝓡 3) toSphereThree ((graph κC B).1.band s t).proj
      ((graph κC B).1.band s t).2 : Space) = _
    rw [show ((graph κC B).1.band s t).proj = crossPlace l j from hc]
    exact (congrArg _ hband).trans (map_smul _ _ _)

/-- The box of the last legs is a site for the handle of the grading sphere, for a compatible class
that restricts to those of the two surfaces. -/
theorem isHandleSite
    (hpoint : ∀ i, κC.point (M.index i) = (S.colour i, !S.sign i))
    (hslot : ∀ i, κC.point (M.slotIndex i) =
      ((gradingSphere r k).colour i, !(gradingSphere r k).sign i))
    {θ : singularHomology 1 ↥(SpaceRibbonGraph.inSphere (graph κC B)).imageᶜ →+
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hθ : (SpaceRibbonGraph.sphereTriple (graph κC B) θ).IsCompatible)
    (houter : ∀ (j : C(↥(S.points ∪ M.disc '' closedBall 0 (3 / 4))ᶜ,
        ↥(SpaceRibbonGraph.inSphere (graph κC B)).imageᶜ))
      (j' : C(↥(S.points ∪ M.disc '' closedBall 0 (3 / 4))ᶜ, S.Punctured)),
      (∀ y, (j y : SphereThree) = (param l.genus ∘ M.toModel) y) →
      (∀ y, (j' y : S.surface.carrier) = y) →
      ∀ z, θ (singularHomologyMap 1 j z) =
        RelativeCohomologyOne.toHomologyHom S.omega (singularHomologyMap 1 j' z))
    (hinner : ∀ (j : C(↥(ball (0 : E2) 1 \ slotSet k),
        ↥(SpaceRibbonGraph.inSphere (graph κC B)).imageᶜ))
      (j' : C(↥(ball (0 : E2) 1 \ slotSet k), (gradingSphere r k).Punctured)),
      (∀ x, (j x : SphereThree) =
        toSphereThree (boxMap (boxMid l k) (boxStep l k) (slice x))) →
      (∀ x, ((j' x).1 : UnitSphere 2) = SpherePlane.point x) →
      ∀ z, θ (singularHomologyMap 1 j z) = RelativeCohomologyOne.toHomologyHom
        (gradingSphere r k).omega (singularHomologyMap 1 j' z)) :
    IsHandleSite S k (graph κC B) θ (level l.genus) (param l.genus ∘ M.toModel)
      (boxMap (boxMid l k) (boxStep l k)) M.disc where
  isLocalDiffeomorph_box := (boxMap_chart (boxStep_pos l k)).1
  injective_box := injective_boxMap (boxStep_pos l k)
  contMDiff_fun := contMDiff_level _
  differential_ne_zero q hq := by
    obtain ⟨a, rfl⟩ : q ∈ range (param l.genus) := by rw [range_param]; exact hq
    exact differential_level_ne_zero _ a
  sign_box := M.onTopSheet.sign_level_boxMap
  isPreconnected_neg := isPreconnected_level_neg _
  contMDiff_param := contMDiff_param_comp M.toModel
  injective_param := injective_param_comp M.toModel
  injective_differential := injective_differential_param_comp M.toModel
  range_param := range_param_comp M.toModel
  outward y v hv := outward_comp M.isOrientationPreserving y v hv
  isLocalDiffeomorph_disc x := (isLocalDiffeomorph_boxDisc M.onTopSheet x).comp
    (hg := M.toModel.symm.isLocalDiffeomorph _)
  injective_disc := M.toModel.symm.injective.comp (injective_boxDisc M.onTopSheet)
  oriented_disc := (M.isOrientationPreserving.of_inverse M.toModel.contMDiff
    M.toModel.symm.contMDiff M.toModel.apply_symm_apply).comp
      (isOrientationPreserving_boxDisc M.onTopSheet) (M.toModel.symm.mdifferentiable (by simp))
      ((contMDiff_boxDisc M.onTopSheet).mdifferentiable (by simp))
  param_disc := M.param_disc
  disc_notMem_points := M.disc_notMem_points
  disc_notMem_basePoint := M.disc_notMem_basePoint
  box_mem_iff := boxMap_mem_graph_iff_slotSet κC B M.points_eq
  image_inter := by
    rw [show (SpaceRibbonGraph.inSphere (graph κC B)).image =
      toSphereThree '' (graph κC B).1.image from EmbeddedRibbonGraph.image_map _ _ _ _,
      image_inter_level κC B]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      by_cases hj : (j : ℕ) < S.numPoints
      · exact .inl ⟨_, ⟨⟨j, hj⟩, rfl⟩, congrArg (param l.genus) (M.apply_point ⟨j, hj⟩).1⟩
      · have hi : (j : ℕ) - S.numPoints < (gradingSlots k).length := by
          have := j.2
          have := M.points_eq
          omega
        refine .inr ⟨_, ⟨⟨(j : ℕ) - S.numPoints, hi⟩, rfl⟩, ?_⟩
        rw [comp_apply, comp_apply, boxMap_slot M.points_eq ⟨_, hi⟩, param_crossPoint,
          Nat.add_sub_cancel' (not_lt.1 hj)]
    · rintro _ (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
      · exact ⟨_, ⟨M.index i, rfl⟩, (congrArg (param l.genus) (M.apply_point i).1).symm⟩
      · refine ⟨_, ⟨M.slotIndex i, rfl⟩, ?_⟩
        rw [param_crossPoint, comp_apply, comp_apply, boxMap_slot M.points_eq i]
        rfl
  coupon_ne_zero c q hq := coupon_level_ne_zero κC B c hq
  crossing i s t ht h := by
    have hp : (param l.genus ∘ M.toModel) (S.point i).proj = toSphereThree (crossPlace l i) := by
      rw [comp_apply, (M.apply_point i).1, param_crossPoint]
    obtain ⟨hcol, hvel, a, ha, hband⟩ := crossing_inSphere B (M.index i) ht (h.trans hp)
    rw [hpoint] at hcol hvel hband
    refine ⟨hcol, ?_, a, ha, ?_⟩
    · rw [hp]
      cases hs : S.sign i <;> simpa [hs, index] using hvel
    · have hd : (differential (𝓡 2) (𝓡 3) (param l.genus ∘ M.toModel) (S.point i).proj
      (S.point i).2 :
          Space) = differential (𝓡 3) (𝓡 3) toSphereThree (crossPlace l (M.index i))
            (EuclideanSpace.single 0 1) := by
        exact differential_param_point M i _ rfl
      refine hband.trans (Eq.symm ?_)
      erw [map_smul, hd, smul_smul]
      cases S.sign i <;> simp <;> rfl
  crossing_slot i s t ht h := by
    rw [boxMap_slot M.points_eq i] at h
    obtain ⟨hcol, hvel, a, ha, hband⟩ := crossing_inSphere B (M.slotIndex i) ht h
    rw [hslot] at hcol hvel hband
    set x := gradingCoordinate ((gradingSlots k).get i)
    obtain ⟨b, hb, hd⟩ := exists_differential_boxMap_slice (mid := boxMid l k) (boxStep_pos l k) x
    refine ⟨hcol, ?_, a / b, div_pos ha hb, ?_⟩
    · rw [h]
      cases hs : (gradingSphere r k).sign i <;> simpa [hs, slotIndex] using hvel
    · rw [hband, differential_comp (contMDiff_toSphereThree.mdifferentiableAt (by simp))
        ((boxMap_chart (boxStep_pos l k)).1.contMDiff.mdifferentiableAt (by simp)),
        ContinuousLinearMap.comp_apply, map_smul, map_smul, map_smul, boxMap_slot M.points_eq i]
      erw [hd, map_smul, smul_smul, smul_smul]
      refine congrArg (· • _) ?_
      cases (gradingSphere r k).sign i <;> simp [hb.ne']
  isCompatible := hθ
  omega_outer := houter
  omega_inner := hinner

end ModelPlacement

end Canon.JohnsonModel

end
