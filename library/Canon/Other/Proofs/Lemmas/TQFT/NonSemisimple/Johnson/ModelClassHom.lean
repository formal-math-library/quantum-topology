import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.ModelDegrees
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.ModelSite
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.SiteClass
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.SphereCharts
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PointMeridianNear

/-!
# The class of a placed surface and a grading sphere on the model surface

A decorated surface in the place of the model, with a grading sphere in the box, gives a
homomorphism on the first homology of the model surface less its crossings. Its values on the
meridians of the crossings are the degrees of the colours there, it is the class of the surface on
curves beyond the box, and every extension of it to the complement of the model graph restricts to
the classes of the surface and of the sphere at the site of the handle.

## Main results

* `Canon.JohnsonModel.ModelPlacement.exists_classHom`
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Stereographic coordinates from the south pole are a positive parametrisation of the sphere. -/
theorem SphereHandle.point_chart :
    IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ SpherePlane.point ∧
      IsOrientationPreserving (standardOrientation 2) (ManifoldOrientation.sphere 2)
        SpherePlane.point := by
  have h := chart_of_leftInverse SpherePlane.contDiff_embedding SpherePlane.embedding_mem
    (fun w ↦ differentiableAt_projection (one_add_embedding_ne_zero w))
    SpherePlane.projection_embedding (by
      rw [fderiv_embedding_zero.1, fderiv_embedding_zero.2, Matrix.det_fin_three]
      simp [SpherePlane.embedding, Matrix.cons_val])
  exact ⟨h.1, h.2.1⟩

namespace JohnsonModel

open HandlebodyProfile (Surface)
open RegularFunction (incl)
open DecoratedSurface (gradingSlots gradingCoordinate gradingSphere)
open SphereHandle (slice slotSet)
open SegmentMeridian (circleVector circleVector_ne_zero)
open UnrolledWeightModule (weightDegree)

variable {r : ℕ} [r.AtLeastTwo]

namespace ModelPlacement

variable {S : DecoratedSurface r} {l : Layout} {k : ℤ} (M : ModelPlacement S l k)

lemma disc_slot (i : Fin (gradingSlots k).length) :
    M.toModel (M.disc (gradingCoordinate ((gradingSlots k).get i))) =
      crossPoint l (M.slotIndex i) := by
  apply injective_param l.genus
  rw [M.param_disc, param_crossPoint, boxMap_slot M.points_eq i]
  rfl

/-- The points and the slots are what goes to the crossings. -/
lemma toModel_mem_crossings_iff (y : S.surface.carrier) :
    M.toModel y ∈ range (crossPoint l) ↔ y ∈ S.points ∪ M.disc '' slotSet k := by
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : (j : ℕ) < S.numPoints
    · exact .inl ⟨⟨j, h⟩, M.toModel.injective ((M.apply_point ⟨j, h⟩).1.trans hj)⟩
    · have hi : (j : ℕ) - S.numPoints < (gradingSlots k).length := by
        have := j.2
        have := M.points_eq
        omega
      refine .inr ⟨_, ⟨⟨_, hi⟩, rfl⟩, M.toModel.injective ((M.disc_slot ⟨_, hi⟩).trans ?_)⟩
      exact (congrArg (crossPoint l) (Fin.ext (Nat.add_sub_cancel' (not_lt.1 h)))).trans hj
  · rintro (⟨i, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
    · exact ⟨M.index i, (M.apply_point i).1.symm⟩
    · exact ⟨M.slotIndex i, (M.disc_slot i).symm⟩

/-- The model surface less its crossings, back in the decorated surface. -/
def unplace : C(↥(range (crossPoint l))ᶜ, ↥(S.points ∪ M.disc '' slotSet k)ᶜ) :=
  ⟨fun q ↦ ⟨M.toModel.symm q, fun h ↦ q.2 (by
      have := (M.toModel_mem_crossings_iff _).2 h
      rwa [M.toModel.apply_symm_apply] at this)⟩,
    (M.toModel.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma toModel_unplace (q : ↥(range (crossPoint l))ᶜ) : M.toModel (M.unplace q) = (q : Surface _) :=
  M.toModel.apply_symm_apply _

lemma isLocalDiffeomorph_disc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ M.disc := fun x ↦
  (isLocalDiffeomorph_boxDisc M.onTopSheet x).comp (hg := M.toModel.symm.isLocalDiffeomorph _)

lemma injective_disc : Injective M.disc :=
  M.toModel.symm.injective.comp (injective_boxDisc M.onTopSheet)

lemma isOrientationPreserving_disc :
    IsOrientationPreserving (standardOrientation 2) S.surface.orientation M.disc :=
  (M.isOrientationPreserving.of_inverse M.toModel.contMDiff
    M.toModel.symm.contMDiff M.toModel.apply_symm_apply).comp
      (isOrientationPreserving_boxDisc M.onTopSheet) (M.toModel.symm.mdifferentiable (by simp))
      ((contMDiff_boxDisc M.onTopSheet).mdifferentiable (by simp))

/-- A meridian of a crossing, back in the decorated surface, is a meridian of its point. -/
lemma isPointMeridian_unplace {p : Surface l.genus}
    {μ : C(Circle, ↥(range (crossPoint l))ᶜ)}
    (hμ : IsPointMeridian (surface l.genus) (range (crossPoint l)) p μ) :
    IsPointMeridian S.surface (S.points ∪ M.disc '' slotSet k) (M.toModel.symm p)
      (M.unplace.comp μ) := by
  obtain ⟨φ, hφ, hinj, hor, hP, h0, hw⟩ := hμ
  refine ⟨M.toModel.symm ∘ φ, fun x ↦ (hφ x).comp (hg := M.toModel.symm.isLocalDiffeomorph _),
    M.toModel.symm.injective.comp hinj, ?_, fun x ↦ ?_, congrArg M.toModel.symm h0,
    fun w ↦ congrArg M.toModel.symm (hw w)⟩
  · exact (M.isOrientationPreserving.of_inverse M.toModel.contMDiff
      M.toModel.symm.contMDiff M.toModel.apply_symm_apply).comp hor
      (M.toModel.symm.mdifferentiable (by simp)) fun x ↦ (hφ x).mdifferentiableAt (by simp)
  · rw [← M.toModel_mem_crossings_iff,
      show M.toModel ((M.toModel.symm ∘ φ) x) = φ x from M.toModel.apply_symm_apply _]
    exact hP x

/-- The class of a placed surface and a grading sphere, as a homomorphism on the first homology of
the model surface less its crossings: on the meridians of the crossings it has the degrees of the
colours, on loops beyond the abscissa one it is the class of the surface, and what extends it to
the complement of the model graph restricts to the two classes at the site of the handle. -/
theorem exists_classHom :
    ∃ φ : singularHomology 1 ↥(range (crossPoint l))ᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      (∀ (i : Fin S.numPoints) (μ : C(Circle, ↥(range (crossPoint l))ᶜ)),
        IsPointMeridian (surface l.genus) (range (crossPoint l)) (crossPoint l (M.index i)) μ →
          weightDegree (if S.sign i then -φ (loopHomologyClass μ) else φ (loopHomologyClass μ))
            (S.colour i)) ∧
      (∀ (i : Fin (gradingSlots k).length) (μ : C(Circle, ↥(range (crossPoint l))ᶜ)),
        IsPointMeridian (surface l.genus) (range (crossPoint l)) (crossPoint l (M.slotIndex i)) μ →
          weightDegree (if (gradingSphere r k).sign i then -φ (loopHomologyClass μ)
            else φ (loopHomologyClass μ)) ((gradingSphere r k).colour i)) ∧
      (∀ (γ : C(Circle, ↥(range (crossPoint l))ᶜ)) (γS : C(Circle, S.Punctured)),
        (∀ z, M.toModel (γS z) = (γ z : Surface l.genus)) →
        (∀ z, 1 ≤ incl (γ z : Surface l.genus) 0) →
        φ (loopHomologyClass γ) =
          RelativeCohomologyOne.toHomologyHom S.omega (loopHomologyClass γS)) ∧
      ∀ {κC : Colouring l (UnrolledWeightModule r)}
        (B : Boxes κC (CouponColour (UnrolledWeightModule r)))
        {θ : singularHomology 1 ↥(SpaceRibbonGraph.inSphere (graph κC B)).imageᶜ →+
          ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)},
        (∀ e : C(↥(range (crossPoint l))ᶜ, ↥(SpaceRibbonGraph.inSphere (graph κC B)).imageᶜ),
          (∀ y, (e y : SphereThree) = param l.genus y) →
          ∀ z, θ (singularHomologyMap 1 e z) = φ z) →
        (∀ (j : C(↥(S.points ∪ M.disc '' closedBall 0 (3 / 4))ᶜ,
            ↥(SpaceRibbonGraph.inSphere (graph κC B)).imageᶜ))
          (j' : C(↥(S.points ∪ M.disc '' closedBall 0 (3 / 4))ᶜ, S.Punctured)),
          (∀ y, (j y : SphereThree) = (param l.genus ∘ M.toModel) y) →
          (∀ y, (j' y : S.surface.carrier) = y) →
          ∀ z, θ (singularHomologyMap 1 j z) =
            RelativeCohomologyOne.toHomologyHom S.omega (singularHomologyMap 1 j' z)) ∧
        ∀ (j : C(↥(ball (0 : E2) 1 \ slotSet k),
            ↥(SpaceRibbonGraph.inSphere (graph κC B)).imageᶜ))
          (j' : C(↥(ball (0 : E2) 1 \ slotSet k), (gradingSphere r k).Punctured)),
          (∀ x, (j x : SphereThree) =
            toSphereThree (boxMap (boxMid l k) (boxStep l k) (slice x))) →
          (∀ x, ((j' x).1 : UnitSphere 2) = SpherePlane.point x) →
          ∀ z, θ (singularHomologyMap 1 j z) = RelativeCohomologyOne.toHomologyHom
            (gradingSphere r k).omega (singularHomologyMap 1 j' z) := by
  obtain ⟨φ₀, hout, hin⟩ := SphereHandle.exists_siteHom S k M.isLocalDiffeomorph_disc
    M.injective_disc M.disc_notMem_points
  have hslots : slotSet k ⊆ closedBall 0 (3 / 4) := fun x hx ↦ mem_closedBall_zero_iff.2
    ((SphereHandle.norm_le_half_of_mem_slotSet hx).trans (by norm_num))
  have hQ : S.points ∪ M.disc '' slotSet k ⊆ S.points ∪ M.disc '' closedBall 0 (3 / 4) :=
    union_subset_union_right _ (image_mono hslots)
  have hde : IsOpenEmbedding M.disc :=
    IsLocalDiffeomorph.isOpenEmbedding M.isLocalDiffeomorph_disc M.injective_disc
  let inOut : C(↥(S.points ∪ M.disc '' closedBall 0 (3 / 4))ᶜ,
    ↥(S.points ∪ M.disc '' slotSet k)ᶜ) :=
    ⟨fun y ↦ ⟨y, fun h ↦ y.2 (hQ h)⟩, continuous_subtype_val.subtype_mk _⟩
  let punct : C(↥(S.points ∪ M.disc '' closedBall 0 (3 / 4))ᶜ, S.Punctured) :=
    ⟨fun y ↦ ⟨y, fun h ↦ y.2 (.inl h)⟩, continuous_subtype_val.subtype_mk _⟩
  let inBall : C(↥(ball (0 : E2) 1 \ slotSet k), ↥(S.points ∪ M.disc '' slotSet k)ᶜ) :=
    ⟨fun x ↦ ⟨M.disc x, fun h ↦ by
      rcases h with h | ⟨x', hx', e⟩
      · exact M.disc_notMem_points _ h
      · exact x.2.2 (M.injective_disc e ▸ hx')⟩,
      (hde.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨φ₀.comp (singularHomologyMap 1 M.unplace), fun i μ hμ ↦ ?_, fun i μ hμ ↦ ?_,
    fun γ γS hγ hfar ↦ ?_, fun {κC} B {θ} hθ ↦ ?_⟩
  · -- a point of the surface
    have hμ' := M.isPointMeridian_unplace hμ
    rw [show M.toModel.symm (crossPoint l (M.index i)) = (S.point i).proj from
      M.toModel.injective ((M.toModel.apply_symm_apply _).trans (M.apply_point i).1.symm)] at hμ'
    obtain ⟨ψ, hψ, hψi, hψo, hψQ, hψ0, hψU, γ', hγ', he⟩ := hμ'.exists_near
      (U := (M.disc '' closedBall 0 (3 / 4))ᶜ)
      (((isCompact_closedBall (0 : E2) _).image hde.continuous).isClosed.isOpen_compl.mem_nhds
        fun ⟨x, _, hx⟩ ↦ M.disc_notMem_points x (hx ▸ mem_range_self i))
    let γ'' : C(Circle, ↥(S.points ∪ M.disc '' closedBall 0 (3 / 4))ᶜ) :=
      ⟨fun w ↦ ⟨γ' w, fun h ↦ by
        rcases h with h | h
        · exact (γ' w).2 (.inl h)
        · exact hψU ⟨_, (hγ' w).symm⟩ h⟩,
        (continuous_subtype_val.comp γ'.continuous).subtype_mk _⟩
    have h := S.omega_meridian i (punct.comp γ'')
      ⟨ψ, hψ, hψi, hψo, fun x ↦ ⟨fun hx ↦ (hψQ x).1 (.inl hx), fun hx ↦ by
        rw [hx, hψ0]; exact mem_range_self i⟩, hψ0, fun w ↦ hγ' w⟩
    rw [← singularHomologyMap_loopHomologyClass, ← hout inOut punct (fun _ ↦ rfl) (fun _ ↦ rfl),
      singularHomologyMap_loopHomologyClass,
      show inOut.comp γ'' = γ' from ContinuousMap.ext fun w ↦ Subtype.ext rfl, ← he,
      ← singularHomologyMap_loopHomologyClass] at h
    simp only [AddMonoidHom.comp_apply]
    cases hs : S.sign i <;> simpa [hs] using h
  · -- a point of the sphere
    have hμ' := M.isPointMeridian_unplace hμ
    set x₀ := gradingCoordinate ((gradingSlots k).get i)
    rw [show M.toModel.symm (crossPoint l (M.slotIndex i)) = M.disc x₀ from
      M.toModel.injective ((M.toModel.apply_symm_apply _).trans (M.disc_slot i).symm)] at hμ'
    obtain ⟨ψ, hψ, hψi, hψo, hψQ, hψ0, hψU, γ', hγ', he⟩ := hμ'.exists_near
      (U := M.disc '' ball 0 1)
      ((hde.isOpenMap _ isOpen_ball).mem_nhds ⟨x₀, mem_ball_zero_iff.2 (by
        linarith [SphereHandle.norm_le_half_of_mem_slotSet (k := k) ⟨i, rfl⟩]), rfl⟩)
    choose χ hχ hχψ using fun x ↦ hψU (mem_range_self x)
    have hχc : Continuous χ := hde.isEmbedding.continuous_iff.2
      ((show M.disc ∘ χ = ψ from funext hχψ) ▸ hψ.contMDiff.continuous)
    have hχd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ χ := fun x ↦
      (M.isLocalDiffeomorph_disc (χ x)).of_comp hχc.continuousAt
        ((show M.disc ∘ χ = ψ from funext hχψ).symm ▸ hψ x)
    have hpd := SphereHandle.point_chart
    have hχ0 : χ 0 = x₀ := M.injective_disc ((hχψ 0).trans hψ0)
    have hχP : ∀ x, SpherePlane.point (χ x) ∈ (gradingSphere r k).points ↔ x = 0 := fun x ↦ by
      refine ⟨fun hx ↦ (hψQ x).1 (.inr ⟨χ x, ?_, hχψ x⟩), fun hx ↦ ?_⟩
      · by_contra hn
        exact SphereHandle.point_mem_compl_points (r := r) hn hx
      · rw [hx, hχ0]
        exact mem_range_self i
    let γ'' : C(Circle, ↥(ball (0 : E2) 1 \ slotSet k)) :=
      ⟨fun w ↦ ⟨χ (circleVector w), hχ _, fun h ↦ circleVector_ne_zero w
        ((hψQ _).1 (.inr ⟨_, h, hχψ _⟩))⟩,
        (hχc.comp SegmentMeridian.continuous_circleVector).subtype_mk _⟩
    let inSph : C(↥(ball (0 : E2) 1 \ slotSet k), (gradingSphere r k).Punctured) :=
      ⟨fun x ↦ ⟨SpherePlane.point x.1, SphereHandle.point_mem_compl_points x.2.2⟩,
        (SpherePlane.contMDiff_point.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have h := (gradingSphere r k).omega_meridian i (inSph.comp γ'')
      ⟨SpherePlane.point ∘ χ, fun x ↦ (hχd x).comp (hg := hpd.1 _),
        fun x y e ↦ hψi (by
          have h2 : χ x = χ y := (SpherePlane.projection_embedding _).symm.trans
            ((congrArg (fun v : UnitSphere 2 ↦ SpherePlane.projection v) e).trans
              (SpherePlane.projection_embedding _))
          rw [← hχψ, ← hχψ, h2]),
        fun x ↦ PreservesOrientationAt.comp (hpd.2 _)
          (PreservesOrientationAt.of_comp_left (g := M.disc) (M.isOrientationPreserving_disc _)
            ((show M.disc ∘ χ = ψ from funext hχψ).symm ▸ hψo x)
            ((M.isLocalDiffeomorph_disc _).mdifferentiableAt (by simp))
            ((hχd x).mdifferentiableAt (by simp)))
          ((hpd.1 _).mdifferentiableAt (by simp)) ((hχd x).mdifferentiableAt (by simp)),
        hχP, congrArg SpherePlane.point hχ0, fun w ↦ rfl⟩
    rw [← singularHomologyMap_loopHomologyClass, ← hin inBall inSph (fun _ ↦ rfl) (fun _ ↦ rfl),
      singularHomologyMap_loopHomologyClass,
      show inBall.comp γ'' = γ' from ContinuousMap.ext fun w ↦ Subtype.ext
        ((hχψ _).trans (hγ' w).symm), ← he,
      ← singularHomologyMap_loopHomologyClass] at h
    simp only [AddMonoidHom.comp_apply]
    cases hs : (gradingSphere r k).sign i <;> simpa [hs] using h
  · -- a loop beyond the box
    have hd : ∀ z, (γS z : S.surface.carrier) ∉ M.disc '' closedBall 0 (3 / 4) := by
      rintro z ⟨x, -, hx⟩
      have h := incl_boxDisc_zero_lt M.onTopSheet x
      rw [← M.toModel_disc, hx, hγ] at h
      linarith [hfar z]
    let γ' : C(Circle, ↥(S.points ∪ M.disc '' closedBall 0 (3 / 4))ᶜ) :=
      ⟨fun z ↦ ⟨γS z, fun h ↦ h.elim (γS z).2 (hd z)⟩,
        (continuous_subtype_val.comp γS.continuous).subtype_mk _⟩
    rw [AddMonoidHom.comp_apply, singularHomologyMap_loopHomologyClass,
      show M.unplace.comp γ = inOut.comp γ' from ContinuousMap.ext fun z ↦ Subtype.ext
        (M.toModel.injective ((M.toModel_unplace _).trans (hγ z).symm)),
      ← singularHomologyMap_loopHomologyClass, hout inOut punct (fun _ ↦ rfl) (fun _ ↦ rfl),
      singularHomologyMap_loopHomologyClass]
    rfl
  · -- the site
    have hoff : ∀ q : ↥(range (crossPoint l))ᶜ,
        param l.genus q ∈ (SpaceRibbonGraph.inSphere (graph κC B)).imageᶜ := fun q h ↦ q.2 (by
      rw [show (SpaceRibbonGraph.inSphere (graph κC B)).image =
        toSphereThree '' (graph κC B).1.image from EmbeddedRibbonGraph.image_map _ _ _ _] at h
      obtain ⟨q', hq', e⟩ := (image_inter_level κC B).subset
        ⟨h, (range_param l.genus).subset (mem_range_self _)⟩
      exact injective_param _ e ▸ hq')
    let e : C(↥(range (crossPoint l))ᶜ, ↥(SpaceRibbonGraph.inSphere (graph κC B)).imageᶜ) :=
      ⟨fun q ↦ ⟨param l.genus q, hoff q⟩,
        ((contMDiff_param _).continuous.comp continuous_subtype_val).subtype_mk _⟩
    have hmem : ∀ y ∈ (S.points ∪ M.disc '' slotSet k)ᶜ, M.toModel y ∈ (range (crossPoint l))ᶜ :=
      fun y hy h ↦
      hy ((M.toModel_mem_crossings_iff y).1 h)
    let place : C(↥(S.points ∪ M.disc '' slotSet k)ᶜ, ↥(range (crossPoint l))ᶜ) :=
      ⟨fun y ↦ ⟨M.toModel y, hmem y y.2⟩,
        (M.toModel.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have hback : M.unplace.comp place = ContinuousMap.id _ :=
      ContinuousMap.ext fun y ↦ Subtype.ext (M.toModel.symm_apply_apply _)
    have key : ∀ z, θ (singularHomologyMap 1 (e.comp place) z) = φ₀ z := fun z ↦ by
      rw [singularHomologyMap_comp, hθ e (fun _ ↦ rfl), AddMonoidHom.comp_apply,
        ← singularHomologyMap_comp, hback, singularHomologyMap_id]
    refine ⟨fun j j' hj hj' z ↦ ?_, fun j j' hj hj' z ↦ ?_⟩
    · rw [show j = (e.comp place).comp inOut from
          ContinuousMap.ext fun y ↦ Subtype.ext (hj y), singularHomologyMap_comp, key]
      exact hout inOut j' (fun _ ↦ rfl) hj' z
    · rw [show j = (e.comp place).comp inBall from ContinuousMap.ext fun x ↦ Subtype.ext
          ((hj x).trans (M.param_disc x).symm), singularHomologyMap_comp, key]
      exact hin inBall j' (fun _ ↦ rfl) hj' z

end ModelPlacement

end JohnsonModel

end Canon

end
