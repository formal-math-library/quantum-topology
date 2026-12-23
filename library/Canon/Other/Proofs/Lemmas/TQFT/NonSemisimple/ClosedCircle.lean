import Canon.Other.Proofs.Lemmas.Manifold.ClosedBordism
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.GreatCircle.Meridian
import Canon.Other.Proofs.Manifold.RibbonGraphCover

/-!
# The great circle in the bordism between empty surfaces on the three-sphere

The identification of the three-sphere with a bordism between empty surfaces carries the framed
great circle across, with its complement and its meridians.

## Main definitions

* `Canon.ClosedGreatCircle.graph`: the coloured great circle in the bordism;
* `Canon.ClosedGreatCircle.pull`, `Canon.ClosedGreatCircle.meridian`: its complement and a meridian.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.ClosedGreatCircle

open GreatCircle (sphereManifold)

/-- The bordism between empty surfaces on the sphere. -/
abbrev bordism : Bordism (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2) :=
  closedBordism 2 sphereManifold

/-- The identification of the sphere with the bordism. -/
abbrev toBordism : SphereThree ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ bordism.carrier :=
  closedBordismDiffeomorph 2 sphereManifold

lemma mdifferentiableAt_toBordism (x : SphereThree) :
    MDifferentiableAt (𝓡 3) (collarModel 2) toBordism x :=
  toBordism.mdifferentiable (by simp) x

/-- The great circle with its framing, carried across. -/
def band (t : ℝ) : TangentBundle (collarModel 2) bordism.carrier :=
  tangentMap (𝓡 3) (collarModel 2) toBordism (GreatCircle.band t)

lemma band_proj (t : ℝ) : (band t).proj = toBordism (GreatCircle.point t) := rfl

lemma curveVelocity_band (t : ℝ) :
    (curveVelocity (collarModel 2) (fun u ↦ (band u).proj) t :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      differential (𝓡 3) (collarModel 2) toBordism (GreatCircle.point t)
        (curveVelocity (𝓡 3) GreatCircle.point t) := by
  have h := mfderiv_comp (I := 𝓘(ℝ)) t (mdifferentiableAt_toBordism (GreatCircle.point t))
    (f := GreatCircle.point)
    (((Bundle.contMDiff_proj (IB := 𝓡 3) (TangentSpace (𝓡 3) : SphereThree → Type _)).comp
      GreatCircle.contMDiff_band).mdifferentiableAt (by simp))
  exact DFunLike.congr_fun h (1 : ℝ)

lemma isFramedLinkBand_band : IsFramedLinkBand (n := 1) fun _ ↦ band where
  smooth _ := (toBordism.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp
    GreatCircle.contMDiff_band
  periodic _ t := congrArg (tangentMap (𝓡 3) (collarModel 2) toBordism)
    (GreatCircle.periodic_band t)
  injective i j s t h :=
    ⟨Subsingleton.elim i j, (GreatCircle.point_eq_iff s t).1 (toBordism.injective h)⟩
  independent _ t := by
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
      ![curveVelocity (collarModel 2) (fun u ↦ (band u).proj) t, (band t).2]
    rw [curveVelocity_band]
    have hinj : Injective (differential (𝓡 3) (collarModel 2) toBordism (GreatCircle.point t)) :=
      (toBordism.mfderivToContinuousLinearEquiv (by simp) _).injective
    refine LinearIndependent.pair_iff.2 fun a b hab ↦ ?_
    refine LinearIndependent.pair_iff.1 (GreatCircle.isFramedLinkBand_band.independent 0 t) a b
      (hinj ?_)
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
      differential (𝓡 3) (collarModel 2) toBordism (GreatCircle.point t)
    have key : ∀ u v : EuclideanSpace ℝ (Fin 3), a • D u + b • D v = 0 → D (a • u + b • v) = D 0 :=
      fun u v h ↦ by rw [map_add, map_smul, map_smul, h, map_zero]
    exact key _ _ hab

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

variable (Coupon) in
/-- The great circle with a colour, in the bordism. -/
def graph (U : κ) : EmbeddedRibbonGraph κ Coupon (collarModel 2) bordism.carrier where
  numLoops := 1
  numEdges := 0
  numCoupons := 0
  numEnds := 0
  loop _ := band
  edge := Fin.elim0
  coupon := Fin.elim0
  loopColour _ := U
  edgeColour := Fin.elim0
  label := Fin.elim0
  endpoint := Equiv.equivOfIsEmpty _ _
  isFramedLinkBand := isFramedLinkBand_band
  smooth_edge i := i.elim0
  independent_edge i := i.elim0
  smooth_coupon i := i.elim0
  immersed_coupon i := i.elim0
  injOn_edge p := p.1.elim0
  injOn_coupon p := p.1.elim0
  loop_ne_edge _ j := j.elim0
  loop_notMem_coupon _ _ c := c.elim0
  edge_notMem_coupon i := i.elim0
  end_notMem_coupon i := i.elim0
  attached i := i.elim0

lemma image_graph (U : κ) :
    (graph Coupon U).image = toBordism '' (GreatCircle.graph Coupon U).image := by
  ext q
  constructor
  · rintro (h | h)
    · obtain ⟨e | e, t, ht, rfl⟩ := mem_iUnion.1 h
      · exact ⟨GreatCircle.point t, Or.inl (mem_iUnion.2 ⟨Sum.inl e, t, ht, rfl⟩), rfl⟩
      · exact e.elim0
    · exact Fin.elim0 (mem_iUnion.1 h).choose
  · rintro ⟨x, h | h, rfl⟩
    · obtain ⟨e | e, t, ht, rfl⟩ := mem_iUnion.1 h
      · exact Or.inl (mem_iUnion.2 ⟨Sum.inl e, t, ht, rfl⟩)
      · exact e.elim0
    · exact Fin.elim0 (mem_iUnion.1 h).choose

lemma mem_image_graph (U : κ) {x : SphereThree} :
    toBordism x ∈ (graph Coupon U).image ↔ x ∈ (GreatCircle.graph Coupon U).image := by
  rw [image_graph]
  exact toBordism.injective.mem_set_image

/-- The way back to the sphere off the great circle. -/
def pull (U : κ) : C(↥(graph Coupon U).imageᶜ, ↥(GreatCircle.graph Coupon U).imageᶜ) :=
  ⟨fun p ↦ ⟨toBordism.symm p.1, fun h ↦ p.2
      (by rw [← toBordism.apply_symm_apply p.1]; exact (mem_image_graph U).2 h)⟩,
    (toBordism.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The way into the bordism off the great circle. -/
def push (U : κ) : C(↥(GreatCircle.graph Coupon U).imageᶜ, ↥(graph Coupon U).imageᶜ) :=
  ⟨fun p ↦ ⟨toBordism p.1, fun h ↦ p.2 ((mem_image_graph U).1 h)⟩,
    (toBordism.continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma pull_comp_push (U : κ) : (pull (Coupon := Coupon) U).comp (push U) = ContinuousMap.id _ :=
  ContinuousMap.ext fun p ↦ Subtype.ext (toBordism.symm_apply_apply p.1)

/-- The horizontal circle in the bordism. -/
def meridian (U : κ) : C(Circle, ↥(graph Coupon U).imageᶜ) :=
  (push U).comp (GreatCircle.meridian U)

theorem isMeridianLoop_meridian (U : κ) :
    IsMeridianLoop bordism.orientation (graph Coupon U).image
      ((graph Coupon U).curve (Sum.inl (0 : Fin 1))) univ (meridian (Coupon := Coupon) U) := by
  obtain ⟨φ, hloc, hinj, hor, hK, ⟨s, hs, hc, hsa⟩, hw⟩ :=
    GreatCircle.isMeridianLoop_meridian (Coupon := Coupon) U
  refine ⟨toBordism ∘ φ, fun x ↦ (hloc x).comp _ _ (toBordism.isLocalDiffeomorph _),
    toBordism.injective.comp hinj,
    (isOrientationPreserving_closedBordismDiffeomorph 2 sphereManifold).comp hor
      (toBordism.mdifferentiable (by simp))
      (fun x ↦ (hloc x).contMDiffAt.mdifferentiableAt (by simp)),
    fun x ↦ (mem_image_graph U).trans (hK x),
    ⟨s, hs, hc, fun z ↦ ⟨(hsa z).1, congrArg toBordism (hsa z).2⟩⟩,
    fun w ↦ congrArg toBordism (hw w)⟩

/-- A meridian in the bordism is one in the sphere. -/
theorem isMeridianLoop_pull {U : κ} {γ : C(Circle, ↥(graph Coupon U).imageᶜ)}
    (h : IsMeridianLoop bordism.orientation (graph Coupon U).image
      ((graph Coupon U).curve (Sum.inl (0 : Fin 1))) univ γ) :
    IsMeridianLoop (ManifoldOrientation.sphere 3) (GreatCircle.graph Coupon U).image
      GreatCircle.point univ ((pull U).comp γ) := by
  obtain ⟨φ, hloc, hinj, hor, hK, ⟨s, hs, hc, hsa⟩, hw⟩ := h
  refine ⟨toBordism.symm ∘ φ, fun x ↦ (hloc x).comp _ _ (toBordism.symm.isLocalDiffeomorph _),
    toBordism.symm.injective.comp hinj,
    (isOrientationPreserving_closedBordismDiffeomorph 2 sphereManifold).symm_diffeomorph.comp hor
      (toBordism.symm.mdifferentiable (by simp))
      (fun x ↦ (hloc x).contMDiffAt.mdifferentiableAt (by simp)),
    fun x ↦ ((mem_image_graph U).symm.trans (by
      simp only [comp_apply, toBordism.apply_symm_apply])).trans (hK x),
    ⟨s, hs, hc, fun z ↦ ⟨(hsa z).1, ?_⟩⟩,
    fun w ↦ congrArg toBordism.symm (hw w)⟩
  show toBordism.symm (φ !₂[0, 0, z]) = _
  rw [(hsa z).2]
  exact toBordism.symm_apply_apply _

end Canon.ClosedGreatCircle

end
