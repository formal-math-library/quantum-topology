import Canon.Other.Proofs.Lemmas.Knot.SphereCurves
import Canon.Other.Proofs.Lemmas.Manifold.Radial.Collar
import Canon.Other.Proofs.Lemmas.Manifold.SumOrientation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.BallArc
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Sphere
import Canon.Other.Proofs.TQFT.Weighted.LinkedBordism

/-!
# The sphere and the neck

The round sphere with its only Lagrangian, and the neck: the shell between the radii `1` and
`exp (1 / 4)` as a bordism from the empty surface to two spheres, the inner one read through the
antipodal map so that both are outgoing.
The collars of the neck together fill it but for the middle sphere of radius `exp (1 / 8)`.

## Main definitions

* `Canon.Neck.sphere`, `Canon.Neck.shellDomain`, `Canon.Neck.shell`;
* `Canon.Neck.shellFilling`, `Canon.Neck.ballFilling`: the neck and the ball without links.

## Main results

* `Canon.Neck.range_collar`: the collars of the neck miss only the middle sphere.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Canon.Neck

open Canon.Manifold
open SphereCurves (sphere₂)

theorem subsingleton_realFirstCohomology_sphere :
    Subsingleton (RealFirstCohomology sphere₂.carrier) := by
  have : Subsingleton (singularHomology 1 (UnitSphere 2)) :=
    subsingleton_singularHomology_sphere (m := 2) finrank_euclideanSpace_fin one_ne_zero
      (by norm_num)
  exact ⟨fun u v => AddMonoidHom.ext fun z => by
    rw [Subsingleton.elim (α := singularHomology 1 (UnitSphere 2)) z 0, map_zero, map_zero]⟩

/-- The round sphere with its only Lagrangian. -/
@[reducible]
def sphere : ExtendedSurface where
  surface := sphere₂
  lagrangian := ⊤
  isLagrangian := by
    have := subsingleton_realFirstCohomology_sphere
    exact Submodule.ext fun u => by simp [Subsingleton.elim u 0]

/-- A radial collar that runs inwards reverses the orientation. -/
theorem preservesOrientationAt_halfCollar_neg {a : ℝ} (ha : 0 < a)
    (p : UnitSphere 2 × EuclideanHalfSpace 1) :
    PreservesOrientationAt ((ManifoldOrientation.sphere 2).prod (ManifoldOrientation.halfSpace 1))
      (-standardOrientation 3) (RadialCollar.halfCollar 0 (-1) a) p := by
  have h := RadialCollar.preservesOrientationAt_halfCollar (c := 0) (σ := -1) ha (by norm_num) p
  rwa [if_neg (by norm_num)] at h

/-- The radius of the outer sphere. -/
def outerRadius : ℝ := Real.exp (1 / 4)

/-- The radius of the middle sphere. -/
def middleRadius : ℝ := Real.exp (1 / 8)

theorem one_lt_middleRadius : 1 < middleRadius := Real.one_lt_exp_iff.2 (by norm_num)

theorem middleRadius_lt_outerRadius : middleRadius < outerRadius :=
  Real.exp_lt_exp.2 (by norm_num)

theorem outerRadius_pos : 0 < outerRadius := Real.exp_pos _

theorem outerRadius_mul_exp : outerRadius * Real.exp (-1 / 8) = middleRadius := by
  rw [outerRadius, middleRadius, ← Real.exp_add]
  norm_num

/-- The antipodal map of the sphere. -/
def antipode (x : UnitSphere 2) : UnitSphere 2 := -x

theorem isLocalDiffeomorph_antipode : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ antipode := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let φ : UnitSphere 2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ UnitSphere 2 :=
    { toEquiv := Equiv.neg _
      contMDiff_toFun := contMDiff_neg_sphere
      contMDiff_invFun := contMDiff_neg_sphere }
  exact φ.isLocalDiffeomorph

/-- The collars of the neck: outwards from the inner sphere read through the antipodal map, and
inwards from the outer one. -/
def collarMap (p : (UnitSphere 2 ⊕ UnitSphere 2) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Sum.elim (fun y => RadialCollar.collarMap 0 1 1 (antipode y, p.2))
    (fun y => RadialCollar.collarMap 0 (-1) outerRadius (y, p.2)) p.1

theorem norm_collarMap_inl_lt (y : UnitSphere 2) (t : ℝ) :
    ‖collarMap (Sum.inl y, t)‖ < middleRadius := by
  show ‖RadialCollar.collarMap 0 1 1 (antipode y, t)‖ < _
  rw [← sub_zero (RadialCollar.collarMap 0 1 1 _), RadialCollar.norm_collarMap_sub one_pos]
  simpa [middleRadius] using RadialCollar.radius_lt (σ := 1) one_pos one_pos t

theorem lt_norm_collarMap_inr (y : UnitSphere 2) (t : ℝ) :
    middleRadius < ‖collarMap (Sum.inr y, t)‖ := by
  show _ < ‖RadialCollar.collarMap 0 (-1) outerRadius (y, t)‖
  rw [← sub_zero (RadialCollar.collarMap 0 (-1) outerRadius _),
    RadialCollar.norm_collarMap_sub outerRadius_pos, ← outerRadius_mul_exp]
  exact RadialCollar.lt_radius outerRadius_pos (by norm_num) t

theorem injective_collarMap : Injective collarMap := by
  rintro ⟨y | y, s⟩ ⟨z | z, t⟩ h
  · obtain ⟨e, rfl⟩ :=
      Prod.ext_iff.1 (RadialCollar.injective_collarMap one_pos one_ne_zero h)
    rw [neg_injective e]
  · exact absurd (h ▸ norm_collarMap_inl_lt y s) (lt_norm_collarMap_inr z t).not_gt
  · exact absurd (h ▸ lt_norm_collarMap_inr y s) (norm_collarMap_inl_lt z t).not_gt
  · obtain ⟨e, rfl⟩ :=
      Prod.ext_iff.1 (RadialCollar.injective_collarMap outerRadius_pos (by norm_num) h)
    rw [show y = z from e]

theorem collarMap_mem_iff (p : (UnitSphere 2 ⊕ UnitSphere 2) × ℝ) :
    ‖collarMap p‖ ∈ Icc 1 outerRadius ↔ 0 ≤ p.2 := by
  rcases p with ⟨y | y, t⟩
  · have e : ‖collarMap (Sum.inl y, t)‖ = RadialCollar.radius 1 1 t := by
      rw [← sub_zero (collarMap _)]
      exact RadialCollar.norm_collarMap_sub one_pos _
    rw [mem_Icc, and_iff_left
      ((norm_collarMap_inl_lt y t).trans middleRadius_lt_outerRadius).le, e,
      RadialCollar.le_radius_iff one_pos one_pos]
  · have e : ‖collarMap (Sum.inr y, t)‖ = RadialCollar.radius (-1) outerRadius t := by
      rw [← sub_zero (collarMap _)]
      exact RadialCollar.norm_collarMap_sub outerRadius_pos _
    rw [mem_Icc, and_iff_right (one_lt_middleRadius.trans (lt_norm_collarMap_inr y t)).le, e,
      RadialCollar.radius_le_iff outerRadius_pos (by norm_num)]

theorem image_zero_collarMap :
    collarMap '' {p | p.2 = 0} = {v | ‖v‖ = 1} ∪ {v | ‖v‖ = outerRadius} := by
  have h1 := RadialCollar.image_zero (c := 0) (σ := 1) (a := 1) one_pos one_ne_zero
  have h2 := RadialCollar.image_zero (c := 0) (σ := -1) (a := outerRadius) outerRadius_pos
    (by norm_num)
  simp only [sub_zero] at h1 h2
  rw [← h1, ← h2]
  ext v
  constructor
  · rintro ⟨⟨y | y, t⟩, ht, rfl⟩
    · exact .inl ⟨(antipode y, t), ht, rfl⟩
    · exact .inr ⟨(y, t), ht, rfl⟩
  · rintro (⟨⟨y, t⟩, ht, rfl⟩ | ⟨⟨y, t⟩, ht, rfl⟩)
    · exact ⟨(Sum.inl (antipode y), t), ht, by simp [collarMap, antipode]⟩
    · exact ⟨(Sum.inr y, t), ht, rfl⟩

/-- The shell between the radii `1` and `exp (1 / 4)`, collared along the radii. -/
def shellDomain : CollaredDomain 2 (UnitSphere 2 ⊕ UnitSphere 2) where
  carrier := {v | ‖v‖ ∈ Icc 1 outerRadius}
  collarMap := collarMap
  isCompact_carrier := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) outerRadius)
    |>.of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) fun v hv => mem_closedBall_zero_iff.2 hv.2
  injective_collarMap := injective_collarMap
  isLocalDiffeomorph_collarMap := by
    have hid : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ (id : ℝ → ℝ) :=
      (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph
    rintro ⟨y | y, s⟩
    · exact ((isLocalDiffeomorph_inl (M' := UnitSphere 2) y).prodMap (hid s)).of_comp_right
        (f := Prod.map Sum.inl id) (h := collarMap)
        (((isLocalDiffeomorph_antipode y).prodMap (hid s)).comp _ _
          (RadialCollar.isLocalDiffeomorph_collarMap one_pos one_ne_zero _))
    · exact ((isLocalDiffeomorph_inr (M' := UnitSphere 2) y).prodMap (hid s)).of_comp_right
        (f := Prod.map Sum.inr id) (h := collarMap)
        (RadialCollar.isLocalDiffeomorph_collarMap outerRadius_pos (by norm_num) _)
  mem_carrier_iff := collarMap_mem_iff
  isOpen_diff := by
    rw [image_zero_collarMap,
      show {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ ∈ Icc 1 outerRadius} \
          ({v | ‖v‖ = 1} ∪ {v | ‖v‖ = outerRadius}) =
        (fun v => ‖v‖) ⁻¹' Ioo 1 outerRadius by
          ext v; simp only [mem_sdiff, mem_ofPred_eq, mem_union, mem_preimage, mem_Icc, mem_Ioo,
            not_or, lt_iff_le_and_ne, ne_comm]; tauto]
    exact isOpen_Ioo.preimage continuous_norm

/-- The collars of the neck miss only the middle sphere. -/
theorem range_collar :
    range shellDomain.collar = {z | ‖shellDomain.val z‖ ≠ middleRadius} := by
  ext z
  constructor
  · rintro ⟨⟨y | y, t⟩, rfl⟩
    · exact (norm_collarMap_inl_lt y _).ne
    · exact (lt_norm_collarMap_inr y _).ne'
  intro hne
  obtain ⟨h1, h2⟩ : 1 ≤ ‖shellDomain.val z‖ ∧ ‖shellDomain.val z‖ ≤ outerRadius :=
    shellDomain.val_mem z
  have hpos : 0 < ‖shellDomain.val z‖ := one_pos.trans_le h1
  have hv : shellDomain.val z ≠ 0 := norm_pos_iff.1 hpos
  obtain ⟨p, hp⟩ : shellDomain.val z ∈ range collarMap := by
    rcases (show ‖shellDomain.val z‖ ≠ middleRadius from hne).lt_or_gt with h | h
    · obtain ⟨⟨y, t⟩, e⟩ := RadialCollar.mem_range_collarMap (c := 0) (σ := 1) one_pos one_ne_zero
        hv (by
          rw [sub_zero, RadialCollar.profileAt, div_one, div_one]
          have := Real.log_lt_log hpos h
          rw [middleRadius, Real.log_exp] at this
          linarith)
      exact ⟨(Sum.inl (antipode y), t), by simpa [collarMap, antipode] using e⟩
    · obtain ⟨⟨y, t⟩, e⟩ := RadialCollar.mem_range_collarMap (c := 0) (σ := -1) outerRadius_pos
        (by norm_num) hv (by
          rw [sub_zero, RadialCollar.profileAt, Real.log_div hpos.ne' outerRadius_pos.ne']
          have := Real.log_lt_log (zero_lt_one.trans one_lt_middleRadius) h
          rw [middleRadius, Real.log_exp] at this
          rw [outerRadius, Real.log_exp]
          linarith)
      exact ⟨(Sum.inr y, t), e⟩
  refine ⟨(p.1, halfLineMk p.2), shellDomain.val_injective ?_⟩
  rw [CollaredDomain.val_collar, halfLineCoord_mk]
  show collarMap (p.1, max p.2 0) = _
  rw [max_eq_left ((collarMap_mem_iff p).1 (hp ▸ ⟨h1, h2⟩))]
  exact hp

/-- The collars of the neck reverse orientation. -/
theorem isOrientationReversing_shellCollar :
    IsOrientationReversing (sphere₂.disjointUnion sphere₂).collarOrientation
      shellDomain.orientation shellDomain.collar := by
  have hs : MDifferentiable (collarModel 2) (collarModel 2) shellDomain.collar :=
    shellDomain.isLocalDiffeomorph_collar.mdifferentiable (by simp)
  have hneg : ∀ v : EuclideanSpace ℝ (Fin 3), PreservesOrientationAt (standardOrientation 3)
      (-standardOrientation 3) (fun v : EuclideanSpace ℝ (Fin 3) => -v) v := fun v => by
    set R : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))
    have hdet : LinearMap.det R.toLinearMap = -1 := by
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.det_fin_three]
      simp [LinearMap.toMatrix_apply, R]
    have hd : differential (𝓡 3) (𝓡 3) (fun v : EuclideanSpace ℝ (Fin 3) => -v) v = R :=
      R.hasFDerivAt.hasMFDerivAt.mfderiv
    refine (preservesOrientationAt_or_neg (o := standardOrientation 3)
      (o' := standardOrientation 3) ?_).resolve_left fun hp => ?_
    · rw [hd]
      exact LinearMap.equivOfDetNeZero R.toLinearMap (by rw [hdet]; norm_num) |>.bijective
    · unfold PreservesOrientationAt at hp
      rw [hd] at hp
      have := (preservesOrientation_self_iff_det_pos _ _).1
        (hp : PreservesOrientation R.toLinearMap (euclideanOrientation 3) (euclideanOrientation 3))
      rw [hdet] at this
      linarith
  have hsum : ∀ (f : UnitSphere 2 → UnitSphere 2 ⊕ UnitSphere 2),
      MDifferentiable (𝓡 2) (𝓡 2) f →
      IsOrientationPreserving sphere₂.orientation (sphere₂.disjointUnion sphere₂).orientation f →
      ∀ y t, PreservesOrientationAt sphere₂.collarOrientation (-standardOrientation 3)
        (fun p : UnitSphere 2 × EuclideanHalfSpace 1 => collarMap (f p.1, halfLineCoord p.2))
        (y, t) →
      PreservesOrientationAt (sphere₂.disjointUnion sphere₂).collarOrientation
        (-shellDomain.orientation) shellDomain.collar (f y, t) := fun f hfd hfo y t h => by
    refine PreservesOrientationAt.of_comp_right (f := Prod.map f id) (x := (y, t))
      ((hfo.prodMap (isOrientationPreserving_id (ManifoldOrientation.halfSpace 1))
        hfd mdifferentiable_id) (y, t)) ?_ (hs _)
      ((hfd y).prodMap mdifferentiableAt_id)
    exact PreservesOrientationAt.of_comp_left (g := shellDomain.val)
      (o'' := -standardOrientation 3)
      (isOrientationPreserving_neg_neg_iff.2 shellDomain.isOrientationPreserving_val _) h
      ((shellDomain.contMDiff_val _).mdifferentiableAt (by simp))
      ((hs _).comp _ ((hfd y).prodMap mdifferentiableAt_id))
  rintro ⟨y | y, t⟩
  · refine hsum Sum.inl (fun _ => mdifferentiableAt_inl _)
      ((ManifoldOrientation.sphere 2).isOrientationPreserving_inl _) y t ?_
    have h := RadialCollar.preservesOrientationAt_halfCollar (c := 0) (σ := 1) one_pos one_ne_zero
      (y, t)
    rw [if_pos one_pos] at h
    rw [show (fun p : UnitSphere 2 × EuclideanHalfSpace 1 =>
        collarMap (Sum.inl p.1, halfLineCoord p.2)) =
        (fun v : EuclideanSpace ℝ (Fin 3) => -v) ∘ RadialCollar.halfCollar 0 1 1 from
        funext fun p => by
      simp [collarMap, RadialCollar.halfCollar, RadialCollar.collarMap, antipode]]
    exact (hneg _).comp h ((differentiable_id.neg).differentiableAt.mdifferentiableAt)
      (((RadialCollar.isLocalDiffeomorph_collarMap one_pos one_ne_zero _).mdifferentiableAt
        (by simp)).comp _ (mdifferentiableAt_id.prodMap
          ((contMDiff_halfLineCoord (n := 1)).mdifferentiableAt one_ne_zero)))
  · exact hsum Sum.inr (fun _ => mdifferentiableAt_inr _)
      ((ManifoldOrientation.sphere 2).isOrientationPreserving_inr _) y t
      (preservesOrientationAt_halfCollar_neg outerRadius_pos (y, t))

/-- The neck as a bordism from the empty surface to two spheres. -/
def shell : Bordism (ClosedOrientedManifold.empty 2) (sphere₂.disjointUnion sphere₂) where
  carrier := shellDomain.Space
  orientation := shellDomain.orientation
  inCollar := isEmptyElim
  outCollar := shellDomain.collar
  isOpenEmbedding_inCollar :=
    ⟨⟨⟨Subsingleton.elim _ _⟩, isEmptyElim⟩, by simp [range_eq_empty]⟩
  isOpenEmbedding_outCollar := shellDomain.isOpenEmbedding_collar
  isLocalDiffeomorph_inCollar := isEmptyElim
  isLocalDiffeomorph_outCollar := shellDomain.isLocalDiffeomorph_collar
  isOrientationPreserving_inCollar := isEmptyElim
  isOrientationReversing_outCollar := isOrientationReversing_shellCollar
  disjoint_collars := by simp [range_eq_empty]
  boundary_eq := by simp [shellDomain.boundary_eq, Set.eq_empty_of_isEmpty]

/-- The neck of weight zero without a link. -/
def shellFilling : LinkedBordism ExtendedSurface.empty (sphere.disjointUnion sphere) where
  bordism := shell
  weight := 0
  link := FramedLink.emptyLink _ _
  link_subset_interior := by simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink]

/-- The ball of weight zero without a link. -/
def ballFilling : LinkedBordism ExtendedSurface.empty sphere where
  bordism := BallArc.bordism
  weight := 0
  link := FramedLink.emptyLink _ _
  link_subset_interior := by simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink]

end Canon.Neck

end
