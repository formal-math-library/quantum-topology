import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Image
import Canon.Other.Proofs.Lemmas.Topology.FirstCohomologyUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.Knot
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.SiteClass

/-!
# The class on the level of the sphere handle

On the level of the surgery along the boxed circle, a class that is a class in the sphere turned
round the circle is the class of the surface on its part and that of the grading sphere on its
part: both classes are read off the level before surgery, where the turns vanish.

## Main results

* `Canon.singularHomology_hom_ext_of_chart`
* `Canon.SphereHandle.IsHandleSite.class_surfaceParam`
* `Canon.SphereHandle.IsHandleSite.class_sphereParam`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff Real

namespace Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Removing a point with a plane neighbourhood loses no first homology: a homomorphism is
determined on the complement of the point. -/
theorem singularHomology_hom_ext_of_chart {A : Type} [AddCommGroup A] {X : Type}
    [TopologicalSpace X] [T1Space X] {c : E2 → X} (hc : IsOpenEmbedding c)
    {w w' : singularHomology 1 X →+ A}
    (h : ∀ z, w (singularHomologyMap 1 (subtypeInclusion ({c 0}ᶜ : Set X)) z) =
      w' (singularHomologyMap 1 (subtypeInclusion ({c 0}ᶜ : Set X)) z)) : w = w' := by
  have heq : ({c 0}ᶜ : Set X) ∩ range c = c '' {x : E2 | x ≠ 0} := by
    ext y
    constructor
    · rintro ⟨hy, x, rfl⟩
      exact ⟨x, fun e ↦ hy (congrArg c e), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun e ↦ hx (hc.injective e), mem_range_self x⟩
  have : PathConnectedSpace ↥(({c 0}ᶜ : Set X) ∩ range c) := by
    rw [heq]
    exact isPathConnected_iff_pathConnectedSpace.1
      ((isPathConnected_compl_singleton_of_one_lt_rank (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) (0 : E2)).image
        hc.continuous)
  refine singularHomology_hom_ext isClosed_singleton.isOpen_compl hc.isOpen_range
    (eq_univ_of_forall fun y ↦ ?_) (fun y _ _ ↦ reducedHomology_zero_eq_zero y) h fun z ↦ ?_
  · by_cases hy : y = c 0
    exacts [.inr (hy ▸ mem_range_self 0), .inl hy]
  · let crd : C(range c, E2) := ⟨hc.isEmbedding.toHomeomorph.symm,
      hc.isEmbedding.toHomeomorph.symm.continuous⟩
    have hcrd : ∀ y, c (crd y) = (y : X) := fun y ↦
      congrArg Subtype.val (hc.isEmbedding.toHomeomorph.apply_symm_apply y)
    have h0 : singularHomologyMap 1 (subtypeInclusion (range c)) z = 0 := by
      rw [show subtypeInclusion (range c) = (⟨c, hc.continuous⟩ : C(E2, X)).comp crd from
        ContinuousMap.ext fun y ↦ (hcrd y).symm]
      exact singularHomologyMap_one_eq_zero_of_homotopic_const (c := c 0) ⟨{
        toFun := fun p ↦ c ((1 - (p.1 : ℝ)) • crd p.2)
        continuous_toFun := hc.continuous.comp (by fun_prop)
        map_zero_left := fun y ↦ by simp
        map_one_left := fun y ↦ by simp }⟩ z
    rw [h0, map_zero, map_zero]

namespace SphereHandle

open DecoratedSurface (gradingSlots gradingCoordinate gradingSphere gradingUnit)
open SphereCurves (southPole)

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r} {k : ℤ} {G : SpaceRibbonGraph r}
  {θ : singularHomology 1 ↥G.inSphere.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {f : SphereThree → ℝ} {e : S.surface.carrier → SphereThree} {Φ : E3 → E3}
  {d : E2 → S.surface.carrier}

/-- A function without zeros whose real part has a constant sign is nullhomotopic. -/
lemma homotopic_const_of_sign_re {X : Type} [TopologicalSpace X] (a : C(X, {z : ℂ // z ≠ 0}))
    {s : ℝ} (hs : s ≠ 0) (h : ∀ x, 0 < s * (a x : ℂ).re) :
    a.Homotopic (ContinuousMap.const X ⟨(s : ℂ), Complex.ofReal_ne_zero.2 hs⟩) :=
  ⟨{ toFun := fun p ↦ ⟨((1 - (p.1 : ℝ) : ℝ) : ℂ) * (a p.2 : ℂ) + ((p.1 : ℝ) : ℂ) * (s : ℂ),
      fun h0 ↦ by
        have hre := congrArg Complex.re h0
        simp at hre
        rcases p.1.2.1.eq_or_lt with e | e
        · rw [← e] at hre
          simp at hre
          simpa [hre] using h p.2
        · nlinarith [mul_nonneg (sub_nonneg.2 p.1.2.2) (h p.2).le,
            mul_pos e (mul_self_pos.2 hs), congrArg (s * ·) hre]⟩
     continuous_toFun := Continuous.subtype_mk (.add (.mul (by fun_prop)
       ((continuous_subtype_val.comp a.continuous).comp continuous_snd)) (by fun_prop)) _
     map_zero_left := fun x ↦ Subtype.ext (by simp)
     map_one_left := fun x ↦ Subtype.ext (by simp) }⟩

/-- The stereographic parametrisation is an open embedding. -/
lemma isOpenEmbedding_point : IsOpenEmbedding SpherePlane.point := by
  have hne : ∀ x, SpherePlane.point x ≠ southPole := fun x ↦
    sphere_ne_southPole fun h ↦ one_add_embedding_ne_zero x
      (by linarith [show SpherePlane.embedding x 2 = -1 from h])
  let E : E2 ≃ₜ ({southPole}ᶜ : Set (UnitSphere 2)) :=
    { toFun := fun x ↦ ⟨SpherePlane.point x, hne x⟩
      invFun := fun v ↦ SpherePlane.projection (v.1 : E3)
      left_inv := SpherePlane.projection_embedding
      right_inv := fun v ↦ Subtype.ext (Subtype.ext (SpherePlane.embedding_projection
        (mem_sphere_zero_iff_norm.1 v.1.2) fun h ↦ v.2 (sphere_eq_southPole_of_eq h)))
      continuous_toFun := SpherePlane.contMDiff_point.continuous.subtype_mk _
      continuous_invFun := continuous_iff_continuousAt.2 fun v ↦
        (projection_chart v.2).1.contMDiffAt.continuousAt.comp
          (f := (Subtype.val : ↥({southPole}ᶜ : Set (UnitSphere 2)) → UnitSphere 2))
          continuous_subtype_val.continuousAt }
  exact isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal.comp E.isOpenEmbedding

lemma continuous_radialMap_innerRadius : Continuous (radialMap innerRadius) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · refine continuousAt_id.congr ?_
    filter_upwards [ball_mem_nhds (0 : E2) (by norm_num : (0 : ℝ) < 3 / 4)] with z hz
    exact (radialMap_of_eq (innerRadius_of_le (mem_ball_zero_iff.1 hz).le)).symm
  · exact (radialMap_chart hx (innerRadius_mem (norm_pos_iff.2 hx)).1
      (exists_deriv_innerRadius_pos (norm_pos_iff.2 hx))
      fun s hs ↦ contDiffAt_innerRadius hs).1.contMDiffAt.continuousAt

lemma norm_radialMap_innerRadius_lt_one (x : E2) : ‖radialMap innerRadius x‖ < 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [radialMap_zero]
  · have hm := innerRadius_mem (norm_pos_iff.2 hx)
    rw [norm_radialMap hx hm.1.le]
    exact hm.2

/-- On the way from the radial map to the identity no point outside the slots meets them. -/
lemma segment_notMem_slotSet {k : ℤ} {x : E2} (hx : x ∉ slotSet k) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : (1 - t) • radialMap innerRadius x + t • x ∉ slotSet k := by
  rcases le_or_gt ‖x‖ (3 / 4) with hn | hn
  · rwa [radialMap_of_eq (innerRadius_of_le hn), ← add_smul, sub_add_cancel, one_smul]
  · intro hm
    have hpos : 0 < ‖x‖ := by linarith
    have hρ : 1 / 2 < innerRadius ‖x‖ := by
      refine (blend_mem (lo := 1 / 2) (hi := ‖x‖ + 1) (a := id)
        (b := fun s ↦ 1 - discRadius (1 / 4 / s))
        (fun _ ↦ ⟨by show 1 / 2 < ‖x‖; linarith, by show ‖x‖ < ‖x‖ + 1; linarith⟩)
        fun _ ↦ ?_).1
      have hu : 1 / 4 / ‖x‖ < 1 / 3 := by rw [div_lt_iff₀ hpos]; linarith
      exact ⟨by linarith [discRadius_le (show 0 ≤ 1 / 4 / ‖x‖ by positivity)],
        by linarith [discRadius_pos (show 0 < 1 / 4 / ‖x‖ by positivity)]⟩
    have hle := norm_le_half_of_mem_slotSet hm
    rw [radialMap_apply, smul_smul, ← add_smul, norm_smul, Real.norm_of_nonneg (by
      have : 0 ≤ 1 - t := by linarith
      positivity), add_mul, mul_assoc, div_mul_cancel₀ _ hpos.ne'] at hle
    rcases h0.eq_or_lt with rfl | ht
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hρ.le),
        mul_pos ht (show 0 < ‖x‖ - 1 / 2 by linarith)]

/-- A chart at the south pole of the grading sphere misses its points. -/
lemma exists_southCap (k : ℤ) : ∃ cap : E2 → UnitSphere 2, IsOpenEmbedding cap ∧
    cap 0 = southPole ∧ ∀ x, cap x ∈ (gradingSphere r k).pointsᶜ := by
  let turn : UnitSphere 2 ≃ₜ UnitSphere 2 :=
    { toFun := fun v ↦ ⟨halfTurn v, mem_sphere_zero_iff_norm.2
        ((norm_halfTurn v).trans (mem_sphere_zero_iff_norm.1 v.2))⟩
      invFun := fun v ↦ ⟨halfTurn v, mem_sphere_zero_iff_norm.2
        ((norm_halfTurn v).trans (mem_sphere_zero_iff_norm.1 v.2))⟩
      left_inv := fun v ↦ Subtype.ext (halfTurn_halfTurn v)
      right_inv := fun v ↦ Subtype.ext (halfTurn_halfTurn v)
      continuous_toFun := (halfTurn.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (halfTurn.continuous.comp continuous_subtype_val).subtype_mk _ }
  set u := OpenPartialHomeomorph.univBall (0 : E2) (1 / 4)
  let cap : E2 → UnitSphere 2 := turn ∘ SpherePlane.point ∘ u
  have hu : IsOpenEmbedding u :=
    u.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hcap : IsOpenEmbedding cap :=
    turn.isOpenEmbedding.comp (isOpenEmbedding_point.comp hu)
  have hcap0 : cap 0 = southPole := by
    refine sphere_eq_southPole_of_eq ?_
    simp [cap, u, turn, halfTurn_apply, SpherePlane.point, SpherePlane.embedding]
  have hcapP : ∀ x, cap x ∈ (gradingSphere r k).pointsᶜ := fun x ⟨i, hi⟩ ↦ by
    have hb : ‖u x‖ < 1 / 4 := mem_ball_zero_iff.1 (by
      rw [← OpenPartialHomeomorph.univBall_target (0 : E2) (by norm_num : (0 : ℝ) < 1 / 4)]
      exact u.map_source (by simp [u]))
    have h2 := congrArg (fun v : UnitSphere 2 ↦ (v : E3) 2) hi
    have hpt := one_add_embedding_ne_zero (u x)
    have hsq : ‖u x‖ ^ 2 < (1 / 4) ^ 2 := pow_lt_pow_left₀ hb (norm_nonneg _) two_ne_zero
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    have hd := SpherePlane.denominator_pos (u x)
    have hneg : (cap x : E3) 2 < 0 := by
      show (halfTurn (SpherePlane.embedding (u x))) 2 < 0
      have h1 := SpherePlane.one_add_embedding (u x)
      have h3 : 1 < 2 / (1 + ((u x) 0 ^ 2 + (u x) 1 ^ 2)) := by
        rw [lt_div_iff₀ hd]; nlinarith
      simp [halfTurn_apply]
      linarith
    change ((DecoratedSurface.gradingPoint ((gradingSlots k).get i)).proj : E3) 2 = _ at h2
    rw [DecoratedSurface.coe_gradingPoint] at h2
    rw [← h2] at hneg
    generalize (gradingSlots k).get i = a at hneg
    fin_cases a <;> norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hneg
  exact ⟨cap, hcap, hcap0, hcapP⟩

/-- Two maps to the punctured sphere whose coordinates differ by the radial map are homotopic. -/
lemma homotopic_point (k : ℤ) {Y : Type} [TopologicalSpace Y] (pr : C(Y, E2))
    (hpr : ∀ y, pr y ∉ slotSet k) (a b : C(Y, (gradingSphere r k).Punctured))
    (ha : ∀ y, (a y).1 = SpherePlane.point (radialMap innerRadius (pr y)))
    (hb : ∀ y, (b y).1 = SpherePlane.point (pr y)) : a.Homotopic b := by
  let c : unitInterval × Y → E2 := fun p ↦
    (1 - (p.1 : ℝ)) • radialMap innerRadius (pr p.2) + (p.1 : ℝ) • pr p.2
  have ht : Continuous fun p : unitInterval × Y ↦ (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hp : Continuous fun p : unitInterval × Y ↦ pr p.2 := pr.continuous.comp continuous_snd
  have hc : Continuous c :=
    (((continuous_const (y := (1 : ℝ))).sub ht).smul
      (continuous_radialMap_innerRadius.comp hp)).add (ht.smul hp)
  exact ⟨{
    toFun := fun p ↦ ⟨SpherePlane.point (c p),
      point_mem_compl_points (segment_notMem_slotSet (hpr p.2) p.1.2.1 p.1.2.2)⟩
    continuous_toFun := (SpherePlane.contMDiff_point.continuous.comp hc).subtype_mk _
    map_zero_left := fun y ↦ Subtype.ext (by
      refine Eq.trans ?_ (ha y).symm
      simp [c]
      rfl)
    map_one_left := fun y ↦ Subtype.ext (by
      refine Eq.trans ?_ (hb y).symm
      simp [c]
      rfl) }⟩

variable (h : IsHandleSite S k G θ f e Φ d)

include h

private lemma mem_range_disc {y : S.surface.carrier}
    (hy : e y ∈ range (toSphereThree ∘ Φ)) : y ∈ range d := by
  obtain ⟨z, hz⟩ := hy
  have h0 : z 0 = 0 := by
    have h1 := h.sign_box z
    rwa [show toSphereThree (Φ z) = e y from hz,
      show f (e y) = 0 from h.range_param.subset (mem_range_self y), sign_zero, eq_comm,
      sign_eq_zero_iff] at h1
  refine ⟨!₂[z 1, z 2], h.injective_param ?_⟩
  rw [h.param_disc, ← hz]
  refine congrArg (toSphereThree ∘ Φ) (PiLp.ext fun i ↦ ?_)
  fin_cases i <;> simp [slice_apply, h0]

/-- Off the points and the slots the level misses the graph. -/
theorem IsHandleSite.param_notMem_image {y : S.surface.carrier} (hp : y ∉ S.points)
    (hs : y ∉ d '' slotSet k) : e y ∉ G.inSphere.image := fun hy ↦ by
  rcases h.image_inter.subset ⟨hy, h.range_param.subset (mem_range_self y)⟩ with
    ⟨p, hp', e'⟩ | ⟨x, hx, e'⟩
  · exact hp (h.injective_param e' ▸ hp')
  · exact hs ⟨x, hx, h.injective_param ((h.param_disc x).trans e')⟩

variable {N : ClosedOrientedManifold 3} {σ : Fin 1 → ℝ × ℂ → N.carrier}
  {ψ : SphereThree → N.carrier}
  {T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (𝓡 3) N.carrier}
  {η : singularHomology 1 ↥T.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  (F : C(↥(boxKnot h.isLocalDiffeomorph_box h.injective_box).toLink.sphereImageᶜ,
    {z : ℂ // z ≠ 0}))
  {c : ℂ}
  (key : ∀ (Y : Type) [TopologicalSpace Y] (j : C(Y, ↥T.imageᶜ))
    (j₀ : C(Y, ↥G.inSphere.imageᶜ))
    (jK : C(Y, ↥(boxKnot h.isLocalDiffeomorph_box h.injective_box).toLink.sphereImageᶜ)),
    (∀ y, (jK y : SphereThree) = j₀ y) → (∀ y, (j y : N.carrier) = ψ (j₀ y)) →
    ∀ z, η (singularHomologyMap 1 j z) = θ (singularHomologyMap 1 j₀ z) +
      RelativeCohomologyOne.toHomologyHom (CircleWinding.logClass F Set.subsingleton_empty
        ((QuotientAddGroup.mk' _).comp (AddMonoidHom.mulLeft c)))
        (singularHomologyMap 1 jK z))
  (hF : ∀ (q : ↥(boxKnot h.isLocalDiffeomorph_box h.injective_box).toLink.sphereImageᶜ),
    f q = 0 → (F q : ℂ).im = 0 ∧
      ((∀ x, ‖x‖ ≤ 1 → (q : SphereThree) ≠ toSphereThree (Φ (slice x))) → 0 < (F q : ℂ).re) ∧
      ∀ x, ‖x‖ < 1 → (q : SphereThree) = toSphereThree (Φ (slice x)) → (F q : ℂ).re < 0)

include key hF

/-- On the part of the level at the surface the class is that of the surface. -/
theorem IsHandleSite.class_surfaceParam (j : C(S.Punctured, ↥T.imageᶜ))
    (hj : ∀ y, (j y : N.carrier) = surfaceParam σ ψ e d y.1) (z : singularHomology 1 S.Punctured) :
    η (singularHomologyMap 1 j z) = RelativeCohomologyOne.toHomologyHom S.omega z := by
  set P : E3 → SphereThree := toSphereThree ∘ Φ
  have hPi : Injective P := toSphereThree_injective.comp h.injective_box
  have hde : IsOpenEmbedding d :=
    IsLocalDiffeomorph.isOpenEmbedding h.isLocalDiffeomorph_disc h.injective_disc
  let cS : E2 → S.Punctured := fun x ↦ ⟨d x, h.disc_notMem_points x⟩
  have hcS : IsOpenEmbedding cS :=
    IsOpenEmbedding.of_comp cS (finite_range _).isClosed.isOpen_compl.isOpenEmbedding_subtypeVal hde
  refine DFunLike.congr_fun (singularHomology_hom_ext_of_chart hcS
    (w := η.comp (singularHomologyMap 1 j)) fun z ↦ ?_) z
  rw [AddMonoidHom.comp_apply, ← singularHomologyMap_comp]
  let U : Set S.Punctured := {cS 0}ᶜ
  change singularHomology 1 U at z
  have hne : ∀ y : U, y.1.1 ≠ d 0 := fun y e' ↦ y.2 (Subtype.ext e')
  have hnorm : ∀ (y : U) x, surfacePush d y.1.1 = d x → 1 < ‖x‖ := fun y x hx ↦
    (surfacePush_ne (Φ := P) hPi h.injective_param h.param_disc h.injective_disc
      (fun y ↦ mem_range_disc h) (hne y)).2 x ((congrArg e hx).trans (h.param_disc x))
  have hA : ∀ y : U, surfacePush d y.1.1 ∉ S.points ∪ d '' closedBall 0 (3 / 4) := fun y ↦ by
    rintro (hy | ⟨x, hx, hy⟩)
    · by_cases hr : y.1.1 ∈ range d
      · obtain ⟨x, hx⟩ := hr
        rw [← hx, surfacePush_apply h.injective_disc] at hy
        exact h.disc_notMem_points _ hy
      · rw [surfacePush_of_notMem hr] at hy
        exact y.1.2 hy
    · linarith [hnorm y x hy.symm, mem_closedBall_zero_iff.1 hx]
  let push : C(U, ↥(S.points ∪ d '' closedBall 0 (3 / 4))ᶜ) := ⟨fun y ↦ ⟨_, hA y⟩,
    (continuous_iff_continuousAt.2 fun y ↦
      (surfacePush_chart h.isLocalDiffeomorph_disc h.injective_disc h.oriented_disc
        (hne y)).1.contMDiffAt.continuousAt.comp (f := fun y : U ↦ y.1.1)
          (continuous_subtype_val.comp continuous_subtype_val).continuousAt).subtype_mk _⟩
  have hoff : ∀ y : ↥(S.points ∪ d '' closedBall 0 (3 / 4))ᶜ, e y ∉ G.inSphere.image := fun y ↦
    h.param_notMem_image (fun hy ↦ y.2 (.inl hy)) fun ⟨x, hx, hy⟩ ↦ y.2 (.inr ⟨x,
      mem_closedBall_zero_iff.2 (by linarith [norm_le_half_of_mem_slotSet hx]), hy⟩)
  let jA : C(↥(S.points ∪ d '' closedBall 0 (3 / 4))ᶜ, ↥G.inSphere.imageᶜ) :=
    ⟨fun y ↦ ⟨_, hoff y⟩, (h.contMDiff_param.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let jP : C(↥(S.points ∪ d '' closedBall 0 (3 / 4))ᶜ, S.Punctured) :=
    ⟨fun y ↦ ⟨y, fun hy ↦ y.2 (.inl hy)⟩, continuous_subtype_val.subtype_mk _⟩
  have hcore : ∀ y : U, e (surfacePush d y.1.1) ∈
      (boxKnot h.isLocalDiffeomorph_box h.injective_box).toLink.sphereImageᶜ := fun y ↦ by
    rw [← tubeCores_boxTube]
    exact (surfacePush_ne (Φ := P) hPi h.injective_param h.param_disc h.injective_disc
      (fun y ↦ mem_range_disc h) (hne y)).1
  let jK : C(U, ↥(boxKnot h.isLocalDiffeomorph_box h.injective_box).toLink.sphereImageᶜ) :=
    ⟨fun y ↦ ⟨_, hcore y⟩, ((h.contMDiff_param.continuous.comp
      (continuous_subtype_val.comp push.continuous))).subtype_mk _⟩
  rw [key U (j.comp (subtypeInclusion U)) (jA.comp push) jK (fun y ↦ rfl)
    (fun y ↦ (hj y.1).trans (if_neg (hne y)))]
  rw [CircleWinding.toHomologyHom_logClass_map_eq_zero _ _ _ jK
      (homotopic_const_of_sign_re _ one_ne_zero fun y ↦ by
        rw [one_mul]
        refine (hF (jK y) (h.range_param.subset (mem_range_self _))).2.1 fun x hx e' ↦ ?_
        linarith [hnorm y x (h.injective_param (e'.trans (h.param_disc x).symm))]) z,
    add_zero, singularHomologyMap_comp, h.omega_outer jA jP (fun y ↦ rfl) (fun y ↦ rfl),
    ← singularHomologyMap_comp]
  refine congrArg _ (Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic ?_ z)
  -- back from the push to the inclusion
  let H : unitInterval → S.surface.carrier → S.surface.carrier := fun t ↦
    extend d (fun x ↦ d ((1 - (t : ℝ)) • radialMap outerRadius x + (t : ℝ) • x)) id
  have hH : ∀ t x, H t (d x) = d ((1 - (t : ℝ)) • radialMap outerRadius x + (t : ℝ) • x) :=
    fun t x ↦ h.injective_disc.extend_apply _ _ x
  have hH' : ∀ t y, y ∉ range d → H t y = y := fun t y hy ↦ extend_apply' _ _ _ hy
  have hmem : ∀ (t : unitInterval) (y : U), H t y.1.1 ∈ S.pointsᶜ := fun t y hy ↦ by
    by_cases hr : y.1.1 ∈ range d
    · obtain ⟨x, hx⟩ := hr
      rw [← hx, hH] at hy
      exact h.disc_notMem_points _ hy
    · rw [hH' t _ hr] at hy
      exact y.1.2 hy
  have hcont : Continuous fun p : unitInterval × U ↦ H p.1 p.2.1.1 :=
    continuous_iff_continuousAt.2 fun ⟨t, y⟩ ↦ by
      have hv : Continuous fun p : unitInterval × U ↦ p.2.1.1 :=
        continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
      by_cases hr : y.1.1 ∈ range d
      · obtain ⟨x, hx⟩ := hr
        set crd := (IsOpenEmbedding.toOpenPartialHomeomorph d hde).symm
        have hd : ∀ x, crd (d x) = x := fun x ↦
          (IsOpenEmbedding.toOpenPartialHomeomorph d hde).left_inv (mem_univ x)
        have hx0 : x ≠ 0 := fun e' ↦ hne y (by rw [← hx, e'])
        have hc : ContinuousAt crd (d x) :=
          crd.continuousAt (show d x ∈ crd.source from ⟨x, mem_univ x, rfl⟩)
        have hr' : ContinuousAt (radialMap outerRadius) x :=
          (radialMap_chart hx0 (one_pos.trans (one_lt_outerRadius (norm_pos_iff.2 hx0)))
            (exists_deriv_outerRadius_pos _) fun s _ ↦
              contDiffAt_outerRadius s).1.contMDiffAt.continuousAt
        have hcy : ContinuousAt (fun p : unitInterval × U ↦ crd p.2.1.1) (t, y) :=
          ContinuousAt.comp_of_eq hc hv.continuousAt hx.symm
        have ht : ContinuousAt (fun p : unitInterval × U ↦ (p.1 : ℝ)) (t, y) :=
          (continuous_subtype_val.comp continuous_fst).continuousAt
        refine (hde.continuous.continuousAt.comp (((continuousAt_const (y := (1 : ℝ))).sub ht).smul
          (hr'.comp_of_eq hcy (by simp [← hx, hd])) |>.add (ht.smul hcy))).congr ?_
        filter_upwards [hv.continuousAt.preimage_mem_nhds
          (hde.isOpen_range.mem_nhds ⟨x, hx⟩)] with p ⟨w, hw⟩
        change d w = p.2.1.1 at hw
        simp only [comp_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply']
        rw [← hw, hH, hd]
      · refine hv.continuousAt.congr ?_
        filter_upwards [hv.continuousAt.preimage_mem_nhds
          ((((isCompact_closedBall (0 : E2) 2).image hde.continuous).isClosed.isOpen_compl).mem_nhds
            fun ⟨x, _, e'⟩ ↦ hr ⟨x, e'⟩)] with p hp
        by_cases hr' : p.2.1.1 ∈ range d
        · obtain ⟨x, hx⟩ := hr'
          have h2 : 2 < ‖x‖ := not_le.1 fun hle ↦ hp ⟨x, mem_closedBall_zero_iff.2 hle, hx⟩
          rw [← hx, hH, radialMap_of_eq (outerRadius_of_ge (by linarith)), ← add_smul,
            sub_add_cancel, one_smul]
        · exact (hH' _ _ hr').symm
  exact ⟨{
    toFun := fun p ↦ ⟨H p.1 p.2.1.1, hmem p.1 p.2⟩
    continuous_toFun := hcont.subtype_mk _
    map_zero_left := fun y ↦ Subtype.ext (by
      show H 0 y.1.1 = surfacePush d y.1.1
      by_cases hr : y.1.1 ∈ range d
      · obtain ⟨x, hx⟩ := hr
        rw [← hx, hH, surfacePush_apply h.injective_disc]
        simp
      · rw [hH' _ _ hr, surfacePush_of_notMem hr])
    map_one_left := fun y ↦ Subtype.ext (by
      show H 1 y.1.1 = y.1.1
      by_cases hr : y.1.1 ∈ range d
      · obtain ⟨x, hx⟩ := hr
        rw [← hx, hH]
        simp
      · rw [hH' _ _ hr]) }⟩

/-- On the part of the level at the sphere the class is that of the grading sphere. -/
theorem IsHandleSite.class_sphereParam (j : C((gradingSphere r k).Punctured, ↥T.imageᶜ))
    (hj : ∀ v, (j v : N.carrier) = sphereParam σ ψ (toSphereThree ∘ Φ) v.1)
    (z : singularHomology 1 (gradingSphere r k).Punctured) :
    η (singularHomologyMap 1 j z) =
      RelativeCohomologyOne.toHomologyHom (gradingSphere r k).omega z := by
  set P : E3 → SphereThree := toSphereThree ∘ Φ
  have hPi : Injective P := toSphereThree_injective.comp h.injective_box
  obtain ⟨cap, hcap, hcap0, hcapP⟩ := exists_southCap (r := r) k
  let cS : E2 → (gradingSphere r k).Punctured := fun x ↦ ⟨cap x, hcapP x⟩
  have hcS : IsOpenEmbedding cS := IsOpenEmbedding.of_comp cS
    (finite_range _).isClosed.isOpen_compl.isOpenEmbedding_subtypeVal hcap
  refine DFunLike.congr_fun (singularHomology_hom_ext_of_chart hcS
    (w := η.comp (singularHomologyMap 1 j)) fun z ↦ ?_) z
  rw [AddMonoidHom.comp_apply, ← singularHomologyMap_comp]
  let U : Set (gradingSphere r k).Punctured := {cS 0}ᶜ
  change singularHomology 1 U at z
  let pS : U → UnitSphere 2 := fun v ↦ v.1.1
  have hne : ∀ v : U, (v.1.1 : UnitSphere 2) ≠ southPole := fun v e' ↦
    v.2 (Subtype.ext (e'.trans hcap0.symm))
  have hpj : ∀ v : U, SpherePlane.point (SpherePlane.projection (pS v : E3)) = v.1.1 := fun v ↦
    Subtype.ext (SpherePlane.embedding_projection (mem_sphere_zero_iff_norm.1 v.1.1.2)
      fun e' ↦ hne v (sphere_eq_southPole_of_eq e'))
  have hns : ∀ v : U, SpherePlane.projection (pS v : E3) ∉ slotSet k := fun v ⟨i, hi⟩ ↦
    v.1.2 ⟨i, (congrArg SpherePlane.point hi).trans (hpj v)⟩
  have hprc : Continuous fun v : U ↦ SpherePlane.projection (pS v : E3) :=
    continuous_iff_continuousAt.2 fun v ↦
      (projection_chart (hne v)).1.contMDiffAt.continuousAt.comp
        (f := fun v : U ↦ (v.1.1 : UnitSphere 2))
        (continuous_subtype_val.comp continuous_subtype_val).continuousAt
  have hrad : ∀ v : U,
      radialMap innerRadius (SpherePlane.projection (pS v : E3)) ∈ ball (0 : E2) 1 \ slotSet k :=
    fun v ↦ ⟨mem_ball_zero_iff.2 (norm_radialMap_innerRadius_lt_one _), by
      simpa using segment_notMem_slotSet (hns v) le_rfl zero_le_one⟩
  let q : C(U, ↥(ball (0 : E2) 1 \ slotSet k)) :=
    ⟨fun v ↦ ⟨_, hrad v⟩, (continuous_radialMap_innerRadius.comp hprc).subtype_mk _⟩
  have hoff : ∀ x : ↥(ball (0 : E2) 1 \ slotSet k), P (slice x) ∉ G.inSphere.image := fun x hx ↦ by
    rw [show P (slice x) = e (d x) from (h.param_disc x).symm] at hx
    exact h.param_notMem_image (h.disc_notMem_points x)
      (fun ⟨y, hy, e'⟩ ↦ x.2.2 (h.injective_disc e' ▸ hy)) hx
  let jB : C(↥(ball (0 : E2) 1 \ slotSet k), ↥G.inSphere.imageᶜ) := ⟨fun x ↦ ⟨_, hoff x⟩,
    ((contMDiff_toSphereThree.continuous.comp h.isLocalDiffeomorph_box.contMDiff.continuous).comp
      (slice.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  let jS : C(↥(ball (0 : E2) 1 \ slotSet k), (gradingSphere r k).Punctured) :=
    ⟨fun x ↦ ⟨SpherePlane.point x.1, point_mem_compl_points x.2.2⟩,
      (SpherePlane.contMDiff_point.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hcore : ∀ v : U, P (slice (q v)) ∈
      (boxKnot h.isLocalDiffeomorph_box h.injective_box).toLink.sphereImageᶜ := fun v ↦ by
    rw [← tubeCores_boxTube]
    exact fun hc ↦ (mem_ball_zero_iff.1 (hrad v).1).ne ((mem_tubeCores_iff hPi _).1 hc)
  let jK : C(U, ↥(boxKnot h.isLocalDiffeomorph_box h.injective_box).toLink.sphereImageᶜ) :=
    ⟨fun v ↦ ⟨_, hcore v⟩, (continuous_subtype_val.comp (jB.comp q).continuous).subtype_mk _⟩
  rw [key U (j.comp (subtypeInclusion U)) (jB.comp q) jK (fun v ↦ rfl)
    (fun v ↦ (hj v.1).trans (if_neg (hne v)))]
  rw [CircleWinding.toHomologyHom_logClass_map_eq_zero _ _ _ jK
      (homotopic_const_of_sign_re _ (s := -1) (by norm_num) fun v ↦ by
        have hneg := (hF (jK v) (h.range_param.subset
          ⟨d (q v), h.param_disc _⟩)).2.2 (q v) (mem_ball_zero_iff.1 (hrad v).1) rfl
        simpa using hneg) z,
    add_zero, singularHomologyMap_comp,
    h.omega_inner jB jS (fun v ↦ rfl) (fun v ↦ rfl), ← singularHomologyMap_comp]
  refine congrArg _ (Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic ?_ z)
  exact homotopic_point k ⟨fun v : U ↦ SpherePlane.projection (pS v : E3), hprc⟩ hns
    (jS.comp q) (subtypeInclusion U) (fun v ↦ rfl) fun v ↦ (hpj v).symm

end SphereHandle

end Canon

end
