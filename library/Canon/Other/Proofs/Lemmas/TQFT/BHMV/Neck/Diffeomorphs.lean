import Canon.Other.Proofs.Lemmas.Manifold.Circle.SphereTorus
import Canon.Other.Proofs.Lemmas.Manifold.DomainComplement
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.Gluing
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.Model
import Canon.Other.Proofs.TQFT.BHMV.UniversalConstruction
import Canon.Other.Proofs.TQFT.BordismReversal

/-!
# The closed manifolds glued from necks and balls

A ball glued to its reverse is the three-sphere, and so is the neck glued to two balls turned
round; the neck glued to its reverse is the product of the circle and the sphere.

## Main results

* `Canon.Neck.exists_diffeomorph_ball_double`
* `Canon.Neck.exists_diffeomorph_shell_balls`
* `Canon.Neck.exists_diffeomorph_shell_double`
-/

noncomputable section

open Set Function Filter Topology Real
open Canon.Manifold Canon.Tie Canon.SphereThree
open scoped Manifold ContDiff

namespace Canon.Neck

open CircleSurgery (CircleTimesSphere puncturedSpace dilationProj quotientMapAll)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An affine change of the line, as a local diffeomorphism. -/
theorem isLocalDiffeomorph_affine {k : ℝ} (hk : k ≠ 0) (b : ℝ) :
    IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ fun s : ℝ => k * s + b :=
  ({ toFun := fun s => k * s + b
     invFun := fun s => k⁻¹ * (s - b)
     left_inv := fun s => by field_simp; ring
     right_inv := fun s => by field_simp; ring
     contMDiff_toFun := ((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff
     contMDiff_invFun := (contDiff_const.mul (contDiff_id.sub contDiff_const)).contMDiff } :
    ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ).isLocalDiffeomorph

theorem log_norm_polarMap (p : UnitSphere 2 × ℝ) : log ‖polarMap p‖ = p.2 := by
  rw [norm_polarMap, log_exp]

theorem isLocalDiffeomorph_sphereThree_polarMap :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (toSphereThree ∘ polarMap) := fun p =>
  (isLocalDiffeomorph_polarMap p).comp _ _ (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)

theorem isLocalDiffeomorph_antiStereo : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ antiStereo := fun w =>
  ⟨{ toPartialEquiv := antiStereoChart.symm.toPartialEquiv
     open_source := antiStereoChart.open_target
     open_target := antiStereoChart.open_source
     contMDiffOn_toFun := contMDiff_antiStereo.contMDiffOn
     contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas antiStereoChart_mem_maximalAtlas },
    mem_univ w, fun _ _ => rfl⟩

theorem antiStereo_injective : Injective antiStereo := fun _ _ h =>
  neg_injective (toSphereThree_injective (neg_injective h))

/-- The two projections in polar coordinates. -/
theorem antiStereo_polarMap (p : UnitSphere 2 × ℝ) :
    antiStereo (polarMap p) = toSphereThree (polarMap (p.1, -p.2)) := by
  rw [← toSphereThree_eq_antiStereo (polarMap_ne_zero p),
    show sqLength (polarMap p) = ‖polarMap p‖ ^ 2 by
      simp [sqLength, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three],
    norm_polarMap, polarMap, polarMap, smul_smul]
  congr 2
  rw [exp_neg]
  field_simp

theorem antiStereo_zero : antiStereo 0 = northPole := by
  refine (eq_northPole_iff _).2 ?_
  simp [antiStereo, toSphereThree, mk', sqLength]

theorem quotientMapAll_polarMap (p : UnitSphere 2 × ℝ) :
    quotientMapAll (polarMap p) = ((Circle.exp p.2, p.1) : Circle × UnitSphere 2) :=
  CircleProdSphere.quotientMap_polar (p.2, p.1)

theorem isLocalDiffeomorph_quotientMapAll_polarMap :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (quotientMapAll ∘ polarMap) := fun p =>
  (isLocalDiffeomorph_polarMap p).comp _ _
    ((puncturedSpace.isLocalDiffeomorph_val ⟨polarMap p, polarMap_ne_zero p⟩).of_comp_right
      (CircleSurgery.isLocalDiffeomorph_dilationProj ⟨polarMap p, polarMap_ne_zero p⟩))

/-! ### The ball and the neck in polar coordinates -/

/-- The collar of the ball in polar coordinates, near the sphere. -/
theorem val_ball_collar (y : UnitSphere 2) {s : ℝ} (h0 : 0 ≤ s) (h : s ≤ 1 / 16) :
    BallArc.domain.val (BallArc.domain.collar (y, halfLineMk s)) = polarMap (y, -(s / 4)) := by
  rw [BallArc.val_collar]
  simp only [RadialCollar.halfCollar, RadialCollar.collarMap, RadialCollar.radius, Prod.map, id,
    halfLineCoord_mk, max_eq_left h0, collarProfile_of_le h, polarMap]
  rw [zero_add, one_mul]
  ring_nf

theorem log_norm_ball_nonpos (v : BallArc.domain.Space) : log ‖BallArc.domain.val v‖ ≤ 0 :=
  log_nonpos (norm_nonneg _) (mem_closedBall_zero_iff.1 (BallArc.domain.val_mem v))

/-- A point of the ball on the sphere is on the zero section of the collar. -/
theorem eq_ball_collar_zero {v : BallArc.domain.Space} (hv : BallArc.domain.val v ≠ 0)
    (h : log ‖BallArc.domain.val v‖ = 0) :
    v = BallArc.domain.collar (RadialCollar.direction (BallArc.domain.val v), 0) := by
  refine BallArc.domain.val_injective ?_
  have h1 : ‖BallArc.domain.val v‖ = 1 := by rw [← exp_log (norm_pos_iff.2 hv), h, exp_zero]
  rw [BallArc.val_collar_zero, RadialCollar.coe_direction hv, h1, inv_one, one_smul]

theorem isLocalDiffeomorphAt_ballVal {v : BallArc.domain.Space}
    (hv : ∀ y, v ≠ BallArc.domain.collar (y, 0)) :
    IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ BallArc.domain.val v :=
  BallArc.domain.isLocalDiffeomorphAt_val fun ⟨p, hp, e⟩ => hv p.1 (by
    rw [← e]
    exact congrArg _ (Prod.ext rfl (show p.2 = 0 from hp)))

theorem shell_val_ne_zero (v : shellDomain.Space) : shellDomain.val v ≠ 0 := fun h => by
  have := (shellDomain.val_mem v).1
  rw [h, norm_zero] at this
  linarith

theorem log_norm_shell_mem (v : shellDomain.Space) :
    log ‖shellDomain.val v‖ ∈ Icc (0 : ℝ) (1 / 4) := by
  obtain ⟨h1, h2⟩ : 1 ≤ ‖shellDomain.val v‖ ∧ ‖shellDomain.val v‖ ≤ outerRadius :=
    shellDomain.val_mem v
  exact ⟨log_nonneg h1, (log_le_iff_le_exp (one_pos.trans_le h1)).2 h2⟩

theorem val_shell_inl (y : UnitSphere 2) {s : ℝ} (h0 : 0 ≤ s) (h : s ≤ 1 / 16) :
    shellDomain.val (shellDomain.collar (Sum.inl y, halfLineMk s)) = polarMap (-y, s / 4) := by
  rw [CollaredDomain.val_collar]
  simp only [shellDomain, collarMap, Sum.elim_inl, antipode, RadialCollar.collarMap,
    RadialCollar.radius, halfLineCoord_mk, max_eq_left h0, collarProfile_of_le h, polarMap]
  rw [zero_add, one_mul, one_mul]

theorem val_shell_inr (y : UnitSphere 2) {s : ℝ} (h0 : 0 ≤ s) (h : s ≤ 1 / 16) :
    shellDomain.val (shellDomain.collar (Sum.inr y, halfLineMk s)) =
      polarMap (y, 1 / 4 - s / 4) := by
  rw [CollaredDomain.val_collar]
  simp only [shellDomain, collarMap, Sum.elim_inr, RadialCollar.collarMap,
    RadialCollar.radius, halfLineCoord_mk, max_eq_left h0, collarProfile_of_le h, polarMap]
  rw [zero_add, outerRadius, ← exp_add]
  ring_nf

theorem halfLineMk_zero : halfLineMk 0 = (0 : EuclideanHalfSpace 1) :=
  halfLineCoord_eq_zero.1 (by simp [halfLineCoord_mk])

theorem eq_shell_collar_inl {v : shellDomain.Space} (h : log ‖shellDomain.val v‖ = 0) :
    v = shellDomain.collar (Sum.inl (-RadialCollar.direction (shellDomain.val v)), 0) := by
  refine shellDomain.val_injective ?_
  rw [← halfLineMk_zero, val_shell_inl _ le_rfl (by norm_num), neg_neg, zero_div]
  conv_lhs => rw [← polarMap_log _ (shell_val_ne_zero v), h]

theorem eq_shell_collar_inr {v : shellDomain.Space} (h : log ‖shellDomain.val v‖ = 1 / 4) :
    v = shellDomain.collar (Sum.inr (RadialCollar.direction (shellDomain.val v)), 0) := by
  refine shellDomain.val_injective ?_
  rw [← halfLineMk_zero, val_shell_inr _ le_rfl (by norm_num), zero_div, sub_zero]
  conv_lhs => rw [← polarMap_log _ (shell_val_ne_zero v), h]

theorem isLocalDiffeomorphAt_shellVal {v : shellDomain.Space}
    (hv : v ∉ range fun y => shellDomain.collar (y, 0)) :
    IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ shellDomain.val v :=
  shellDomain.isLocalDiffeomorphAt_val fun ⟨p, hp, e⟩ => hv ⟨p.1, by
    rw [← e]
    exact congrArg _ (Prod.ext rfl (show (0 : EuclideanHalfSpace 1) = p.2 from hp.symm))⟩

theorem isLocalDiffeomorph_neg_sphere :
    IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ fun y : UnitSphere 2 => -y :=
  isLocalDiffeomorph_antipode

/-- A map given on each of two spheres times the line by an affine change of the line is a local
diffeomorphism, as soon as the map it is composed with is one. -/
theorem isLocalDiffeomorph_twoSided {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {Φ : UnitSphere 2 × ℝ → N}
    (hΦ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ Φ) {k₁ k₂ : ℝ} (h₁ : k₁ ≠ 0)
    (h₂ : k₂ ≠ 0) (b₁ b₂ : ℝ) :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞
      fun p : (UnitSphere 2 ⊕ UnitSphere 2) × ℝ =>
        Sum.elim (fun y => Φ (-y, k₁ * p.2 + b₁)) (fun y => Φ (y, k₂ * p.2 + b₂)) p.1 := by
  have hid : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ (id : ℝ → ℝ) :=
    (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph
  rintro ⟨y | y, s⟩
  · exact ((isLocalDiffeomorph_inl (M' := UnitSphere 2) y).prodMap (hid s)).of_comp_right
      (f := Prod.map Sum.inl id)
      (((isLocalDiffeomorph_neg_sphere y).prodMap (isLocalDiffeomorph_affine h₁ b₁ s)).comp _ _
        (hΦ _))
  · exact ((isLocalDiffeomorph_inr (M' := UnitSphere 2) y).prodMap (hid s)).of_comp_right
      (f := Prod.map Sum.inr id)
      ((((Diffeomorph.refl (𝓡 2) (UnitSphere 2) ∞).isLocalDiffeomorph y).prodMap
        (isLocalDiffeomorph_affine h₂ b₂ s)).comp _ _ (hΦ _))

/-! ### The three closed manifolds -/

/-- A ball glued to its reverse is the three-sphere. -/
theorem exists_diffeomorph_ball_double :
    Nonempty ((BallArc.bordism.comp BallArc.bordism.reverse).carrier
      ≃ₘ^∞⟮collarModel 2, 𝓡 3⟯ SphereThree) := by
  let D := BallArc.domain
  refine Exists.elim (Bordism.exists_diffeomorph_comp_of_closed BallArc.bordism
    BallArc.bordism.reverse (f := fun v => toSphereThree (D.val v))
    (g := fun v => antiStereo (D.val v))
    (F := fun p : UnitSphere 2 × ℝ => toSphereThree (polarMap (p.1, 1 / 4 * p.2 + 0)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) fun Φ _ => ⟨Φ⟩
  · exact fun v hv => (isLocalDiffeomorphAt_ballVal fun y e => hv ⟨y, e.symm⟩).comp _ _
      (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)
  · exact fun v hv => (isLocalDiffeomorphAt_ballVal fun y e => hv ⟨y, e.symm⟩).comp _ _
      (isLocalDiffeomorph_antiStereo _)
  · exact fun y => ((((Diffeomorph.refl (𝓡 2) (UnitSphere 2) ∞).isLocalDiffeomorph y).prodMap
      (isLocalDiffeomorph_affine (by norm_num) 0 0)).comp _ _
      (isLocalDiffeomorph_sphereThree_polarMap _))
  · intro y s h0 h
    show toSphereThree (D.val (D.collar (y, halfLineMk s))) = _
    rw [val_ball_collar y h0 h]
    ring_nf
  · intro y s h0 h
    show antiStereo (D.val (D.collar (y, halfLineMk s))) = _
    rw [val_ball_collar y h0 h, antiStereo_polarMap]
    ring_nf
  · exact toSphereThree_injective.comp D.val_injective
  · exact antiStereo_injective.comp D.val_injective
  · intro a b h
    by_cases hb : D.val b = 0
    · simp only [hb, antiStereo_zero] at h
      exact absurd h (toSphereThree_ne_northPole _)
    rw [← polarMap_log _ hb, antiStereo_polarMap] at h
    have e := toSphereThree_injective h
    have ha0 : D.val a ≠ 0 := e ▸ polarMap_ne_zero _
    have hl : log ‖D.val a‖ = -log ‖D.val b‖ := by rw [e, log_norm_polarMap]
    have := log_norm_ball_nonpos a
    have := log_norm_ball_nonpos b
    rw [← polarMap_log _ ha0] at e
    refine ⟨RadialCollar.direction (D.val b), ?_, eq_ball_collar_zero hb (by linarith)⟩
    have hd : RadialCollar.direction (D.val a) = RadialCollar.direction (D.val b) :=
      (Prod.mk.inj (polarMap_injective e)).1
    rw [← hd]
    exact eq_ball_collar_zero ha0 (by linarith)
  · intro q
    rcases eq_or_ne q northPole with rfl | hq
    · exact .inr ⟨⟨0, mem_closedBall_zero_iff.2 (by simp)⟩, antiStereo_zero⟩
    rw [← toSphereThree_ofSphereThree hq]
    set u := ofSphereThree q
    by_cases hu : ‖u‖ ≤ 1
    · exact .inl ⟨⟨u, mem_closedBall_zero_iff.2 hu⟩, rfl⟩
    have hu0 : u ≠ 0 := fun e => hu (by simp [e])
    refine .inr ⟨⟨polarMap (RadialCollar.direction u, -log ‖u‖), mem_closedBall_zero_iff.2 ?_⟩, ?_⟩
    · rw [norm_polarMap, exp_le_one_iff, neg_nonpos]
      exact log_nonneg (not_le.1 hu).le
    · show antiStereo (polarMap _) = _
      rw [antiStereo_polarMap, neg_neg, polarMap_log u hu0]

/-- The two balls as one bordism from the empty surface. -/
def ballPair : Bordism (ClosedOrientedManifold.empty 2)
    (SphereCurves.sphere₂.disjointUnion SphereCurves.sphere₂) :=
  (BallArc.bordism.sum BallArc.bordism).precomp LinkedBordism.emptyDouble fun z => isEmptyElim z

/-- The neck glued to the two balls turned round is the three-sphere. -/
theorem exists_diffeomorph_shell_balls :
    Nonempty ((shell.comp ballPair.reverse).carrier ≃ₘ^∞⟮collarModel 2, 𝓡 3⟯ SphereThree) := by
  let D := BallArc.domain
  let g : D.Space ⊕ D.Space → SphereThree :=
    Sum.elim (fun v => toSphereThree (-D.val v)) fun v => antiStereo (exp (-(1 / 4)) • D.val v)
  have hneg : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun v : E3 => -v :=
    (ContinuousLinearEquiv.neg ℝ).toDiffeomorph.isLocalDiffeomorph
  have hscale : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun v : E3 => exp (-(1 / 4)) • v :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (exp (-(1 / 4))) (exp_pos _).ne')
      ).toDiffeomorph.isLocalDiffeomorph
  have hinr : ∀ v, D.val v ≠ 0 → antiStereo (exp (-(1 / 4)) • D.val v) = toSphereThree
      (polarMap (RadialCollar.direction (D.val v), 1 / 4 - log ‖D.val v‖)) := fun v hv => by
    conv_lhs => rw [← polarMap_log (D.val v) hv, smul_polarMap, antiStereo_polarMap]
    ring_nf
  have hne : ∀ v w, toSphereThree (-D.val v) ≠ antiStereo (exp (-(1 / 4)) • D.val w) :=
    fun v w h => by
      by_cases hw : D.val w = 0
      · simp only [hw, smul_zero, antiStereo_zero] at h
        exact toSphereThree_ne_northPole _ h
      rw [hinr w hw] at h
      have e := congrArg norm (toSphereThree_injective h)
      rw [norm_neg, norm_polarMap] at e
      have h1 := mem_closedBall_zero_iff.1 (D.val_mem v)
      rw [e, exp_le_one_iff] at h1
      linarith [log_norm_ball_nonpos w]
  refine Exists.elim (Bordism.exists_diffeomorph_comp_of_closed shell
    ballPair.reverse (f := fun v => toSphereThree (shellDomain.val v)) (g := g)
    (F := fun p => Sum.elim (fun y => (toSphereThree ∘ polarMap) (-y, -(1 / 4) * p.2 + 0))
      (fun y => (toSphereThree ∘ polarMap) (y, 1 / 4 * p.2 + 1 / 4)) p.1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) fun Φ _ => ⟨Φ⟩
  · exact fun v hv => (isLocalDiffeomorphAt_shellVal hv).comp _ _
      (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)
  · rintro (v | v) hv
    · refine (isLocalDiffeomorph_inl (M' := D.Space) v).of_comp_right ?_
      exact ((isLocalDiffeomorphAt_ballVal fun y e => hv ⟨Sum.inl y, congrArg Sum.inl e.symm⟩).comp
        _ _ (hneg _)).comp _ _ (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)
    · refine (isLocalDiffeomorph_inr (M' := D.Space) v).of_comp_right ?_
      exact ((isLocalDiffeomorphAt_ballVal fun y e => hv ⟨Sum.inr y, congrArg Sum.inr e.symm⟩).comp
        _ _ (hscale _)).comp _ _ (isLocalDiffeomorph_antiStereo _)
  · exact fun y => isLocalDiffeomorph_twoSided isLocalDiffeomorph_sphereThree_polarMap
      (by norm_num) (by norm_num) 0 (1 / 4) _
  · rintro (y | y) s h0 h
    · show toSphereThree (shellDomain.val (shellDomain.collar (Sum.inl y, halfLineMk s))) = _
      rw [val_shell_inl y h0 h]
      simp only [comp_apply, Sum.elim_inl]
      ring_nf
    · show toSphereThree (shellDomain.val (shellDomain.collar (Sum.inr y, halfLineMk s))) = _
      rw [val_shell_inr y h0 h]
      simp only [comp_apply, Sum.elim_inr]
      ring_nf
  · rintro (y | y) s h0 h
    · show toSphereThree (-D.val (D.collar (y, halfLineMk s))) = _
      rw [val_ball_collar y h0 h, neg_polarMap]
      simp only [comp_apply, Sum.elim_inl]
      ring_nf
    · show antiStereo (exp (-(1 / 4)) • D.val (D.collar (y, halfLineMk s))) = _
      rw [val_ball_collar y h0 h, smul_polarMap, antiStereo_polarMap]
      simp only [comp_apply, Sum.elim_inr]
      ring_nf
  · exact toSphereThree_injective.comp shellDomain.val_injective
  · rintro (v | v) (w | w) h
    · exact congrArg Sum.inl (D.val_injective (neg_injective (toSphereThree_injective h)))
    · exact absurd h (hne v w)
    · exact absurd h.symm (hne w v)
    · exact congrArg Sum.inr (D.val_injective
        (smul_right_injective E3 (exp_pos (-(1 / 4))).ne' (antiStereo_injective h)))
  · rintro a (v | v) h
    · have e : shellDomain.val a = -D.val v := toSphereThree_injective h
      have hv : D.val v ≠ 0 := fun h0 => shell_val_ne_zero a (by rw [e, h0, neg_zero])
      have hl : log ‖shellDomain.val a‖ = log ‖D.val v‖ := by rw [e, norm_neg]
      have := (log_norm_shell_mem a).1
      have := log_norm_ball_nonpos v
      have hd : RadialCollar.direction (shellDomain.val a) =
          -RadialCollar.direction (D.val v) := by
        rw [← polarMap_log _ (shell_val_ne_zero a), ← polarMap_log _ hv, neg_polarMap] at e
        exact (Prod.mk.inj (polarMap_injective e)).1
      refine ⟨Sum.inl (RadialCollar.direction (D.val v)), ?_, ?_⟩
      · rw [← neg_neg (RadialCollar.direction (D.val v)), ← hd]
        exact eq_shell_collar_inl (by linarith)
      · exact congrArg Sum.inl (eq_ball_collar_zero hv (by linarith))
    · change toSphereThree _ = antiStereo _ at h
      by_cases hv : D.val v = 0
      · simp only [hv, smul_zero, antiStereo_zero] at h
        exact absurd h (toSphereThree_ne_northPole _)
      have e := toSphereThree_injective (h.trans (hinr v hv))
      have hl : log ‖shellDomain.val a‖ = 1 / 4 - log ‖D.val v‖ := by rw [e, log_norm_polarMap]
      rw [← polarMap_log _ (shell_val_ne_zero a)] at e
      have := (log_norm_shell_mem a).2
      have := log_norm_ball_nonpos v
      refine ⟨Sum.inr (RadialCollar.direction (D.val v)), ?_, ?_⟩
      · rw [← (Prod.mk.inj (polarMap_injective e)).1]
        exact eq_shell_collar_inr (by linarith)
      · exact congrArg Sum.inr (eq_ball_collar_zero hv (by linarith))
  · intro q
    rcases eq_or_ne q northPole with rfl | hq
    · refine .inr ⟨Sum.inr ⟨0, mem_closedBall_zero_iff.2 (by simp)⟩, ?_⟩
      show antiStereo (exp (-(1 / 4)) • (0 : E3)) = _
      rw [smul_zero, antiStereo_zero]
    rw [← toSphereThree_ofSphereThree hq]
    set u := ofSphereThree q
    by_cases h1 : ‖u‖ < 1
    · refine .inr ⟨Sum.inl ⟨-u, mem_closedBall_zero_iff.2 (by rw [norm_neg]; exact h1.le)⟩, ?_⟩
      show toSphereThree (- -u) = _
      rw [neg_neg]
    rw [not_lt] at h1
    by_cases h2 : ‖u‖ ≤ outerRadius
    · exact .inl ⟨⟨u, h1, h2⟩, rfl⟩
    have hu0 : u ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h1)
    set z := polarMap (RadialCollar.direction u, -log ‖u‖ + 1 / 4)
    have hz : ‖z‖ ≤ 1 := by
      rw [norm_polarMap, exp_le_one_iff]
      have : 1 / 4 < log ‖u‖ := (lt_log_iff_exp_lt (norm_pos_iff.2 hu0)).2 (not_le.1 h2)
      linarith
    refine .inr ⟨Sum.inr ⟨z, mem_closedBall_zero_iff.2 hz⟩, ?_⟩
    show antiStereo (exp (-(1 / 4)) • z) = _
    rw [smul_polarMap, antiStereo_polarMap]
    conv_rhs => rw [← polarMap_log u hu0]
    ring_nf

/-- The neck glued to its reverse is the product of the circle and the sphere. -/
theorem exists_diffeomorph_shell_double :
    Nonempty ((shell.comp shell.reverse).carrier
      ≃ₘ^∞⟮collarModel 2, 𝓡 3⟯ CircleTimesSphere) := by
  let f : ℝ → shellDomain.Space → CircleTimesSphere := fun k v =>
    (quotientMapAll ∘ polarMap) (RadialCollar.direction (shellDomain.val v),
      k * log ‖shellDomain.val v‖ + 0)
  have hloc : ∀ k ≠ 0, ∀ v, (v ∉ range fun y => shellDomain.collar (y, 0)) →
      IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ (f k) v := fun k hk v hv =>
    (((isLocalDiffeomorphAt_shellVal hv).comp _ _
      (isLocalDiffeomorphAt_polarCoord (shell_val_ne_zero v))).comp _ _
      (((Diffeomorph.refl (𝓡 2) (UnitSphere 2) ∞).isLocalDiffeomorph _).prodMap
        (isLocalDiffeomorph_affine hk 0 _))).comp _ _
      (isLocalDiffeomorph_quotientMapAll_polarMap _)
  have hinj : ∀ k, |k| = 4 * π → Injective (f k) := fun k hk a b h => by
    simp only [f, comp_apply, quotientMapAll_polarMap] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    have hk0 : k ≠ 0 := fun e => by
      rw [e, abs_zero] at hk
      linarith [pi_pos]
    have ha := log_norm_shell_mem a
    have hb := log_norm_shell_mem b
    have hd : |(m : ℝ) * (2 * π)| ≤ π := by
      rw [show (m : ℝ) * (2 * π) = k * (log ‖shellDomain.val a‖ - log ‖shellDomain.val b‖) by
        linarith, abs_mul, hk]
      have : |log ‖shellDomain.val a‖ - log ‖shellDomain.val b‖| ≤ 1 / 4 :=
        abs_le.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
      nlinarith [pi_pos]
    have hm0 : m = 0 := by
      rw [abs_mul, abs_of_pos two_pi_pos] at hd
      have : |(m : ℝ)| < 1 := by nlinarith [pi_pos, abs_nonneg (m : ℝ)]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
    have hlog := mul_left_cancel₀ hk0 (by linarith : k * log ‖shellDomain.val a‖ =
      k * log ‖shellDomain.val b‖)
    refine shellDomain.val_injective ?_
    rw [← polarMap_log _ (shell_val_ne_zero a), ← polarMap_log _ (shell_val_ne_zero b), h2, hlog]
  have h4 : (4 * π : ℝ) ≠ 0 := by positivity
  refine Exists.elim (Bordism.exists_diffeomorph_comp_of_closed shell
    shell.reverse (f := f (4 * π)) (g := f (-(4 * π)))
    (F := fun p => Sum.elim (fun y => (quotientMapAll ∘ polarMap) (-y, -π * p.2 + 0))
      (fun y => (quotientMapAll ∘ polarMap) (y, π * p.2 + π)) p.1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) fun Φ _ => ⟨Φ⟩
  · exact hloc _ h4
  · exact hloc _ (neg_ne_zero.2 h4)
  · exact fun y => isLocalDiffeomorph_twoSided isLocalDiffeomorph_quotientMapAll_polarMap
      (neg_ne_zero.2 pi_ne_zero) pi_ne_zero 0 π _
  · rintro (y | y) s h0 h
    · show f (4 * π) (shellDomain.collar (Sum.inl y, halfLineMk s)) = _
      simp only [f, val_shell_inl y h0 h]
      rw [direction_polarMap, log_norm_polarMap]
      simp only [comp_apply, Sum.elim_inl]
      ring_nf
    · show f (4 * π) (shellDomain.collar (Sum.inr y, halfLineMk s)) = _
      simp only [f, val_shell_inr y h0 h]
      rw [direction_polarMap, log_norm_polarMap]
      simp only [comp_apply, Sum.elim_inr]
      ring_nf
  · rintro (y | y) s h0 h
    · show f (-(4 * π)) (shellDomain.collar (Sum.inl y, halfLineMk s)) = _
      simp only [f, val_shell_inl y h0 h]
      rw [direction_polarMap, log_norm_polarMap]
      simp only [comp_apply, Sum.elim_inl]
      ring_nf
    · show f (-(4 * π)) (shellDomain.collar (Sum.inr y, halfLineMk s)) = _
      simp only [f, val_shell_inr y h0 h]
      rw [direction_polarMap, log_norm_polarMap]
      simp only [comp_apply, quotientMapAll_polarMap]
      exact Prod.ext (Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩) rfl
  · exact hinj _ (abs_of_pos (by positivity))
  · exact hinj _ (by rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 * π)])
  · intro a b h
    simp only [f, comp_apply, quotientMapAll_polarMap] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    have ha := log_norm_shell_mem a
    have hb := log_norm_shell_mem b
    have hs : log ‖shellDomain.val a‖ + log ‖shellDomain.val b‖ = m / 2 := by
      refine mul_left_cancel₀ h4 ?_
      linarith
    have hm2 : m = 0 ∨ m = 1 := by
      have h3 : (0 : ℝ) ≤ m := by linarith [ha.1, hb.1]
      have h4 : (m : ℝ) ≤ 1 := by linarith [ha.2, hb.2]
      have : 0 ≤ m := by exact_mod_cast h3
      have : m ≤ 1 := by exact_mod_cast h4
      omega
    rcases hm2 with rfl | rfl <;> push_cast at hs
    · refine ⟨Sum.inl (-RadialCollar.direction (shellDomain.val a)),
        eq_shell_collar_inl (by linarith [ha.1, hb.1]), ?_⟩
      rw [h2]
      exact eq_shell_collar_inl (by linarith [ha.1, hb.1])
    · refine ⟨Sum.inr (RadialCollar.direction (shellDomain.val a)),
        eq_shell_collar_inr (by linarith [ha.2, hb.2]), ?_⟩
      rw [h2]
      exact eq_shell_collar_inr (by linarith [ha.2, hb.2])
  · intro x
    obtain ⟨z, y⟩ := (x : Circle × UnitSphere 2)
    set θ := Complex.arg (z : ℂ)
    have h1 := Complex.neg_pi_lt_arg (z : ℂ)
    have h2 := Complex.arg_le_pi (z : ℂ)
    have hz : Circle.exp θ = z := Circle.exp_arg z
    have hmem : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 4 → polarMap (y, t) ∈ shellDomain.carrier :=
      fun t h0 h => by
        show ‖polarMap (y, t)‖ ∈ Icc 1 outerRadius
        rw [norm_polarMap]
        exact ⟨one_le_exp h0, exp_le_exp.2 h⟩
    rcases le_total 0 θ with h | h
    · refine .inl ⟨⟨polarMap (y, θ / (4 * π)), hmem _ (div_nonneg h (by positivity))
        ((div_le_iff₀ (by positivity)).2 (by linarith))⟩, ?_⟩
      show (quotientMapAll ∘ polarMap) (RadialCollar.direction (polarMap _),
        4 * π * log ‖polarMap _‖ + 0) = _
      rw [direction_polarMap, log_norm_polarMap, mul_div_cancel₀ _ h4, add_zero, comp_apply,
        quotientMapAll_polarMap, hz]
    · refine .inr ⟨⟨polarMap (y, -θ / (4 * π)), hmem _ (div_nonneg (by linarith) (by positivity))
        ((div_le_iff₀ (by positivity)).2 (by linarith))⟩, ?_⟩
      show (quotientMapAll ∘ polarMap) (RadialCollar.direction (polarMap _),
        -(4 * π) * log ‖polarMap _‖ + 0) = _
      rw [direction_polarMap, log_norm_polarMap, neg_mul, mul_div_cancel₀ _ h4, neg_neg, add_zero,
        comp_apply, quotientMapAll_polarMap, hz]

end Canon.Neck

end
