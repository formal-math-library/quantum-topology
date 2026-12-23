/-
Motions of the sphere carried radially into the ball.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.CylinderCut.Maps
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.DrawnBall
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.PlaneMotion

/-!
# Motions in the ball

A motion of the plane, run along the radii between `9 / 16` and `5 / 8`, gives a diffeomorphism
of a model of the ball which is the end of the motion on the collar of the sphere.  In the cube
over the face it moves every horizontal square by the motion at the time of its height.

## Main definitions

* `BordismPresentation.ModularFunctor.faceCoord`, `facePlane`: the face in the plane.
* `BordismPresentation.ModularFunctor.motionMap`: a motion as a map of space.
* `BordismPresentation.ModularFunctor.PlaneMotion.ballDiffeo`.

## Main results

* `BordismPresentation.ModularFunctor.PlaneMotion.isBordismEquiv_ballDiffeo`.
* `BordismPresentation.ModularFunctor.PlaneMotion.ballDiffeo_faceChart`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric BordismB RibbonGraphB
open DGGPR DGGPR.Spanning

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- A point of the face in the plane: rows along the real axis, the front at negative imaginary
part. -/
def faceCoord (q : ℝ × ℝ) : ℂ :=
  ⟨q.2 - 1 / 2, 1 / 2 - q.1⟩

/-- The inverse of `faceCoord`. -/
def facePlane (w : ℂ) : ℝ × ℝ :=
  (1 / 2 - w.im, w.re + 1 / 2)

@[simp]
theorem facePlane_faceCoord (q : ℝ × ℝ) : facePlane (faceCoord q) = q := by
  simp [facePlane, faceCoord]

@[simp]
theorem faceCoord_facePlane (w : ℂ) : faceCoord (facePlane w) = w := by
  apply Complex.ext <;> simp [facePlane, faceCoord]

/-- The derivative of `faceCoord`. -/
def faceLin : ℝ × ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (1 : ℂ) -
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight Complex.I

theorem faceLin_apply (v : ℝ × ℝ) : faceLin v = ⟨v.2, -v.1⟩ := by
  apply Complex.ext <;> simp [faceLin]

/-- The derivative of `facePlane`. -/
def planeLin : ℂ →L[ℝ] ℝ × ℝ :=
  (-Complex.imCLM).prod Complex.reCLM

@[simp]
theorem planeLin_apply (v : ℂ) : planeLin v = (-v.im, v.re) :=
  rfl

theorem faceCoord_eq (q : ℝ × ℝ) : faceCoord q = faceLin q + ⟨-(1 / 2), 1 / 2⟩ := by
  rw [faceLin_apply]
  apply Complex.ext <;> simp [faceCoord] <;> ring

theorem hasFDerivAt_faceCoord (q : ℝ × ℝ) : HasFDerivAt faceCoord faceLin q := by
  rw [funext faceCoord_eq]
  exact faceLin.hasFDerivAt.add_const _

theorem facePlane_eq (w : ℂ) : facePlane w = planeLin w + (1 / 2, 1 / 2) := by
  simp [facePlane, sub_eq_neg_add]

theorem hasFDerivAt_facePlane (w : ℂ) : HasFDerivAt facePlane planeLin w := by
  rw [funext facePlane_eq]
  exact planeLin.hasFDerivAt.add_const _

theorem contDiff_faceCoord : ContDiff ℝ ∞ faceCoord := by
  rw [funext faceCoord_eq]
  exact faceLin.contDiff.add contDiff_const

theorem contDiff_facePlane : ContDiff ℝ ∞ facePlane := by
  rw [funext facePlane_eq]
  exact planeLin.contDiff.add contDiff_const

theorem facePoint_eq_spherePoint {q : ℝ × ℝ} (h : ‖faceCoord q‖ ≤ 2) :
    facePoint q = spherePoint (faceCoord q) := by
  rw [spherePoint_eq_planePoint h]
  simp [facePoint, squarePoint, quarterTurn, planeOfSquare, faceCoord]
  ring_nf

theorem norm_faceCoord_lt {q : ℝ × ℝ} (h : q ∈ openSquare) : ‖faceCoord q‖ < 2 := by
  simp only [openSquare, mem_prod, mem_Ioo] at h
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  have h1 : |(faceCoord q).re| < 1 := abs_lt.2 (by
    constructor <;> simp [faceCoord] <;> linarith [h.2.1, h.2.2])
  have h2 : |(faceCoord q).im| < 1 := abs_lt.2 (by
    constructor <;> simp [faceCoord] <;> linarith [h.1.1, h.1.2])
  linarith

/-- A motion as a map of space, the height as the time. -/
def motionMap (φ : ℝ → ℂ → ℂ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((facePlane (φ p.2.2 (faceCoord (p.1, p.2.1)))).1,
    (facePlane (φ p.2.2 (faceCoord (p.1, p.2.1)))).2, p.2.2)

/-- The time of the motion at a radius. -/
def motionTime (r : ℝ) : ℝ :=
  16 * r - 9

theorem exists_smul_spacePoint (p : ℝ × ℝ × ℝ) :
    ∃ s : ℝ, 0 ≤ s ∧ ∃ x : (ClosedOrientedManifold.sphere 2).carrier, p = s • spacePoint x := by
  by_cases hp : p = 0
  · exact ⟨0, le_rfl, spherePole, by simp [hp]⟩
  · have hne : Skein.ofCoords3 p ≠ 0 := fun h => hp <| by
      rw [Skein.ofCoords3_apply] at h
      have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) h
      have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 1) h
      have h2 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h
      simp at h0 h1 h2
      exact Prod.ext h0 (Prod.ext h1 h2)
    refine ⟨√(sqRadius p), Real.sqrt_nonneg _,
      Schoenflies.sphereRetraction 2 (Skein.ofCoords3 p), ?_⟩
    have h := Schoenflies.coe_sphereRetraction hne
    have hs : √(sqRadius p) ≠ 0 := by rw [← norm_ofCoords3]; exact norm_ne_zero_iff.2 hne
    rw [norm_ofCoords3, Skein.ofCoords3_apply] at h
    have e0 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) h
    have e1 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 1) h
    have e2 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h
    simp at e0 e1 e2
    simp only [spacePoint, Skein.ofCoords3_apply, Prod.smul_mk, smul_eq_mul, e0, e1, e2,
      ← mul_assoc, mul_inv_cancel₀ hs, one_mul]

theorem sphereRetraction_smul_spacePoint {s : ℝ} (hs : 0 < s)
    (x : (ClosedOrientedManifold.sphere 2).carrier) :
    Schoenflies.sphereRetraction 2 (Skein.ofCoords3 (s • spacePoint x)) = x := by
  have hx : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
  have hn : ‖s • x.1‖ = s := by rw [norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos hs]
  have hne : s • x.1 ≠ 0 := norm_ne_zero_iff.1 (hn.trans_ne hs.ne')
  rw [ContinuousLinearMap.map_smul, ofCoords3_spacePoint]
  exact Subtype.ext (by rw [Schoenflies.coe_sphereRetraction hne, hn, smul_smul,
    inv_mul_cancel₀ hs.ne', one_smul])

theorem contMDiff_spacePoint : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
    (spacePoint : (ClosedOrientedManifold.sphere 2).carrier → ℝ × ℝ × ℝ) :=
  ((EuclideanSpace.proj (0 : Fin 3)).prod ((EuclideanSpace.proj (1 : Fin 3)).prod
    (EuclideanSpace.proj (2 : Fin 3)))).contDiff.contMDiff.comp contMDiff_coe_sphere

namespace PlaneMotion

variable (φ : PlaneMotion)

/-- The motion on space, along the radii. -/
def spaceMap (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if sqRadius p ≤ 1 / 4 then p
  else √(sqRadius p) • spacePoint (onSphere (φ (motionTime √(sqRadius p)))
    (Schoenflies.sphereRetraction 2 (Skein.ofCoords3 p)))

/-- The motion on space on the point at the radius `s` in the direction `x`. -/
theorem spaceMap_smul {s : ℝ} (hs : 0 ≤ s) (x : (ClosedOrientedManifold.sphere 2).carrier) :
    φ.spaceMap (s • spacePoint x) = s • spacePoint (onSphere (φ (motionTime s)) x) := by
  rw [spaceMap, sqRadius_smul_spacePoint, Real.sqrt_sq hs]
  split_ifs with h
  · rw [onSphere_eq_self (φ.of_le (motionTime s) (by unfold motionTime; nlinarith))]
  · rw [sphereRetraction_smul_spacePoint (hs.lt_of_ne fun e => h (by rw [← e]; norm_num))]

theorem spaceMap_left_inv (p : ℝ × ℝ × ℝ) : φ.symm.spaceMap (φ.spaceMap p) = p := by
  obtain ⟨s, hs, x, rfl⟩ := exists_smul_spacePoint p
  rw [φ.spaceMap_smul hs, φ.symm.spaceMap_smul hs, φ.onSphere_left_inv]

theorem sqRadius_spaceMap (p : ℝ × ℝ × ℝ) : sqRadius (φ.spaceMap p) = sqRadius p := by
  obtain ⟨s, hs, x, rfl⟩ := exists_smul_spacePoint p
  rw [φ.spaceMap_smul hs, sqRadius_smul_spacePoint, sqRadius_smul_spacePoint]

theorem spaceMap_of_lt {p : ℝ × ℝ × ℝ} (h : sqRadius p < 8 / 25) : φ.spaceMap p = p := by
  obtain ⟨s, hs, x, rfl⟩ := exists_smul_spacePoint p
  rw [sqRadius_smul_spacePoint] at h
  rw [φ.spaceMap_smul hs,
    onSphere_eq_self (φ.of_le (motionTime s) (by unfold motionTime; nlinarith))]

theorem contDiff_spaceMap : ContDiff ℝ ∞ φ.spaceMap := by
  have hsq : ContDiff ℝ ∞ sqRadius := by unfold sqRadius; fun_prop
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : sqRadius p < 8 / 25
  · exact contDiffAt_id.congr_of_eventuallyEq
      ((isOpen_lt hsq.continuous continuous_const).eventually_mem hp |>.mono fun q hq =>
        φ.spaceMap_of_lt hq)
  have h14 : 1 / 4 < sqRadius p := by linarith [not_lt.1 hp]
  have hne : Skein.ofCoords3 p ≠ 0 := norm_ne_zero_iff.1 (by
    rw [norm_ofCoords3]; exact (Real.sqrt_pos.2 (by linarith)).ne')
  have hr : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun q => √(sqRadius q)) p :=
    (hsq.contDiffAt.sqrt (by linarith : sqRadius p ≠ 0)).contMDiffAt
  have hd : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞
      (fun q => Schoenflies.sphereRetraction 2 (Skein.ofCoords3 q)) p :=
    (Manifold.contMDiffAt_sphereRetraction hne).comp p
      Skein.ofCoords3.contDiff.contMDiff.contMDiffAt
  have ht : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun q => motionTime √(sqRadius q)) p :=
    ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff.contMDiffAt.comp p hr
  have h := hr.smul (contMDiff_spacePoint.contMDiffAt.comp p
    (φ.contMDiff_onSphere.contMDiffAt.comp p (ht.prodMk hd)))
  refine (contMDiffAt_iff_contDiffAt.1 h).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const hsq.continuous).eventually_mem h14] with q hq
  rw [spaceMap, if_neg (not_le.2 hq)]
  rfl

variable (M : CGP.UnitBall.Model)

/-- The motion on the ball. -/
def ballMapFun (w : M.W.carrier) : M.W.carrier :=
  M.σ (φ.spaceMap (M.ι w))

theorem ι_ballMapFun (w : M.W.carrier) : M.ι (φ.ballMapFun M w) = φ.spaceMap (M.ι w) :=
  M.ι_σ (le_of_eq_of_le (φ.sqRadius_spaceMap (M.ι w)) (ballRho_le_one M w))

theorem ballMapFun_left_inv (w : M.W.carrier) :
    φ.symm.ballMapFun M (φ.ballMapFun M w) = w := by
  rw [ballMapFun, ι_ballMapFun, spaceMap_left_inv, M.σ_ι]

theorem ballMapFun_outCollar {q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier}
    (hq : q.1.1 0 < 1 / 50) :
    φ.ballMapFun M (M.W.outCollar q) = M.W.outCollar (q.1, onSphere (φ 1) q.2) := by
  have h0 : q.1.1 0 < 1 / 8 := by linarith
  apply M.isSpaceModel.2.1
  rw [ι_ballMapFun, ι_outCollar_eq h0,
    ι_outCollar_eq (q := (q.1, onSphere (φ 1) q.2)) h0,
    φ.spaceMap_smul (by linarith [q.1.2]), φ.of_ge _ (by unfold motionTime; linarith)]

theorem contMDiff_ballMapFun : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (φ.ballMapFun M) := by
  intro w
  rcases (ballRho_le_one M w).lt_or_eq with h1 | h1
  · have h : sqRadius (φ.spaceMap (M.ι w)) < 1 := by rwa [sqRadius_spaceMap]
    exact (M.contMDiffOn_σ.contMDiffAt (CGP.UnitBall.Model.isOpen_openBall.mem_nhds h)).comp w
      ((φ.contDiff_spaceMap.contMDiff.comp (contMDiff_ι M)).contMDiffAt)
  · obtain ⟨x, rfl⟩ := exists_outEnd_eq h1
    have hw : M.W.outEnd x = M.W.outCollar (Manifold.halfLineMk 0, x) := rfl
    rw [hw]
    set q₀ : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier :=
      (Manifold.halfLineMk 0, x) with hq₀
    obtain ⟨Φ, hmem, hΦ⟩ := M.W.isLocalDiffeomorph_outCollar q₀
    rw [show M.W.outCollar q₀ = Φ q₀ from hΦ hmem]
    have htgt := Φ.map_source hmem
    have hinv : ContMDiffAt (𝓡∂ (2 + 1)) ((𝓡∂ 1).prod (𝓡 2)) ∞ Φ.symm (Φ q₀) :=
      Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds htgt)
    have hback : Φ.symm (Φ q₀) = q₀ := Φ.left_inv hmem
    have hprod : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
        (Prod.map id (onSphere (φ 1)) :
          EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier → _) :=
      contMDiff_id.prodMap (φ.contMDiff_onSphere_apply 1)
    refine ((M.W.isLocalDiffeomorph_outCollar.contMDiff.comp hprod).contMDiffAt.comp (Φ q₀)
      hinv).congr_of_eventuallyEq ?_
    have hsmall : ∀ᶠ y in 𝓝 (Φ q₀), (Φ.symm y).1.1 0 < 1 / 50 := by
      have hopen : IsOpen {q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier |
          q.1.1 0 < 1 / 50} :=
        isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
      exact hinv.continuousAt (hopen.mem_nhds
        (by rw [hback, hq₀]; simp [Manifold.halfLineMk]))
    filter_upwards [hsmall, Φ.open_target.mem_nhds htgt] with y hy hyt
    have e : M.W.outCollar (Φ.symm y) = y := (hΦ (Φ.map_target hyt)).trans (Φ.right_inv hyt)
    conv_lhs => rw [← e, ballMapFun_outCollar φ M hy]
    rfl

/-- **The diffeomorphism of the ball.** -/
def ballDiffeo : M.W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M.W.carrier where
  toFun := φ.ballMapFun M
  invFun := φ.symm.ballMapFun M
  left_inv := φ.ballMapFun_left_inv M
  right_inv := φ.symm.ballMapFun_left_inv M
  contMDiff_toFun := φ.contMDiff_ballMapFun M
  contMDiff_invFun := φ.symm.contMDiff_ballMapFun M

/-- The ball is connected. -/
private theorem preconnectedSpace_ball : PreconnectedSpace M.W.carrier := by
  have he := (contMDiff_ι M).continuous.isClosedEmbedding M.isSpaceModel.2.1
  refine ⟨he.toIsEmbedding.toIsInducing.isPreconnected_image.1 ?_⟩
  rw [image_univ]
  refine isPreconnected_of_forall (0 : ℝ × ℝ × ℝ) ?_
  rintro _ ⟨w, rfl⟩
  refine ⟨(fun c : ℝ => c • M.ι w) '' Icc 0 1, ?_, ⟨0, by simp, by simp⟩, ⟨1, by simp, by simp⟩,
    isPreconnected_Icc.image _ (by fun_prop)⟩
  rintro _ ⟨c, hc, rfl⟩
  have h' : sqRadius (c • M.ι w) ≤ 1 := by
    have h : sqRadius (M.ι w) ≤ 1 := ballRho_le_one M w
    obtain ⟨s, -, x, e⟩ := exists_smul_spacePoint (M.ι w)
    rw [e, sqRadius_smul_spacePoint] at h
    rw [e, smul_smul, sqRadius_smul_spacePoint, mul_pow]
    exact mul_le_one₀ (pow_le_one₀ hc.1 hc.2) (sq_nonneg s) h
  exact ⟨M.σ (c • M.ι w), M.ι_σ h'⟩

theorem preserves_ballDiffeo :
    M.W.orientation.Preserves M.W.orientation (φ.ballDiffeo M) := by
  intro w
  have : PreconnectedSpace M.W.carrier := preconnectedSpace_ball M
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) isPreconnected_univ (fun y _ => (φ.ballDiffeo M).isLocalDiffeomorph y)
    (mem_univ (M.σ 0)) ?_ (mem_univ w)
  refine (M.W.orientation.preservesAt_id (M.σ 0)).congr_of_eventuallyEq ?_
  have h0 : ∀ᶠ y in 𝓝 (M.σ 0), ballRho M y < 8 / 25 :=
    (isOpen_lt (continuous_ballRho M) continuous_const).eventually_mem (by
      show sqRadius (M.ι (M.σ 0)) < _
      rw [M.ι_σ (by simp)]
      simp [sqRadius])
  filter_upwards [h0] with y hy
  show id y = M.σ (φ.spaceMap (M.ι y))
  rw [φ.spaceMap_of_lt hy, M.σ_ι]
  rfl

/-- The diffeomorphism is an equivalence with the ball read through the end of the motion. -/
theorem isBordismEquiv_ballDiffeo :
    CGP.IsBordismEquiv
      (M.W.relabelOut (φ.sphereDiffeo 1) (φ.preserves_sphereDiffeo 1)) M.W (φ.ballDiffeo M) := by
  refine ⟨φ.preserves_ballDiffeo M, ⟨1, one_pos, fun p _ => ?_⟩, ⟨1 / 50, by norm_num, ?_⟩⟩
  · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) p.2
  · rintro ⟨u, y⟩ hu
    show φ.ballMapFun M (M.W.outCollar (u, (φ.sphereDiffeo 1).symm y)) = _
    rw [φ.ballMapFun_outCollar M (q := (u, (φ.sphereDiffeo 1).symm y)) hu]
    show M.W.outCollar (u, φ.sphereDiffeo 1 ((φ.sphereDiffeo 1).symm y)) = _
    rw [Diffeomorph.apply_symm_apply]

/-- In the cube over the face the diffeomorphism moves the squares by the motion. -/
theorem ballDiffeo_faceChart {p : ℝ × ℝ × ℝ} (hp : p ∈ coneSlab)
    (h1 : ‖faceCoord (p.1, p.2.1)‖ ≤ 2)
    (h2 : ‖φ (motionTime p.2.2) (faceCoord (p.1, p.2.1))‖ ≤ 2) :
    φ.ballDiffeo M (faceChart M p) = faceChart M (motionMap (fun t => φ (motionTime t)) p) := by
  have hp' : motionMap (fun t => φ (motionTime t)) p ∈ coneSlab := hp
  have key : ∀ r : ℝ × ℝ × ℝ, r ∈ coneSlab → ‖faceCoord (r.1, r.2.1)‖ ≤ 2 →
      M.ι (faceChart M r) = r.2.2 • spacePoint (spherePoint (faceCoord (r.1, r.2.1))) := by
    intro r hr h
    rw [faceChart, ι_ballChart M (turnSpace_mem_coneSlab hr), ballCone_eq,
      ← facePoint_eq_spherePoint h]
    rfl
  apply M.isSpaceModel.2.1
  show M.ι (φ.ballMapFun M (faceChart M p)) = _
  rw [ι_ballMapFun, key p hp h1, φ.spaceMap_smul hp.1.le, onSphere_spherePoint,
    key _ hp' (by simpa [motionMap] using h2)]
  simp [motionMap]

end PlaneMotion

end BordismPresentation.ModularFunctor

end
