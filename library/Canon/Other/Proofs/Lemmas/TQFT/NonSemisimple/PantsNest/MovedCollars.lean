import Canon.Other.Proofs.Lemmas.Manifold.Radial.Collar
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Bands
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.Moves

/-!
# The collars of a moved nesting

A bordism that lies in space as a nesting, with collars along the radii, goes by its move onto the
nest: the faces go to the faces and, near each face, the lines of the collars to the lines of the
collars of the nest, with another positive speed.

## Main results

* `Canon.RoundPants.exists_inCollar_moved`, `Canon.RoundPants.exists_outCollar_moved`;
* `Canon.RoundPants.moved_inFace`, `Canon.RoundPants.moved_outFace`;
* `Canon.RoundPants.le_shellProfile`, `Canon.RoundPants.deriv_shellProfile_pos`: the radius along
  the collar of a shell can be such a speed.
-/

noncomputable section

open Set Metric Function Filter Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open SphereCurves (sphere₂)
open RadialCollar (radius halfCollar)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The radius after a radial move with the factor `f`. -/
private def movedRadius (f ρ : ℝ → ℝ) (u : ℝ) : ℝ := ρ u * f (ρ u ^ 2)

private theorem hasDerivAt_movedRadius {f ρ : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hρ : Differentiable ℝ ρ) (u : ℝ) :
    HasDerivAt (movedRadius f ρ)
      (deriv ρ u * (f (ρ u ^ 2) + 2 * ρ u ^ 2 * deriv f (ρ u ^ 2))) u := by
  have h := (hρ u).hasDerivAt.mul ((hf (ρ u ^ 2)).hasDerivAt.comp u ((hρ u).hasDerivAt.pow 2))
  refine h.congr_deriv ?_
  simp
  ring

private theorem deriv_movedRadius_pos {f ρ : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hfp : ∀ u, 0 < f u) (hfm : Monotone f) (hρ : Differentiable ℝ ρ) {u : ℝ}
    {σ : ℝ} (h : 0 < σ * deriv ρ u) : 0 < σ * deriv (movedRadius f ρ) u := by
  rw [(hasDerivAt_movedRadius hf hρ u).deriv, ← mul_assoc]
  exact mul_pos h (add_pos_of_pos_of_nonneg (hfp _)
    (mul_nonneg (mul_nonneg two_pos.le (sq_nonneg _)) hfm.deriv_nonneg))

/-- A map that runs along the radii near a point of a half-line has there the differential of such
a map. -/
private theorem differential_lines {G : UnitSphere 2 × EuclideanHalfSpace 1 → E3} {c : E3}
    {ρ : ℝ → ℝ} (hρ : Differentiable ℝ ρ) {p : UnitSphere 2 × EuclideanHalfSpace 1}
    (hG : G =ᶠ[𝓝 p] fun q ↦ c + ρ (halfLineCoord q.2) • (q.1 : E3))
    (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)) :
    differential ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) G p (v, w) =
      (w 0 * deriv ρ (halfLineCoord p.2)) • (p.1 : E3) +
        ρ (halfLineCoord p.2) • sphereIncl p.1 v := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hm : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3)
      (fun q : UnitSphere 2 × ℝ ↦ c + ρ q.2 • (q.1 : E3)) (Prod.map id halfLineCoord p) := by
    have h1 : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (fun q : UnitSphere 2 × ℝ ↦ (q.1 : E3))
        (Prod.map id halfLineCoord p) :=
      (((contMDiff_coe_sphere (m := 1) (E := E3) (n := 2)).comp
        contMDiff_fst).mdifferentiableAt one_ne_zero)
    have h2 : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) (fun q : UnitSphere 2 × ℝ ↦ ρ q.2)
        (Prod.map id halfLineCoord p) :=
      (hρ _).mdifferentiableAt.comp _ mdifferentiableAt_snd
    exact mdifferentiableAt_const.add (h2.smul h1)
  rw [show differential ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) G p =
      differential ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3)
        ((fun q : UnitSphere 2 × ℝ ↦ c + ρ q.2 • (q.1 : E3)) ∘ Prod.map id halfLineCoord) p from
      hG.mfderiv_eq,
    differential_comp hm (mdifferentiableAt_id.prodMap
      ((contMDiff_halfLineCoord (n := 1)).mdifferentiableAt one_ne_zero)),
    CollaredDomain.differential_map_halfLineCoord]
  exact RadialCollar.differential_radialLines _ (hρ _) v (w 0)

/-- Two radial lines through one point agree to first order up to a speed along them. -/
private theorem exists_speed {G : UnitSphere 2 × EuclideanHalfSpace 1 → E3} {c : E3} {σ a : ℝ}
    (ha : 0 < a) (hσ : σ ≠ 0) {ρ : ℝ → ℝ} (hρ : Differentiable ℝ ρ) (y : UnitSphere 2)
    {z z' : EuclideanHalfSpace 1}
    (hG : G =ᶠ[𝓝 (y, z)] fun q ↦ c + ρ (halfLineCoord q.2) • (q.1 : E3))
    (hd : 0 < σ * deriv ρ (halfLineCoord z))
    (he : ρ (halfLineCoord z) = radius σ a (halfLineCoord z')) :
    G (y, z) = halfCollar c σ a (y, z') ∧ ∃ b : ℝ, 0 < b ∧ ∀ v w,
      differential ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) G (y, z) (v, w) =
        differential ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) (halfCollar c σ a) (y, z') (v, b • w) := by
  have hd' : 0 < σ * deriv (radius σ a) (halfLineCoord z') := by
    rw [RadialCollar.deriv_radius, ← mul_assoc]
    have := deriv_collarProfile_pos (halfLineCoord z')
    exact mul_pos (mul_self_pos.2 hσ) (by positivity)
  refine ⟨hG.self_of_nhds.trans (congrArg (fun t ↦ c + t • (y : E3)) he),
    deriv ρ (halfLineCoord z) / deriv (radius σ a) (halfLineCoord z'), ?_, fun v w ↦ ?_⟩
  · rw [← mul_div_mul_left _ _ hσ]
    exact div_pos hd hd'
  · rw [differential_lines hρ hG, RadialCollar.differential_halfCollar ha hσ,
      RadialCollar.differential_collarMap, he]
    show _ = (_ / _ * w 0 * _) • _ + _
    rw [mul_assoc, mul_comm (w 0) (deriv (radius σ a) _), ← mul_assoc,
      div_mul_cancel₀ _ (fun h ↦ by simp [h] at hd'), mul_comm (w 0)]

section Collars

variable {W : Bordism ((sphere₂.disjointUnion sphere₂).disjointUnion sphere₂) sphere₂}
  {ι : W.carrier → EuclideanSpace ℝ (Fin 3)} (hι : ContMDiff (collarModel 2) (𝓡 3) ∞ ι)
  {Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3)} {c : Fin 3 → ℝ}

section Inner

variable (hΦ : ∀ i, ∀ w : EuclideanSpace ℝ (Fin 3), ‖w‖ ≤ 29 / 100 →
    Φ (planePoint (c i) 0 + w) = nestCentre i + nestScale (‖w‖ ^ 2) • w)
  {ρ : Fin 3 → ℝ → ℝ} (hρ0 : ∀ i, ρ i 0 = 1 / 4)
  (hin : ∀ q z, ι (W.inCollar (q, z)) = planePoint (c (nestHole q).1) 0 +
    ρ (nestHole q).1 (halfLineCoord z) • ((nestHole q).2 : EuclideanSpace ℝ (Fin 3)))

include hΦ hρ0 hin

/-- The move takes an incoming face to that of the nest. -/
theorem moved_inFace (q : (UnitSphere 2 ⊕ UnitSphere 2) ⊕ UnitSphere 2) :
    Φ (ι (W.inFace q)) = nestDomain.val (nestBordism.inFace q) := by
  rw [val_nestBordism_inFace, show W.inFace q = W.inCollar (q, 0) from rfl, hin,
    halfLineCoord_zero, hρ0]
  have hn : ‖(1 / 4 : ℝ) • ((nestHole q).2 : E3)‖ = 1 / 4 := by
    rw [norm_smul, norm_eq_of_mem_sphere]
    norm_num
  rw [hΦ _ _ (by rw [hn]; norm_num), hn, nestScale_of_le (by norm_num), smul_smul]
  norm_num

variable (hρ : ∀ i, Differentiable ℝ (ρ i)) (hρd : ∀ i u, 0 < deriv (ρ i) u)
  (hρle : ∀ i, ∀ u, 0 ≤ u → radius (1 / 4) (1 / 4) u ≤ ρ i u)

include hι hρ hρd hρle

/-- The move takes the lines of the incoming collar to those of the nest, with a positive
speed. -/
theorem exists_inCollar_moved (q : (UnitSphere 2 ⊕ UnitSphere 2) ⊕ UnitSphere 2)
    (z' : EuclideanHalfSpace 1) :
    ∃ z, Φ (ι (W.inCollar (q, z))) = nestDomain.val (nestBordism.inCollar (q, z')) ∧
      ∃ b : ℝ, 0 < b ∧ ∀ (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)),
        differential (collarModel 2) (𝓡 3) (Φ ∘ ι) (W.inCollar (q, z))
            (differential (collarModel 2) (collarModel 2) W.inCollar (q, z) (v, w)) =
          differential (collarModel 2) (𝓡 3) nestDomain.val (nestBordism.inCollar (q, z'))
            (differential (collarModel 2) (collarModel 2) nestBordism.inCollar (q, z')
              (v, b • w)) := by
  set i := (nestHole q).1
  set R := radius (1 / 4) (1 / 8) (halfLineCoord z')
  have hs := halfLineCoord_nonneg z'
  have hR : 1 / 8 ≤ R := (RadialCollar.le_radius_iff (by norm_num) (by norm_num)).2 hs
  have hR' : R < 13 / 100 := by
    have := RadialCollar.radius_lt (σ := 1 / 4) (a := 1 / 8) (by norm_num) (by norm_num)
      (halfLineCoord z')
    linarith [exp_thirtySecond_lt]
  have h2R : radius (1 / 4) (1 / 4) (halfLineCoord z') = 2 * R := by
    simp only [R, RadialCollar.radius]
    ring
  -- where the moved radius is that of the nest
  have hm : StrictMono (ρ i) := strictMono_of_deriv_pos (hρd i)
  obtain ⟨u₁, hu₁, he₁⟩ := intermediate_value_Icc hs (hρ i).continuous.continuousOn
    (show 2 * R ∈ Icc (ρ i 0) (ρ i (halfLineCoord z')) from
      ⟨by rw [hρ0]; linarith, h2R ▸ hρle i _ hs⟩)
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc hu₁.1
    (f := movedRadius nestScale (ρ i))
    (fun t _ ↦ (hasDerivAt_movedRadius (contDiff_nestScale.differentiable (by simp))
      (hρ i) t).continuousAt.continuousWithinAt)
    (show R ∈ Icc (movedRadius nestScale (ρ i) 0) (movedRadius nestScale (ρ i) u₁) from ⟨by
        rw [movedRadius, hρ0, nestScale_of_le (by norm_num)]
        linarith, by
        have hhalf : 1 / 2 ≤ nestScale (ρ i u₁ ^ 2) :=
          (nestScale_of_le (u := 0) (by positivity)).ge.trans (monotone_nestScale (sq_nonneg _))
        rw [movedRadius, he₁] at *
        nlinarith⟩)
  refine ⟨halfLineMk u, ?_⟩
  have hcu : halfLineCoord (halfLineMk u) = u := by rw [halfLineCoord_mk, max_eq_left hu.1]
  have hnear : ρ i u < 29 / 100 :=
    ((hm.monotone hu.2).trans he₁.le).trans_lt (by linarith)
  -- one hole at a time
  have key : ∀ (j : UnitSphere 2 → (UnitSphere 2 ⊕ UnitSphere 2) ⊕ UnitSphere 2) (y : UnitSphere 2),
      (∀ y', nestHole (j y') = (i, y')) → MDifferentiableAt (𝓡 2) (𝓡 2) j y →
      differential (𝓡 2) (𝓡 2) j y = ContinuousLinearMap.id ℝ _ →
      Φ (ι (W.inCollar (j y, halfLineMk u))) = nestDomain.val (nestBordism.inCollar (j y, z')) ∧
      ∃ b : ℝ, 0 < b ∧ ∀ (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)),
        differential (collarModel 2) (𝓡 3) (Φ ∘ ι) (W.inCollar (j y, halfLineMk u))
            (differential (collarModel 2) (collarModel 2) W.inCollar (j y, halfLineMk u) (v, w)) =
          differential (collarModel 2) (𝓡 3) nestDomain.val (nestBordism.inCollar (j y, z'))
            (differential (collarModel 2) (collarModel 2) nestBordism.inCollar (j y, z')
              (v, b • w)) := by
    intro j y hj hjd hjid
    have hG : (fun p : UnitSphere 2 × EuclideanHalfSpace 1 ↦ Φ (ι (W.inCollar (j p.1, p.2))))
        =ᶠ[𝓝 (y, halfLineMk u)] fun p ↦ nestCentre i +
          movedRadius nestScale (ρ i) (halfLineCoord p.2) • (p.1 : E3) := by
      have ho : Continuous fun p : UnitSphere 2 × EuclideanHalfSpace 1 ↦
          ρ i (halfLineCoord p.2) :=
        (hρ i).continuous.comp (continuous_halfLineCoord.comp continuous_snd)
      filter_upwards [ho.continuousAt.preimage_mem_nhds (Iio_mem_nhds
        (show ρ i (halfLineCoord ((y, halfLineMk u) : UnitSphere 2 × EuclideanHalfSpace 1).2) <
          29 / 100 by simpa [hcu] using hnear))] with p hp
      have hn : ‖ρ i (halfLineCoord p.2) • (p.1 : E3)‖ = ρ i (halfLineCoord p.2) := by
        rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg]
        linarith [hρ0 i, hm.monotone (halfLineCoord_nonneg p.2)]
      rw [hin, hj]
      show Φ (planePoint (c i) 0 + ρ i (halfLineCoord p.2) • (p.1 : E3)) = _
      rw [hΦ i _ (hn.trans_le (le_of_lt hp)), hn, smul_smul, mul_comm]
      rfl
    have hk : (fun p : UnitSphere 2 × EuclideanHalfSpace 1 ↦
        nestDomain.val (nestBordism.inCollar (j p.1, p.2))) =
          halfCollar (nestCentre i) (1 / 4) (1 / 8) := funext fun p ↦
      (val_nestInCollar (j p.1, p.2)).trans (by rw [hj])
    obtain ⟨h1, b, hb, h2⟩ := exists_speed (σ := 1 / 4) (a := 1 / 8) (by norm_num) (by norm_num)
      (ρ := movedRadius nestScale (ρ i)) (z' := z')
      (fun t ↦ (hasDerivAt_movedRadius (contDiff_nestScale.differentiable (by simp))
        (hρ i) t).differentiableAt) y hG
      (deriv_movedRadius_pos (contDiff_nestScale.differentiable (by simp)) nestScale_pos
        monotone_nestScale (hρ i) (mul_pos (by norm_num) (hρd i _)))
      (by rw [hcu]; exact he)
    refine ⟨h1.trans (congrFun hk (y, z')).symm, b, hb, fun v w ↦ ?_⟩
    have hincl : ∀ z : EuclideanHalfSpace 1, differential (collarModel 2) (collarModel 2)
        (Prod.map j id : UnitSphere 2 × EuclideanHalfSpace 1 → _) (y, z) =
          ContinuousLinearMap.id ℝ _ := fun z ↦ by
      refine (mfderiv_prodMap (p := (y, z)) hjd mdifferentiableAt_id).trans ?_
      show (differential (𝓡 2) (𝓡 2) j y).prodMap
        (differential (𝓡∂ 1) (𝓡∂ 1) (id : EuclideanHalfSpace 1 → _) z) = _
      rw [hjid, show differential (𝓡∂ 1) (𝓡∂ 1) (id : EuclideanHalfSpace 1 → _) z =
        ContinuousLinearMap.id ℝ _ from mfderiv_id]
      rfl
    have hg := (Φ.mdifferentiable (by simp)).comp (hι.mdifferentiable (by simp))
    have hW := W.isLocalDiffeomorph_inCollar.mdifferentiable (by simp)
    have hN := nestBordism.isLocalDiffeomorph_inCollar.mdifferentiable (by simp)
    have e₁ := differential_comp (f := Prod.map j id) (x := (y, halfLineMk u))
      ((hg _).comp _ (hW (j y, halfLineMk u)))
      (hjd.prodMap (mdifferentiableAt_id (I := 𝓡∂ 1) (x := halfLineMk u)))
    have e₂ := differential_comp (f := Prod.map j id) (x := (y, z'))
      (((nestDomain.contMDiff_val.mdifferentiable (by simp)) _).comp _ (hN (j y, z')))
      (hjd.prodMap (mdifferentiableAt_id (I := 𝓡∂ 1) (x := z')))
    rw [differential_comp (hg _) (hW _)] at e₁
    rw [differential_comp ((nestDomain.contMDiff_val.mdifferentiable (by simp)) _) (hN _)] at e₂
    have := h2 v w
    rw [show (fun p : UnitSphere 2 × EuclideanHalfSpace 1 ↦ Φ (ι (W.inCollar (j p.1, p.2)))) =
        ((Φ ∘ ι) ∘ W.inCollar) ∘ Prod.map j id from rfl, e₁, ← hk,
      show (fun p : UnitSphere 2 × EuclideanHalfSpace 1 ↦
        nestDomain.val (nestBordism.inCollar (j p.1, p.2))) =
        (nestDomain.val ∘ nestBordism.inCollar) ∘ Prod.map j id from rfl, e₂, hincl, hincl] at this
    exact this
  obtain (y | y) | y := q
  · refine key (Sum.inl ∘ Sum.inl) y (fun _ ↦ rfl)
      ((mdifferentiableAt_inl _).comp y (mdifferentiableAt_inl y)) ?_
    rw [differential_comp (mdifferentiableAt_inl _) (mdifferentiableAt_inl y), differential_inl,
      differential_inl]
    rfl
  · refine key (Sum.inl ∘ Sum.inr) y (fun _ ↦ rfl)
      ((mdifferentiableAt_inl _).comp y (mdifferentiableAt_inr y)) ?_
    rw [differential_comp (mdifferentiableAt_inl _) (mdifferentiableAt_inr y), differential_inl,
      differential_inr]
    rfl
  · exact key Sum.inr y (fun _ ↦ rfl) (mdifferentiableAt_inr y) (differential_inr y)

end Inner

section Outer

variable (hΦ : ∀ v : EuclideanSpace ℝ (Fin 3), 77 / 20 ≤ ‖v‖ → Φ v = outerScale (‖v‖ ^ 2) • v)
  (hout : ∀ p, ι (W.outCollar p) = halfCollar 0 (-1 / 4) 4 p)

include hΦ hout

/-- The move takes the outgoing face to that of the nest. -/
theorem moved_outFace (y : UnitSphere 2) :
    Φ (ι (W.outFace y)) = nestDomain.val (nestBordism.outFace y) := by
  rw [val_nestBordism_outFace, show W.outFace y = W.outCollar (y, 0) from rfl, hout]
  show Φ (RadialCollar.collarMap 0 (-1 / 4) 4 (y, halfLineCoord 0)) = _
  rw [halfLineCoord_zero, RadialCollar.collarMap_zero, zero_add]
  have hn : ‖(4 : ℝ) • (y : E3)‖ = 4 := by
    rw [norm_smul, norm_eq_of_mem_sphere]
    norm_num
  rw [hΦ _ (by rw [hn]; norm_num), hn, outerScale_of_ge (by norm_num), smul_smul]
  norm_num

include hι

/-- The move takes the lines of the outgoing collar to those of the nest, with a positive
speed. -/
theorem exists_outCollar_moved (y : UnitSphere 2) (z' : EuclideanHalfSpace 1) :
    ∃ z, Φ (ι (W.outCollar (y, z))) = nestDomain.val (nestBordism.outCollar (y, z')) ∧
      ∃ b : ℝ, 0 < b ∧ ∀ (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)),
        differential (collarModel 2) (𝓡 3) (Φ ∘ ι) (W.outCollar (y, z))
            (differential (collarModel 2) (collarModel 2) W.outCollar (y, z) (v, w)) =
          differential (collarModel 2) (𝓡 3) nestDomain.val (nestBordism.outCollar (y, z'))
            (differential (collarModel 2) (collarModel 2) nestBordism.outCollar (y, z')
              (v, b • w)) := by
  set R := radius (-1 / 4) 5 (halfLineCoord z')
  have hs := halfLineCoord_nonneg z'
  have hr := RadialCollar.differentiable_radius (σ := -1 / 4) (a := 4)
  have hd := fun t ↦ hasDerivAt_movedRadius (contDiff_outerScale.differentiable (by simp)) hr t
  have h5 : R = 5 / 4 * radius (-1 / 4) 4 (halfLineCoord z') := by
    simp only [R, RadialCollar.radius]
    ring
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc' hs
    (f := movedRadius outerScale (radius (-1 / 4) 4))
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (show R ∈ Icc _ _ from ⟨by
        rw [movedRadius, h5, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (RadialCollar.radius_pos (by norm_num) _).le
        exact (monotone_outerScale (le_max_left _ ((397 / 100) ^ 2))).trans
          (outerScale_of_ge (le_max_right _ _)).le, by
        rw [movedRadius, RadialCollar.radius_zero, outerScale_of_ge (by norm_num)]
        have := (RadialCollar.radius_le_iff (σ := -1 / 4) (a := 5) (by norm_num)
          (by norm_num)).2 hs
        linarith [show R ≤ 5 from this]⟩)
  refine ⟨halfLineMk u, ?_⟩
  have hcu : halfLineCoord (halfLineMk u) = u := by rw [halfLineCoord_mk, max_eq_left hu.1]
  have hG : (Φ ∘ ι) ∘ W.outCollar =ᶠ[𝓝 (y, halfLineMk u)] fun p ↦ (0 : E3) +
      movedRadius outerScale (radius (-1 / 4) 4) (halfLineCoord p.2) • (p.1 : E3) := by
    refine .of_forall fun p ↦ ?_
    have hlt := RadialCollar.lt_radius (σ := -1 / 4) (a := 4) (by norm_num) (by norm_num)
      (halfLineCoord p.2)
    have hn : ‖radius (-1 / 4) 4 (halfLineCoord p.2) • (p.1 : E3)‖ =
        radius (-1 / 4) 4 (halfLineCoord p.2) := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg (RadialCollar.radius_pos (by norm_num) _).le]
    show Φ (ι (W.outCollar p)) = _
    rw [hout]
    show Φ (0 + radius (-1 / 4) 4 (halfLineCoord p.2) • (p.1 : E3)) =
      0 + movedRadius outerScale (radius (-1 / 4) 4) (halfLineCoord p.2) • (p.1 : E3)
    rw [zero_add, zero_add, hΦ _ (by rw [hn]; linarith [le_exp_neg_thirtySecond]), hn, smul_smul,
      mul_comm]
    rfl
  obtain ⟨h1, b, hb, h2⟩ := exists_speed (σ := -1 / 4) (a := 5) (by norm_num) (by norm_num)
    (fun t ↦ (hd t).differentiableAt) y (z' := z') hG
    (deriv_movedRadius_pos (contDiff_outerScale.differentiable (by simp))
      (fun t ↦ zero_lt_one.trans_le (one_le_outerScale t)) monotone_outerScale hr (by
      rw [RadialCollar.deriv_radius, ← mul_assoc]
      have := deriv_collarProfile_pos (halfLineCoord (halfLineMk u))
      exact mul_pos (by norm_num) (by positivity)))
    (by rw [hcu]; exact he)
  refine ⟨h1, b, hb, fun v w ↦ ?_⟩
  have := h2 v w
  rw [← funext val_nestOutCollar, differential_comp
      (((Φ.mdifferentiable (by simp)).comp (hι.mdifferentiable (by simp))) _)
      (W.isLocalDiffeomorph_outCollar.mdifferentiable (by simp) _),
    show (fun p ↦ nestDomain.val (nestOutCollar p)) =
      nestDomain.val ∘ nestBordism.outCollar from rfl,
    differential_comp (nestDomain.contMDiff_val.mdifferentiable (by simp) _)
      (nestBordism.isLocalDiffeomorph_outCollar.mdifferentiable (by simp) _)] at this
  exact this

end Outer

end Collars

/-- The radius along the collar of a shell at the inner sphere starts at one quarter. -/
theorem shellProfile_zero : shellRadius (collarProfile 0) = 1 / 4 := by
  rw [collarProfile_zero, shellRadius_ends.1]

/-- The radius along the collar of a shell is at least that along the collar of round pants
shrunk four times. -/
theorem le_shellProfile {u : ℝ} (hu : 0 ≤ u) :
    radius (1 / 4) (1 / 4) u ≤ shellRadius (collarProfile u) := by
  have hp := collarProfile_nonneg hu
  have e : (1 / 4 : ℝ) = Real.exp (-Real.log 4) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  rw [RadialCollar.radius, shellRadius, shellLog]
  conv_lhs => enter [1]; rw [e]
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := mul_nonneg (step_mem (collarProfile u)).1 (sub_nonneg.2 one_sixteenth_lt_log_four.le)
  linarith

theorem differentiable_shellProfile : Differentiable ℝ fun u ↦ shellRadius (collarProfile u) :=
  (contDiff_shellRadius.differentiable (by simp)).comp differentiable_collarProfile

/-- The radius along the collar of a shell increases. -/
theorem deriv_shellProfile_pos (u : ℝ) : 0 < deriv (fun u ↦ shellRadius (collarProfile u)) u := by
  obtain ⟨b, hb, h⟩ := exists_deriv_shellRadius (collarProfile u)
  have h' : HasDerivAt (fun u ↦ shellRadius (collarProfile u)) (b * deriv collarProfile u) u :=
    h.comp u (differentiable_collarProfile u).hasDerivAt
  exact h'.deriv ▸ mul_pos hb (deriv_collarProfile_pos u)

end Canon.RoundPants

end
