import Canon.Other.Proofs.Lemmas.Skein.Finiteness.RadialChart
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The value of a link with injective directions from centres of balls

A framed link in disjoint balls whose points are seen from the centres in distinct directions and
whose framing deforms to the radial one has no crossings seen from the centres: in the skein
module it is `-(A² + A⁻²)` to the number of its components times the empty link.
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open LineKink (framed)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ}

/-- Some rotation carries a given radius of space onto one avoiding all the directions of a
curve. -/
lemma exists_rotation_avoiding {y : ℝ → EuclideanSpace ℝ (Fin 3)} (hy : ContDiff ℝ ∞ y)
    (h0 : ∀ t, y t ≠ 0) :
    ∃ Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      0 < LinearMap.det Q.toLinearEquiv.toLinearMap ∧
      ∀ t, ¬(Q.symm (y t) 0 = 0 ∧ Q.symm (y t) 1 = 0) := by
  let F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => p.1 • y p.2
  have hF : ContDiff ℝ 1 F :=
    (contDiff_fst.smul (hy.comp contDiff_snd)).of_le (by simp)
  obtain ⟨ν, hν⟩ := (hF.dense_compl_range_of_finrank_lt_finrank (by simp)).nonempty
  have hν0 : ν ≠ 0 := fun h => hν ⟨(0, 0), by simp [F, h]⟩
  set e := EuclideanSpace.single (2 : Fin 3) (1 : ℝ) with he
  set u := ‖ν‖⁻¹ • ν with hu
  have hnorm : ‖e‖ = ‖u‖ := by simp [e, u, norm_smul, hν0]
  set Q₀ := Submodule.reflection (ℝ ∙ (e - u))ᗮ
  have hQ₀ : Q₀ e = u := Submodule.reflection_sub hnorm
  have key : ∀ Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3), ∀ c : ℝ, c ≠ 0 →
      Q e = c • ν → ∀ t, ¬(Q.symm (y t) 0 = 0 ∧ Q.symm (y t) 1 = 0) := by
    intro Q c hc hQ t ⟨e0, e1⟩
    have hm : Q.symm (y t) = Q.symm (y t) 2 • e := by
      ext i; fin_cases i <;> simp [e, e0, e1]
    have hy' : y t = (Q.symm (y t) 2 * c) • ν := by
      rw [← smul_smul, ← hQ, ← map_smul, ← hm, Q.apply_symm_apply]
    refine hν ⟨((Q.symm (y t) 2 * c)⁻¹, t), ?_⟩
    show (Q.symm (y t) 2 * c)⁻¹ • y t = ν
    have hne : Q.symm (y t) 2 * c ≠ 0 := fun h => h0 t (by rw [hy', h, zero_smul])
    exact (congrArg ((Q.symm (y t) 2 * c)⁻¹ • ·) hy').trans (inv_smul_smul₀ hne ν)
  have hc : ‖ν‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hν0)
  rcases lt_or_gt_of_ne (LinearEquiv.isUnit_det' Q₀.toLinearEquiv).ne_zero with hd | hd
  · refine ⟨Q₀.trans (LinearIsometryEquiv.neg ℝ), ?_, key _ (-‖ν‖⁻¹) (neg_ne_zero.2 hc) ?_⟩
    · have : (Q₀.trans (LinearIsometryEquiv.neg ℝ)).toLinearEquiv.toLinearMap =
          (-1 : ℝ) • Q₀.toLinearEquiv.toLinearMap := by
        ext x; simp
      rw [this, LinearMap.det_smul, finrank_euclideanSpace_fin]
      linarith
    · show -(Q₀ e) = _
      rw [hQ₀, neg_smul]
  · exact ⟨Q₀, hd, key _ _ hc hQ₀⟩

/-- Radial coordinates in a ball, after a rotation. -/
def radialChart (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  c + r • Q (radialModel q)

/-- A positive embedding stays one in radial coordinates, in which the vertical is along the
rays. -/
lemma isPositiveEmbedding_comp_radialChart {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsPositiveEmbedding o φ) (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r)
    {Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hQ : 0 < LinearMap.det Q.toLinearEquiv.toLinearMap) :
    IsPositiveEmbedding o (φ ∘ radialChart c r Q) ∧ ∀ q,
      framed I (φ ∘ radialChart c r Q) (q, vertical) =
        framed I φ (radialChart c r Q q, (1 - Real.sigmoid (q 2)) • (radialChart c r Q q - c)) := by
  let S : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    r • Q.toContinuousLinearEquiv.toContinuousLinearMap
  have hfd : ∀ q T, HasFDerivAt radialModel T q →
      HasFDerivAt (radialChart c r Q) (S.comp T) q := fun q T hT =>
    (S.hasFDerivAt.comp q hT).const_add c
  refine ⟨hφ.comp_of_det_pos (contDiff_const.add (S.contDiff.comp contDiff_radialModel))
    (fun p q h => injective_radialModel (Q.injective (smul_right_injective _ hr.ne'
      (add_left_cancel h)))) fun q => ?_, fun q => ?_⟩
  · obtain ⟨T, hT, hdet, -⟩ := hasFDerivAt_radialModel q
    rw [(hfd q T hT).fderiv]
    refine lt_of_lt_of_eq ?_ ((LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (S.comp T).toLinearMap).symm.trans (congrArg Matrix.det ?_))
    · rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      refine mul_pos ?_ hdet
      show 0 < LinearMap.det (r • Q.toLinearEquiv.toLinearMap)
      rw [LinearMap.det_smul]
      positivity
    · ext i j
      simp [LinearMap.toMatrix_apply]
  · obtain ⟨T, hT, -, hv⟩ := hasFDerivAt_radialModel q
    rw [framed, tangentMap_comp_at _ (hφ.2.1.mdifferentiableAt (by simp))
      (hfd q T hT).differentiableAt.mdifferentiableAt]
    refine congrArg (tangentMap (𝓡 3) I φ) (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
    show mfderiv (𝓡 3) (𝓡 3) (radialChart c r Q) q vertical = _
    rw [mfderiv_eq_fderiv, (hfd q T hT).fderiv]
    show r • Q (T vertical) = _
    rw [hv, map_smul, radialChart, add_sub_cancel_left, smul_comm]

/-- A framed link in disjoint balls with injective directions from the centres, framed
homotopically to the rays, is a product of trivial circles. -/
theorem mk_eq_pow_smul_empty_of_radial {ι : Type*}
    {φ : ι → EuclideanSpace ℝ (Fin 3) → M} (hφ : ∀ v, IsPositiveEmbedding o (φ v))
    {c : ι → EuclideanSpace ℝ (Fin 3)} {r : ι → ℝ}
    (hd : Pairwise fun v w =>
      Disjoint (φ v '' closedBall (c v) (r v)) (φ w '' closedBall (c w) (r w)))
    (L : FramedLink I M) (v : Fin L.numComponents → ι)
    {p u : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hp : ∀ i, ContDiff ℝ ∞ (p i)) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hband : ∀ i t, L.band i t = framed I (φ (v i)) (p i t, u i t))
    (hball : ∀ i t, p i t ∈ ball (c (v i)) (r (v i))) (hne : ∀ i t, p i t ≠ c (v i))
    (hinj : ∀ i j, v i = v j → ∀ a b l, (0 : ℝ) < l →
      p j b - c (v i) = l • (p i a - c (v i)) → i = j ∧ ∃ k : ℤ, b = a + k)
    (hind : ∀ i t, ∀ s ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![deriv (p i) t, (1 - s) • u i t + s • (p i t - c (v i))]) :
    SkeinModule.mk o R A L = (-((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) ^ L.numComponents •
      SkeinModule.mk o R A (FramedLink.emptyLink I M) := by
  induction hn : L.numComponents generalizing L with
  | zero =>
    rw [pow_zero, one_smul]
    congr 1
    obtain ⟨n, b, hb⟩ := L
    subst hn
    congr
    exact funext fun i => i.elim0
  | succ n ih =>
    let i₀ : Fin L.numComponents := ⟨0, by omega⟩
    have hper : ∀ i, Periodic (p i) 1 := fun i t => (hφ (v i)).1.injective <| by
      have := congrArg Bundle.TotalSpace.proj
        ((hband i (t + 1)).symm.trans ((L.isFramedLinkBand.periodic i t).trans (hband i t)))
      exact this
    have huper : ∀ i, Periodic (u i) 1 := fun i t => by
      have h := (hband i (t + 1)).symm.trans ((L.isFramedLinkBand.periodic i t).trans (hband i t))
      rw [hper i t] at h
      exact ((hφ (v i)).bijective_mfderiv (p i t)).1 (eq_of_heq (Bundle.TotalSpace.ext_iff.1 h).2)
    have hr : ∀ i, 0 < r (v i) := fun i => dist_nonneg.trans_lt (mem_ball.1 (hball i 0))
    have hlt : ∀ i t, ‖(r (v i))⁻¹ • (p i t - c (v i))‖ < 1 := fun i t => by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hr i).le), ← dist_eq_norm,
        inv_mul_lt_one₀ (hr i)]
      exact hball i t
    have hy : ∀ i, ContDiff ℝ ∞ fun t => (r (v i))⁻¹ • (p i t - c (v i)) := fun i =>
      ((hp i).sub contDiff_const).const_smul _
    have hy0 : ∀ i t, (r (v i))⁻¹ • (p i t - c (v i)) ≠ 0 := fun i t =>
      smul_ne_zero (inv_ne_zero (hr i).ne') (sub_ne_zero.2 (hne i t))
    obtain ⟨Q, hQ, hQy⟩ := exists_rotation_avoiding (hy i₀) (hy0 i₀)
    set v₀ := v i₀
    set c₀ := c v₀
    set r₀ := r v₀
    set Θ := radialChart c₀ r₀ Q with hΘ
    obtain ⟨hθ, hvert⟩ := isPositiveEmbedding_comp_radialChart (hφ v₀) c₀ (hr i₀) hQ
    set w : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => Q.symm (r₀⁻¹ • (p i₀ t - c₀)) with hw
    have hwc : ContDiff ℝ ∞ w := Q.symm.toContinuousLinearEquiv.contDiff.comp (hy i₀)
    have hw1 : ∀ t, ‖w t‖ < 1 := fun t => (Q.symm.norm_map _).trans_lt (hlt i₀ t)
    have hw2 : ∀ t, 0 < ‖w t‖ + w t 2 := fun t => by
      have hsq : ‖w t‖ ^ 2 = w t 0 ^ 2 + w t 1 ^ 2 + w t 2 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [Fin.sum_univ_three]
      by_contra h
      have h' : 0 ≤ ‖w t‖ := norm_nonneg _
      exact hQy t ⟨by nlinarith, by nlinarith⟩
    have hw0 : ∀ t, w t ≠ 0 := fun t h => by simpa [h] using hw2 t
    set γ : ℝ → ℂ := fun t => radialShadow (w t)
    set h : ℝ → ℝ := fun t => radialHeight (w t)
    have hγc : ContDiff ℝ ∞ γ := contDiff_radialShadow hwc hw2
    have hhc : ContDiff ℝ ∞ h := contDiff_radialHeight hwc hw0 hw1
    have hmodel : ∀ t, radialModel (planePointAt (γ t) (h t)) = w t := fun t =>
      radialModel_planePointAt (hw1 t) (hw2 t)
    have hΘp : ∀ t, Θ (planePointAt (γ t) (h t)) = p i₀ t := fun t => by
      rw [hΘ, radialChart, hmodel]
      show c₀ + r₀ • Q (Q.symm _) = _
      rw [Q.apply_symm_apply, smul_inv_smul₀ (hr i₀).ne', add_sub_cancel]
    have hσh : ∀ t, Real.sigmoid (h t) = ‖w t‖ := fun t => by
      rw [← hmodel t, norm_radialModel, (planePointAt_apply _ _).2.2]
    -- points over the shadow are seen in the same direction
    have hdir : ∀ (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ), (⟨q 0, q 1⟩ : ℂ) = γ t → ∃ l : ℝ, 0 < l ∧
        Θ q - c₀ = l • (p i₀ t - c₀) := fun q t hq => by
      refine ⟨Real.sigmoid (q 2) / Real.sigmoid (h t),
        div_pos (Real.sigmoid_pos _) (Real.sigmoid_pos _), ?_⟩
      rw [← hΘp t, hΘ, radialChart, radialChart, add_sub_cancel_left, add_sub_cancel_left,
        smul_comm (Real.sigmoid (q 2) / Real.sigmoid (h t))]
      refine congrArg (r₀ • ·) ?_
      rw [← map_smul]
      refine congrArg Q ?_
      have e0 : γ t = ⟨q 0, q 1⟩ := hq.symm
      ext i
      fin_cases i <;> simp [radialModel, planePointAt, e0] <;>
        field_simp [(Real.sigmoid_pos (h t)).ne']
    have hγ : PlaneCurves.IsLoop γ := by
      refine ⟨hγc, fun t => by simp only [γ, w, hper i₀ t], fun a b hab => ?_, fun t h0 => ?_⟩
      · obtain ⟨l, hl, he⟩ := hdir (planePointAt (γ b) (h b)) a
          ((mk_planePointAt _ _).trans hab.symm)
        rw [hΘp] at he
        exact (hinj i₀ i₀ rfl a b l hl he).2
      · have hder := hasDerivAt_planePointAt ((hγc.differentiable (by simp) t).hasDerivAt)
          ((hhc.differentiable (by simp) t).hasDerivAt)
        have hv : planePointAt (deriv γ t) (deriv h t) = deriv h t • vertical := by
          ext i; fin_cases i <;> simp [planePointAt, vertical, h0]
        obtain ⟨T, hT, -, hTv⟩ := hasFDerivAt_radialModel (planePointAt (γ t) (h t))
        have hp' := (((Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp _
          hT).comp_hasDerivAt t hder).const_smul r₀).const_add c₀
        have e1 : deriv (p i₀) t = (deriv h t * (1 - Real.sigmoid (h t))) • (p i₀ t - c₀) := by
          rw [← (hp'.congr_of_eventuallyEq (Eventually.of_forall fun s =>
            (hΘp s).symm)).deriv.symm]
          show r₀ • Q (T (planePointAt (deriv γ t) (deriv h t))) = _
          rw [hv, map_smul, hTv, map_smul, map_smul, hmodel, (planePointAt_apply _ _).2.2]
          show r₀ • deriv h t • (1 - Real.sigmoid (h t)) • Q (Q.symm _) = _
          rw [Q.apply_symm_apply, ← mul_smul (deriv h t), smul_comm, smul_inv_smul₀ (hr i₀).ne']
        have := hind i₀ t 1 (right_mem_Icc.2 zero_le_one)
        rw [e1, sub_self, zero_smul, zero_add, one_smul, LinearIndependent.pair_iff] at this
        have := (this 1 (-(deriv h t * (1 - Real.sigmoid (h t)))) (by rw [one_smul, neg_smul,
          add_neg_cancel])).1
        exact one_ne_zero this
    -- turn the vector to the ray
    let σ := Real.smoothTransition
    have hσ : ContDiff ℝ ∞ fun q : ℝ × ℝ => σ q.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have hk : ∀ t, 0 < 1 - Real.sigmoid (h t) := fun t => sub_pos.2 (Real.sigmoid_lt_one _)
    obtain ⟨hb, hiso⟩ := exists_isIsotopic_update (hφ v₀) L i₀ (P := fun q => p i₀ q.2)
      (U := fun q => (1 - σ q.1) • u i₀ q.2 +
        (σ q.1 * (1 - Real.sigmoid (h q.2))) • (p i₀ q.2 - c₀))
      ((hp i₀).comp contDiff_snd)
      (((contDiff_const.sub hσ).smul ((hu i₀).comp contDiff_snd)).add
        ((hσ.mul (contDiff_const.sub (((contDiff_sigmoid.of_le le_top).comp hhc).comp
          contDiff_snd))).smul (((hp i₀).comp contDiff_snd).sub contDiff_const)))
      (fun s t => hper i₀ t) (fun s t => by simp only [h, w, hper i₀ t, huper i₀ t])
      (fun s a b e => (hinj i₀ i₀ rfl a b 1 one_pos (by rw [one_smul, e])).2)
      (fun s t => by
        have hs0 := Real.smoothTransition.nonneg s
        have hs1 := Real.smoothTransition.le_one s
        set μ := (1 - σ s) + σ s * (1 - Real.sigmoid (h t)) with hμdef
        have hμ : 0 < μ := by nlinarith [hk t, Real.sigmoid_pos (h t)]
        have := hind i₀ t (σ s * (1 - Real.sigmoid (h t)) / μ)
          ⟨div_nonneg (mul_nonneg hs0 (hk t).le) hμ.le, (div_le_one hμ).2 (by linarith)⟩
        rw [LinearIndependent.pair_iff] at this ⊢
        intro a b hab
        obtain ⟨ha, hb'⟩ := this a (b * μ) (by
          rw [← hab, smul_add, smul_smul, smul_smul, smul_add, smul_smul, smul_smul]
          congr 3 <;> field_simp; simp [μ])
        exact ⟨ha, (mul_eq_zero.1 hb').resolve_right hμ.ne'⟩)
      (fun j hj s a b e => by
        rw [FramedLink.curve, hband] at e
        change φ v₀ (p i₀ a) = φ (v j) (p j b) at e
        rcases eq_or_ne v₀ (v j) with hv | hv
        · rw [← hv] at e
          have := (hinj i₀ j hv a b 1 one_pos (by
            rw [one_smul, ← (hφ v₀).1.injective e])).1
          exact hj this.symm
        · exact (hd hv).ne_of_mem (mem_image_of_mem _ (ball_subset_closedBall (hball i₀ a)))
            (mem_image_of_mem _ (ball_subset_closedBall (hball j b))) e)
      (fun t => by simp [hband i₀ t, σ, Real.smoothTransition.zero, v₀])
    set L₁ : FramedLink I M := ⟨_, _, hb⟩
    obtain ⟨L₀, g, hg, hg₀, hg', hL₀, hcard⟩ := exists_erase L₁ i₀
    have hne₁ : ∀ j, j ≠ i₀ → L₁.band j = L.band j := fun j hj => update_of_ne hj _ _
    let f : Fin L.numComponents → ℝ → ℝ := fun i t =>
      radialHeight ((r (v i))⁻¹ • (p i t - c (v i)))
    obtain ⟨b, hb'⟩ := (isCompact_iUnion fun i => (Periodic.compact_of_continuous
      (f := f i) (fun t => by simp only [f, hper i t]) one_ne_zero
      (contDiff_radialHeight (hy i) (hy0 i) (hlt i)).continuous)).bddAbove
    rw [SkeinModule.mk_eq_mk_of_isIsotopic (o := o) (R := R) (A := A) hiso,
      mk_eq_smul_of_planar_component hθ L₁ hγ hhc (fun t => by simp only [h, w, hper i₀ t])
        (b := b + 1) (i₀ := i₀) (fun t => ?_) (fun j hj t q e => ?_) hg₀ hg' hL₀,
      ih L₀ (v ∘ g) (p := p ∘ g) (u := u ∘ g) (fun k => hp _) (fun k => hu _)
        (fun k t => by rw [hL₀, hne₁ _ (hg₀ k)]; exact hband _ t) (fun k t => hball _ t)
        (fun k t => hne _ t) (fun k l e a b m hm e' => ⟨hg (hinj _ _ e a b m hm e').1,
          (hinj _ _ e a b m hm e').2⟩) (fun k t => hind _ t)
        (by change L₀.numComponents + 1 = L.numComponents at hcard; omega),
      smul_smul, ← pow_succ']
    · rw [hvert, (planePointAt_apply _ _).2.2, show radialChart c₀ (r (v i₀)) Q _ = _ from hΘp t]
      simp [L₁, σ, Real.smoothTransition.one]
    · replace e : φ v₀ (Θ q) = (L₁.band j t).proj := e
      rw [hne₁ j hj, hband] at e
      change φ v₀ (Θ q) = φ (v j) (p j t) at e
      have hvj : v j = v₀ := by
        by_contra hv
        refine (hd hv).ne_of_mem (mem_image_of_mem _ (ball_subset_closedBall (hball j t)))
          (mem_image_of_mem _ ?_) e.symm
        rw [mem_closedBall, dist_eq_norm, hΘ, radialChart, add_sub_cancel_left, norm_smul,
          Q.norm_map, norm_radialModel, Real.norm_of_nonneg (hr i₀).le]
        exact mul_le_of_le_one_right (hr i₀).le (Real.sigmoid_le_one _)
      rw [hvj] at e
      have hq : Θ q = p j t := (hφ v₀).1.injective e
      constructor
      · have hm : r₀⁻¹ • (p j t - c₀) = Q (radialModel q) := by
          rw [← hq, hΘ, radialChart, add_sub_cancel_left, inv_smul_smul₀ (hr i₀).ne']
        have hf : f j t = q 2 := by
          show radialHeight ((r (v j))⁻¹ • (p j t - c (v j))) = _
          rw [hvj, hm, radialHeight, Q.norm_map, ← radialHeight]
          exact (planePointAt_apply _ _).2.2.symm.trans (congrArg (· 2)
            (planePointAt_radialModel q))
        linarith [hb' (mem_iUnion.2 ⟨j, t, hf⟩)]
      · rintro ⟨s, hs⟩
        obtain ⟨l, hl, hl'⟩ := hdir q s hs.symm
        rw [hq] at hl'
        exact hj (hinj i₀ j hvj.symm s t l hl hl').1.symm

end Canon.Skein
