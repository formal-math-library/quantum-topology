import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.RectangleMove
import Canon.Other.Proofs.Lemmas.Skein.Layers.ParameterGerm

/-!
# Moving the highest point on a level to the side of the band

The line a quarter of the half width beside the middle line of the band of an edge is a graph over
the coordinate along the rectangle. A simple closed curve that crosses the level of the edge is
isotopic, by a move along the levels, to one that follows this line through its highest point on
the level and lies below it elsewhere on that level.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.Skein

open BandModel (Plane)
open SimpleClosedCurve (IsParameterChange)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

namespace GraphModel

variable (Γ : GraphModel o)

/-- The height in its rectangle of the line beside the middle line of the band of an edge. -/
def sideOrdinate (y : ℝ) : ℝ := Γ.bandProfile y * Real.tan (Γ.portScale / 8)

/-- The time along the band of the point of this line with a given first coordinate. -/
lemma slabCoord_side (y : ℝ) :
    Γ.slabCoord !₂[10 * (y + 3) - 1, 1 / 4] = !₂[y, Γ.sideOrdinate y] := by
  have hb : bandParam !₂[10 * (y + 3) - 1, (1 : ℝ) / 4] = y := by simp [bandParam]
  rw [slabCoord, hb, sideOrdinate]
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring_nf

/-- The line beside the middle line in the rectangle. -/
lemma edgeBand_side (e : Γ.Edge) {y : ℝ} (hy : |y| < 2) :
    Γ.edgeBand e !₂[10 * (y + 3) - 1, 1 / 4] = Γ.pieceAt (.inr e) !₂[y, Γ.sideOrdinate y] := by
  rw [Γ.edgeBand_eq_slab (by simpa [bandParam] using hy), slabCoord_side]

/-- The line stays in the rectangle. -/
lemma abs_sideOrdinate_lt (e : Γ.Edge) {y : ℝ} (hy : |y| < 2) : |Γ.sideOrdinate y| < 1 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hy
  have hp : !₂[10 * (y + 3) - 1, (1 : ℝ) / 4] ∈ BandModel.bandBox 58 :=
    ⟨by simp; linarith, by simp; linarith, by simp; norm_num⟩
  obtain ⟨-, h⟩ := Γ.slabCoord_mem e hp (by simpa [bandParam] using hy)
  replace h : |Γ.slabCoord !₂[10 * (y + 3) - 1, 1 / 4] 1| < 1 := h
  rw [slabCoord_side] at h
  simpa using h

/-- The line is smooth. -/
lemma contDiff_sideOrdinate : ContDiff ℝ ∞ Γ.sideOrdinate := by
  unfold sideOrdinate bandProfile
  have := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  fun_prop

variable {Γ} {c : Γ.Edge → ℝ} {e₀ : Γ.Edge}

/-- A curve through a level is isotopic, by a move along the levels, to one which runs beside the
middle line of the band through the highest point of the level and meets it lower elsewhere. -/
theorem exists_levelMove [T2Space M] (hc : ∀ e, |c e| ≤ 1)
    (γ : SimpleClosedCurve (𝓡 2) Γ.middleSurface)
    {τ₀ x₁ : ℝ} (hx₁ : |x₁| < 1) (hτ : γ τ₀ = Γ.pieceAt (.inr e₀) !₂[c e₀, x₁])
    (hd : deriv (fun s => Γ.middleChart (.inr e₀) (γ s) 0) τ₀ ≠ 0)
    (htop : ∀ p ∈ Γ.middleDomain (.inr e₀), p 0 = c e₀ → Γ.pieceAt (.inr e₀) p ∈ γ.range →
      p 1 ≤ x₁) :
    ∃ (δ : SimpleClosedCurve (𝓡 2) Γ.middleSurface) (v : ℝ → ℝ), γ.IsIsotopic δ ∧
      IsParameterChange v ∧ v 0 = τ₀ ∧
      (∀ t e, δ t ∈ Γ.middleRect e ↔ γ (v t) ∈ Γ.middleRect e) ∧
      (∀ t e, γ (v t) ∈ Γ.middleRect e →
        Γ.middleChart (.inr e) (δ t) 0 = Γ.middleChart (.inr e) (γ (v t)) 0) ∧
      (∀ᶠ t in 𝓝 0, δ t = Γ.pieceAt (.inr e₀) !₂[c e₀ + 1 / 80 * (√(1 + t ^ 2))⁻¹ * t,
        Γ.sideOrdinate (c e₀ + 1 / 80 * (√(1 + t ^ 2))⁻¹ * t)]) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ p ∈ Γ.middleDomain (.inr e₀), p 0 = c e₀ →
        δ t = Γ.pieceAt (.inr e₀) p → p 1 < Γ.sideOrdinate (c e₀) := by
  classical
  set c₀ := c e₀ with hc₀
  obtain ⟨hc₁, hc₂⟩ := abs_le.1 (hc e₀)
  have hm₀ : !₂[c₀, x₁] ∈ Γ.middleDomain (.inr e₀) :=
    ⟨by simp; linarith [hc e₀], by simpa using hx₁⟩
  have hrect₀ : γ τ₀ ∈ Γ.middleRect e₀ := hτ ▸ mem_image_of_mem _ hm₀
  -- the coordinate along the rectangle, in the direction in which it rises
  obtain ⟨ε, hε, hεd⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      0 < ε * deriv (fun s => Γ.middleChart (.inr e₀) (γ s) 0) τ₀ := by
    rcases lt_or_gt_of_ne hd with h | h
    exacts [⟨-1, .inr rfl, by linarith⟩, ⟨1, .inl rfl, by linarith⟩]
  set θ : ℝ → ℝ := fun s => τ₀ + ε * s with hθ
  set T : Set ℝ := (fun s => γ (θ s)) ⁻¹' Γ.middleRect e₀
  have hγc : Continuous γ.toFun := γ.contMDiff_toFun.continuous
  have hT : IsOpen T := (Γ.isOpen_middleRect e₀).preimage (hγc.comp (by fun_prop))
  have h0T : (0 : ℝ) ∈ T := by simpa [T, hθ] using hrect₀
  set k : ℝ → Plane := fun s => Γ.middleChart (.inr e₀) (γ (θ s)) with hkdef
  have hk : ContDiffOn ℝ ∞ k T := contMDiffOn_iff_contDiffOn.1 (by
    refine ((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (mem_range_self (Sum.inr e₀)))).comp (γ.contMDiff_toFun.comp
      (show ContDiff ℝ ∞ θ by fun_prop).contMDiff).contMDiffOn fun s hs => ?_)
    obtain ⟨p, hp, he⟩ := hs
    show γ (θ s) ∈ (Γ.middleChart (.inr e₀)).source
    rw [← show Γ.pieceAt (.inr e₀) p = γ (θ s) from he]
    exact (Γ.middleChart _).map_target (by rwa [Γ.middleChart_target]))
  have hk0 : k 0 = !₂[c₀, x₁] := by simp [hkdef, hθ, hτ, middleChart_pieceAt hm₀]
  have hkmem : ∀ s ∈ T, k s ∈ Γ.middleDomain (.inr e₀) ∧
      Γ.pieceAt (.inr e₀) (k s) = γ (θ s) := by
    rintro s ⟨p, hp, he⟩
    have he' : Γ.pieceAt (.inr e₀) p = γ (θ s) := he
    simp only [hkdef, ← he', middleChart_pieceAt hp]
    exact ⟨hp, trivial⟩
  have hk0' : ContDiffOn ℝ ∞ (fun s => k s 0) T :=
    (contDiff_piLp_apply (p := 2) (i := 0)).comp_contDiffOn hk
  have hd0 : 0 < deriv (fun s => k s 0) 0 := by
    have hθ0 : HasDerivAt θ ε 0 :=
        by simpa [hθ] using ((hasDerivAt_id (0 : ℝ)).const_mul ε).const_add τ₀
    have h0 : HasDerivAt (fun s => Γ.middleChart (.inr e₀) (γ s) 0)
        (deriv (fun s => Γ.middleChart (.inr e₀) (γ s) 0) τ₀) (θ 0) := by
      rw [show θ 0 = τ₀ by simp [hθ]]; exact (differentiableAt_of_deriv_ne_zero hd).hasDerivAt
    rw [show deriv (fun s => k s 0) 0 = _ from (h0.comp 0 hθ0).deriv, mul_comm]
    exact hεd
  -- an interval on which it rises, and its inverse there
  obtain ⟨r, hr, hrU⟩ : ∃ r > 0, ∀ s ∈ Metric.ball (0 : ℝ) r,
      s ∈ T ∧ 0 < deriv (fun s => k s 0) s := by
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 ((hT.eventually_mem h0T).and
      (((hk0'.continuousOn_deriv_of_isOpen hT (by simp)).continuousAt (hT.mem_nhds h0T)).eventually
        (Ioi_mem_nhds hd0)))
    exact ⟨r, hr, fun s hs => h s hs⟩
  set U := Metric.ball (0 : ℝ) r
  have hbij : ∀ s, deriv (fun s => k s 0) s ≠ 0 →
      Bijective (mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s => k s 0) s) := fun s hne => by
    have e : ∀ v : ℝ, mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun s => k s 0) s v = deriv (fun s => k s 0) s * v := by
      intro v
      rw [mfderiv_eq_fderiv]
      show fderiv ℝ (fun s => k s 0) s v = _
      rw [show v = v • (1 : ℝ) by simp, map_smul, fderiv_apply_one_eq_deriv]
      simp [mul_comm]
    refine ⟨fun a b hab => ?_, fun y => ⟨(show ℝ from y) / deriv (fun s => k s 0) s,
      (e _).trans (mul_div_cancel₀ _ hne)⟩⟩
    have := (e a).symm.trans (hab.trans (e b))
    exact @mul_left_cancel₀ ℝ _ _ _ _ a b hne this
  have hinj : InjOn (fun s => k s 0) U :=
    (strictMonoOn_of_deriv_pos (convex_ball _ _)
      (hk0'.continuousOn.mono fun s hs => (hrU s hs).1)
      fun s hs => (hrU s (interior_subset hs)).2).injOn
  have hU0 : (0 : ℝ) ∈ U := Metric.mem_ball_self hr
  have hloc : map (fun s => k s 0) (𝓝 0) = 𝓝 c₀ := by
    have h := (map_nhds_and_contMDiffAt_invFunOn (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) Metric.isOpen_ball
      (hk0'.mono fun s hs => (hrU s hs).1).contMDiffOn hinj hU0 ?_).1
    · simpa [hk0] using h
    · exact hbij 0 hd0.ne'
  set j := invFunOn (fun s => k s 0) U
  have hjs : ∀ s ∈ U, ContDiffAt ℝ ∞ j (k s 0) := fun s hs =>
    contMDiffAt_iff_contDiffAt.1 (map_nhds_and_contMDiffAt_invFunOn (I := 𝓘(ℝ)) (J := 𝓘(ℝ))
      Metric.isOpen_ball (hk0'.mono fun s hs => (hrU s hs).1).contMDiffOn hinj hs
      (hbij s (hrU s hs).2.ne')).2
  have hJ : (fun s => k s 0) '' U ∈ 𝓝 c₀ :=
    hloc ▸ image_mem_map (Metric.isOpen_ball.mem_nhds hU0)
  -- the change of parameter
  let σ : ℝ → ℝ := fun t => 1 / 80 * (√(1 + t ^ 2))⁻¹ * t
  have hσ : ContDiff ℝ ∞ fun t => c₀ + σ t := contDiff_const.add ((contDiff_const.mul
    (((contDiff_const.add (contDiff_id.pow 2)).sqrt fun t =>
        (by positivity : (1 + id t ^ 2) ≠ 0)).inv
      fun t => (Real.sqrt_pos.2 (by positivity)).ne')).mul contDiff_id)
  obtain ⟨ρ₁, hρ₁, hρ₁J⟩ := Metric.nhds_basis_ball.mem_iff.1
    (hσ.continuous.continuousAt.preimage_mem_nhds
      (show (fun s => k s 0) '' U ∈ 𝓝 (c₀ + σ 0) by simpa [σ] using hJ))
  let B₁ : ContDiffBump (0 : ℝ) := ⟨ρ₁ / 4, ρ₁ / 2, by linarith, by linarith⟩
  let f : ℝ → ℝ := fun t => B₁ t * j (c₀ + σ t)
  have hf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun t => by
    by_cases ht : t ∈ Metric.ball (0 : ℝ) ρ₁
    · obtain ⟨s, hs, hs'⟩ := hρ₁J ht
      replace hs' : k s 0 = c₀ + σ t := hs'
      exact B₁.contDiffAt.mul (ContDiffAt.comp t (g := j) (f := fun t => c₀ + σ t)
        (hs' ▸ hjs s hs) hσ.contDiffAt)
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      have hlt : ρ₁ / 2 < |t| := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt] at ht
        linarith
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hlt)] with s hs
      simp only [f, B₁.zero_of_le_dist (x := s) (by simpa using hs.le), zero_mul]
  have hnear : ∀ t, |t| < ρ₁ / 4 → f t ∈ U ∧ k (f t) 0 = c₀ + σ t := by
    intro t ht
    obtain ⟨s, hs, hs'⟩ := hρ₁J (show t ∈ Metric.ball (0 : ℝ) ρ₁ by
      simpa using ht.trans (by linarith))
    replace hs' : k s 0 = c₀ + σ t := hs'
    have hj : j (c₀ + σ t) = s := by rw [← hs']; exact hinj.leftInvOn_invFunOn hs
    simp only [f, B₁.one_of_mem_closedBall (x := t) (by simpa using ht.le), one_mul, hj]
    exact ⟨hs, hs'⟩
  have hf0 : f 0 = 0 := by
    obtain ⟨hm, he⟩ := hnear 0 (by simpa using by linarith)
    exact hinj hm hU0 (by simpa [σ, hk0] using he)
  have hf1 : 0 < deriv f 0 := by
    have hc1 : HasDerivAt (fun t => k (f t) 0) (deriv (fun s => k s 0) 0 * deriv f 0) 0 := by
      have h3 : HasDerivAt (fun s => k s 0) (deriv (fun s => k s 0) 0) (f 0) := by
        rw [hf0]; exact (differentiableAt_of_deriv_ne_zero hd0.ne').hasDerivAt
      exact h3.comp 0 (hf.differentiable (by simp) 0).hasDerivAt
    have hσd : HasDerivAt (fun t => c₀ + σ t) (1 / 80) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (√(1 + t ^ 2))⁻¹) 0 0 := by
        simpa using ((((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_add 1).sqrt (by simp)).fun_inv
          (by simp)
      simpa [σ] using ((h1.const_mul (1 / 80 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))).const_add c₀
    have hev : (fun t => k (f t) 0) =ᶠ[𝓝 0] fun t => c₀ + σ t :=
      mem_of_superset (Metric.ball_mem_nhds 0 (by linarith : 0 < ρ₁ / 4)) fun t ht =>
        (hnear t (by simpa using ht)).2
    have := (hc1.congr_of_eventuallyEq hev.symm).unique hσd
    by_contra hle
    push Not at hle
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hd0.le hle]
  obtain ⟨w, hw, hshift, -, hgerm⟩ := exists_isParameterChange_eventuallyEq hf hf0 hf1
  have hw0 : w 0 = 0 := hgerm.eq_of_nhds.trans hf0
  have hv : IsParameterChange fun t => θ (w t) := by
    refine ⟨(show ContDiff ℝ ∞ θ by fun_prop).comp hw.contDiff, fun t => ?_, ?_⟩
    · have h : HasDerivAt (fun t => τ₀ + ε * w t) (ε * deriv w t) t :=
        ((hw.contDiff.differentiable (by simp) t).hasDerivAt.const_mul ε).const_add τ₀
      rw [show deriv (fun t => θ (w t)) t = _ from h.deriv]
      exact mul_ne_zero (by rcases hε with rfl | rfl <;> norm_num) (hw.deriv_ne_zero t)
    · rcases hε with rfl | rfl
      exacts [⟨1, .inl rfl, fun t => by simp [hθ, hshift]; ring⟩,
        ⟨-1, .inr rfl, fun t => by simp [hθ, hshift]; ring⟩]
  set γ₁ := γ.reparam _ hv
  -- the move
  set a₀ := Γ.sideOrdinate c₀
  have ha₀ : |a₀| < 1 := Γ.abs_sideOrdinate_lt e₀ (by linarith [hc e₀])
  set μ := (1 - |a₀|) / 4
  have hμ : 0 < μ := by simp only [μ]; linarith
  have hμ4 : μ ≤ 1 / 4 := by simp only [μ]; linarith [abs_nonneg a₀]
  obtain ⟨ρ₂, hρ₂, hρ₂J⟩ := Metric.nhds_basis_ball.mem_iff.1
    (inter_mem hJ (Γ.contDiff_sideOrdinate.continuous.abs.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show |Γ.sideOrdinate c₀| < (1 + |a₀|) / 2 by show |a₀| < _; linarith))))
  set ρ := min (ρ₂ / 2) (1 / 4)
  have hρ : 0 < ρ := lt_min (by linarith) (by norm_num)
  let B : ContDiffBump c₀ := ⟨ρ / 2, ρ, by linarith, by linarith⟩
  have hBin : ∀ y, ρ ≤ |y - c₀| → B y = 0 := fun y hy =>
    B.zero_of_le_dist (by rwa [Real.dist_eq])
  have hJy : ∀ y, |y - c₀| ≤ ρ → ∃ s ∈ U, k s 0 = y ∧ j y = s ∧
      |Γ.sideOrdinate y| < (1 + |a₀|) / 2 := fun y hy => by
    obtain ⟨⟨s, hs, hs'⟩, hb⟩ := hρ₂J (show y ∈ Metric.ball c₀ ρ₂ by
      rw [Metric.mem_ball, Real.dist_eq]; linarith [min_le_left (ρ₂ / 2) (1 / 4)])
    exact ⟨s, hs, hs', hs' ▸ hinj.leftInvOn_invFunOn hs, hb⟩
  let ν : ℝ → ℝ := fun y => B y * (Γ.sideOrdinate y - μ * k (j y) 1)
  have hν : ContDiff ℝ ∞ ν := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : |y - c₀| ≤ ρ
    · obtain ⟨s, hs, hks, hjy, -⟩ := hJy y hy
      have h1 : ContDiffAt ℝ ∞ (fun z => k (j z) 1) y :=
        ContDiffAt.comp y (g := fun s => k s 1) (f := j)
          ((((contDiff_piLp_apply (p := 2) (i := 1)).comp_contDiffOn hk).contDiffAt
            (hT.mem_nhds (hjy.symm ▸ (hrU s hs).1))))
          (hks ▸ hjs s hs)
      exact B.contDiffAt.mul (Γ.contDiff_sideOrdinate.contDiffAt.sub (contDiffAt_const.mul h1))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [((continuous_id.sub continuous_const).abs).continuousAt.eventually
        (lt_mem_nhds (show ρ < |id y - c₀| from not_le.1 hy))] with z hz
      simp only [ν, hBin z hz.le, zero_mul]
  have hbound : ∀ y, |ν y| ≤ (1 - μ) * B y := fun y => by
    by_cases hy : |y - c₀| ≤ ρ
    · obtain ⟨s, hs, -, hjy, hb⟩ := hJy y hy
      obtain ⟨hm, -⟩ := hkmem s (hrU s hs).1
      have h1 : |k s 1| < 1 := hm.2
      simp only [ν, hjy, abs_mul, abs_of_nonneg B.nonneg]
      rw [mul_comm (1 - μ)]
      refine mul_le_mul_of_nonneg_left ?_ B.nonneg
      have := abs_sub (Γ.sideOrdinate y) (μ * k s 1)
      rw [abs_mul, abs_of_pos hμ] at this
      have : μ * |k s 1| ≤ μ := mul_le_of_le_one_right hμ.le h1.le
      simp only [μ] at *
      linarith
    · simp [ν, hBin y (not_le.1 hy).le]
  obtain ⟨δ, hδ, hδt⟩ := exists_isIsotopic_verticalMove (e := e₀)
    (β := fun y => (1 - μ) * B y) (contDiff_const.mul B.contDiff) hν hbound
    (fun y => by nlinarith [B.nonneg (x := y), B.le_one (x := y)]) (η := 3 / 2) le_rfl
    (fun y hy => by
      rw [hBin y ?_, mul_zero]
      have := abs_sub_abs_le_abs_sub y c₀
      linarith [min_le_right (ρ₂ / 2) (1 / 4), hc e₀]) γ₁
  have hγ₁ : γ.IsIsotopic γ₁ :=
    ⟨fun _ => γ, γ.contMDiff_toFun.comp contMDiff_snd, rfl,
      (SimpleClosedCurve.range_reparam γ hv).symm⟩
  have hone : ∀ y, |y - c₀| ≤ ρ / 2 → B y = 1 := fun y hy =>
    B.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, Real.dist_eq])
  set g : Plane → Plane := fun p => !₂[p 0, (1 - (1 - μ) * B (p 0)) * p 1 + ν (p 0)] with hg
  have hgm : ∀ p ∈ Γ.middleDomain (.inr e₀), g p ∈ Γ.middleDomain (.inr e₀) := by
    rintro p ⟨hp0, hp1⟩
    refine ⟨by simpa [g] using hp0, show |g p 1| < 1 from ?_⟩
    simp only [g, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    obtain ⟨h1, h2⟩ := abs_lt.1 (show |p 1| < 1 from hp1)
    obtain ⟨h3, h4⟩ := abs_le.1 (hbound (p 0))
    have : (1 - μ) * B (p 0) < 1 := by nlinarith [B.nonneg (x := p 0), B.le_one (x := p 0)]
    exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
  have hrects : ∀ t e, (δ t ∈ Γ.middleRect e ↔ γ₁ t ∈ Γ.middleRect e) ∧ (γ₁ t ∈ Γ.middleRect e →
      Γ.middleChart (.inr e) (δ t) 0 = Γ.middleChart (.inr e) (γ₁ t) 0) := by
    intro t e
    rw [hδt]
    by_cases hx : γ₁ t ∈ Γ.middleRect e₀
    · obtain ⟨p, hp, he⟩ := hx
      rw [← he, onRect_pieceAt _ hp]
      rcases eq_or_ne e e₀ with rfl | hne
      · exact ⟨iff_of_true (mem_image_of_mem _ (hgm p hp)) (mem_image_of_mem _ hp), fun _ => by
          rw [middleChart_pieceAt (hgm p hp), middleChart_pieceAt hp]; simp [g]⟩
      · have hno : ∀ q ∈ Γ.middleDomain (.inr e₀), Γ.pieceAt (.inr e₀) q ∉ Γ.middleRect e := by
          rintro q hq ⟨q', hq', hqq⟩
          rcases Γ.glued_of_pieceAt_eq hq' hq hqq with ⟨h, -⟩ | ⟨e', s, -, h, -⟩ | ⟨e', s, -, h, -⟩
          · exact hne (Sum.inr.inj h)
          all_goals exact absurd h (by simp)
        exact ⟨iff_of_false (hno _ (hgm p hp)) (hno p hp), fun h => absurd h (hno p hp)⟩
    · rw [onRect_of_notMem _ hx]
      exact ⟨Iff.rfl, fun _ => rfl⟩
  refine ⟨δ, _, hγ₁.trans hδ, hv, by simp [hθ, hw0], fun t e => (hrects t e).1,
    fun t e => (hrects t e).2, ?_, fun t ht p hp hp0 hpe => ?_⟩
  · filter_upwards [hgerm, Metric.ball_mem_nhds (0 : ℝ) (by linarith : 0 < ρ₁ / 4),
      hσ.continuous.continuousAt.preimage_mem_nhds (show Metric.closedBall c₀ (ρ / 2) ∈ 𝓝 (c₀ + σ 0)
        by simpa [σ] using Metric.closedBall_mem_nhds c₀ (by linarith : 0 < ρ / 2))] with t ht ht'
             ht''
    obtain ⟨hm, he⟩ := hnear t (by simpa using ht')
    obtain ⟨hp, hpe⟩ := hkmem _ (hrU _ hm).1
    have hj : j (c₀ + σ t) = f t := he ▸ hinj.leftInvOn_invFunOn hm
    rw [hδt, show γ₁ t = γ (θ (w t)) from rfl, ht, ← hpe, onRect_pieceAt _ hp]
    congr 1
    ext i
    fin_cases i
    · simpa [σ, g] using he
    · have hB : B (c₀ + σ t) = 1 := hone _ (by simpa [Real.dist_eq] using ht'')
      show g (k (f t)) 1 = _
      simp only [g, ν, Matrix.cons_val_one, Matrix.cons_val_fin_one, he, hB, hj]
      simp [σ]
  · have hx : γ₁ t ∈ Γ.middleRect e₀ :=
      ((hrects t e₀).1).1 (hpe ▸ mem_image_of_mem _ hp)
    obtain ⟨q, hq, hqe⟩ := hx
    rw [hδt, ← hqe, onRect_pieceAt _ hq] at hpe
    have hgp : g q = p := by rw [← middleChart_pieceAt (hgm q hq), hpe, middleChart_pieceAt hp]
    have hq0 : q 0 = c₀ := by rw [← hgp] at hp0; simpa [g] using hp0
    have hB : B c₀ = 1 := hone _ (by simp; linarith)
    have hj : j c₀ = 0 := by
      have := hinj.leftInvOn_invFunOn hU0
      simpa [hk0] using this
    have hp1 : p 1 = μ * q 1 + (a₀ - μ * x₁) := by
      rw [← hgp]; simp [g, ν, hq0, hB, hj, hk0, a₀]
    have hqle : q 1 ≤ x₁ := htop q hq hq0 (hqe ▸ ⟨_, rfl⟩)
    have hne : q 1 ≠ x₁ := by
      intro h
      have hq' : q = !₂[c₀, x₁] := by ext i; fin_cases i <;> simp [hq0, h]
      obtain ⟨n, hn⟩ := γ₁.injective_mod 0 t (by
        show γ (θ (w 0)) = _
        rw [← hqe, hq', hw0, ← hτ]
        simp [hθ])
      obtain ⟨h1, h2⟩ := ht
      rw [hn, zero_add] at h1 h2
      norm_cast at h1 h2
      omega
    rw [hp1]
    nlinarith [lt_of_le_of_ne hqle hne]

end GraphModel

end Canon.Skein

end
