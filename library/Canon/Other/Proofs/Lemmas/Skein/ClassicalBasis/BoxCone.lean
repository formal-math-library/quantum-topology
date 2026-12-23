import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxBasic
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.RegionTopology

/-!
# Curves close to an arc at one of its ends

In the box at an end of an arc, a curve with the same end whose points and velocities are close to
those of the arc runs into the open region from the vertex, as does every path that leaves the
vertex inside the wedge.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

namespace GraphRegion

/-- A path that starts at the vertex of a closed region with a direction inside the wedge, shifted
upwards by a small multiple of a function that vanishes at the start, runs into the band. -/
lemma eventually_add_mem_bandRegion (R : GraphRegion S) (hclosed : R.lo R.a = R.hi R.a)
    {γ : ℝ → S.carrier} {β : Bool} (hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (paramDomain true))
    (hvert : γ (endParam β) = R.vertex)
    (hw : 0 < R.coords.differential R.vertex (endVelocity S γ β) 0)
    (hslope : R.coords.differential R.vertex (endVelocity S γ β) 1 /
        R.coords.differential R.vertex (endVelocity S γ β) 0 ∈
        Ioo (derivWithin R.lo (Icc R.a R.b) R.a) (derivWithin R.hi (Icc R.a R.b) R.a))
    {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivWithinAt f f' (Icc 0 1) (endParam β))
    (hf0 : f (endParam β) = 0) :
    ∀ᶠ p in 𝓝[univ ×ˢ (Icc 0 1 \ {endParam β})] ((0 : ℝ), endParam β),
      γ p.2 ∈ R.coords.source ∧ R.coords (γ p.2) + (p.1 * f p.2) • planePoint 0 1 ∈
        bandRegion R.a R.b R.lo R.hi := by
  set e₀ := endParam β
  set w := R.coords.differential R.vertex (endVelocity S γ β)
  set s : ℝ := bif β then -1 else 1
  obtain ⟨ρ, hρ, δ, hδ, hwedge⟩ := R.exists_wedge hclosed hw hslope
  have hlo : planePoint R.a (R.lo R.a) ∈ R.coords.target :=
    R.mem_target _ (left_mem_Icc.2 R.lt.le) _ ⟨le_rfl, hclosed.le⟩
  have hsrc : γ e₀ ∈ R.coords.source := hvert ▸ R.coords.map_target hlo
  have hP0 : R.coords (γ e₀) = planePoint R.a (R.lo R.a) := by
    rw [hvert]; exact R.coords.right_inv hlo
  have he₀ : e₀ ∈ paramDomain true := endParam_mem_paramDomain β
  have hd := hasDerivWithinAt_iff_tendsto_slope.1
    (PlaneCoords.hasDerivWithinAt_comp (κ := R.coords) hsm he₀ hsrc)
  have hw' : w = s • R.coords.differential (γ e₀) (curveVelocityWithin S true γ e₀) := by
    rw [← map_smul, hvert]; rfl
  set l := 𝓝[univ ×ˢ (Icc 0 1 \ {e₀})] ((0 : ℝ), e₀)
  have hsnd : Tendsto Prod.snd l (𝓝[Icc 0 1 \ {e₀}] e₀) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin fun p hp => hp.2
  have hlim : Tendsto (fun p : ℝ × ℝ => s • (slope (R.coords ∘ γ) e₀ p.2 +
      (p.1 * slope f e₀ p.2) • planePoint 0 1)) l (𝓝 w) := by
    have h1 : Tendsto (fun p : ℝ × ℝ => p.1 * slope f e₀ p.2) l (𝓝 (0 * f')) :=
      (continuous_fst.continuousWithinAt.tendsto).mul
        ((hasDerivWithinAt_iff_tendsto_slope.1 hf).comp hsnd)
    have := ((hd.comp hsnd).add (h1.smul_const (planePoint 0 1))).const_smul s
    rw [zero_mul, zero_smul, add_zero, ← hw'] at this
    exact this
  filter_upwards [hlim.eventually_mem (ball_mem_nhds w hρ),
    hsnd.eventually (((hsm.continuousOn e₀ he₀).mono (sdiff_subset (t := {e₀}))).eventually_mem
      (R.coords.open_source.mem_nhds hsrc)),
    hsnd.eventually self_mem_nhdsWithin,
    hsnd.eventually (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds e₀ hδ))] with p ht hts htd htδ
  refine ⟨hts, ?_⟩
  obtain ⟨⟨h0, h1⟩, hne⟩ := htd
  have hne' : p.2 - e₀ ≠ 0 := sub_ne_zero.2 hne
  have hτ : 0 < |p.2 - e₀| := abs_pos.2 hne'
  have hts' : s * (p.2 - e₀) = |p.2 - e₀| := by
    simp only [s, e₀]
    cases β <;> simp [endParam, abs_of_nonneg h0, abs_of_nonpos (show p.2 - 1 ≤ 0 by linarith)]
  rw [Real.dist_eq] at htδ
  have := (hwedge _ ht).2 |p.2 - e₀| ⟨hτ, htδ.le⟩
  have hs2 : s * s = 1 := by
    rcases Bool.eq_false_or_eq_true β with h | h <;> simp [s, h]
  rw [slope_def_field, hf0, sub_zero, slope_def_module, smul_add, smul_add, smul_smul, smul_smul,
    smul_smul, smul_smul, ← hts', Function.comp_apply, Function.comp_apply] at this
  rw [show s * (p.2 - e₀) * s * (p.2 - e₀)⁻¹ = 1 by
      rw [show s * (p.2 - e₀) * s = s * s * (p.2 - e₀) by ring, hs2, one_mul, mul_inv_cancel₀ hne'],
    show s * (p.2 - e₀) * s * (p.1 * (f p.2 / (p.2 - e₀))) = p.1 * f p.2 by
      rw [show s * (p.2 - e₀) * s = s * s * (p.2 - e₀) by ring, hs2, one_mul]; field_simp,
    one_smul, hP0, ← add_assoc, add_sub_cancel] at this
  exact this

/-- A path that starts at the vertex of a closed region with a direction inside the wedge runs
into the region. -/
lemma eventually_mem_carrier_of_endVelocity (R : GraphRegion S) (hclosed : R.lo R.a = R.hi R.a)
    {γ : ℝ → S.carrier} {β : Bool} (hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (paramDomain true))
    (hvert : γ (endParam β) = R.vertex)
    (hw : 0 < R.coords.differential R.vertex (endVelocity S γ β) 0)
    (hslope : R.coords.differential R.vertex (endVelocity S γ β) 1 /
        R.coords.differential R.vertex (endVelocity S γ β) 0 ∈
        Ioo (derivWithin R.lo (Icc R.a R.b) R.a) (derivWithin R.hi (Icc R.a R.b) R.a)) :
    ∀ᶠ t in 𝓝[Icc 0 1 \ {endParam β}] endParam β, γ t ∈ R.carrier := by
  have hc : ContinuousWithinAt (fun t : ℝ => ((0 : ℝ), t)) (Icc 0 1 \ {endParam β}) (endParam β) :=
    (by fun_prop : Continuous fun t : ℝ => ((0 : ℝ), t)).continuousWithinAt
  have hm : MapsTo (fun t : ℝ => ((0 : ℝ), t)) (Icc 0 1 \ {endParam β})
      (univ ×ˢ (Icc 0 1 \ {endParam β})) := fun t ht => ⟨trivial, ht⟩
  filter_upwards [(hc.tendsto_nhdsWithin hm).eventually
    (R.eventually_add_mem_bandRegion hclosed hsm hvert hw hslope
      (hasDerivWithinAt_const (endParam β) _ 0) rfl)] with t ht
  rw [carrier_eq]
  exact ⟨ht.1, by simpa using ht.2⟩

end GraphRegion

namespace CurveDiagram

variable {A B : CurveDiagram S}

/-- The points and velocities of the curve of a box differ by at most `η` from those of the
diagram. -/
def Box.IsCloseOn (X : Box A B) (η : ℝ) (c : Fin B.numCurves → ℝ → S.carrier) : Prop :=
  ∀ t ∈ X.domain, c X.curve t ∈ X.region.coords.source ∧
    ‖X.point c t - X.point B.curve t‖ ≤ η ∧ ‖X.velocity c t - X.velocity B.curve t‖ ≤ η

lemma BoxSystem.IsClose.isCloseOn {W : BoxSystem A B} {η : ℝ}
    {c : Fin B.numCurves → ℝ → S.carrier} (h : W.IsClose η c) (x : B.ends ⊕ Fin W.numInner) :
    (W.box x).IsCloseOn η c :=
  h.2 x

lemma Box.IsCloseOn.mono {X : Box A B} {η η' : ℝ} {c : Fin B.numCurves → ℝ → S.carrier}
    (h : X.IsCloseOn η c) (hη : η ≤ η') : X.IsCloseOn η' c :=
  fun t ht => ⟨(h t ht).1, (h t ht).2.1.trans hη, (h t ht).2.2.trans hη⟩

namespace Box.IsAtEnd

variable {X : Box A B} {e : Fin B.numCurves × Bool} (hX : X.IsAtEnd e) (he : B.isArc e.1 = true)

include hX he

lemma end_mem_domain : endParam e.2 ∈ X.domain :=
  ⟨Ioo_subset_Icc_self hX.end_mem, by rw [hX.curve_eq, he]; exact endParam_mem_paramDomain _⟩

lemma uniqueDiffOn : UniqueDiffOn ℝ X.domain := by
  obtain ⟨h1, h2⟩ := hX.end_mem
  obtain ⟨t, ht, ht'⟩ : ∃ t ∈ Ioo X.left X.right, t ∈ Ioo (0 : ℝ) 1 := by
    cases hb : e.2
    · rw [hb] at h1 h2
      simp only [endParam, Bool.cond_false] at h1 h2
      exact ⟨min X.right 1 / 2, ⟨by linarith [show (0 : ℝ) < min X.right 1 from lt_min h2 one_pos],
        by linarith [min_le_left X.right 1, lt_min h2 one_pos]⟩,
        by linarith [lt_min h2 one_pos], by linarith [min_le_right X.right 1, lt_min h2 one_pos]⟩
    · rw [hb] at h1 h2
      simp only [endParam, Bool.cond_true] at h1 h2
      exact ⟨(1 + max X.left 0) / 2, ⟨by linarith [le_max_left X.left 0, max_lt h1 zero_lt_one],
        by linarith [max_lt h1 zero_lt_one]⟩, by linarith [le_max_right X.left 0],
        by linarith [max_lt h1 zero_lt_one]⟩
  exact X.uniqueDiffOn_domain ht (by rw [hX.curve_eq, he]; exact ht')

/-- A close curve with the same end leaves the vertex inside the wedge and enters the region. -/
lemma exists_cone : ∃ η > 0, ∃ δ > 0, ∀ c, B.IsShapedCurves c →
    c e.1 (endParam e.2) = B.curve e.1 (endParam e.2) → X.IsCloseOn η c →
    (0 < X.region.coords.differential X.region.vertex (endVelocity S (c e.1) e.2) 0 ∧
      X.region.coords.differential X.region.vertex (endVelocity S (c e.1) e.2) 1 /
        X.region.coords.differential X.region.vertex (endVelocity S (c e.1) e.2) 0 ∈
        Ioo (derivWithin X.region.lo (Icc X.region.a X.region.b) X.region.a)
          (derivWithin X.region.hi (Icc X.region.a X.region.b) X.region.a)) ∧
    ∀ t ∈ X.domain, t ≠ endParam e.2 → |t - endParam e.2| ≤ δ →
      X.point c t ∈ bandRegion X.region.a X.region.b X.region.lo X.region.hi := by
  set R := X.region
  set e₀ := endParam e.2
  set s : ℝ := bif e.2 then -1 else 1
  set w₀ := R.coords.differential R.vertex (endVelocity S (B.curve e.1) e.2)
  have hs2 : s * s = 1 := by
    rcases Bool.eq_false_or_eq_true e.2 with h | h <;> simp [s, h]
  have hvel : ∀ c : Fin B.numCurves → ℝ → S.carrier, c e.1 e₀ = B.curve e.1 e₀ →
      X.velocity c e₀ = s • R.coords.differential R.vertex (endVelocity S (c e.1) e.2) := by
    intro c hce
    have e1 : endVelocity S (c e.1) e.2 =
        s • curveVelocityWithin S true (c e.1) e₀ := rfl
    simp only [Box.velocity, hX.curve_eq, he, e₀]
    rw [e1, map_smul, smul_smul, ← hX.vertex_eq, hce, hs2, one_smul]
  have hV : X.velocity B.curve e₀ = s • w₀ := hvel _ rfl
  obtain ⟨ρ, hρ, δ₀, hδ₀, hwedge⟩ := R.exists_wedge hX.closes hX.increasing hX.slope_mem
  -- velocities near the end
  have hvc := X.continuousOn_velocity B.isShapedCurves (hX.uniqueDiffOn he) X.source
    e₀ (hX.end_mem_domain he)
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.continuousWithinAt_iff.1 hvc (ρ / 3) (by linarith)
  refine ⟨ρ / 3, by linarith, min (δ₁ / 2) δ₀, by positivity, fun c hc' hce hclose => ⟨?_, ?_⟩⟩
  · refine (hwedge _ ?_).1
    have h1 := (hclose e₀ (hX.end_mem_domain he)).2.2
    rw [hvel c hce, hV, ← smul_sub, norm_smul, Real.norm_eq_abs,
      show |s| = 1 by rcases Bool.eq_false_or_eq_true e.2 with h | h <;> simp [s, h], one_mul] at h1
    rw [mem_ball, dist_eq_norm]
    linarith
  intro t ht hne htδ
  set τ := |t - e₀|
  have hτ : 0 < τ := abs_pos.2 (sub_ne_zero.2 hne)
  have hts : t - e₀ = s * τ := by
    obtain ⟨h0, h1⟩ : t ∈ Icc (0 : ℝ) 1 := by simpa [hX.curve_eq, he, paramDomain] using ht.2
    simp only [s, τ, e₀]
    cases e.2 <;> simp [endParam, abs_of_nonneg h0, abs_of_nonpos (show t - 1 ≤ 0 by linarith)]
  have hP : X.point c e₀ = planePoint R.a (R.lo R.a) := by
    rw [Box.point, hX.curve_eq, hce, hX.vertex_eq, hX.apply_vertex]
  -- the chord from the end is close to `τ • w₀`
  set w := τ⁻¹ • (X.point c t - X.point c e₀)
  have hw_mem : w ∈ ball w₀ ρ := by
    have hseg : uIcc e₀ t ⊆ X.domain :=
      X.convex_domain.ordConnected.uIcc_subset (hX.end_mem_domain he) ht
    have hb : ∀ z ∈ uIcc e₀ t, ‖X.velocity c z - s • w₀‖ ≤ 2 * ρ / 3 := fun z hz => by
      have h1 := (hclose z (hseg hz)).2.2
      have h2 : ‖X.velocity B.curve z - X.velocity B.curve e₀‖ ≤ ρ / 3 := by
        refine le_of_lt ?_
        rw [← dist_eq_norm]
        refine hsub₁ (hseg hz) ?_
        rw [Real.dist_eq]
        have := abs_sub_left_of_mem_uIcc hz
        linarith [min_le_left (δ₁ / 2) δ₀]
      rw [← hV]
      calc ‖X.velocity c z - X.velocity B.curve e₀‖
          ≤ ‖X.velocity c z - X.velocity B.curve z‖ +
            ‖X.velocity B.curve z - X.velocity B.curve e₀‖ := norm_sub_le_norm_sub_add_norm_sub ..
        _ ≤ _ := by linarith
    have hmvt := (convex_uIcc e₀ t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => X.point c z - z • (s • w₀)) (f' := fun z => X.velocity c z - s • w₀)
      (fun z hz => ((X.hasDerivWithinAt_point hc' (hseg hz) (hclose z (hseg hz)).1).mono hseg).sub
        (((hasDerivWithinAt_id z _).smul_const (s • w₀)).congr_deriv (one_smul ℝ _)))
      hb left_mem_uIcc right_mem_uIcc
    rw [Real.norm_eq_abs] at hmvt
    have e1 : X.point c t - t • (s • w₀) - (X.point c e₀ - e₀ • (s • w₀)) = τ • (w - w₀) := by
      have : (t - e₀) • (s • w₀) = τ • w₀ := by
        rw [hts, smul_smul, mul_right_comm, hs2, one_mul]
      rw [smul_sub τ w w₀, smul_inv_smul₀ hτ.ne', ← this, sub_smul]
      abel
    rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos hτ] at hmvt
    rw [mem_ball, dist_eq_norm]
    have : ‖w - w₀‖ ≤ 2 * ρ / 3 := le_of_mul_le_mul_left (by linarith [hmvt]) hτ
    linarith
  have := (hwedge w hw_mem).2 τ ⟨hτ, htδ.trans (min_le_right _ _)⟩
  rwa [smul_inv_smul₀ hτ.ne', ← hP, add_sub_cancel] at this

end Box.IsAtEnd

end CurveDiagram

end Canon.MarkedSurface

end
