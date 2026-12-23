import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.EdgeColumn

/-!
# The front of a column near the edge

A column over a half plane chart of the model triangle is cut by a plane in which the height falls
along the edge. Near the edge the front projection of this plane to the slab, by the first
coordinate and the level, is an embedding. Where a direction is level the front and the depth
change with the same sign at the bottom and with opposite signs at the top.

## Main results

* `Canon.QuantumTrace.exists_frontBox`: the front near the edge.
* `Canon.QuantumTrace.eventually_edgeLevel_lt`, `exists_pos_le_edgeLevel`: small levels are
  those near the edge.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology Manifold

namespace Canon.QuantumTrace

open Skein StripModel

private abbrev P := EuclideanSpace ℝ (Fin 2)

/-- The first slab coordinate on the plane of height slope `-k` in a column. -/
def columnFront (ψ : EuclideanHalfSpace 2 → (surface false).punctured) (c r k : ℝ) (v : P) : ℝ :=
  (c - r * k * v 1 + slabShift (edgeCoord ψ v)) / 2

/-- The points of the half plane with first coordinate at most `ε` and second at most `1` in
size. -/
def edgeStrip (ε : ℝ) : Set P := {v | v 0 ∈ Icc (0 : ℝ) ε ∧ |v 1| ≤ 1}

/-- A strip at the edge is in the half plane. -/
lemma edgeStrip_subset (ε : ℝ) : edgeStrip ε ⊆ halfPlane := fun _ hv => hv.1.1

/-- A strip at the edge is convex. -/
lemma convex_edgeStrip (ε : ℝ) : Convex ℝ (edgeStrip ε) := by
  have e : edgeStrip ε = (fun v : P => v 0) ⁻¹' Icc 0 ε ∩ (fun v : P => v 1) ⁻¹' Icc (-1) 1 := by
    ext v
    simp [edgeStrip, abs_le]
  rw [e]
  exact ((convex_Icc 0 ε).is_linear_preimage (EuclideanSpace.proj 0).isLinear).inter
    ((convex_Icc (-1 : ℝ) 1).is_linear_preimage (EuclideanSpace.proj 1).isLinear)

/-- What holds near every point of the edge segment holds on a strip. -/
lemma exists_edgeStrip {Q : P → Prop}
    (h : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ᶠ v in 𝓝[halfPlane] Canon.planePoint 0 y, Q v) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v ∈ edgeStrip ε, Q v := by
  have key : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ y ∈ Icc (-1 : ℝ) 1, 0 ≤ x → Q (Canon.planePoint x y) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun y hy => ?_
    have hc : Tendsto (fun z : ℝ × ℝ => Canon.planePoint z.1 z.2) (𝓝 (0, y))
        (𝓝 (Canon.planePoint 0 y)) :=
      (continuous_planePoint continuous_fst continuous_snd).tendsto _
    filter_upwards [hc.eventually (eventually_nhdsWithin_iff.1 (h y hy))] with z hz h0
    exact hz (show 0 ≤ Canon.planePoint z.1 z.2 0 by simpa using h0)
  obtain ⟨ρ, hρ, hsub⟩ := Metric.eventually_nhds_iff.1 key
  filter_upwards [Ioo_mem_nhdsGT hρ] with ε hε v hv
  have := hsub (y := v 0) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hv.1.1]; linarith [hv.1.2,
    hε.2]) (v 1) (abs_le.1 hv.2) hv.1.1
  rwa [show Canon.planePoint (v 0) (v 1) = v from plane_ext (by simp) (by simp)] at this

/-- Two functions with nearly diagonal differentials on a convex set separate its points. -/
lemma eq_of_diagonal {S : Set P} (hS : Convex ℝ S) {f g : P → ℝ} {f' g' : P → P →L[ℝ] ℝ}
    (hf : ∀ v ∈ S, HasFDerivWithinAt f (f' v) S v) (hg : ∀ v ∈ S, HasFDerivWithinAt g (g' v) S v)
    {a b : ℝ} (ha : ∀ v ∈ S, a < f' v (Canon.planePoint 1 0) ∧ |f' v (Canon.planePoint 0 1)| < a)
    (hb : ∀ v ∈ S, g' v (Canon.planePoint 0 1) < -b ∧ |g' v (Canon.planePoint 1 0)| < b)
    {v w : P} (hv : v ∈ S) (hw : w ∈ S) (hfv : f v = f w) (hgv : g v = g w) : v = w := by
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, v + s • (w - v) ∈ S := fun s hs =>
    hS.add_smul_sub_mem hv hw hs
  have hmvt : ∀ {h : P → ℝ} {h' : P → P →L[ℝ] ℝ}, (∀ v ∈ S, HasFDerivWithinAt h (h' v) S v) →
      h v = h w → ∃ u ∈ S, h' u (w - v) = 0 := fun {h h'} hd he => by
    have hder : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => h (v + s • (w - v)))
        (h' (v + s • (w - v)) (w - v)) (Icc 0 1) s := fun s hs => by
      refine (hd _ (hseg s hs)).comp_hasDerivWithinAt s ?_ hseg
      simpa using (((hasDerivAt_id s).smul_const (w - v)).const_add v).hasDerivWithinAt
    obtain ⟨s, hs, hs0⟩ := exists_hasDerivAt_eq_slope (fun s => h (v + s • (w - v))) _ zero_lt_one
      (fun s hs => (hder s hs).continuousWithinAt)
      fun s hs => (hder s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    refine ⟨_, hseg s (Ioo_subset_Icc_self hs), ?_⟩
    simpa [he] using hs0
  have hdec : w - v = (w - v) 0 • Canon.planePoint 1 0 + (w - v) 1 • Canon.planePoint 0 1 :=
    plane_ext (by simp) (by simp)
  obtain ⟨u, hu, hfu⟩ := hmvt hf hfv
  obtain ⟨u', hu', hgu⟩ := hmvt hg hgv
  rw [hdec, map_add, map_smul, map_smul] at hfu hgu
  simp only [smul_eq_mul] at hfu hgu
  obtain ⟨ha0, ha1⟩ := ha u hu
  obtain ⟨hb1, hb0⟩ := hb u' hu'
  set x := (w - v) 0
  set y := (w - v) 1
  have e1 : |x| * f' u (Canon.planePoint 1 0) = |y| * |f' u (Canon.planePoint 0 1)| := by
    rw [← abs_of_pos ((abs_nonneg _).trans_lt (ha1.trans ha0)), ← abs_mul, ← abs_mul,
      show x * f' u (Canon.planePoint 1 0) = -(y * f' u (Canon.planePoint 0 1)) by linarith,
      abs_neg]
  have e2 : |y| * (-g' u' (Canon.planePoint 0 1)) = |x| * |g' u' (Canon.planePoint 1 0)| := by
    rw [← abs_of_pos (show 0 < -g' u' (Canon.planePoint 0 1) from
      by linarith [abs_nonneg (g' u' (Canon.planePoint 1 0))]), ← abs_mul, ← abs_mul]
    exact congrArg abs (by linarith)
  have hxy : |x| = 0 ∧ |y| = 0 := by
    have hx : |x| ≤ |y| := le_of_mul_le_mul_right (a := a)
      ((mul_le_mul_of_nonneg_left ha0.le (abs_nonneg x)).trans
        (e1.trans_le (mul_le_mul_of_nonneg_left ha1.le (abs_nonneg y))))
      ((abs_nonneg _).trans_lt ha1)
    have hy : |y| ≤ |x| := le_of_mul_le_mul_right (a := b)
      ((mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg y)).trans
        (e2.trans_le (mul_le_mul_of_nonneg_left hb0.le (abs_nonneg x))))
      ((abs_nonneg _).trans_lt hb0)
    have hxy' := le_antisymm hx hy
    rw [hxy'] at e1
    have : |y| = 0 := by nlinarith [abs_nonneg y, ha0, ha1]
    exact ⟨hxy'.trans this, this⟩
  obtain ⟨hx0, hy0⟩ := hxy
  simp only [abs_eq_zero, x, y, PiLp.sub_apply, sub_eq_zero] at hx0 hy0
  exact plane_ext hx0.symm hy0.symm

variable {ψ : EuclideanHalfSpace 2 → (surface false).punctured}
  (hψ : IsPositiveHalfPlaneChart (surface false).puncturedOrientation ψ)
include hψ

/-- The level over a half plane chart is smooth. -/
lemma contDiffOn_edgeLevel (top : Bool) :
    ContDiffOn ℝ ∞ (edgeLevel top ∘ edgeCoord ψ) halfPlane := by
  have h := (contDiffOn_edgeCoord hψ).fst
  cases top
  exacts [h, contDiffOn_const.sub h]

/-- The shift of heights over a half plane chart is smooth. -/
lemma contDiffOn_slabShift_edgeCoord :
    ContDiffOn ℝ ∞ (slabShift ∘ edgeCoord ψ) halfPlane := fun v hv =>
  (contDiffAt_slabShift (edgeCoord_mem v).2).comp_contDiffWithinAt v (contDiffOn_edgeCoord hψ v hv)

/-- The front on a plane in a column is smooth. -/
lemma contDiffOn_columnFront (c r k : ℝ) : ContDiffOn ℝ ∞ (columnFront ψ c r k) halfPlane :=
  (((contDiff_const.sub (contDiff_const.mul (EuclideanSpace.proj (1 : Fin 2)).contDiff)
    ).contDiffOn).add (contDiffOn_slabShift_edgeCoord hψ)).div_const 2

variable {top : Bool} (h0 : edgeLevel top (edgeCoord ψ 0) = 0)
include h0

/-- On the edge the front falls along the edge and is stationary inwards. -/
lemma columnFront_fderivWithin {v : P} (hv : v 0 = 0) (c r k : ℝ) (e : P) :
    fderivWithin ℝ (columnFront ψ c r k) halfPlane v e = -(r * k * e 1) / 2 := by
  have hmem : v ∈ halfPlane := hv.ge
  have hface : (edgeCoord ψ v).1 = 0 ∨ (edgeCoord ψ v).1 = 1 := by
    have h := edgeLevel_edgeCoord_zero hψ h0 hv
    cases top <;> simp [edgeLevel] at h
    · exact .inl h
    · exact .inr (by linarith)
  have h1 : HasFDerivWithinAt (slabShift ∘ edgeCoord ψ) (0 : P →L[ℝ] ℝ) halfPlane v := by
    have h := ((contDiffAt_slabShift (edgeCoord_mem (ψ := ψ) v).2).differentiableAt
      (by simp)).hasFDerivAt.comp_hasFDerivWithinAt v
      (((contDiffOn_edgeCoord hψ).differentiableOn (by simp) v hmem).hasFDerivWithinAt)
    rwa [fderiv_slabShift_eq_zero (edgeCoord_mem v).2 hface, ContinuousLinearMap.zero_comp] at h
  have h2 : HasFDerivWithinAt (columnFront ψ c r k)
      ((1 / 2 : ℝ) • (-((r * k) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) +
        (0 : P →L[ℝ] ℝ))) halfPlane v := by
    refine HasFDerivWithinAt.congr
      (((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivWithinAt (s := halfPlane)
        (x := v)).const_mul (r * k)).const_sub c |>.add h1).const_mul ((1 : ℝ) / 2))
      (fun w _ => ?_) ?_ <;>
      simp [columnFront] <;> ring
  rw [h2.fderivWithin (uniqueDiffOn_halfPlane v hmem)]
  simp
  ring

/-- **The front of a column near the edge.** Near the edge the front on a falling plane embeds,
and along level directions it changes with the sign of the depth at the bottom and against it at
the top. -/
theorem exists_frontBox {c r k : ℝ} (hrk : 0 < r * k) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      InjOn (fun v => (columnFront ψ c r k v, edgeLevel top (edgeCoord ψ v))) (edgeStrip ε) ∧
      ∀ v ∈ edgeStrip ε,
        0 < fderivWithin ℝ (edgeLevel top ∘ edgeCoord ψ) halfPlane v (Canon.planePoint 1 0) ∧
        ∀ e, e ≠ 0 → fderivWithin ℝ (edgeLevel top ∘ edgeCoord ψ) halfPlane v e = 0 →
          0 < (if top then -1 else 1) * (fderivWithin ℝ (columnFront ψ c r k) halfPlane v e *
            (fderivWithin ℝ (edgeCoord ψ) halfPlane v e).2) := by
  set L := edgeLevel top ∘ edgeCoord ψ
  set F := columnFront ψ c r k
  have hLd := contDiffOn_edgeLevel hψ top
  have hFd := contDiffOn_columnFront hψ c r k
  have hcL : ∀ e, ContinuousOn (fun v => fderivWithin ℝ L halfPlane v e) halfPlane := fun e =>
    (hLd.continuousOn_fderivWithin uniqueDiffOn_halfPlane (by simp)).clm_apply continuousOn_const
  have hcF : ∀ e, ContinuousOn (fun v => fderivWithin ℝ F halfPlane v e) halfPlane := fun e =>
    (hFd.continuousOn_fderivWithin uniqueDiffOn_halfPlane (by simp)).clm_apply continuousOn_const
  obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1))
    ((hcL (Canon.planePoint 1 0)).comp (continuous_planePoint continuous_const continuous_id
      ).continuousOn fun y (_ : y ∈ Icc (-1 : ℝ) 1) =>
        show 0 ≤ Canon.planePoint 0 y 0 by simp)
  set a := fderivWithin ℝ L halfPlane (Canon.planePoint 0 y₀) (Canon.planePoint 1 0) / 2
  have ha : 0 < a := half_pos (edgeLevel_fderivWithin hψ h0 (by simp)).2
  set b := r * k / 4
  have hgood : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ᶠ v in 𝓝[halfPlane] Canon.planePoint 0 y,
      (a < fderivWithin ℝ L halfPlane v (Canon.planePoint 1 0) ∧
        |fderivWithin ℝ L halfPlane v (Canon.planePoint 0 1)| < a) ∧
      fderivWithin ℝ F halfPlane v (Canon.planePoint 0 1) < -b ∧
        |fderivWithin ℝ F halfPlane v (Canon.planePoint 1 0)| < b := fun y hy => by
    have hm : Canon.planePoint 0 y ∈ halfPlane := show 0 ≤ Canon.planePoint 0 y 0 by simp
    have hy2 : 2 * a ≤ fderivWithin ℝ L halfPlane (Canon.planePoint 0 y) (Canon.planePoint 1 0) :=
      by simpa [a, mul_div_cancel₀] using hmin hy
    refine ((((hcL _) _ hm).eventually_const_lt (by linarith)).and
      ((((hcL _) _ hm).abs).eventually_lt_const ?_)).and
        ((((hcF _) _ hm).eventually_lt_const ?_).and
          ((((hcF _) _ hm).abs).eventually_lt_const ?_))
    · change |fderivWithin ℝ L halfPlane (Canon.planePoint 0 y) _| < a
      rw [(edgeLevel_fderivWithin hψ h0 (by simp)).1, abs_zero]
      exact ha
    all_goals simp only [F]; rw [columnFront_fderivWithin hψ h0 (by simp)]
    · simp [b]; linarith
    · simp [b, hrk]
  filter_upwards [exists_edgeStrip hgood] with ε hε
  refine ⟨fun v hv w hw he => ?_, fun v hv => ⟨ha.trans (hε v hv).1.1, fun e he hLe => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    exact eq_of_diagonal (convex_edgeStrip ε)
      (fun u hu => (hLd.differentiableOn (by simp) u (edgeStrip_subset ε hu)).hasFDerivWithinAt.mono
        (edgeStrip_subset ε))
      (fun u hu => (hFd.differentiableOn (by simp) u (edgeStrip_subset ε hu)).hasFDerivWithinAt.mono
        (edgeStrip_subset ε))
      (fun u hu => (hε u hu).1) (fun u hu => (hε u hu).2) hv hw h2 h1
  obtain ⟨⟨hl0, hl1⟩, hf1, hf0⟩ := hε v hv
  have hmem := edgeStrip_subset ε hv
  have hdec : e = e 0 • Canon.planePoint 1 0 + e 1 • Canon.planePoint 0 1 :=
    plane_ext (by simp) (by simp)
  have hd := ((contDiffOn_edgeCoord hψ).differentiableOn (by simp) v hmem).hasFDerivWithinAt
  have hdet := edgeCoord_det_neg hψ hmem
  set D := fderivWithin ℝ (edgeCoord ψ) halfPlane v
  have hL : ∀ u, fderivWithin ℝ L halfPlane v u = (if top then -1 else 1) * (D u).1 := fun u => by
    cases top
    · rw [show L = fun w => (edgeCoord ψ w).1 from rfl,
        hd.fst.fderivWithin (uniqueDiffOn_halfPlane v hmem)]
      simp
    · rw [show L = fun w => 1 - (edgeCoord ψ w).1 from rfl,
        (hd.fst.const_sub 1).fderivWithin (uniqueDiffOn_halfPlane v hmem)]
      simp
  set σ : ℝ := if top then -1 else 1
  have hσ : σ * σ = 1 := by cases top <;> simp [σ]
  set g₀ := fderivWithin ℝ F halfPlane v (Canon.planePoint 1 0)
  set g₁ := fderivWithin ℝ F halfPlane v (Canon.planePoint 0 1)
  have hF : fderivWithin ℝ F halfPlane v e = e 0 * g₀ + e 1 * g₁ := by
    conv_lhs => rw [hdec, map_add, map_smul, map_smul]
    simp [g₀, g₁]
  have hY : (D e).2 =
      e 0 * (D (Canon.planePoint 1 0)).2 + e 1 * (D (Canon.planePoint 0 1)).2 := by
    conv_lhs => rw [hdec, map_add, map_smul, map_smul]
    simp
  rw [hdec, map_add, map_smul, map_smul] at hLe
  simp only [hL, smul_eq_mul] at hLe hl0 hl1
  rw [hF, hY]
  set l₀ := σ * (D (Canon.planePoint 1 0)).1 with hl₀
  set l₁ := σ * (D (Canon.planePoint 0 1)).1 with hl₁
  have hl0' : 0 < l₀ := ha.trans hl0
  have he1 : e 1 ≠ 0 := fun h => he (plane_ext
    (by simpa [h, hl0'.ne'] using hLe) (by simpa using h))
  have hneg : g₁ * l₀ - g₀ * l₁ < 0 := by
    have h1 : |g₀ * l₁| < -(g₁ * l₀) := by
      rw [abs_mul, ← neg_mul]
      exact mul_lt_mul'' (by linarith) (hl1.trans hl0) (abs_nonneg _) (abs_nonneg _)
    linarith [neg_le_abs (g₀ * l₁)]
  set R := σ * ((e 0 * g₀ + e 1 * g₁) *
    (e 0 * (D (Canon.planePoint 1 0)).2 + e 1 * (D (Canon.planePoint 0 1)).2)) with hR
  by_contra hcon
  have key : l₀ * l₀ * R = e 1 * e 1 * ((g₁ * l₀ - g₀ * l₁) *
      ((D (Canon.planePoint 1 0)).1 * (D (Canon.planePoint 0 1)).2 -
        (D (Canon.planePoint 1 0)).2 * (D (Canon.planePoint 0 1)).1)) := by
    have e0 : e 0 * l₀ = -(e 1 * l₁) := by linarith
    calc l₀ * l₀ * R = σ * ((e 0 * l₀ * g₀ + e 1 * g₁ * l₀) *
          (e 0 * l₀ * (D (Canon.planePoint 1 0)).2 +
            e 1 * l₀ * (D (Canon.planePoint 0 1)).2)) := by rw [hR]; ring
      _ = _ := by
        rw [e0, hl₀, hl₁]
        linear_combination (e 1 * e 1 * (g₁ * (σ * (D (Canon.planePoint 1 0)).1) -
          g₀ * (σ * (D (Canon.planePoint 0 1)).1)) *
          ((D (Canon.planePoint 1 0)).1 * (D (Canon.planePoint 0 1)).2 -
            (D (Canon.planePoint 1 0)).2 * (D (Canon.planePoint 0 1)).1)) * hσ
  nlinarith [mul_pos (mul_self_pos.2 he1) (mul_pos_of_neg_of_neg hneg hdet),
    mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg l₀) (not_lt.1 hcon)]

/-- Near the edge the level is small. -/
theorem eventually_edgeLevel_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v ∈ edgeStrip ε, edgeLevel top (edgeCoord ψ v) < δ :=
  exists_edgeStrip fun y _ => by
    have hm : Canon.planePoint 0 y ∈ halfPlane := show 0 ≤ Canon.planePoint 0 y 0 by simp
    refine ((contDiffOn_edgeLevel hψ top).continuousOn _ hm).eventually_lt_const ?_
    rw [comp_apply, edgeLevel_edgeCoord_zero hψ h0 (by simp)]
    exact hδ

omit h0 in
/-- Away from the edge the level is bounded below. -/
theorem exists_pos_le_edgeLevel {ε : ℝ} (hε : 0 < ε) :
    ∃ μ > (0 : ℝ), ∀ v : P, ε ≤ v 0 → v 0 ≤ 1 → |v 1| ≤ 1 → μ ≤ edgeLevel top (edgeCoord ψ v) := by
  set f : ℝ × ℝ → ℝ := fun z => edgeLevel top (edgeCoord ψ (Canon.planePoint z.1 z.2))
  have hpos : ∀ v : P, 0 < v 0 → 0 < edgeLevel top (edgeCoord ψ v) := fun v hv => by
    obtain ⟨h1, h2⟩ := edgeCoord_fst_mem_Ioo hψ hv
    cases top <;> simp [edgeLevel] <;> linarith
  by_cases hε1 : ε ≤ 1
  swap
  · exact ⟨1, one_pos, fun v h1 h2 _ => absurd (h1.trans h2) hε1⟩
  obtain ⟨z, hz, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (s := Icc ε 1 ×ˢ Icc (-1 : ℝ) 1) ⟨(ε, 0), ⟨le_rfl, hε1⟩, by norm_num⟩
    (show ContinuousOn f _ from (contDiffOn_edgeLevel hψ top).continuousOn.comp
      (continuous_planePoint continuous_fst continuous_snd).continuousOn fun w hw =>
        show 0 ≤ Canon.planePoint w.1 w.2 0 by simpa using hε.le.trans hw.1.1)
  refine ⟨f z, hpos _ (by simpa using hε.trans_le hz.1.1), fun v h1 h2 h3 => ?_⟩
  have := hmin (show (v 0, v 1) ∈ Icc ε 1 ×ˢ Icc (-1 : ℝ) 1 from ⟨⟨h1, h2⟩, abs_le.1 h3⟩)
  simp only [f, mem_ofPred_eq] at this
  rwa [show Canon.planePoint (v 0) (v 1) = v from plane_ext (by simp) (by simp)] at this

end Canon.QuantumTrace

end
