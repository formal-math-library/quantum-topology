import Canon.Other.Proofs.Lemmas.Skein.UprightArc.Family
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Pinning.EdgeChart

/-!
# Moving an end of a proper arc along the boundary

In a half plane chart the start of a proper arc is moved, through proper arcs, to any place on the
edge of the chart, where it leaves straight across the edge at a given small speed. Nothing moves
after a given time.

## Main results

* `Canon.Skein.IsProperArc_o.exists_startMove`
-/

noncomputable section

open Set Filter Function Complex
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The velocity of an arc run backwards. -/
lemma shadowVelocity_comp_one_sub {x : ℝ → F} (hx : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ x (Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    shadowVelocity (fun u => x (1 - u)) t = -shadowVelocity x (1 - t) := by
  have hm : MapsTo (fun u : ℝ => 1 - u) (Icc 0 1) (Icc 0 1) := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hd : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ) (fun u : ℝ => 1 - u) (Icc 0 1) t
      (-ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
      ((hasFDerivAt_id t).const_sub 1).hasFDerivWithinAt
  have hc := HasMFDerivWithinAt.comp (g := x) t
    ((hx _ (hm ht)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt hd hm
  rw [shadowVelocity, shadowVelocity]
  erw [hc.mfderivWithin
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one t ht))]
  show mfderivWithin 𝓘(ℝ) (𝓡∂ 2) x (Icc 0 1) (1 - t) (-(1 : ℝ)) = _
  exact map_neg _ _

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- An arc run backwards is proper. -/
theorem IsProperArc_o.reverse {x : ℝ → F} (hx : IsProperArc_o x) : IsProperArc_o fun u => x (1 - u) := by
  have hm : MapsTo (fun u : ℝ => 1 - u) (Icc 0 1) (Icc 0 1) := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have he : ∀ b, 1 - endTime b = endTime (!b) := fun b => by cases b <;> simp [endTime]
  refine ⟨hx.smooth.comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn hm,
    fun t ht => hx.interior _ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    fun b => (he b).symm ▸ hx.boundary _, fun t ht => ?_, fun b => ?_⟩
  · rw [shadowVelocity_comp_one_sub hx.smooth ht]
    exact neg_ne_zero.2 (hx.immersed _ (hm ht))
  · rw [shadowVelocity_comp_one_sub hx.smooth (endTime_mem b), he]
    simpa using hx.transverse (!b)

variable {o : ManifoldOrientation (𝓡∂ 2) F} {f : EuclideanHalfSpace 2 → F}

/-- The velocity of an arc in a chart. -/
lemma shadowVelocity_of_chart (hf : IsPositiveHalfPlaneChart o f) {x : ℝ → F} {ζ : ℝ → ℂ} {ζ' : ℂ}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (ζ u).im)
    (hζ : HasDerivWithinAt ζ ζ' (Icc 0 1) t)
    (hx : x =ᶠ[𝓝[Icc 0 1] t] fun u => f (edgeCoordsPoint (ζ u))) :
    shadowVelocity x t =
      differential (𝓡∂ 2) (𝓡∂ 2) f (edgeCoordsPoint (ζ t)) (edgeCoords ζ') := by
  have hc := ((hf.2.1.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt t
    (hasMFDerivWithinAt_edgeCoordsPoint ht h0 hζ)).congr_of_eventuallyEq hx
      (hx.eq_of_nhdsWithin ht)
  have e : mfderivWithin 𝓘(ℝ) (𝓡∂ 2) x (Icc 0 1) t = _ := hc.mfderivWithin
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one t ht))
  rw [shadowVelocity, e]
  exact congrArg (differential (𝓡∂ 2) (𝓡∂ 2) f (edgeCoordsPoint (ζ t))) (one_smul ℝ _)

/-- On the edge of a chart exactly the directions along it go to directions along the boundary. -/
lemma differential_edge_ne_zero (hf : IsPositiveHalfPlaneChart o f) {q : EuclideanHalfSpace 2}
    (hq : q.1 0 = 0) {w : EuclideanSpace ℝ (Fin 2)} :
    (show EuclideanSpace ℝ (Fin 2) from differential (𝓡∂ 2) (𝓡∂ 2) f q w) 0 ≠ 0 ↔ w 0 ≠ 0 := by
  have hd := hf.2.1.mdifferentiableAt (x := q) (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hb : (𝓡∂ 2).IsBoundaryPoint q := (isBoundaryPoint_halfPlane q).2 hq
  have key := mfderiv_apply_zero_of_isBoundaryPoint hd hb (hf.isBoundaryPoint hq)
  refine ⟨fun h hw => h (key w hw), fun hw h => ?_⟩
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    differential (𝓡∂ 2) (𝓡∂ 2) f q
  obtain ⟨p, hp⟩ := (hf.bijective_differential q).2 (EuclideanSpace.single 0 1)
  have hsplit : p = (p 0 / w 0) • w + (p - (p 0 / w 0) • w) := by abel
  have h2 : (L (p - (p 0 / w 0) • w)) 0 = 0 := key _ (by simp [div_mul_cancel₀ _ hw])
  have h1 : (L p) 0 = 0 := by
    rw [hsplit, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, h2]
    simp [show (L w) 0 = 0 from h]
  rw [show L p = _ from hp] at h1
  simp at h1

/-- **The start of a proper arc moves along an edge.** It ends straight across the edge at a given
place and any small speed, and nothing moves after a given time. -/
theorem IsProperArc_o.exists_startMove (hf : IsPositiveHalfPlaneChart o f) {x : ℝ → F}
    (hx : IsProperArc_o x) (h0 : x 0 ∈ range f) (v : ℝ) :
    ∃ w c₀, 0 < c₀ ∧ f (edgePoint w) = x 0 ∧ ∀ c ∈ Ioc 0 c₀, ∀ ρ > (0 : ℝ),
      ∃ (g : ℝ × ℝ → F) (d : ℝ), 0 < d ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g (univ ×ˢ Icc 0 1) ∧
        (∀ s, IsProperArc_o fun t => g (s, t)) ∧ (∀ t ∈ Icc (0 : ℝ) 1, g (0, t) = x t) ∧
        (∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ρ ≤ t → g (s, t) = x t) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, t ≤ d → g (1, t) = f (edgeCoordsPoint ⟨v, c * t⟩)) ∧
        ∀ s, g (s, 0) =
          f (edgePoint ((1 - Real.smoothTransition s) * w + Real.smoothTransition s * v)) := by
  classical
  set S := Real.smoothTransition
  have : Nonempty (EuclideanHalfSpace 2) := ⟨edgePoint 0⟩
  set Q : ℝ → EuclideanHalfSpace 2 := fun t => invFun f (x t)
  set Y : ℝ → ℝ := fun t => (Q t).1 0
  set W : ℝ → ℝ := fun t => (Q t).1 1
  set K : Set ℝ := Icc 0 1
  have h01 : (0 : ℝ) ∈ K := left_mem_Icc.2 zero_le_one
  have hQ : ∀ t ∈ K, x t ∈ range f → ContDiffWithinAt ℝ ∞ (fun u => (Q u).1) K t ∧
      x t = f (edgeCoordsPoint ⟨W t, Y t⟩) := fun t ht ht' => by
    refine ⟨?_, ?_⟩
    · obtain ⟨p, hp⟩ := ht'
      exact contMDiffWithinAt_iff_contDiffWithinAt.1 <| ((𝓡∂ 2).contMDiff.contMDiffAt
        (x := Q t)).comp_contMDiffWithinAt t
        ((hp ▸ hf.contMDiffAt_invFun p).comp_contMDiffWithinAt t (hx.smooth t ht))
    · have : edgeCoordsPoint ⟨W t, Y t⟩ = Q t := Subtype.ext <| PiLp.ext fun k => by
        rw [val_edgeCoordsPoint (Q t).2, edgeCoords_apply]
        fin_cases k <;> rfl
      rw [this]
      exact (invFun_eq ht').symm
  obtain ⟨r₁, hr₁, hr₁'⟩ : ∃ r > 0, ∀ t ∈ K, t < r → x t ∈ range f := by
    obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.1
      ((hx.smooth.continuousOn 0 h01).preimage_mem_nhdsWithin (hf.1.isOpen_range.mem_nhds h0))
    exact ⟨r, hr, fun t ht hd =>
      h ⟨(by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact hd), ht⟩⟩
  set r : ℝ := min r₁ 1
  have hr : 0 < r := lt_min hr₁ one_pos
  set J : Set ℝ := K ∩ Iio r
  have hJ : ∀ t ∈ J, x t ∈ range f := fun t ht =>
    hr₁' t ht.1 (lt_of_lt_of_le ht.2 (min_le_left _ _))
  have hJn : ∀ t ∈ J, K =ᶠ[𝓝 t] J := fun t ht =>
    eventuallyEq_set.2 (by filter_upwards [eventually_lt_nhds ht.2] with u hu; simp [J, hu])
  have hcd : ContDiffOn ℝ ∞ Y J ∧ ContDiffOn ℝ ∞ W J := by
    constructor <;> intro t ht
    · exact (contDiffWithinAt_euclidean.1 (hQ t ht.1 (hJ t ht)).1 0).mono inter_subset_left
    · exact (contDiffWithinAt_euclidean.1 (hQ t ht.1 (hJ t ht)).1 1).mono inter_subset_left
  have hYK : ∀ t ∈ J, HasDerivWithinAt Y (derivWithin Y J t) K t := fun t ht =>
    ((hcd.1 t ht).differentiableWithinAt (by simp)).hasDerivWithinAt.congr_set (hJn t ht).symm
  have hWK : ∀ t ∈ J, HasDerivWithinAt W (derivWithin W J t) K t := fun t ht =>
    ((hcd.2 t ht).differentiableWithinAt (by simp)).hasDerivWithinAt.congr_set (hJn t ht).symm
  have h0J : (0 : ℝ) ∈ J := ⟨h01, hr⟩
  have hY0 : Y 0 = 0 := by
    have hb := hx.boundary false
    rw [show endTime false = (0 : ℝ) from rfl, ← invFun_eq h0] at hb
    exact hf.zero_of_isBoundaryPoint hb
  have hnonneg : ∀ t, 0 ≤ Y t := fun t => (Q t).2
  have hd0 : 0 < derivWithin Y J 0 := by
    refine lt_of_le_of_ne ?_ fun e => ?_
    · exact nonneg_of_hasDerivWithinAt_start (hYK 0 h0J) fun t _ => by rw [hY0]; exact hnonneg t
    · set ζ : ℝ → ℂ := fun u => W u + Y u * I
      have hζ : HasDerivWithinAt ζ (derivWithin W J 0 + derivWithin Y J 0 * I) K 0 :=
        (hWK 0 h0J).ofReal_comp.add ((hYK 0 h0J).ofReal_comp.mul_const I)
      have hev : x =ᶠ[𝓝[K] 0] fun u => f (edgeCoordsPoint (ζ u)) := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (eventually_lt_nhds hr)] with u hu hu'
        rw [(hQ u hu (hJ u ⟨hu, hu'⟩)).2]
        simp [ζ, edgeCoordsPoint]
      have h := hx.transverse false
      rw [show endTime false = (0 : ℝ) from rfl,
        shadowVelocity_of_chart hf h01 (fun u _ => by simp [ζ, hnonneg]) hζ hev] at h
      refine (differential_edge_ne_zero hf ?_).1 h ?_
      · rw [val_edgeCoordsPoint (by simp [ζ, hnonneg]), edgeCoords_apply]
        simp [ζ, hY0]
      · simp [edgeCoords_apply, e.symm]
  obtain ⟨δ₁, hδ₁, hbig⟩ : ∃ δ > 0, ∀ t ∈ J, t < δ → derivWithin Y J 0 / 2 < derivWithin Y J t := by
    have hu : UniqueDiffOn ℝ J := (uniqueDiffOn_Icc zero_lt_one).inter isOpen_Iio
    have hc := (hcd.1.continuousOn_derivWithin hu (by simp)) 0 h0J
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.1
      (hc (Ioi_mem_nhds (half_lt_self hd0)))
    exact ⟨δ, hδ, fun t ht hd =>
      h ⟨(by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1.1]; exact hd), ht⟩⟩
  set c₀ := derivWithin Y J 0 / 2 with hc₀
  refine ⟨W 0, c₀, half_pos hd0, ?_, fun c hc ρ hρ => ?_⟩
  · rw [(hQ 0 h01 h0).2, hY0]
    rfl
  set δ : ℝ := min (min δ₁ r) ρ
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hr) hρ
  have hδJ : ∀ t ∈ K, t < δ → t ∈ J ∧ c₀ < derivWithin Y J t := fun t ht h => by
    have h1 : t < r := h.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    exact ⟨⟨ht, h1⟩, hbig t ⟨ht, h1⟩ (h.trans_le ((min_le_left _ _).trans (min_le_left _ _)))⟩
  have hlow : ∀ t ∈ K, t < δ → c * t ≤ Y t := fun t ht h => by
    rcases ht.1.eq_or_lt with rfl | htp
    · simp [hY0]
    have hsub : Icc 0 t ⊆ K := fun u hu => ⟨hu.1, hu.2.trans ht.2⟩
    have hder : ∀ u ∈ Ioo 0 t, HasDerivAt Y (derivWithin Y J u) u := fun u hu =>
      (hYK u (hδJ u (hsub (Ioo_subset_Icc_self hu)) (hu.2.trans h)).1).hasDerivAt
        (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2))
    obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope Y (fun u => derivWithin Y J u) htp
      (fun u hu => ((hcd.1 u (hδJ u (hsub hu) (hu.2.trans_lt h)).1).continuousWithinAt.mono
        fun w hw => (hδJ w (hsub hw) (hw.2.trans_lt h)).1)) hder
    have hu' := (hδJ u (hsub (Ioo_subset_Icc_self hu)) (hu.2.trans h)).2
    rw [he, hY0, sub_zero, sub_zero, lt_div_iff₀ htp] at hu'
    nlinarith [hc.2]
  -- one on the first third, zero on the last
  set β : ℝ → ℝ := fun t => S (2 - 3 * t / δ)
  have hβ : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hβ1 : ∀ t, t ≤ δ / 3 → β t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by
    have : 3 * t / δ ≤ 1 := (div_le_one hδ).2 (by linarith)
    linarith)
  have hβ0 : ∀ t, 2 * δ / 3 ≤ t → β t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by
    have : 2 ≤ 3 * t / δ := (le_div_iff₀ hδ).2 (by linarith)
    linarith)
  have hβm : ∀ t, β t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hβd : ∀ t, deriv β t ≤ 0 := fun t => Antitone.deriv_nonpos fun a b hab =>
    Real.smoothTransition.monotone (by gcongr)
  have hSm : ∀ s, S s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set Z : ℝ × ℝ → ℂ := fun q =>
    (((1 - S q.1 * β q.2) * W q.2 + S q.1 * β q.2 * v : ℝ) : ℂ) +
      (((1 - S q.1 * β q.2) * Y q.2 + S q.1 * β q.2 * (c * q.2) : ℝ) : ℂ) * I
  have hZre : ∀ q, (Z q).re = (1 - S q.1 * β q.2) * W q.2 + S q.1 * β q.2 * v := fun q => by
    simp [Z]
  have hZim : ∀ q, (Z q).im = (1 - S q.1 * β q.2) * Y q.2 + S q.1 * β q.2 * (c * q.2) := fun q => by
    simp [Z]
  have hZm : ∀ q : ℝ × ℝ, S q.1 * β q.2 ∈ Icc (0 : ℝ) 1 := fun q =>
    ⟨mul_nonneg (hSm _).1 (hβm _).1, mul_le_one₀ (hSm _).2 (hβm _).1 (hβm _).2⟩
  have hZ0 : ∀ q : ℝ × ℝ, 0 ≤ q.2 → 0 ≤ (Z q).im := fun q hq => by
    rw [hZim]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 (hZm q).2) (hnonneg _))
      (mul_nonneg (hZm q).1 (mul_nonneg hc.1.le hq))
  have hZx : ∀ q : ℝ × ℝ, q.2 ∈ K → q.2 < δ → S q.1 * β q.2 = 0 →
      f (edgeCoordsPoint (Z q)) = x q.2 := fun q hq hlt h => by
    rw [(hQ q.2 hq (hJ _ (hδJ _ hq hlt).1)).2]
    congr 2
    exact Complex.ext (by rw [hZre, h]; simp) (by rw [hZim, h]; simp)
  set g : ℝ × ℝ → F := fun q => if q.2 < δ then f (edgeCoordsPoint (Z q)) else x q.2
  have hgnear : ∀ t, t < δ → ∀ s, (fun u => g (s, u)) =ᶠ[𝓝[K] t]
      fun u => f (edgeCoordsPoint (Z (s, u))) := fun t ht s => by
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds ht)] with u hu
    exact if_pos hu
  have hgfar : ∀ q : ℝ × ℝ, q.2 ∈ K → 2 * δ / 3 ≤ q.2 → g q = x q.2 := fun q hq h => by
    by_cases h' : q.2 < δ
    · rw [show g q = _ from if_pos h']
      exact hZx q hq h' (by rw [hβ0 _ h, mul_zero])
    · exact if_neg h'
  have hgs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g (univ ×ˢ K) := by
    rintro ⟨s, t⟩ ⟨-, ht⟩
    by_cases h : t < δ
    · set D : Set (ℝ × ℝ) := univ ×ˢ K ∩ Prod.snd ⁻¹' Iio δ
      have hmem : D ∈ 𝓝[univ ×ˢ K] (s, t) := inter_mem_nhdsWithin _
        ((isOpen_Iio.preimage continuous_snd).mem_nhds h)
      have hA : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => S q.1 * β q.2) D :=
        ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
          (hβ.comp contDiff_snd)).contDiffOn
      have hmap : MapsTo Prod.snd D J := fun q hq => (hδJ _ hq.1.2 hq.2).1
      have him : ContDiffOn ℝ ∞ (fun q => (Z q).im) D := by
        simp only [hZim]
        exact ((contDiffOn_const.sub hA).mul (hcd.1.comp contDiff_snd.contDiffOn hmap)).add
          (hA.mul (contDiff_const.mul contDiff_snd).contDiffOn)
      have hre : ContDiffOn ℝ ∞ (fun q => (Z q).re) D := by
        simp only [hZre]
        exact ((contDiffOn_const.sub hA).mul (hcd.2.comp contDiff_snd.contDiffOn hmap)).add
          (hA.mul contDiffOn_const)
      have hp : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q => f (edgeCoordsPoint (Z q))) D :=
        hf.2.1.comp_contMDiffOn (contMDiffOn_planeCoords him hre fun q hq => hZ0 q hq.1.2.1)
      have hg' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g D := hp.congr fun q hq => if_pos hq.2
      exact (hg' (s, t) (show (s, t) ∈ D from
        Set.mem_inter (Set.mk_mem_prod (mem_univ s) ht) h)).mono_of_mem_nhdsWithin hmem
    · refine ((hx.smooth.comp (contDiff_snd.contMDiff.contMDiffOn (s := univ ×ˢ K))
        fun q hq => hq.2)
        (s, t) ⟨trivial, ht⟩).congr_of_eventuallyEq ?_ (if_neg h)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((isOpen_Ioi.preimage continuous_snd).mem_nhds
          (show 2 * δ / 3 < t by linarith [not_lt.1 h]))] with q hq hq'
      exact hgfar q hq.2 (le_of_lt hq')
  refine ⟨g, δ / 3, by linarith, hgs, fun s => ?_, fun t ht => ?_,
    fun s t ht h => hgfar (s, t) ht (le_trans ?_ h), fun t ht h => ?_, fun s => ?_⟩
  · -- each stage is proper
    have hder : ∀ t ∈ K, t < δ → ∃ ζ', HasDerivWithinAt (fun u => Z (s, u)) ζ' K t ∧
        0 < ζ'.im := fun t ht h => by
      obtain ⟨htJ, hYd⟩ := hδJ t ht h
      have hb := ((hβ.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt (s := K)).const_mul
        (S s)
      have hu := (((hb.const_sub 1).mul (hWK t htJ)).add (hb.mul_const v)).ofReal_comp.add
        ((((hb.const_sub 1).mul (hYK t htJ)).add
          (hb.mul ((hasDerivWithinAt_id t K).const_mul c))).ofReal_comp.mul_const I)
      refine ⟨_, hu, ?_⟩
      simp
      obtain ⟨hA0, hA1⟩ := hZm (s, t)
      have h1 : 0 ≤ -(S s * deriv β t) * (Y t - c * t) :=
        mul_nonneg (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hSm s).1 (hβd t)))
          (sub_nonneg.2 (hlow t ht h))
      rcases hA1.eq_or_lt with hA | hA
      · simp only at hA
        rw [hA]; nlinarith [hc.1]
      · have h2 : 0 < (1 - S s * β t) * derivWithin Y J t :=
          mul_pos (sub_pos.2 hA) (by linarith [hc.1, hc.2])
        nlinarith [mul_nonneg hA0 hc.1.le]
    have hnn : ∀ u ∈ K, 0 ≤ (Z (s, u)).im := fun u hu => hZ0 (s, u) hu.1
    have hvel : ∀ t ∈ K, t < δ → ∃ ζ', 0 < ζ'.im ∧ shadowVelocity (fun u => g (s, u)) t =
        differential (𝓡∂ 2) (𝓡∂ 2) f (edgeCoordsPoint (Z (s, t))) (edgeCoords ζ') :=
      fun t ht h => by
        obtain ⟨ζ', hu, hpos⟩ := hder t ht h
        exact ⟨ζ', hpos, shadowVelocity_of_chart hf ht hnn hu (hgnear t h s)⟩
    have hold : ∀ t ∈ K, δ ≤ t → g (s, t) = x t ∧
        shadowVelocity (fun u => g (s, u)) t = shadowVelocity x t := fun t ht h => by
      have he : (fun u => g (s, u)) =ᶠ[𝓝[K] t] x := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (eventually_gt_nhds (show 2 * δ / 3 < t by linarith))] with u hu hu'
        exact hgfar (s, u) hu hu'.le
      exact ⟨he.eq_of_nhdsWithin ht,
        congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (1 : ℝ))
        (he.mfderivWithin_eq (I := 𝓘(ℝ)) (I' := 𝓡∂ 2) (he.eq_of_nhdsWithin ht))⟩
    have hedge : (edgeCoordsPoint (Z (s, 0))).1 0 = 0 := by
      rw [val_edgeCoordsPoint (hnn 0 h01), edgeCoords_apply]
      simp [hZim, hY0]
    have h1δ : δ ≤ 1 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨hgs.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      fun u hu => ⟨trivial, hu⟩, fun t ht => ?_, fun b => ?_, fun t ht => ?_, fun b => ?_⟩
    · by_cases h : t < δ
      · refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
        rw [show g (s, t) = _ from if_pos h] at hb
        have := hf.zero_of_isBoundaryPoint hb
        rw [val_edgeCoordsPoint (hnn t (Ioo_subset_Icc_self ht)), edgeCoords_apply] at this
        simp [hZim] at this
        have h' := hlow t (Ioo_subset_Icc_self ht) h
        have := hZm (s, t)
        nlinarith [mul_pos hc.1 ht.1, this.1, this.2]
      · exact (hold t (Ioo_subset_Icc_self ht) (not_lt.1 h)).1 ▸ hx.interior t ht
    · cases b
      · rw [show g (s, endTime false) = _ from if_pos hδ]
        exact hf.isBoundaryPoint hedge
      · exact (hold 1 (endTime_mem true) h1δ).1 ▸ hx.boundary true
    · by_cases h : t < δ
      · obtain ⟨ζ', hpos, e⟩ := hvel t ht h
        rw [e]
        intro h0
        have hz : edgeCoords ζ' = 0 := (hf.bijective_differential _).1 (h0.trans (map_zero _).symm)
        rw [edgeCoords_injective (hz.trans (map_zero edgeCoords).symm)] at hpos
        simp at hpos
      · exact (hold t ht (not_lt.1 h)).2 ▸ hx.immersed t ht
    · cases b
      · obtain ⟨ζ', hpos, e⟩ := hvel 0 h01 hδ
        show shadowVelocity (fun u => g (s, u)) 0 0 ≠ 0
        rw [e]
        refine (differential_edge_ne_zero hf hedge).2 ?_
        simpa [edgeCoords_apply] using hpos.ne'
      · exact (hold 1 (endTime_mem true) h1δ).2 ▸ hx.transverse true
  · dsimp only [g]
    split_ifs with h
    · exact hZx (0, t) ht h (by simp [S])
    · rfl
  · linarith [min_le_right (min δ₁ r) ρ]
  · rw [show g (1, t) = _ from if_pos (show t < δ by linarith)]
    congr 2
    exact Complex.ext (by simp [hZre, S, hβ1 t h]) (by simp [hZim, S, hβ1 t h])
  · rw [show g (s, 0) = _ from if_pos hδ, edgePoint, planeCoords]
    congr 2
    · simp [edgeCoordsPoint, hZre, hZim, hY0, hβ1 0 (by linarith)]

end Canon.Skein

end
