import Canon.Other.Proofs.Lemmas.Analysis.ImplicitSolution
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.GraphMove
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Curves as graphs in aligned coordinates

Linear coordinates in which a given vector is the first unit vector, followed after the preferred
chart at a point, give plane coordinates at that point. In any plane coordinates a piece of a
regular curve whose velocity is not vertical is the graph of a smooth function, also up to an end
of the curve.
-/

noncomputable section

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon

/-- A smooth path of the plane with nowhere vertical velocity on an interval is a smooth graph. -/
lemma exists_graph_of_derivWithin_ne {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {p q : ℝ} (hpq : p < q)
    (hγ : ContDiffOn ℝ ∞ γ (Icc p q))
    (hd : ∀ t ∈ Icc p q, derivWithin γ (Icc p q) t 0 ≠ 0) :
    InjOn (fun t => γ t 0) (Icc p q) ∧ Convex ℝ ((fun t => γ t 0) '' Icc p q) ∧
      UniqueDiffOn ℝ ((fun t => γ t 0) '' Icc p q) ∧
      ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g ((fun t => γ t 0) '' Icc p q) ∧
        ∀ t ∈ Icc p q, g (γ t 0) = γ t 1 ∧ derivWithin γ (Icc p q) t 1 =
          derivWithin g ((fun t => γ t 0) '' Icc p q) (γ t 0) *
            derivWithin γ (Icc p q) t 0 := by
  set J := Icc p q
  set u := fun t => γ t 0
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hpq
  have hcoord : ∀ k, ContDiffOn ℝ ∞ (fun t => γ t k) J := (contDiffOn_piLp 2).1 hγ
  have hD : ∀ k, ∀ t ∈ J, HasDerivWithinAt (fun t => γ t k) (derivWithin γ J t k) J t :=
    fun k t ht => (PiLp.hasFDerivAt_apply 2 (γ t) k).comp_hasDerivWithinAt t
      ((hγ.differentiableOn (by simp)) t ht).hasDerivWithinAt
  have hinj : InjOn u J := fun x hx y hy hxy => by
    by_contra hne
    wlog hlt : x < y generalizing x y
    · exact this y hy x hx hxy.symm (Ne.symm hne) ((not_lt.1 hlt).lt_of_ne (Ne.symm hne))
    have hsub : Icc x y ⊆ J := Icc_subset_Icc hx.1 hy.2
    obtain ⟨z, hz, h0⟩ := exists_hasDerivAt_eq_zero hlt
      (fun t ht => (hD 0 t (hsub ht)).continuousWithinAt.mono hsub) hxy
      fun t ht => (hD 0 t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
        (Icc_mem_nhds (hx.1.trans_lt ht.1) (ht.2.trans_le hy.2))
    exact hd z (hsub (Ioo_subset_Icc_self hz)) h0
  have hu : ContinuousOn u J := (hcoord 0).continuousOn
  have hconv : Convex ℝ (u '' J) :=
    (convex_iff_ordConnected.2 (isPreconnected_Icc.image u hu).ordConnected)
  have huniq : UniqueDiffOn ℝ (u '' J) := by
    refine uniqueDiffOn_convex hconv ?_
    have hp : u p ∈ u '' J := mem_image_of_mem u (left_mem_Icc.2 hpq.le)
    have hq : u q ∈ u '' J := mem_image_of_mem u (right_mem_Icc.2 hpq.le)
    have hne : u p ≠ u q := fun h =>
      hpq.ne (hinj (left_mem_Icc.2 hpq.le) (right_mem_Icc.2 hpq.le) h)
    refine Nonempty.mono (interior_mono (hconv.ordConnected.uIcc_subset hp hq)) ?_
    rw [uIcc, interior_Icc]
    exact nonempty_Ioo.2 (min_lt_max.2 hne)
  set φ := Function.invFunOn u J
  have hφm : MapsTo φ (u '' J) J := fun y hy => Function.invFunOn_mem hy
  have hφe : ∀ y ∈ u '' J, u (φ y) = y := fun y hy => Function.invFunOn_eq hy
  have hφ : ∀ t ∈ J, φ (u t) = t := fun t ht =>
    hinj (hφm (mem_image_of_mem u ht)) ht (hφe _ (mem_image_of_mem u ht))
  have hφc : ContinuousOn φ (u '' J) := by
    refine continuousOn_iff_isClosed.2 fun C hC => ⟨u '' (C ∩ J),
      ((isCompact_Icc.inter_left hC).image_of_continuousOn (hu.mono inter_subset_right)).isClosed,
      ?_⟩
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_image]
    constructor
    · rintro ⟨hy, t, ht, rfl⟩
      exact ⟨⟨t, ⟨hφ t ht ▸ hy, ht⟩, rfl⟩, t, ht, rfl⟩
    · rintro ⟨⟨t, ⟨hC', ht⟩, rfl⟩, h⟩
      exact ⟨(hφ t ht).symm ▸ hC', h⟩
  have hφs : ContDiffOn ℝ ∞ φ (u '' J) :=
    contDiffOn_of_comp_eq huniq hJ contDiffOn_id (hcoord 0) hφc hφm hφe fun t ht => by
      rw [(hD 0 t ht).derivWithin (hJ t ht)]
      exact hd t ht
  refine ⟨hinj, hconv, huniq, fun y => γ (φ y) 1, (hcoord 1).comp hφs hφm, fun t ht => ?_⟩
  refine ⟨by simp only [show φ (γ t 0) = t from hφ t ht], ?_⟩
  have hg := (((hcoord 1).comp hφs hφm).differentiableOn (by simp) (u t)
    (mem_image_of_mem u ht)).hasDerivWithinAt
  have h : HasDerivWithinAt (fun t => γ t 1) _ J t :=
    (hg.comp t (hD 0 t ht) (mapsTo_image u J)).congr
      (fun s hs => (congrArg (fun s => γ s 1) (hφ s hs)).symm)
      (congrArg (fun s => γ s 1) (hφ t ht)).symm
  exact (hJ t ht).eq_deriv _ (hD 1 t ht) h

namespace MarkedSurface

variable {S : MarkedSurface}

/-- The linear coordinates of the plane in which `b` is the first unit vector, the first one
sheared by `c` times the second. -/
def alignEquiv (b : EuclideanSpace ℝ (Fin 2)) (hb : b ≠ 0) (c : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => planePoint
        ((b 0 * z 0 + b 1 * z 1 + c * (b 0 * z 1 - b 1 * z 0)) / (b 0 ^ 2 + b 1 ^ 2))
        ((b 0 * z 1 - b 1 * z 0) / (b 0 ^ 2 + b 1 ^ 2))
      map_add' := fun x y => by ext i; fin_cases i <;> simp [planePoint] <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [planePoint] <;> ring
      invFun := fun w => planePoint ((w 0 - c * w 1) * b 0 - w 1 * b 1)
        ((w 0 - c * w 1) * b 1 + w 1 * b 0)
      left_inv := fun z => by
        have hn : b 0 ^ 2 + b 1 ^ 2 ≠ 0 := fun h => hb (by
          obtain ⟨h0, h1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
          ext i; fin_cases i <;> simp [sq_eq_zero_iff.1 h0, sq_eq_zero_iff.1 h1])
        ext i
        fin_cases i <;> simp [planePoint] <;> field_simp <;> ring
      right_inv := fun w => by
        have hn : b 0 ^ 2 + b 1 ^ 2 ≠ 0 := fun h => hb (by
          obtain ⟨h0, h1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
          ext i; fin_cases i <;> simp [sq_eq_zero_iff.1 h0, sq_eq_zero_iff.1 h1])
        ext i
        fin_cases i <;> simp [planePoint] <;> field_simp <;> ring }

/-- The aligned vector has coordinates one and zero. -/
lemma alignEquiv_self (b : EuclideanSpace ℝ (Fin 2)) (hb : b ≠ 0) (c : ℝ) :
    alignEquiv b hb c b = planePoint 1 0 := by
  rw [← (alignEquiv b hb c).eq_symm_apply]
  ext i
  fin_cases i <;> simp [alignEquiv, planePoint]

/-- Finitely many further non-zero vectors can be kept from being vertical. -/
lemma exists_alignEquiv_apply_ne {b : EuclideanSpace ℝ (Fin 2)} (hb : b ≠ 0)
    (T : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ c, ∀ w ∈ T, w ≠ 0 → alignEquiv b hb c w 0 ≠ 0 := by
  classical
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
    (T.image fun w => -(alignEquiv b hb 0 w 0) / alignEquiv b hb 0 w 1)
  refine ⟨c, fun w hw hw0 h => hc (Finset.mem_image.2 ⟨w, hw, ?_⟩)⟩
  have he : alignEquiv b hb c w 0 = alignEquiv b hb 0 w 0 + c * alignEquiv b hb 0 w 1 := by
    simp [alignEquiv, planePoint]
    ring
  have h1 : alignEquiv b hb 0 w 1 ≠ 0 := fun h1 => by
    rw [he, h1, mul_zero, add_zero] at h
    exact hw0 ((alignEquiv b hb 0).injective (by ext i; fin_cases i <;> simp [h, h1]))
  rw [div_eq_iff h1]
  linarith

namespace PlaneCoords

variable (x : S.carrier) (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))

/-- The preferred chart at `x`, centred there and followed by a linear change of coordinates. -/
def chart : PlaneCoords S where
  toPartialEquiv := (extChartAt (𝓡∂ 2) x).trans
    ((Equiv.subRight (extChartAt (𝓡∂ 2) x x)).trans L.toEquiv).toPartialEquiv
  open_source := by simpa using isOpen_extChartAt_source (I := 𝓡∂ 2) x
  contMDiffOn_toFun := by
    refine ((L.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.comp_contMDiffOn
      ((contMDiffOn_extChartAt (I := 𝓡∂ 2) (x := x)).mono ?_)).congr fun y _ => rfl
    simp
  contMDiffOn_invFun := by
    refine ((contMDiffOn_extChartAt_symm (I := 𝓡∂ 2) x).comp
      (L.symm.contDiff.add contDiff_const).contMDiff.contMDiffOn ?_).congr fun z _ => rfl
    exact fun z hz => hz.2

/-- The formula for the coordinates. -/
lemma chart_apply (y : S.carrier) :
    chart x L y = L (extChartAt (𝓡∂ 2) x y - extChartAt (𝓡∂ 2) x x) := rfl

/-- The formula for the inverse of the coordinates. -/
lemma chart_invFun (z : EuclideanSpace ℝ (Fin 2)) :
    (chart x L).invFun z = (extChartAt (𝓡∂ 2) x).symm (L.symm z + extChartAt (𝓡∂ 2) x x) := rfl

/-- The centre is in the domain. -/
lemma mem_chart_source : x ∈ (chart x L).source := by simp [chart]

/-- The centre has coordinates zero. -/
lemma chart_self : chart x L x = 0 := by simp [chart_apply]

/-- The inverse takes zero to the centre. -/
lemma chart_invFun_zero : (chart x L).invFun 0 = x := by
  rw [chart_invFun, map_zero, zero_add]
  exact extChartAt_to_inv x

/-- The differential at the centre is the linear change. -/
lemma differential_chart (v : EuclideanSpace ℝ (Fin 2)) :
    (chart x L).differential x v = L v := by
  have h := ((mdifferentiableAt_extChartAt (I := 𝓡∂ 2)
    (ChartedSpace.mem_chart_source x)).hasMFDerivAt)
  rw [mfderiv_extChartAt_self] at h
  have h' := (hasMFDerivAt_iff_hasFDerivAt.2 (L.hasFDerivAt.comp (extChartAt (𝓡∂ 2) x x)
    ((hasFDerivAt_id _).sub_const (extChartAt (𝓡∂ 2) x x)))).comp x h
  exact DFunLike.congr_fun h'.mfderiv v

/-- Near zero the target consists of the points that lie in the half plane. -/
lemma eventually_mem_target :
    ∀ᶠ z in 𝓝 0, 0 ≤ (L.symm z + extChartAt (𝓡∂ 2) x x) 0 → z ∈ (chart x L).target := by
  have h : (extChartAt (𝓡∂ 2) x).target ∈ 𝓝[{w | 0 ≤ w 0}] extChartAt (𝓡∂ 2) x x := by
    rw [← range_modelWithCornersEuclideanHalfSpace]
    exact extChartAt_target_mem_nhdsWithin x
  have hc : Tendsto (fun z => L.symm z + extChartAt (𝓡∂ 2) x x) (𝓝 0)
      (𝓝 (extChartAt (𝓡∂ 2) x x)) := (by fun_prop : Continuous _).tendsto' _ _ (by simp)
  filter_upwards [hc.eventually (eventually_nhdsWithin_iff.1 h)] with z hz hz'
  exact ⟨mem_univ _, hz hz'⟩

/-- A point of the target over the open half plane is an interior point. -/
lemma isInteriorPoint_chart_invFun {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ (chart x L).target)
    (h : 0 < (L.symm z + extChartAt (𝓡∂ 2) x x) 0) :
    (𝓡∂ 2).IsInteriorPoint ((chart x L).invFun z) := by
  have hy : L.symm z + extChartAt (𝓡∂ 2) x x ∈ (extChartAt (𝓡∂ 2) x).target := hz.2
  have hs := (extChartAt (𝓡∂ 2) x).map_target hy
  rw [extChartAt_source] at hs
  refine ((𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ x) hs).2 ?_
  change extChartAt (𝓡∂ 2) x ((extChartAt (𝓡∂ 2) x).symm _) ∈
    _root_.interior (extChartAt (𝓡∂ 2) x).target
  rw [PartialEquiv.right_inv _ hy, mem_interior_iff_mem_nhds]
  have hr : L.symm z + extChartAt (𝓡∂ 2) x x ∈ _root_.interior (range (𝓡∂ 2)) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact h
  have := extChartAt_target_mem_nhdsWithin_of_mem hy
  rwa [nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hr)] at this

end PlaneCoords

variable {κ : PlaneCoords S} {a : Bool} {c : ℝ → S.carrier}

/-- The velocity of a curve in coordinates. -/
def PlaneCoords.velocity (κ : PlaneCoords S) (a : Bool) (c : ℝ → S.carrier) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  κ.differential (c t) (curveVelocityWithin S a c t)

/-- A piece of a curve about a parameter as the graph of a smooth function in coordinates. -/
structure PlaneCoords.Branch (κ : PlaneCoords S) (a : Bool) (c : ℝ → S.carrier) (t₀ : ℝ) where
  /-- The radius of the interval of parameters. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- The first coordinates of the piece. -/
  domain : Set ℝ
  /-- The second coordinate as a function of the first. -/
  graph : ℝ → ℝ
  uniqueDiffOn : UniqueDiffOn ℝ domain
  convex : Convex ℝ domain
  contDiffOn : ContDiffOn ℝ ∞ graph domain
  mem : ∀ t ∈ paramDomain a, |t - t₀| ≤ radius → c t ∈ κ.source ∧ κ (c t) 0 ∈ domain ∧
    graph (κ (c t) 0) = κ (c t) 1 ∧ κ.velocity a c t 0 ≠ 0 ∧
    κ.velocity a c t = κ.velocity a c t 0 • planePoint 1 (derivWithin graph domain (κ (c t) 0))
  exists_param : ∀ u ∈ domain, ∃ t ∈ paramDomain a, |t - t₀| ≤ radius ∧ κ (c t) 0 = u
  mem_nhds : t₀ ∈ innerDomain a → domain ∈ 𝓝 (κ (c t₀) 0)

/-- A curve with non-vertical velocity is near its parameter a smooth graph. -/
theorem PlaneCoords.nonempty_branch (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (paramDomain a))
    {t₀ : ℝ} (ht : t₀ ∈ paramDomain a) (hx : c t₀ ∈ κ.source) (hw : κ.velocity a c t₀ 0 ≠ 0) :
    Nonempty (κ.Branch a c t₀) := by
  obtain ⟨O, hO, htO, hOs⟩ := mem_nhdsWithin.1 ((hc.continuousOn t₀ ht).preimage_mem_nhdsWithin
    (κ.open_source.mem_nhds hx))
  have hud : UniqueDiffOn ℝ (paramDomain a ∩ O) := (uniqueDiffOn_paramDomain a).inter hO
  have hγ : ContDiffOn ℝ ∞ (κ ∘ c) (paramDomain a ∩ O) :=
    (κ.contMDiffOn_toFun.comp (hc.mono inter_subset_left) fun t h => hOs ⟨h.2, h.1⟩).contDiffOn
  have hvel : ∀ t ∈ paramDomain a ∩ O,
      HasDerivWithinAt (κ ∘ c) (κ.velocity a c t) (paramDomain a) t := fun t h =>
    PlaneCoords.hasDerivWithinAt_comp hc h.1 (hOs ⟨h.2, h.1⟩)
  have hcont : ContinuousWithinAt (κ.velocity a c) (paramDomain a ∩ O) t₀ :=
    ((((contDiffOn_infty_iff_derivWithin hud).1 hγ).2.continuousOn) t₀ ⟨ht, htO⟩).congr
      (fun t h => (((hvel t h).mono inter_subset_left).derivWithin (hud t h)).symm)
      (((hvel t₀ ⟨ht, htO⟩).mono inter_subset_left).derivWithin (hud t₀ ⟨ht, htO⟩)).symm
  have hne : ∀ᶠ t in 𝓝[paramDomain a] t₀, κ.velocity a c t 0 ≠ 0 ∧ t ∈ O := by
    refine Eventually.and ?_ (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds htO))
    rw [← nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds htO))]
    exact ((PiLp.continuous_apply 2 _ (0 : Fin 2)).continuousAt.comp_continuousWithinAt
      hcont).eventually_ne hw
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhdsWithin_iff.1 hne
  set ρ := min (r / 2) (1 / 2)
  have hρ : 0 < ρ := lt_min (half_pos hr) one_half_pos
  have hmem : ∀ t, t ∈ paramDomain a → |t - t₀| ≤ ρ → κ.velocity a c t 0 ≠ 0 ∧ t ∈ O :=
    fun t h h' => hrs ⟨by rw [mem_ball, Real.dist_eq]; linarith [min_le_left (r / 2) (1 / 2)], h⟩
  obtain ⟨p, q, hpq, hJ⟩ : ∃ p q, p < q ∧
      Icc p q = paramDomain a ∩ {t | |t - t₀| ≤ ρ} := by
    have hball : {t | |t - t₀| ≤ ρ} = Icc (t₀ - ρ) (t₀ + ρ) := by
      ext t
      simp only [Set.mem_ofPred, mem_Icc, abs_le]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    cases a
    · exact ⟨t₀ - ρ, t₀ + ρ, by linarith, by simp [hball, paramDomain]⟩
    · refine ⟨max 0 (t₀ - ρ), min 1 (t₀ + ρ), ?_, by simp [hball, paramDomain, Icc_inter_Icc]⟩
      obtain ⟨h0, h1⟩ : t₀ ∈ Icc (0 : ℝ) 1 := ht
      have : ρ ≤ 1 / 2 := min_le_right _ _
      simp only [max_lt_iff, lt_min_iff]
      exact ⟨⟨zero_lt_one, by linarith⟩, by linarith, by linarith⟩
  have hJm : ∀ {t}, t ∈ Icc p q → t ∈ paramDomain a ∧ |t - t₀| ≤ ρ := fun {t} h => by
    rwa [hJ] at h
  have hsub : Icc p q ⊆ paramDomain a ∩ O := fun t h => ⟨(hJm h).1, (hmem t (hJm h).1 (hJm h).2).2⟩
  have hder : ∀ t ∈ Icc p q, derivWithin (κ ∘ c) (Icc p q) t = κ.velocity a c t := fun t h =>
    ((hvel t (hsub h)).mono fun s hs => (hJm hs).1).derivWithin (uniqueDiffOn_Icc hpq t h)
  obtain ⟨-, hconv, huniq, g, hg, hgt⟩ := exists_graph_of_derivWithin_ne hpq (hγ.mono hsub)
    fun t h => hder t h ▸ (hmem t (hJm h).1 (hJm h).2).1
  have ht₀ : t₀ ∈ Icc p q := hJ ▸ ⟨ht, by simpa using hρ.le⟩
  refine ⟨⟨ρ, hρ, _, g, huniq, hconv, hg, fun t h h' => ?_, ?_, fun hin => ?_⟩⟩
  · have htJ : t ∈ Icc p q := hJ ▸ ⟨h, h'⟩
    obtain ⟨e, e'⟩ := hgt t htJ
    rw [hder t htJ] at e'
    refine ⟨hOs ⟨(hsub htJ).2, h⟩, mem_image_of_mem _ htJ, e, (hmem t h h').1, ?_⟩
    ext k
    fin_cases k
    · simp [planePoint]
    · simpa [planePoint, mul_comm] using e'
  · rintro _ ⟨t, h, rfl⟩
    exact ⟨t, (hJm h).1, (hJm h).2, rfl⟩
  · have hn : Icc p q ∈ 𝓝 t₀ := hJ ▸ inter_mem
      (mem_of_superset ((isOpen_innerDomain a).mem_nhds hin) (innerDomain_subset a))
      (mem_of_superset (closedBall_mem_nhds t₀ hρ) fun t h => by simpa [Real.dist_eq] using h)
    have h0 : ContDiffAt ℝ ∞ (fun t => κ (c t) 0) t₀ :=
      ((contDiffOn_piLp 2).1 (hγ.mono hsub) 0).contDiffAt hn
    have hd₀ : HasDerivAt (fun t => κ (c t) 0) (κ.velocity a c t₀ 0) t₀ := by
      have h1 : HasDerivAt (κ ∘ c) (κ.velocity a c t₀) t₀ :=
        ((hvel t₀ (hsub ht₀)).mono fun s hs => (hJm hs).1).hasDerivAt hn
      exact (PiLp.hasFDerivAt_apply 2 ((κ ∘ c) t₀) (0 : Fin 2)).comp_hasDerivAt t₀ h1
    have hd := h0.hasStrictFDerivAt' hd₀.hasFDerivAt (by simp)
    have hs : HasStrictDerivAt (fun t => κ (c t) 0) (κ.velocity a c t₀ 0) t₀ := by
      simpa using hd.hasStrictDerivAt
    rw [← hs.map_nhds_eq hw]
    exact image_mem_map hn

/-- Near its parameter the second coordinate of a piece varies at most `M` times as fast as the
first when `M` exceeds the slope. -/
lemma PlaneCoords.Branch.abs_sub_le {t₀ : ℝ} (β : κ.Branch a c t₀) (ht : t₀ ∈ paramDomain a)
    {M : ℝ} (hM : |derivWithin β.graph β.domain (κ (c t₀) 0)| < M) :
    ∀ᶠ u in 𝓝[β.domain] κ (c t₀) 0,
      |β.graph u - β.graph (κ (c t₀) 0)| ≤ M * |u - κ (c t₀) 0| := by
  have hu := (β.mem t₀ ht (by simpa using β.radius_pos.le)).2.1
  have hd := ((β.contDiffOn.differentiableOn (by simp)) _ hu).hasDerivWithinAt
  filter_upwards [(hasDerivWithinAt_iff_isLittleO.1 hd).bound (sub_pos.2 hM)] with u hb
  simp only [smul_eq_mul, Real.norm_eq_abs] at hb
  have := abs_add_le (β.graph u - β.graph (κ (c t₀) 0) -
    (u - κ (c t₀) 0) * derivWithin β.graph β.domain (κ (c t₀) 0))
    ((u - κ (c t₀) 0) * derivWithin β.graph β.domain (κ (c t₀) 0))
  rw [sub_add_cancel, abs_mul] at this
  linarith [mul_comm (|u - κ (c t₀) 0|) |derivWithin β.graph β.domain (κ (c t₀) 0)|]

end MarkedSurface

end Canon

end
