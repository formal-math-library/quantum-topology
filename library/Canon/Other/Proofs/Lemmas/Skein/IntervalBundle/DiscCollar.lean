import Canon.Other.Proofs.Lemmas.Analysis.RadialTwist
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.GermStraightening
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.CollarRadius
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.SpokedPieces

/-!
# A window in which a link is radial near the rim

Around a compact part of a window there is a circle that the link crosses transversally and off
its crossings. Turning the circles near it and shearing the vertical lines gives coordinates in
which the link runs near the cylinder over the circle along radial segments at height zero.
-/

noncomputable section

open Complex Set Filter Function Bundle Topology Module
open scoped Manifold ContDiff Real

namespace Canon.FibreWindow

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}

/-- The squared norm of the complex number of a pair. -/
lemma sq_norm_symm (z : ℝ × ℝ) : ‖equivRealProdCLM.symm z‖ ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
  rw [Complex.sq_norm, normSq_apply]
  simp [equivRealProdCLM_symm_apply]
  ring

/-- The squared norm of the horizontal part is the squared distance from the axis. -/
lemma sq_norm_planeProj (q : EuclideanSpace ℝ (Fin 3)) :
    ‖equivRealProdCLM.symm (planeProj q)‖ ^ 2 = axisDistSq q :=
  sq_norm_symm _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Through a point where it crosses the unit cylinder transversally a component is a graph over
the logarithm of the radius: an angle and a height. -/
theorem exists_polar_graph (W : FibreWindow I o p) {L : FramedLink J M} {i : Fin L.numComponents}
    {t₀ : ℝ} (hr : p (L.curve i t₀) ∈ range W.base) (h1 : axisDistSq (W.coord L i t₀) = 1)
    (hd : deriv (fun u => axisDistSq (W.coord L i u)) t₀ ≠ 0) :
    ∃ (η α β : ℝ → ℝ) (S : Set ℝ), IsOpen S ∧ (0 : ℝ) ∈ S ∧ α 0 = 0 ∧ ContDiffOn ℝ ∞ α S ∧
      ContDiffOn ℝ ∞ β S ∧
      (∀ τ ∈ S, p (L.curve i (η τ)) ∈ range W.base ∧
        equivRealProdCLM.symm (planeProj (W.coord L i (η τ))) = (Real.exp τ : ℂ) *
          (equivRealProdCLM.symm (planeProj (W.coord L i t₀)) * exp ((α τ : ℂ) * Complex.I)) ∧
        W.coord L i (η τ) 2 = β τ) ∧
      ∀ δ > 0, ∀ᶠ u in 𝓝 t₀, ∃ τ ∈ S, |τ| < δ ∧ η τ = u := by
  set g : ℝ → ℝ := fun u => axisDistSq (W.coord L i u)
  set U : Set ℝ := {u | p (L.curve i u) ∈ range W.base ∧ 0 < g u}
  have hR : IsOpen {u | p (L.curve i u) ∈ range W.base} := by
    rw [show {u | p (L.curve i u) ∈ range W.base} = L.curve i ⁻¹' range W.space by
      ext u; rw [mem_preimage, W.range_space]; rfl]
    exact W.isPositiveEmbedding.1.isOpen_range.preimage (L.continuous_curve i)
  have hgc : ∀ u, p (L.curve i u) ∈ range W.base → ContDiffAt ℝ ∞ g u := fun u hu =>
    contDiff_axisDistSq.contDiffAt.comp u (W.contDiffAt_coord L hu)
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun u hu =>
    inter_mem (hR.mem_nhds hu.1) ((hgc u hu.1).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hu.2))
  have ht₀ : t₀ ∈ U := ⟨hr, by simp [g, h1]⟩
  set h : ℝ → ℝ := fun u => Real.log (g u) / 2
  have hh : ContDiffOn ℝ ∞ h U := fun u hu =>
    (((hgc u hu.1).log hu.2.ne').div_const 2).contDiffWithinAt
  have hhd : deriv h t₀ ≠ 0 := by
    have hg := ((hgc t₀ hr).differentiableAt (by simp)).hasDerivAt
    rw [((hg.log ht₀.2.ne').div_const 2).deriv]
    simp only [g, h1]
    simpa using hd
  obtain ⟨η, S, hS, hS0, hη, hinv⟩ :=
    PlaneCurves.exists_localInverse_contDiffOn hU ht₀ hh hhd
  have hh0 : h t₀ = 0 := by simp [h, g, h1]
  rw [hh0] at hS0
  have hη0 : η 0 = t₀ := by rw [← hh0]; exact hinv.self_of_nhds
  -- parameters with the given logarithm of the radius
  set c₀ := equivRealProdCLM.symm (planeProj (W.coord L i t₀))
  set G : ℝ → ℂ := fun τ => equivRealProdCLM.symm (planeProj (W.coord L i (η τ))) /
    ((Real.exp τ : ℂ) * c₀)
  have hc₀ : ‖c₀‖ = 1 := by
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, sq_norm_planeProj, h1, one_pow]
  have hden : ∀ τ : ℝ, (Real.exp τ : ℂ) * c₀ ≠ 0 := fun τ =>
    mul_ne_zero (ofReal_ne_zero.2 (Real.exp_pos τ).ne') (norm_ne_zero_iff.1 (by rw [hc₀]; simp))
  have hG : ∀ τ ∈ S ∩ η ⁻¹' U, ContDiffAt ℝ ∞ G τ := fun τ hτ => by
    have hc := (W.contDiffAt_coord L hτ.2.1).comp τ (hη.contDiffAt (hS.mem_nhds hτ.1))
    simp only [G, div_eq_mul_inv]
    exact ((equivRealProdCLM.symm.contDiff.comp contDiff_planeProj).contDiffAt.comp τ hc).mul
      (((ofRealCLM.contDiff.comp Real.contDiff_exp).contDiffAt.mul contDiffAt_const).inv (hden τ))
  have hG0 : G 0 = 1 := by
    simp only [G, hη0, Real.exp_zero, ofReal_one, one_mul]
    exact div_self (norm_ne_zero_iff.1 (by rw [hc₀]; simp))
  set S' : Set ℝ := {τ | τ ∈ S ∧ η τ ∈ U ∧ G τ ∈ slitPlane ∧ h (η τ) = τ}
  have hS' : S' ∈ 𝓝 (0 : ℝ) := by
    have hU0 : ∀ᶠ τ in 𝓝 (0 : ℝ), η τ ∈ U :=
      (hη.continuousOn.continuousAt (hS.mem_nhds hS0)).preimage_mem_nhds
        (hU.mem_nhds (by rw [hη0]; exact ht₀))
    have hgs := (hG 0 ⟨hS0, by show η 0 ∈ U; rw [hη0]; exact ht₀⟩).continuousAt.preimage_mem_nhds
      (isOpen_slitPlane.mem_nhds (hG0 ▸ one_mem_slitPlane))
    -- the logarithm of the radius at the parameter is the given one
    have hD := ((hh.contDiffAt (hU.mem_nhds ht₀)).hasStrictDerivAt (by simp))
    have hmap := hD.map_nhds_eq hhd
    rw [hh0] at hmap
    have hright : ∀ᶠ τ in 𝓝 (0 : ℝ), h (η τ) = τ := by
      rw [← hmap, eventually_map]
      filter_upwards [hinv] with u hu
      rw [hu]
    filter_upwards [hS.mem_nhds hS0, hU0, hgs, hright] with τ a b c d using ⟨a, b, c, d⟩
  obtain ⟨S₁, hS₁, hS₁o, hS₁0⟩ := mem_nhds_iff.1 hS'
  refine ⟨η, fun τ => (log (G τ)).im, fun τ => W.coord L i (η τ) 2, S₁, hS₁o, hS₁0, ?_,
    fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, fun δ hδ => ?_⟩
  · simp [hG0]
  · have h' := hS₁ hτ
    exact (imCLM.contDiff.contDiffAt.comp τ (((contDiffAt_log h'.2.2.1).restrict_scalars ℝ).comp τ
      (hG τ ⟨h'.1, h'.2.1⟩))).contDiffWithinAt
  · have h' := hS₁ hτ
    exact (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 2).contDiff).contDiffAt.comp τ
      ((W.contDiffAt_coord L h'.2.1.1).comp τ (hη.contDiffAt (hS.mem_nhds h'.1)))).contDiffWithinAt
  · obtain ⟨-, hτU, hτs, hτh⟩ := hS₁ hτ
    refine ⟨hτU.1, ?_, rfl⟩
    have hn : ‖G τ‖ = 1 := by
      rw [norm_div, norm_mul, hc₀, mul_one, norm_real, Real.norm_of_nonneg (Real.exp_pos τ).le,
        div_eq_one_iff_eq (Real.exp_pos τ).ne',
        ← pow_left_inj₀ (norm_nonneg _) (Real.exp_pos τ).le two_ne_zero, sq_norm_planeProj,
        ← Real.exp_nat_mul]
      conv_rhs => rw [← hτh]
      simp only [h]
      rw [show ((2 : ℕ) : ℝ) * (Real.log (g (η τ)) / 2) = Real.log (g (η τ)) by push_cast; ring,
        Real.exp_log hτU.2]
    have e : exp (((log (G τ)).im : ℂ) * Complex.I) = G τ := by
      conv_rhs => rw [← norm_mul_exp_arg_mul_I (G τ), hn, ofReal_one, one_mul]
      rw [log_im]
    rw [e, ← mul_assoc, mul_div_cancel₀ _ (hden τ)]
  · have hev : ∀ᶠ u in 𝓝 t₀, h u ∈ S₁ ∧ |h u| < δ := by
      have hc : ContinuousAt h t₀ := hh.continuousOn.continuousAt (hU.mem_nhds ht₀)
      refine Eventually.and (hc.eventually_mem (hh0.symm ▸ hS₁o.mem_nhds hS₁0))
        ((hc.abs).eventually (Iio_mem_nhds (by simpa [hh0] using hδ)))
    filter_upwards [hev, hinv] with u hu hu'
    exact ⟨h u, hu.1, hu.2, hu'⟩

variable [T2Space F]

/-- Around a compact part of a window there is a window with the same points in which the link
consists near the unit cylinder of radial segments at height zero. -/
theorem exists_radial_window (hE : finrank ℝ E = 2) (hp : ContMDiff J I ∞ p)
    (W : FibreWindow I o p) {K : Set F} (hK : IsCompact K) (hKW : K ⊆ range W.base)
    {L : FramedLink J M} (hL : L.IsRegularShadow I p) :
    ∃ (V : FibreWindow I o p) (c : ℝ) (Θ : Set (ℝ × ℝ)), range V.base = range W.base ∧ 0 < c ∧
      Θ.Finite ∧ (∀ θ ∈ Θ, θ.1 ^ 2 + θ.2 ^ 2 = 1) ∧ K ⊆ V.openDisc (Real.exp (-c)) ∧
      ∀ q ∈ shell c, (V.space q ∈ L.image ↔ ∃ θ ∈ Θ, ∃ τ, q = (spokePoint θ τ).proj) := by
  classical
  obtain ⟨W₀, r, hW₀, hr0, hr1, hKr, hcol, hcross⟩ := W.exists_collared_window hp.continuous hK hKW
    (W.isSurfaceWindow.isOpenEmbedding hE) (FramedLink.finite_shadowCrossings hp hE hL)
  have hinj := W₀.isPositiveEmbedding.1.injective
  have hper : ∀ i (k : ℤ) u, L.curve i (u + k) = L.curve i u := fun i k u => by
    simpa using (L.periodic_curve i).int_mul k u
  -- the points of the rim
  have hrimI : ∀ y ∈ W₀.rim L, ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, L.curve i t = y := fun y hy => by
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image_iff.1 hy.1
    refine ⟨i, Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    rw [← hper i ⌊t⌋, Int.fract_add_floor]
  have hnr : ∀ y ∈ W₀.rim L, y ∉ W₀.tube r := by
    rintro _ ⟨-, q, hq, rfl⟩ ⟨q', hq', e⟩
    rw [hinj e] at hq'
    exact absurd ((hq.symm.le).trans hq') (not_le.2 hr1)
  have htr : W₀.IsTransverseToRim L := fun i t ht =>
    hcol i t ((W₀.rim_eq L).subset ht).1.2 (hnr _ ht)
  have hfinrim : (W₀.rim L).Finite := by
    refine (Set.finite_iUnion fun i =>
      (W₀.finite_rim_times hp.continuous htr i 0 1).image (L.curve i)).subset fun y hy => ?_
    obtain ⟨i, t, ht, rfl⟩ := hrimI y hy
    exact mem_iUnion.2 ⟨i, t, ⟨hy, ht⟩, rfl⟩
  have : Fintype (W₀.rim L) := hfinrim.fintype
  choose ic tc htc hyc using fun y : W₀.rim L => hrimI y y.2
  have hrim : ∀ y : W₀.rim L, L.curve (ic y) (tc y) ∈ W₀.rim L := fun y => hyc y ▸ y.2
  have hone : ∀ y : W₀.rim L, p (L.curve (ic y) (tc y)) ∈ range W₀.base ∧
      axisDistSq (W₀.coord L (ic y) (tc y)) = 1 := fun y => by
    obtain ⟨-, q, hq, e⟩ := hrim y
    refine ⟨e ▸ ⟨planeProj q, (W₀.proj_space q).symm⟩, ?_⟩
    rwa [coord, ← e, leftInverse_invFun hinj]
  choose η α β S hS hS0 hα0 hα hβ hgraph hcover using fun y : W₀.rim L =>
    W₀.exists_polar_graph (hone y).1 (hone y).2 (htr _ _ (hrim y))
  set dir : W₀.rim L → ℂ := fun y =>
    equivRealProdCLM.symm (planeProj (W₀.coord L (ic y) (tc y)))
  have hdir : ∀ y, ‖dir y‖ = 1 := fun y => by
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, sq_norm_planeProj, (hone y).2,
      one_pow]
  have hdir_inj : Injective dir := fun y z e => by
    have he := equivRealProdCLM.symm.injective e
    have hpe : p y.1 = p z.1 := by
      rw [← hyc y, ← hyc z, ← W₀.space_coord L (hone y).1, ← W₀.space_coord L (hone z).1,
        W₀.proj_space, W₀.proj_space, he]
    by_contra hne
    refine hnr _ y.2 ?_
    have hx := hcross (p y.1) ⟨y, y.2.1, z, z.2.1, fun h => hne (Subtype.ext h), rfl, hpe.symm⟩
      (by rw [← mem_preimage, ← tube_eq_preimage]; exact ((W₀.rim_eq L).subset y.2).1.2)
    exact W₀.openTube_subset_tube r (W₀.mem_openTube_of_mem_openDisc hx)
  -- bumps about the directions
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ > 0, ρ ≤ 1 / 2 ∧ ∀ y z, y ≠ z → ρ ≤ dist (dir y) (dir z) := by
    have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ 1 / 2 ∧ ∀ y z, y ≠ z → ρ ≤ dist (dir y) (dir z) := by
      refine (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (by norm_num))).and
        (eventually_all.2 fun y => eventually_all.2 fun z => ?_)
      by_cases h : y = z
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · exact ((eventually_nhdsWithin_of_eventually_nhds
          (ge_mem_nhds (dist_pos.2 (hdir_inj.ne h)))).mono fun _ h' _ => h')
    obtain ⟨ρ, h, hρ⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨ρ, hρ, h⟩
  let B : W₀.rim L → ContDiffBump (0 : ℂ) := fun _ => ⟨ρ / 2, ρ, by positivity, by linarith⟩
  set b : W₀.rim L → ℂ → ℝ := fun y x => B y (x - dir y)
  have hb : ∀ y, ContDiff ℝ ∞ (b y) := fun y =>
    (B y).contDiff.comp (contDiff_id.sub contDiff_const)
  have hb0 : ∀ y, b y 0 = 0 := fun y => (B y).zero_of_le_dist (by
    show ρ ≤ dist (0 - dir y) 0
    rw [zero_sub, dist_zero_right, norm_neg, hdir]; linarith)
  have hbdir : ∀ y z, b y (dir z) = if z = y then 1 else 0 := fun y z => by
    split_ifs with h
    · subst h; exact (B z).one_of_mem_closedBall (by simp [(B z).rIn_pos.le])
    · exact (B y).zero_of_le_dist (by
        show ρ ≤ dist (dir z - dir y) 0
        rw [dist_zero_right, ← dist_eq_norm]; exact hρ z y h)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ y x x', |b y x - b y x'| ≤ D * ‖x - x'‖ := by
    obtain ⟨Cb, hCb⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
      ((⟨ρ / 2, ρ, by positivity, by linarith⟩ : ContDiffBump (0 : ℂ)).hasCompactSupport)
      ((⟨ρ / 2, ρ, by positivity, by linarith⟩ : ContDiffBump (0 : ℂ)).contDiff (n := 1))
          one_ne_zero
    refine ⟨Cb, Cb.coe_nonneg, fun y x x' => ?_⟩
    have := hCb.dist_le_mul (x - dir y) (x' - dir y)
    rw [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] at this
    exact this
  -- a thin collar
  set ε : ℝ := 1 / (2 * ((Fintype.card (W₀.rim L) : ℝ) * D + 1))
  have hε : 0 < ε := by have := hD.1; positivity
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ τ, |τ| ≤ 2 * δ → ∀ y, τ ∈ S y ∧ |α y τ| ≤ ε := by
    have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ y, τ ∈ S y ∧ |α y τ| ≤ ε := eventually_all.2 fun y =>
      ((hS y).eventually_mem (hS0 y)).and <| ((hα y).continuousOn.continuousAt
        ((hS y).mem_nhds (hS0 y))).abs.eventually (ge_mem_nhds (by simpa [hα0] using hε))
    obtain ⟨d, hd, hsub⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨d / 3, by positivity, fun τ hτ => hsub (by rw [Real.dist_eq, sub_zero]; linarith)⟩
  let ζ : ContDiffBump (0 : ℝ) := ⟨δ, 2 * δ, hδ0, by linarith⟩
  have hsup : ∀ y, tsupport ζ ⊆ S y := fun y τ hτ => by
    rw [ζ.tsupport_eq, mem_closedBall_zero_iff] at hτ
    exact (hδ τ hτ y).1
  set a : W₀.rim L → ℝ → ℝ := fun y τ => ζ τ • α y τ
  set k : W₀.rim L → ℝ → ℝ := fun y τ => ζ τ • β y τ
  have ha : ∀ y, ContDiff ℝ ∞ (a y) := fun y =>
    contDiff_bump_smul ζ.contDiff (hS y) (hα y) (hsup y)
  have hk : ∀ y, ContDiff ℝ ∞ (k y) := fun y =>
    contDiff_bump_smul ζ.contDiff (hS y) (hβ y) (hsup y)
  have hasupp : ∀ (f : ℝ → ℝ), HasCompactSupport fun τ => ζ τ • f τ := fun f =>
    ζ.hasCompactSupport.smul_right
  have habs : ∀ y τ, |a y τ| ≤ ε := fun y τ => by
    by_cases hτ : |τ| ≤ 2 * δ
    · simp only [a, smul_eq_mul, abs_mul, abs_of_nonneg ζ.nonneg]
      exact (mul_le_of_le_one_left (abs_nonneg _) ζ.le_one).trans (hδ τ hτ y).2
    · simp only [a, ζ.zero_of_le_dist (by rw [dist_zero_right]; exact (not_le.1 hτ).le), zero_smul,
        abs_zero]
      exact hε.le
  set A : ℂ → ℝ := fun z => ∑ y, polarProd (b y) (a y) z
  set hgt : ℂ → ℝ := fun z => ∑ y, polarProd (b y) (k y) z
  have hA : ContDiff ℝ ∞ A := ContDiff.sum fun y _ =>
    (contDiff_polarProd (hb y) (hb0 y) (ha y) (hasupp _)).1
  have hh : ContDiff ℝ ∞ hgt := ContDiff.sum fun y _ =>
    (contDiff_polarProd (hb y) (hb0 y) (hk y) (hasupp _)).1
  have hA0 : A =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [eventually_all.2 fun y =>
      (contDiff_polarProd (hb y) (hb0 y) (ha y) (hasupp _)).2] with z hz
    exact Finset.sum_eq_zero fun y _ => hz y
  have hslow : ∀ z w : ℂ, ‖z‖ = ‖w‖ → ‖z‖ * |A z - A w| ≤ 1 / 2 * ‖z - w‖ := fun z w hzw => by
    have hterm : ∀ y ∈ (Finset.univ : Finset (W₀.rim L)),
        ‖z‖ * |polarProd (b y) (a y) z - polarProd (b y) (a y) w| ≤ D * ε * ‖z - w‖ := fun y _ => by
      by_cases hz : z = 0
      · have := hD.1; simp [hz]; positivity
      rw [polarProd, polarProd, ← hzw, ← sub_mul, abs_mul]
      have h1 := hD.2 y (z / (‖z‖ : ℂ)) (w / (‖z‖ : ℂ))
      rw [← sub_div, norm_div, norm_real, norm_norm] at h1
      calc ‖z‖ * (|b y (z / ‖z‖) - b y (w / ‖z‖)| * |a y (Real.log ‖z‖)|)
          ≤ ‖z‖ * (D * (‖z - w‖ / ‖z‖) * ε) := mul_le_mul_of_nonneg_left
            (mul_le_mul h1 (habs y _) (abs_nonneg _) (by have := hD.1; positivity)) (norm_nonneg _)
        _ = D * ε * ‖z - w‖ := by field_simp [norm_ne_zero_iff.2 hz]
    have hsum : ‖z‖ * |A z - A w| ≤ ∑ _y : W₀.rim L, D * ε * ‖z - w‖ := by
      refine le_trans ?_ (Finset.sum_le_sum hterm)
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      simp only [A, ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    refine hsum.trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have := hD.1
    simp only [ε]
    rw [← mul_assoc, mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨hT, hTb, hTd⟩ := radialTwist_properties hA hslow
  set P : ℝ × ℝ → ℝ × ℝ := fun z => equivRealProdCLM (radialTwist A (equivRealProdCLM.symm z))
  have hP : ContDiff ℝ ∞ P :=
    equivRealProdCLM.contDiff.comp (hT.comp equivRealProdCLM.symm.contDiff)
  have hPd : ∀ z, Injective (fderiv ℝ P z) := fun z => by
    have hd : HasFDerivAt P ((equivRealProdCLM.toContinuousLinearMap.comp
        (fderiv ℝ (radialTwist A) (equivRealProdCLM.symm z))).comp
          equivRealProdCLM.symm.toContinuousLinearMap) z :=
      (equivRealProdCLM.hasFDerivAt.comp _ (hT.differentiable (by simp) _).hasFDerivAt).comp z
        equivRealProdCLM.symm.hasFDerivAt
    rw [hd.fderiv]
    exact equivRealProdCLM.injective.comp ((hTd _).comp equivRealProdCLM.symm.injective)
  have hP0 : P =ᶠ[𝓝 0] id := by
    have : Tendsto equivRealProdCLM.symm (𝓝 (0 : ℝ × ℝ)) (𝓝 0) :=
      equivRealProdCLM.symm.continuous.tendsto' _ _ (map_zero _)
    filter_upwards [this.eventually hA0] with z hz
    simp [P, radialTwist, hz]
  obtain ⟨V, hVb, hVs⟩ := W₀.exists_reparam (P := P)
    (h := fun z => hgt (equivRealProdCLM.symm z)) (κ := 1) hP
    (equivRealProdCLM.injective.comp (hTb.1.comp equivRealProdCLM.symm.injective)) hPd
    (by rw [hP0.fderiv_eq, fderiv_id]; simp) (hh.comp equivRealProdCLM.symm.contDiff) one_pos
  -- the link is radial at height zero
  have hspoke : ∀ y τ, |τ| < δ →
      V.space (spokePoint (equivRealProdCLM (dir y)) τ).proj = L.curve (ic y) (η y τ) := by
    intro y τ hτ
    obtain ⟨hr', hz, h2⟩ := hgraph y τ (hδ τ (by linarith) y).1
    rw [hVs, comp_apply, ← W₀.space_coord L hr']
    congr 1
    have hproj : equivRealProdCLM.symm (planeProj (spokePoint (equivRealProdCLM (dir y)) τ).proj)
        = (Real.exp τ : ℂ) * dir y := by
      apply equivRealProdCLM.injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      simp [planeProj, spokePoint, Complex.exp_ofReal_re]
    have hval : ∀ f : W₀.rim L → ℝ → ℝ,
        (∑ y', polarProd (b y') (fun σ => ζ σ • f y' σ) ((Real.exp τ : ℂ) * dir y)) = f y τ :=
      fun f => by
        simp only [polarProd_exp_mul _ _ (hdir y), hbdir]
        rw [Finset.sum_eq_single y (fun y' _ h => by rw [if_neg (Ne.symm h), zero_mul])
          (fun h => absurd (Finset.mem_univ y) h), if_pos rfl,
          ζ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hτ.le), one_smul, one_mul]
    have hPz : P (planeProj (spokePoint (equivRealProdCLM (dir y)) τ).proj) =
        planeProj (W₀.coord L (ic y) (η y τ)) := by
      simp only [P, hproj, radialTwist, A, a]
      rw [hval α, mul_assoc, ← hz, ContinuousLinearEquiv.apply_symm_apply]
    have hhz : hgt (equivRealProdCLM.symm
        (planeProj (spokePoint (equivRealProdCLM (dir y)) τ).proj)) = β y τ := by
      rw [hproj]; exact hval β
    ext i
    simp only [verticalShear, hPz, hhz]
    fin_cases i <;> simp [planeProj, spokePoint, h2]
  have hnorm : ∀ z, (P z).1 ^ 2 + (P z).2 ^ 2 = z.1 ^ 2 + z.2 ^ 2 := fun z => by
    rw [← sq_norm_symm, ← sq_norm_symm]; simp [P, norm_radialTwist, -equivRealProdCLM_apply]
  have haxis : ∀ q, axisDistSq (verticalShear P (fun z => hgt (equivRealProdCLM.symm z)) 1 q) =
      axisDistSq q := fun q => by
    simpa [axisDistSq, verticalShear, planeProj] using hnorm (planeProj q)
  -- near the rim there is nothing else
  set good : Fin L.numComponents → Set ℝ := fun i =>
    {t | ∀ᶠ u in 𝓝 t, ∃ y τ, |τ| < δ ∧ L.curve i u = L.curve (ic y) (η y τ)}
  have hgood : ∀ i, IsOpen (good i) := fun i => isOpen_setOfPred_eventually_nhds
  have hrimgood : ∀ i t, L.curve i t ∈ W₀.rim L → t ∈ good i := fun i t ht => by
    obtain ⟨hi, m, hm⟩ :=
      L.isFramedLinkBand.injective i (ic ⟨_, ht⟩) t (tc ⟨_, ht⟩) (hyc ⟨_, ht⟩).symm
    have hsh : Tendsto (fun u : ℝ => u + m) (𝓝 t) (𝓝 (tc ⟨_, ht⟩)) :=
      Continuous.tendsto' (by fun_prop) _ _ hm.symm
    refine (hsh.eventually (hcover ⟨_, ht⟩ δ hδ0)).mono fun u hu => ?_
    obtain ⟨τ, -, hτ, e⟩ := hu
    exact ⟨⟨_, ht⟩, τ, hτ, by rw [e, hper]; exact congrFun (congrArg L.curve hi) u⟩
  set C : Fin L.numComponents → Set ℝ := fun i =>
    (Icc (0 : ℝ) 1 ∩ L.curve i ⁻¹' W₀.tube 2) \ good i
  have hC : ∀ i, IsCompact (C i) := fun i => ((isCompact_Icc.inter_right
    ((W₀.isClosed_tube hp.continuous 2).preimage (L.continuous_curve i))).diff (hgood i))
  obtain ⟨c, hc0, hcδ, hcr, hc2, hcC⟩ : ∃ c, 0 < c ∧ c ≤ δ ∧ c ≤ -Real.log r ∧
      Real.exp (2 * c) ≤ 4 ∧
      ∀ i, ∀ t ∈ C i, axisDistSq (W₀.coord L i t) ∉
        Ioo (Real.exp (-(2 * c))) (Real.exp (2 * c)) := by
    have hcl : IsClosed (⋃ i, (fun t => axisDistSq (W₀.coord L i t)) '' C i) :=
      isClosed_iUnion_of_finite fun i => ((hC i).image_of_continuousOn fun t ht =>
        ((contDiff_axisDistSq.contDiffAt.comp t (W₀.contDiffAt_coord L
          (W₀.proj_mem_range_of_mem_tube ht.1.2))).continuousAt).continuousWithinAt).isClosed
    have h1 : (1 : ℝ) ∉ ⋃ i, (fun t => axisDistSq (W₀.coord L i t)) '' C i := by
      simp only [mem_iUnion, mem_image, not_exists, not_and]
      intro i t ht he
      refine ht.2 (hrimgood i t ⟨L.proj_band_mem_image i t, _, he, ?_⟩)
      exact W₀.space_coord L (W₀.proj_mem_range_of_mem_tube ht.1.2)
    obtain ⟨μ, hμ, hμs⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl 1 h1
    have hlogr : 0 < -Real.log r := neg_pos.2 (Real.log_neg hr0 (by nlinarith))
    have hev : ∀ᶠ c in 𝓝 (0 : ℝ), c ≤ δ ∧ c ≤ -Real.log r ∧ Real.exp (2 * c) < 4 ∧
        Real.exp (2 * c) < 1 + μ ∧ 1 - μ < Real.exp (-(2 * c)) := by
      refine (ge_mem_nhds hδ0).and ((ge_mem_nhds hlogr).and ?_)
      have h : Continuous fun c : ℝ => Real.exp (2 * c) := by fun_prop
      have h' : Continuous fun c : ℝ => Real.exp (-(2 * c)) := by fun_prop
      exact (h.continuousAt.eventually_lt continuousAt_const (by norm_num)).and
        ((h.continuousAt.eventually_lt continuousAt_const (by simpa using hμ)).and
          (continuousAt_const.eventually_lt h'.continuousAt (by simpa using hμ)))
    obtain ⟨c, ⟨h1, h2, h3, h4, h5⟩, hc⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    refine ⟨c, hc, h1, h2, h3.le, fun i t ht hm => ?_⟩
    refine hμs ?_ (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hm.1, hm.2]
  have hrange : range V.base = range W₀.base := by
    rw [hVb]
    exact (equivRealProdCLM.surjective.comp
      (hTb.2.comp equivRealProdCLM.symm.surjective)).range_comp _
  refine ⟨V, c, range (equivRealProdCLM ∘ dir), hrange.trans hW₀, hc0, finite_range _,
    forall_mem_range.2 fun y => ?_, fun x hx => ?_, fun q hq => ⟨fun hy => ?_, ?_⟩⟩
  · rw [← sq_norm_symm]; simp [hdir, -equivRealProdCLM_apply]
  · obtain ⟨z, hz, rfl⟩ := hKr hx
    obtain ⟨z', rfl⟩ : z ∈ range P := by
      obtain ⟨x, hx⟩ := hTb.2 (equivRealProdCLM.symm z)
      exact ⟨equivRealProdCLM x, by simp [P, hx, -equivRealProdCLM_apply]⟩
    refine ⟨z', ?_, by rw [hVb]; rfl⟩
    show z'.1 ^ 2 + z'.2 ^ 2 < _
    rw [← hnorm]
    refine lt_of_lt_of_le hz (pow_le_pow_left₀ hr0.le ?_ 2)
    rw [← Real.log_le_iff_le_exp hr0]
    linarith
  · obtain ⟨i, t, ht⟩ := FramedLink.mem_image_iff.1 hy
    set q₀ := verticalShear P (fun z => hgt (equivRealProdCLM.symm z)) 1 q
    have hc' : L.curve i (Int.fract t) = W₀.space q₀ := by
      rw [← hper i ⌊t⌋, Int.fract_add_floor, ht, hVs]; rfl
    have hq₀ : axisDistSq q₀ = axisDistSq q := haxis q
    have htube : L.curve i (Int.fract t) ∈ W₀.tube 2 :=
      ⟨q₀, by show axisDistSq q₀ ≤ 2 ^ 2; rw [hq₀]; linarith [hq.2], hc'.symm⟩
    have hg : Int.fract t ∈ good i := by
      by_contra h
      refine hcC i _ ⟨⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, htube⟩, h⟩ ?_
      rw [coord, hc', leftInverse_invFun hinj, hq₀]
      exact hq
    obtain ⟨y, τ, hτ, e⟩ := hg.self_of_nhds
    refine ⟨_, mem_range_self y, τ, ?_⟩
    refine V.isPositiveEmbedding.1.injective ?_
    rw [hVs, comp_apply, ← hc', e, ← hspoke y τ hτ, hVs]
    rfl
  · rintro ⟨-, ⟨y, rfl⟩, τ, rfl⟩
    have hd : axisDistSq (spokePoint ((equivRealProdCLM ∘ dir) y) τ).proj = Real.exp (2 * τ) :=
      axisDistSq_spokePoint (by rw [← sq_norm_symm]; simp [hdir, -equivRealProdCLM_apply])
    obtain ⟨h1, h2⟩ := hq
    rw [hd, Real.exp_lt_exp] at h1 h2
    rw [comp_apply, hspoke y τ (abs_lt.2 ⟨by linarith, by linarith⟩)]
    exact L.proj_band_mem_image _ _

end Canon.FibreWindow

end
