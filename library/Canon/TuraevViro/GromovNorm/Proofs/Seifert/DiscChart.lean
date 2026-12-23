/-
Discs of the space of fibres over which a Seifert fibred manifold is a solid torus.
-/
import Canon.Lemmas.Skein.FiniteGeneration.EndCharts
import Canon.TuraevViro.GromovNorm.Proofs.Seifert.Base
import Canon.TuraevViro.GromovNorm.Proofs.Seifert.Products

/-!
# Solid tori over discs

An interior point of the space of fibres of a Seifert fibration is the centre of a chart over all
of whose closed discs the manifold is a solid torus, whether the fibre over the point is singular
or not.

## Main results

* `Manifold3.SeifertFibration.exists_disc_chart`
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold

namespace Manifold3

variable {M : Type} [TopologicalSpace M] (S : SeifertFibration M)

/-- The closed discs of a chart over which the fibration is a product lie under solid tori. -/
private theorem nonempty_homeomorph_of_regular [CompactSpace M] [T2Space M]
    {D : ℂ → Quotient S.fibres} (hD : IsOpenEmbedding D) {A : Set (Quotient S.fibres)}
    {Φ : M × Quotient S.fibres → Circle} {Ψ : Quotient S.fibres × Circle → M}
    (h : IsTrivialPullback S.fibreMk id A Φ Ψ) (hA : ∀ z, D z ∈ A) {s : ℝ} (hs : 0 < s) :
    Nonempty (closedBall (0 : ℂ) 1 × Circle ≃ₜ
      ↥(S.fibreMk ⁻¹' (D '' closedBall 0 s))) := by
  have : CompactSpace ↥(closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let f : closedBall (0 : ℂ) 1 → Quotient S.fibres := fun z => D (s • (z : ℂ))
  have hf : Injective f := fun z z' h => Subtype.ext (smul_right_injective ℂ hs.ne' (hD.injective h))
  have hr : range f = D '' closedBall 0 s := by
    ext b
    constructor
    · rintro ⟨z, rfl⟩
      refine mem_image_of_mem _ (mem_closedBall_zero_iff.2 ?_)
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      exact mul_le_of_le_one_right hs.le (mem_closedBall_zero_iff.1 z.2)
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨s⁻¹ • z, mem_closedBall_zero_iff.2 ?_⟩, ?_⟩
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs, mul_one]
        exact mem_closedBall_zero_iff.1 hz
      · show D (s • s⁻¹ • z) = D z
        rw [smul_inv_smul₀ hs.ne']
  have hP : Continuous fun a : closedBall (0 : ℂ) 1 × Circle => Ψ (f a.1, a.2) :=
    h.continuousOn_param.comp_continuous
      (((hD.continuous.comp (continuous_subtype_val.const_smul s)).comp continuous_fst).prodMk
        continuous_snd)
      fun a => ⟨hA _, trivial⟩
  rw [← hr]
  exact nonempty_homeomorph_preimage_of_param hf hP (fun a => h.proj_param _ (hA _) a.2)
    (fun z v v' hv => by
      exact (h.coord_param (f z) (hA _) v).symm.trans
        ((congrArg (fun x => Φ (x, f z)) hv).trans (h.coord_param (f z) (hA _) v')))
    fun z x hx => ⟨Φ (x, f z), h.param_coord x _ (hA _) hx⟩

/-- The fibre over a point without a local product is the core of an open tube. -/
private theorem exists_isTube_of_irregular {b : Quotient S.fibres}
    (hirr : ¬ ∃ A ∈ 𝓝 b, ∃ (Φ : M × Quotient S.fibres → Circle)
      (Ψ : Quotient S.fibres × Circle → M), IsTrivialPullback S.fibreMk id A Φ Ψ) :
    ∃ (p : ℤ) (q : ℕ) (φ : ℂ × Circle → M), S.IsTube p q φ ∧ S.fibreMk (φ (0, 1)) = b := by
  obtain ⟨x, rfl⟩ := S.fibreMk_surjective b
  obtain ⟨N, p, q, e, hN, hsat, hpq, hq, he⟩ := S.exists_nhds_nat x
  obtain ⟨U, hU, hcU, hUN⟩ := mem_nhdsSet_iff_exists.1 hN
  have hxU : x ∈ U := hcU (S.fibres.refl x)
  have hfib : ∀ y, S.fibres.r x y → y ∈ U := fun y hy => hcU (S.fibres.symm hy)
  have h0 : ((e ⟨x, hUN hxU⟩).1 : ℂ) = 0 := by
    by_contra h
    exact hirr (S.exists_isTrivialPullback_of_fst_ne_zero hpq hq hsat he hU hUN
      (x := ⟨x, hUN hxU⟩) hfib h)
  set a₀ := e ⟨x, hUN hxU⟩ with ha₀
  -- the whole core lies in the neighbourhood
  set G : Set (closedBall (0 : ℂ) 1 × Circle) := {b | (e.symm b : M) ∈ U}
  have hcore : ∀ w : Circle, (a₀.1, w) ∈ G := fun w => by
    obtain ⟨η, hη⟩ := exists_zpow_eq (Int.natCast_ne_zero.mpr hq) (w / a₀.2)
    refine hfib _ ((he ⟨x, hUN hxU⟩ (e.symm _)).2 ⟨η, ?_⟩)
    rw [e.apply_symm_apply, ← ha₀]
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp [solidTorusAct, h0]
    · rw [solidTorusAct_snd, hη, div_mul_cancel]
  obtain ⟨V, V', hV, -, hzV, huniv, hVG⟩ := generalized_tube_lemma
    (isCompact_singleton (x := a₀.1)) (isCompact_univ (X := Circle)) (n := G)
    (hU.preimage (continuous_subtype_val.comp e.symm.continuous))
    (by rintro ⟨z, w⟩ ⟨hz, -⟩; obtain rfl : z = a₀.1 := hz; exact hcore w)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hV _ (hzV rfl)
  set r := min r₀ 1
  have hr : 0 < r := lt_min hr₀ one_pos
  have hlt : ∀ z, ‖discMap 0 r z‖ < r := fun z => by
    simpa using mem_ball.1 (discMap_mem_ball 0 hr z)
  let h : ℂ → closedBall (0 : ℂ) 1 := fun z =>
    ⟨discMap 0 r z, mem_closedBall_zero_iff.2 ((hlt z).le.trans (min_le_right _ _))⟩
  let ψ : ℂ × Circle → closedBall (0 : ℂ) 1 × Circle := fun a => (h a.1, a.2 * a₀.2)
  have hψ : IsOpenEmbedding ψ := (isOpenEmbedding_closedBall_of_lt (h := h)
    (isOpenEmbedding_discMap _ hr)).prodMap (Homeomorph.mulRight a₀.2).isOpenEmbedding
  have hψU : ∀ a, (e.symm (ψ a) : M) ∈ U := fun a => by
    refine hVG ⟨hball ?_, huniv (mem_univ _)⟩
    rw [mem_ball, Subtype.dist_eq, h0, dist_zero_right]
    exact (hlt a.1).trans_le (min_le_left _ _)
  have hcomm : ∀ θ a, solidTorusAct p q θ (ψ a) = ψ (tubeAct p q θ a) := fun θ a => by
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact (discMap_mul (mul_zero _) a.1).symm
    · simp [ψ, solidTorusAct_snd, tubeAct, mul_assoc]
  refine ⟨p, q, _, S.isTube_of_model hsat he hU hUN hpq hq hψ hψU
    (fun a b => by simp only [hcomm]), ?_⟩
  have h1 : ψ (0, 1) = a₀ := by
    refine Prod.ext (Subtype.ext ?_) (one_mul _)
    rw [h0]
    exact discMap_zero _ _
  simp only [h1, ha₀, Homeomorph.symm_apply_apply]

/-- The closed discs of the chart of a tube lie under solid tori. -/
private theorem nonempty_homeomorph_of_isTube [T2Space M] {p : ℤ} {q : ℕ} {φ : ℂ × Circle → M}
    (hφ : S.IsTube p q φ) {c : ℂ → Quotient S.fibres} (hc : IsOpenEmbedding c)
    (hcφ : ∀ a, c (tubeProj p q a) = S.fibreMk (φ a)) (hcr : S.fibreMk ⁻¹' range c = range φ)
    {σ : ℝ} (hσ : 0 < σ) :
    Nonempty (closedBall (0 : ℂ) 1 × Circle ≃ₜ
      ↥(S.fibreMk ⁻¹' (c '' closedBall 0 σ))) := by
  have : CompactSpace ↥(closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  set ρ : ℝ := σ ^ (q : ℝ)⁻¹
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hσ _
  have hρq : ρ ^ q = σ := Real.rpow_inv_natCast_pow hσ.le hφ.ne_zero
  have hmem : ∀ a : ℂ × Circle, S.fibreMk (φ a) ∈ c '' closedBall 0 σ ↔ ‖a.1‖ ≤ ρ := fun a => by
    rw [← hcφ, hc.injective.mem_set_image, mem_closedBall_zero_iff, norm_tubeProj, ← hρq]
    exact pow_le_pow_iff_left₀ (norm_nonneg _) hρ.le hφ.ne_zero
  have hn : ∀ z : closedBall (0 : ℂ) 1, ‖ρ • (z : ℂ)‖ ≤ ρ := fun z => by
    rw [norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.1 z.2)
  let H : closedBall (0 : ℂ) 1 × Circle → ↥(S.fibreMk ⁻¹' (c '' closedBall 0 σ)) :=
    fun a => ⟨φ (ρ • (a.1 : ℂ), a.2), (hmem _).2 (hn a.1)⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective H ⟨?_, ?_⟩)
    ((hφ.isOpenEmbedding.continuous.comp (((continuous_subtype_val.const_smul ρ).comp
      continuous_fst).prodMk continuous_snd)).subtype_mk _)⟩
  · rintro ⟨z, w⟩ ⟨z', w'⟩ h
    have h' := hφ.isOpenEmbedding.injective (congrArg Subtype.val h :)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    exact Prod.ext (Subtype.ext (smul_right_injective ℂ hρ.ne' h1)) h2
  · rintro ⟨x, hx⟩
    obtain ⟨⟨z, w⟩, rfl⟩ : x ∈ range φ :=
      hcr ▸ (show S.fibreMk x ∈ range c from image_subset_range _ _ hx)
    refine ⟨(⟨ρ⁻¹ • z, mem_closedBall_zero_iff.2 ?_⟩, w), Subtype.ext ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_le_iff₀ hρ, mul_one]
      exact (hmem (z, w)).1 hx
    · show φ (ρ • ρ⁻¹ • z, w) = φ (z, w)
      rw [smul_inv_smul₀ hρ.ne']

/-- **Discs under solid tori.**  Round an interior point of the space of fibres there is a chart
avoiding the boundary, over whose closed discs the manifold is a solid torus. -/
theorem SeifertFibration.exists_disc_chart [CompactSpace M] (b : Quotient S.fibres)
    (hb : ∀ x, S.fibreMk x = b → x ∉ TopManifold.boundary 3 M) :
    ∃ D : ℂ → Quotient S.fibres, IsOpenEmbedding D ∧ D 0 = b ∧
      (∀ z x, S.fibreMk x = D z → x ∉ TopManifold.boundary 3 M) ∧
      ∀ s : ℝ, 0 < s → Nonempty (closedBall (0 : ℂ) 1 × Circle ≃ₜ
        ↥(S.fibreMk ⁻¹' (D '' closedBall 0 s))) := by
  have := S.isOrientableManifold.t2Space
  have := S.t2Space_fibreSpace
  have hB := S.isTopologicalManifold_fibreSpace
  set C := TopManifold.boundary 2 (Quotient S.fibres)
  have hC : IsClosed C := TopManifold.isClosed_boundary_of_forall_exists_chart
    fun x => hB.exists_halfSpace_chart x
  have hbC : b ∉ C := by
    rw [show C = _ from S.boundary_fibreSpace]
    rintro ⟨x, hx, rfl⟩
    exact hb x rfl hx
  have havoid : ∀ {c : Quotient S.fibres} {x}, c ∉ C → S.fibreMk x = c →
      x ∉ TopManifold.boundary 3 M := fun {c x} hc hx hxb =>
    hc (show c ∈ TopManifold.boundary 2 (Quotient S.fibres) by
      rw [S.boundary_fibreSpace, ← hx]
      exact mem_image_of_mem _ hxb)
  by_cases hreg : ∃ A ∈ 𝓝 b, ∃ (Φ : M × Quotient S.fibres → Circle)
      (Ψ : Quotient S.fibres × Circle → M), IsTrivialPullback S.fibreMk id A Φ Ψ
  · obtain ⟨A, hA, Φ, Ψ, h⟩ := hreg
    have hpl : Surface.IsPlanarAt b := by
      by_contra hn
      exact hbC ((hB.mem_boundary_iff b).2 hn)
    obtain ⟨D, hD, hD0, hDr⟩ := hpl.exists_isOpenEmbedding_complex
      (Filter.inter_mem hA (hC.isOpen_compl.mem_nhds hbC))
    exact ⟨D, hD, hD0, fun z x hx => havoid (hDr (mem_range_self z)).2 hx, fun s hs =>
      nonempty_homeomorph_of_regular S hD h (fun z => (hDr (mem_range_self z)).1) hs⟩
  · obtain ⟨p, q, φ, hφ, hφb⟩ := exists_isTube_of_irregular S hreg
    obtain ⟨c, hc, hcφ, hcr⟩ := hφ.exists_chart
    have hc0 : c 0 = b := by
      rw [← (tubeProj_eq_zero_iff (p := p) hφ.ne_zero).mpr (rfl : ((0, 1) : ℂ × Circle).1 = 0),
        hcφ, hφb]
    obtain ⟨r, hr, hrC⟩ := Metric.isOpen_iff.1 (hC.isOpen_compl.preimage hc.continuous) 0
      (show c 0 ∈ Cᶜ from hc0.symm ▸ hbC)
    refine ⟨c ∘ discMap 0 r, hc.comp (isOpenEmbedding_discMap 0 hr), by simp [discMap_zero, hc0],
      fun z x hx => havoid (hrC (discMap_mem_ball 0 hr z)) hx, fun s hs => ?_⟩
    have himg : discMap 0 r '' closedBall (0 : ℂ) s =
        closedBall 0 (r * s / √(1 + s ^ 2)) := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hz' := mem_closedBall_zero_iff.1 hz
        have hzn := norm_nonneg z
        rw [mem_closedBall_zero_iff, discMap, zero_add, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), mul_assoc, mul_div_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hr.le
        rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
        rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith
      · intro hw
        have hsq : s / √(1 + s ^ 2) < 1 :=
          (div_lt_one (by positivity)).2 (Real.lt_sqrt_of_sq_lt (by linarith))
        have hwr : ‖w‖ < r := (mem_closedBall_zero_iff.1 hw).trans_lt (by
          rw [mul_div_assoc]
          exact mul_lt_of_lt_one_right hr hsq)
        obtain ⟨z, rfl⟩ : w ∈ range (discMap (0 : ℂ) r) := by
          have hwt : w ∈ (OpenPartialHomeomorph.univBall (0 : ℂ) r).target := by
            rwa [OpenPartialHomeomorph.univBall_target _ hr, mem_ball_zero_iff]
          exact ⟨_, (congrFun (discMap_eq_univBall 0 hr) _).trans
            ((OpenPartialHomeomorph.univBall (0 : ℂ) r).right_inv hwt)⟩
        refine mem_image_of_mem _ (mem_closedBall_zero_iff.2 ?_)
        rw [mem_closedBall_zero_iff, discMap, zero_add, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), mul_assoc, mul_div_assoc,
          mul_le_mul_iff_of_pos_left hr, inv_mul_eq_div,
          div_le_div_iff₀ (by positivity) (by positivity),
          ← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hw
        exact (sq_le_sq₀ (norm_nonneg _) hs.le).1 (by nlinarith)
    rw [image_comp, himg]
    exact nonempty_homeomorph_of_isTube S hφ hc hcφ hcr (by positivity)

end Manifold3

end
