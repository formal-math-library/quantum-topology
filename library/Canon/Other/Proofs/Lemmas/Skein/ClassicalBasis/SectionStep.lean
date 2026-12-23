import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SectionLemmas

/-!
# A small step between two sections

Two close sections of a graph region with the same germs at the sides differ by a family of
fibrewise diffeomorphisms of the band that are the identity near the bounds and near the sides.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- A cutoff on the unit interval that is one off the margins `τ` and zero near the ends. -/
def marginCutoff (τ r : ℝ) : ℝ :=
  Real.smoothTransition ((2 * r - τ) / τ) * Real.smoothTransition ((2 * (1 - r) - τ) / τ)

lemma marginCutoff_eq_one {τ r : ℝ} (hτ : 0 < τ) (h1 : τ ≤ r) (h2 : r ≤ 1 - τ) :
    marginCutoff τ r = 1 := by
  rw [marginCutoff, Real.smoothTransition.one_of_one_le ((one_le_div hτ).2 (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div hτ).2 (by linarith)), one_mul]

lemma marginCutoff_eq_zero {τ r : ℝ} (hτ : 0 < τ) (h : r ≤ τ / 2 ∨ 1 - τ / 2 ≤ r) :
    marginCutoff τ r = 0 := by
  rcases h with h | h
  · rw [marginCutoff, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le), zero_mul]
  · rw [marginCutoff, Real.smoothTransition.zero_of_nonpos (x := (2 * (1 - r) - τ) / τ)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hτ.le), mul_zero]

lemma contDiff_marginCutoff (τ : ℝ) : ContDiff ℝ ∞ (marginCutoff τ) := by
  unfold marginCutoff
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma exists_bound_marginCutoff (τ : ℝ) : ∃ L > 0,
    (∀ r ∈ Icc (0 : ℝ) 1, |deriv (marginCutoff τ) r| ≤ L) ∧
    ∀ r ∈ Icc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1,
      |marginCutoff τ r - marginCutoff τ r'| ≤ L * |r - r'| := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((contDiff_marginCutoff τ).continuous_deriv (by simp)).continuousOn
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun r hr => (hC r hr).trans (le_max_left _ _),
    fun r hr r' hr' => ?_⟩
  exact (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => ((contDiff_marginCutoff τ).differentiable (by simp)).differentiableAt)
    (fun x hx => (hC x hx).trans (le_max_left _ _)) hr' hr

lemma contDiffOn_planePoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    {s : Set E} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun x => planePoint (f x) (g x)) s :=
  contDiffOn_euclidean.2 fun i => by fin_cases i <;> simp [hf, hg]

lemma hasDerivWithinAt_planePoint {f g : ℝ → ℝ} {f' g' : ℝ} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f f' s t) (hg : HasDerivWithinAt g g' s t) :
    HasDerivWithinAt (fun x => planePoint (f x) (g x)) (planePoint f' g') s t := by
  have h : HasDerivWithinAt (fun x => ![f x, g x]) ![f', g'] s t :=
    hasDerivWithinAt_pi.2 fun i => by fin_cases i <;> assumption
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp_hasDerivWithinAt
    t h

lemma planePoint_smul (c u v : ℝ) : c • planePoint u v = planePoint (c * u) (c * v) :=
  by ext i; fin_cases i <;> simp [planePoint]

namespace GraphRegion

/-- Two sections so close, relative to the width and to the slope of the cutoff of margin `τ`,
that the fibrewise shift from one to the other is injective. -/
structure IsSmallStep (R : GraphRegion S) (g g' : ℝ → ℝ) (τ : ℝ) : Prop where
  isSection : R.IsSection g
  isSection' : R.IsSection g'
  pos : 0 < τ
  margin : ∀ u ∈ Ioc R.a R.b, τ * R.width u ≤ g u - R.lo u ∧ τ * R.width u ≤ R.hi u - g u
  lipschitz : ∀ u ∈ Ioo R.a R.b, ∀ r ∈ Icc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1,
    |(g' u - g u) * (marginCutoff τ r - marginCutoff τ r')| ≤ R.width u / 2 * |r - r'|
  slope : ∀ u ∈ Ioo R.a R.b, ∀ r ∈ Icc (0 : ℝ) 1,
    |(g' u - g u) * deriv (marginCutoff τ) r| ≤ R.width u / 2
  right_germ : g =ᶠ[𝓝[Icc R.a R.b] R.b] g'
  left_germ : R.lo R.a < R.hi R.a → g =ᶠ[𝓝[Icc R.a R.b] R.a] g'

variable (R : GraphRegion S) (g g' : ℝ → ℝ) (τ : ℝ)

/-- The height of a point in the band, from zero at the lower bound to one at the upper. -/
def relHeight (z : (EuclideanSpace ℝ (Fin 2))) : ℝ := (z 1 - R.lo (z 0)) / R.width (z 0)

/-- The fibrewise shift from one section towards another, cut off at the margins. -/
def stepMap (s : ℝ) (z : (EuclideanSpace ℝ (Fin 2))) : EuclideanSpace ℝ (Fin 2) :=
  planePoint (z 0)
    (z 1 + Real.smoothTransition s * (g' (z 0) - g (z 0)) * marginCutoff τ (R.relHeight z))

variable {R g g' τ}

lemma width_pos_of_mem {z : (EuclideanSpace ℝ (Fin 2))} (hz : z ∈ bandRegion R.a R.b R.lo R.hi) :
    0 < R.width (z 0) :=
  R.width_pos (Ioo_subset_Ioc_self hz.1)

lemma relHeight_mem {z : (EuclideanSpace ℝ (Fin 2))} (hz : z ∈ bandRegion R.a R.b R.lo R.hi) :
    R.relHeight z ∈ Icc (0 : ℝ) 1 :=
  ⟨(div_pos (sub_pos.2 hz.2.1) (R.width_pos_of_mem hz)).le,
    (div_le_one (R.width_pos_of_mem hz)).2 (by rw [GraphRegion.width]; linarith [hz.2.2])⟩

lemma stepMap_zero (z : (EuclideanSpace ℝ (Fin 2))) : R.stepMap g g' τ 0 z = z := by
  simp [stepMap, Real.smoothTransition.zero, GraphRegion.planePoint_eta]

namespace IsSmallStep

variable (h : R.IsSmallStep g g' τ)
include h

lemma abs_shift_le (s : ℝ) {u : ℝ} (hu : u ∈ Ioo R.a R.b) {r r' : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hr' : r' ∈ Icc (0 : ℝ) 1) :
    |Real.smoothTransition s * (g' u - g u) * (marginCutoff τ r - marginCutoff τ r')| ≤
      R.width u / 2 * |r - r'| := by
  rw [mul_assoc, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg s)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one s)).trans
    (h.lipschitz u hu r hr r' hr')

/-- The shift maps the band into itself. -/
lemma mapsTo (s : ℝ) :
    MapsTo (R.stepMap g g' τ s) (bandRegion R.a R.b R.lo R.hi) (bandRegion R.a R.b R.lo R.hi) := by
  intro z hz
  have hτ := h.pos
  refine ⟨by simpa [stepMap] using hz.1, ?_⟩
  simp only [stepMap, planePoint_apply_zero, planePoint_apply_one]
  have hW' := R.width_pos_of_mem hz
  set ρ := R.relHeight with hρ
  have hv : ρ z * R.width (z 0) = z 1 - R.lo (z 0) := div_mul_cancel₀ _ hW'.ne'
  by_cases hr : ρ z ≤ τ / 2 ∨ 1 - τ / 2 ≤ ρ z
  · rw [marginCutoff_eq_zero hτ hr, mul_zero, add_zero]; exact hz.2
  rw [not_or, not_le, not_le] at hr
  have hρz := R.relHeight_mem hz
  rw [← hρ] at hρz
  have hτ2 : τ / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hr.1, hρz.2]⟩
  have hτ2' : 1 - τ / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.2, hρz.1], by linarith⟩
  have h1 := h.abs_shift_le s hz.1 hρz hτ2
  have h2 := h.abs_shift_le s hz.1 hρz hτ2'
  rw [marginCutoff_eq_zero hτ (.inl le_rfl), sub_zero, abs_of_pos (sub_pos.2 hr.1)] at h1
  rw [marginCutoff_eq_zero hτ (.inr le_rfl), sub_zero, abs_of_neg (sub_neg.2 hr.2)] at h2
  constructor
  · nlinarith [(abs_le.1 h1).1, hv, hW', hr.1]
  · have : R.hi (z 0) = R.lo (z 0) + R.width (z 0) := by rw [GraphRegion.width]; ring
    nlinarith [(abs_le.1 h2).2, hv, hW', hr.2, this]

/-- The shift is injective on the band. -/
lemma injOn (s : ℝ) : InjOn (R.stepMap g g' τ s) (bandRegion R.a R.b R.lo R.hi) := by
  intro z hz z' hz' e
  have e0 : z 0 = z' 0 := by
    simpa [stepMap] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) e
  have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) e
  simp only [stepMap, planePoint_apply_one, ← e0] at e1
  have hW' := R.width_pos_of_mem hz
  set ρ := R.relHeight with hρ
  have hr : z 1 - z' 1 = (ρ z - ρ z') * R.width (z 0) := by
    simp only [hρ, relHeight, ← e0]; field_simp; ring
  have h1 := h.abs_shift_le s hz.1 (R.relHeight_mem hz) (R.relHeight_mem hz')
  rw [← hρ] at h1
  have h2 : |(ρ z - ρ z') * R.width (z 0)| ≤ R.width (z 0) / 2 * |ρ z - ρ z'| := by
    refine le_of_eq_of_le ?_ h1
    rw [← hr, ← abs_neg]; congr 1; linarith [e1]
  rw [abs_mul, abs_of_pos hW'] at h2
  have h3 : ρ z = ρ z' := by
    have h0 : |ρ z - ρ z'| = 0 := le_antisymm (by nlinarith [hW']) (abs_nonneg _)
    linarith [abs_eq_zero.1 h0]
  rw [← GraphRegion.planePoint_eta z, ← GraphRegion.planePoint_eta z', e0,
    show z 1 = z' 1 by rw [h3, sub_self, zero_mul] at hr; linarith]

lemma contDiffOn : ContDiffOn ℝ ∞ (Function.uncurry (R.stepMap g g' τ))
    (univ ×ˢ bandRegion R.a R.b R.lo R.hi) := by
  have hproj : ∀ k : Fin 2, ContDiffOn ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin 2)) => p.2 k)
      (univ ×ˢ bandRegion R.a R.b R.lo R.hi) := fun k =>
    ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_snd).contDiffOn
  have hsub : MapsTo (fun p : ℝ × (EuclideanSpace ℝ (Fin 2)) => p.2 0) (univ ×ˢ bandRegion R.a R.b
    R.lo R.hi)
      (Icc R.a R.b) := fun p hp => Ioo_subset_Icc_self hp.2.1
  have hlo := R.contDiffOn_lo.comp (hproj 0) hsub
  refine contDiffOn_planePoint (hproj 0) ((hproj 1).add
    (((Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn.mul
      ((h.isSection'.1.sub h.isSection.1).comp (hproj 0) hsub)).mul
    ((contDiff_marginCutoff τ).comp_contDiffOn
      (((hproj 1).sub hlo).div ((R.contDiffOn_hi.comp (hproj 0) hsub).sub hlo) ?_))))
  exact fun p hp => (R.width_pos_of_mem hp.2).ne'

/-- The shift is an immersion of the band. -/
lemma injective_fderiv (s : ℝ) {z : (EuclideanSpace ℝ (Fin 2))} (hz : z ∈ bandRegion R.a R.b R.lo
    R.hi) :
    Function.Injective (fderiv ℝ (R.stepMap g g' τ s) z) := by
  set G := R.stepMap g g' τ
  set ρ := R.relHeight with hρ
  have hd : DifferentiableAt ℝ (G s) z :=
    ((h.contDiffOn.contDiffAt ((isOpen_univ.prod R.isOpen_bandRegion).mem_nhds ⟨trivial,
      hz⟩)).comp z
      (f := fun w : EuclideanSpace ℝ (Fin 2) => (s, w)) (contDiffAt_const.prodMk
        contDiffAt_id)).differentiableAt
      (by simp)
  -- the derivative along the fibre
  set q := Real.smoothTransition s * (g' (z 0) - g (z 0)) * (deriv (marginCutoff τ) (ρ z) /
    R.width (z 0))
  have hline : HasDerivAt (fun t : ℝ => G s (z + t • planePoint 0 1)) (planePoint 0 (1 + q)) 0 := by
    have he : (fun t : ℝ => G s (z + t • planePoint 0 1)) = fun t => planePoint (z 0)
        (z 1 + t + Real.smoothTransition s * (g' (z 0) - g (z 0)) *
          marginCutoff τ ((z 1 + t - R.lo (z 0)) / R.width (z 0))) := by
      funext t; simp [G, stepMap, relHeight, planePoint_smul]
    rw [he]
    have h1 : HasDerivAt (fun t : ℝ => (z 1 + t - R.lo (z 0)) / R.width (z 0))
        (1 / R.width (z 0)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add (z 1)).sub_const _).div_const _
    have h2 : HasDerivAt (fun t : ℝ => marginCutoff τ ((z 1 + t - R.lo (z 0)) / R.width (z 0)))
        (deriv (marginCutoff τ) (ρ z) * (1 / R.width (z 0))) 0 := by
      have hm := ((contDiff_marginCutoff τ).differentiable (by simp) (ρ z)).hasDerivAt.comp_of_eq
        (0 : ℝ) h1 (by simp [hρ, relHeight])
      simpa [Function.comp_def] using hm
    refine hasDerivWithinAt_univ.1 (hasDerivWithinAt_planePoint (hasDerivWithinAt_const _ _ _) ?_)
    exact ((((hasDerivAt_id (0 : ℝ)).const_add (z 1)).add (h2.const_mul _)).congr_deriv
      (by simp [q, div_eq_mul_inv])).hasDerivWithinAt
  have hcol : fderiv ℝ (G s) z (planePoint 0 1) = planePoint 0 (1 + q) := by
    have := (hd.hasFDerivAt (x := z)).comp_hasDerivAt_of_eq (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).smul_const (planePoint 0 1)).const_add z) (by simp)
    simpa using this.unique hline
  have hfst : ∀ v, fderiv ℝ (G s) z v 0 = v 0 := fun v => by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp z hd.hasFDerivAt
    have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => G s w 0) (EuclideanSpace.proj (𝕜
      := ℝ) (0 : Fin 2)) z := by
      simpa [G, stepMap] using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    exact DFunLike.congr_fun (h1.unique h2) v
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv0 : v 0 = 0 := by rw [← hfst v, hv]; rfl
  have hveq : v = v 1 • planePoint 0 1 := by ext k; fin_cases k <;> simp [hv0, planePoint]
  rw [hveq, map_smul, hcol] at hv
  have hq : -(1 / 2) ≤ q := by
    have h0 : -(R.width (z 0) / 2) ≤
        Real.smoothTransition s * ((g' (z 0) - g (z 0)) * deriv (marginCutoff τ) (ρ z)) := by
      have h3 := abs_le.1 (h.slope _ hz.1 _ (hρ ▸ R.relHeight_mem hz))
      have h4 := Real.smoothTransition.nonneg s
      have h5 := Real.smoothTransition.le_one s
      nlinarith [h3.1, R.width_pos_of_mem hz]
    have hW' := R.width_pos_of_mem hz
    simp only [q, mul_div_assoc']
    rw [le_div_iff₀ hW']
    linarith
  have h2 : v 1 * (1 + q) = 0 := by
    simpa [planePoint] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hv
  rw [hveq, (mul_eq_zero.1 h2).resolve_right (by linarith), zero_smul]

/-- Near the graph of the first section the cutoff is one. -/
lemma stepMap_graph (s : ℝ) {u : ℝ} (hu : u ∈ Ioo R.a R.b) :
    R.stepMap g g' τ s (planePoint u (g u)) =
      planePoint u (g u + Real.smoothTransition s * (g' u - g u)) := by
  have hW' := R.width_pos (Ioo_subset_Ioc_self hu)
  have hm := h.margin u (Ioo_subset_Ioc_self hu)
  have h1 : marginCutoff τ (R.relHeight (planePoint u (g u))) = 1 := by
    refine marginCutoff_eq_one h.pos ?_ ?_ <;>
      simp only [relHeight, planePoint_apply_zero, planePoint_apply_one]
    · rw [le_div_iff₀ hW']; linarith
    · rw [div_le_iff₀ hW', GraphRegion.width]; rw [GraphRegion.width] at hm; linarith
  simp [stepMap, h1]

/-- The shift is fixed off a compact set which meets the unmarked interior only in the region. -/
lemma exists_support : ∃ K : Set S.carrier, IsCompact K ∧
    K ∩ S.freePoints ⊆ R.carrier ∧ ∀ s, ∀ z ∈ bandRegion R.a R.b R.lo R.hi,
      R.coords.invFun z ∉ K → R.stepMap g g' τ s z = z := by
  obtain ⟨η, hη, hηb⟩ := Metric.mem_nhdsWithin_iff.1 h.right_germ
  obtain ⟨η', hη', hηa⟩ : ∃ η' > 0, R.lo R.a < R.hi R.a →
      ∀ u ∈ Icc R.a R.b, u < R.a + η' → g u = g' u := by
    by_cases hop : R.lo R.a < R.hi R.a
    · obtain ⟨η', hη', h'⟩ := Metric.mem_nhdsWithin_iff.1 (h.left_germ hop)
      exact ⟨η', hη', fun _ u hu hlt => h' ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu.1)]; linarith, hu⟩⟩
    · exact ⟨1, one_pos, fun h' => absurd h' hop⟩
  have hb' : ∀ u ∈ Icc R.a R.b, R.b - η < u → g u = g' u := fun u hu hlt => hηb ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hu.2)]; linarith, hu⟩
  have hτ := h.pos
  set lim : ℝ := if R.lo R.a < R.hi R.a then R.a + η' else R.a
  set Kp : Set (EuclideanSpace ℝ (Fin 2)) := R.closedBand ∩
    {z | lim ≤ z 0 ∧ z 0 ≤ R.b - η ∧ τ / 2 * R.width (z 0) ≤ z 1 - R.lo (z 0) ∧
      τ / 2 * R.width (z 0) ≤ R.hi (z 0) - z 1}
  have hKp : IsCompact Kp := by
    have hc : ∀ k : Fin 2, Continuous fun z : EuclideanSpace ℝ (Fin 2) => z k :=
      GraphRegion.continuous_apply
    have hm : MapsTo (fun z : EuclideanSpace ℝ (Fin 2) => z 0) R.closedBand (Icc R.a R.b) := fun
      z hz => hz.1
    have hl := R.contDiffOn_lo.continuousOn.comp (hc 0).continuousOn hm
    have hh := R.contDiffOn_hi.continuousOn.comp (hc 0).continuousOn hm
    refine R.isCompact_closedBand.of_isClosed_subset ?_ inter_subset_left
    have hf : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 2) => (z 0, z 1 - R.lo (z 0) - τ / 2 *
      (R.hi (z 0) - R.lo (z
      0)),
        R.hi (z 0) - z 1 - τ / 2 * (R.hi (z 0) - R.lo (z 0)))) R.closedBand :=
      (hc 0).continuousOn.prodMk ((((hc 1).continuousOn.sub hl).sub
        (continuousOn_const.mul (hh.sub hl))).prodMk
        ((hh.sub (hc 1).continuousOn).sub (continuousOn_const.mul (hh.sub hl))))
    convert hf.preimage_isClosed_of_isClosed R.isCompact_closedBand.isClosed
      ((isClosed_Icc (a := lim) (b := R.b - η)).prod (isClosed_Ici.prod isClosed_Ici) :
        IsClosed (Icc lim (R.b - η) ×ˢ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))) using 1
    ext z
    simp [Kp, GraphRegion.width, and_assoc]
  refine ⟨R.coords.invFun '' Kp, hKp.image_of_continuousOn
    (R.coords.contMDiffOn_invFun.continuousOn.mono
    (inter_subset_left.trans R.closedBand_subset_target)), ?_, ?_⟩
  · rintro _ ⟨⟨z, ⟨hz, h1, h2, h3, h4⟩, rfl⟩, hfree⟩
    refine ⟨z, ?_, rfl⟩
    have hu : z 0 ∈ Ioo R.a R.b := by
      refine ⟨lt_of_le_of_ne hz.1.1 fun h0 => ?_, by linarith⟩
      by_cases hop : R.lo R.a < R.hi R.a
      · simp [lim, hop] at h1; linarith
      · refine hfree.2 ?_
        obtain ⟨hcl, hm, -⟩ := R.left_end.resolve_left hop
        have hz1 := hz.2
        rw [← h0, ← hcl] at hz1
        rw [← GraphRegion.planePoint_eta z, ← h0, le_antisymm hz1.2 hz1.1]
        exact hm
    have hW' := R.width_pos (Ioo_subset_Ioc_self hu)
    exact ⟨hu, by nlinarith, by nlinarith⟩
  · intro s z hz hn
    have hzK : z ∉ Kp := fun h' => hn ⟨z, h', rfl⟩
    suffices hzero : g' (z 0) - g (z 0) = 0 ∨ marginCutoff τ (R.relHeight z) = 0 by
      show planePoint _ _ = z
      rcases hzero with h' | h' <;> simp [h', GraphRegion.planePoint_eta]
    by_contra hne
    rw [not_or] at hne
    refine hzK ⟨R.bandRegion_subset_closedBand hz, ?_, ?_, ?_, ?_⟩
    · by_cases hop : R.lo R.a < R.hi R.a
      · simp only [lim, if_pos hop]
        by_contra h'
        exact hne.1 (sub_eq_zero.2 (hηa hop _ (Ioo_subset_Icc_self hz.1) (not_le.1 h')).symm)
      · simpa [lim, hop] using hz.1.1.le
    · by_contra h'
      exact hne.1 (sub_eq_zero.2 (hb' _ (Ioo_subset_Icc_self hz.1) (not_le.1 h')).symm)
    · by_contra h'
      refine hne.2 (marginCutoff_eq_zero hτ (.inl ?_))
      simp only [relHeight]; rw [div_le_iff₀ (R.width_pos_of_mem hz)]; linarith [not_le.1 h']
    · by_contra h'
      refine hne.2 (marginCutoff_eq_zero hτ (.inr ?_))
      simp only [relHeight]; rw [le_div_iff₀ (R.width_pos_of_mem hz)]
      rw [GraphRegion.width] at h' ⊢
      linarith [not_le.1 h']

end IsSmallStep

end GraphRegion

end Canon.MarkedSurface

end
