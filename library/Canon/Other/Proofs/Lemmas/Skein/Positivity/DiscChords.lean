import Canon.Other.Proofs.Lemmas.DiagramAlgebra.SpinWeight
import Canon.Other.Proofs.Lemmas.Topology.InterlacedChords
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PuncturePolar
import Canon.Other.Proofs.Lemmas.Skein.Positivity.DiscRuns
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The chords of a diagram in a disc of a window

Almost every circle of a window is transverse to finitely many given diagrams. Each curve then
passes the rim at finitely many parameters, so the rim points can be numbered along the rim. A
diagram without crossings in the disc pairs them without interlacing, as two chords with interlaced
ends would meet.

## Main statements

* `Canon.MarkedSurface.CurveDiagram.exists_isRimTransverse`;
* `Canon.MarkedSurface.CurveDiagram.finite_rimParams`;
* `Canon.MarkedSurface.CurveDiagram.IsRimTransverse.existsUnique_isDiscInterval`;
* `Canon.MarkedSurface.CurveDiagram.exists_rimEnumeration`;
* `Canon.MarkedSurface.CurveDiagram.exists_planarMatching_of_runs`.
-/

noncomputable section

open Set Metric Filter Function MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {φ : EuclideanSpace ℝ (Fin 2) → S.carrier} {r : ℝ}
  {D : CurveDiagram S} {i : Fin D.numCurves}

/-- Between two radii there is one whose circle in the window is transverse to each of finitely
many diagrams. -/
theorem exists_isRimTransverse (hφ : IsPlanarWindow S φ) {ι : Type*} [Finite ι]
    (D : ι → CurveDiagram S) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < r₁) :
    ∃ r ∈ Ioo r₀ r₁, ∀ k, (D k).IsRimTransverse φ r := by
  let g : ∀ k, Fin (D k).numCurves → ℝ → ℝ := fun k i u => ‖invFun φ ((D k).curve i u)‖ ^ 2
  let crit : ∀ k, Fin (D k).numCurves → Set ℝ := fun k i => g k i ''
    {t | t ∈ innerDomain ((D k).isArc i) ∧ (D k).curve i t ∈ range φ ∧ deriv (g k i) t = 0}
  have hcrit : ∀ k i, volume (crit k i) = 0 := fun k i =>
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun _ => (0 : ℝ →L[ℝ] ℝ))
      (fun t ht => by
        have hd : HasDerivAt (g k i) (deriv (g k i) t) t :=
          (((contDiffAt_coord hφ ht.1 ht.2.1).differentiableAt (by simp)).norm_sq ℝ).hasDerivAt
        rw [ht.2.2] at hd
        simpa using hd.hasFDerivAt.hasFDerivWithinAt)
      (fun t _ => by simp [ContinuousLinearMap.det])
  let cross : ι → Set ℝ := fun k => (fun x => ‖invFun φ x‖ ^ 2) '' (D k).crossingPoints
  obtain ⟨q, hq, hqN⟩ : ∃ q ∈ Ioo (r₀ ^ 2) (r₁ ^ 2),
      q ∉ (⋃ k, cross k) ∪ ⋃ k, ⋃ i, crit k i := by
    by_contra! hall
    have h1 : volume ((⋃ k, cross k) ∪ ⋃ k, ⋃ i, crit k i) = 0 := by
      refine measure_union_null ?_ ?_
      · exact (countable_iUnion fun k =>
          ((finite_crossingPoints (D k)).image _).countable).measure_zero _
      · exact measure_iUnion_null fun k => measure_iUnion_null (hcrit k)
    have := measure_mono_null hall h1
    simp only [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at this
    nlinarith
  have hq0 : 0 ≤ q := (sq_nonneg r₀).trans hq.1.le
  refine ⟨√q, ⟨?_, ?_⟩, fun k => ⟨fun z hz hc => hqN ?_, fun i t ht hx hd => hqN ?_⟩⟩
  · rw [← Real.sqrt_sq h0]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hq.1
  · rw [Real.sqrt_lt' (h0.trans_lt h)]
    exact hq.2
  · refine .inl (mem_iUnion.2 ⟨k, φ z, hc, ?_⟩)
    simp only [leftInverse_invFun hφ.2.1 z, mem_sphere_zero_iff_norm.1 hz, Real.sq_sqrt hq0]
  · obtain ⟨z, hz, he⟩ := hx
    refine .inr (mem_iUnion₂.2 ⟨k, i, t, ⟨ht, ⟨z, he⟩, hd⟩, ?_⟩)
    simp only [g, ← he, leftInverse_invFun hφ.2.1 z, mem_sphere_zero_iff_norm.1 hz,
      Real.sq_sqrt hq0]

/-- The squared distance from the centre at a rim point. -/
lemma coord_sq_eq_of_mem_sphere (hφ : IsPlanarWindow S φ) {x : S.carrier}
    (hx : x ∈ φ '' sphere 0 r) : ‖invFun φ x‖ ^ 2 = r ^ 2 := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [leftInverse_invFun hφ.2.1 z, mem_sphere_zero_iff_norm.1 hz]

/-- A parameter of a curve whose point is in the window is an inner one. -/
lemma mem_innerDomain_of_mem_range (hφ : IsPlanarWindow S φ) {t : ℝ}
    (ht : t ∈ paramDomain (D.isArc i)) (hx : D.curve i t ∈ range φ) :
    t ∈ innerDomain (D.isArc i) := by
  rcases mem_innerDomain_or_eq_endParam ht with h | ⟨hi, b, rfl⟩
  · exact h
  · obtain ⟨z, hz⟩ := hx
    exact absurd ((hz ▸ (D.isTransverse.2.2.2.1 i hi b).1 : φ z ∈ S.marked)) (hφ.2.2 z).2.1

/-- A bounded interval of parameters holds finitely many rim parameters. -/
theorem finite_rimParams (hφ : IsPlanarWindow S φ) (hD : D.IsRimTransverse φ r) (a b : ℝ) :
    (Icc a b ∩ paramDomain (D.isArc i) ∩ D.curve i ⁻¹' (φ '' sphere 0 r)).Finite := by
  set Z := Icc a b ∩ paramDomain (D.isArc i) ∩ D.curve i ⁻¹' (φ '' sphere 0 r)
  have hcl : IsClosed (paramDomain (D.isArc i)) := by
    cases D.isArc i <;> simp [paramDomain, isClosed_Icc]
  have hc : IsCompact (Icc a b ∩ paramDomain (D.isArc i)) := isCompact_Icc.inter_right hcl
  have hZ : IsCompact Z := hc.of_isClosed_subset
    (((D.continuousOn_curve i).mono inter_subset_right).preimage_isClosed_of_isClosed
      hc.isClosed ((isCompact_sphere 0 r).image hφ.1.continuous).isClosed) inter_subset_left
  refine hZ.finite (isDiscrete_iff_discreteTopology.2
    (discreteTopology_subtype_iff.2 fun s hs => ?_))
  have hx : D.curve i s ∈ range φ := image_subset_range _ _ hs.2
  have hs' := mem_innerDomain_of_mem_range hφ hs.1.2 hx
  have hd := (((contDiffAt_coord hφ hs' hx).differentiableAt (by simp)).norm_sq ℝ).hasDerivAt
  refine Filter.inf_principal_eq_bot.2 ?_
  filter_upwards [hd.eventually_ne (hD.2 i s hs' hs.2) (c := r ^ 2)] with t ht htZ
  exact ht (coord_sq_eq_of_mem_sphere hφ htZ.2)

/-- The interval across the disc at a rim parameter: it ends there or begins there, and there is
no other. -/
theorem IsRimTransverse.existsUnique_isDiscInterval (hD : D.IsRimTransverse φ r)
    (hφ : IsPlanarWindow S φ) (hr : 0 ≤ r) {t : ℝ} (ht : t ∈ innerDomain (D.isArc i))
    (hx : D.curve i t ∈ φ '' sphere 0 r) :
    ∃! p : ℝ × ℝ, D.IsDiscInterval φ r i p.1 p.2 ∧ (p.1 = t ∨ p.2 = t) := by
  set g : ℝ → ℝ := fun u => ‖invFun φ (D.curve i u)‖ ^ 2
  have hxr : D.curve i t ∈ range φ := image_subset_range _ _ hx
  have hg : HasDerivAt g (deriv g t) t :=
    (((contDiffAt_coord hφ ht hxr).differentiableAt (by simp)).norm_sq ℝ).hasDerivAt
  have hg0 : deriv g t ≠ 0 := hD.2 i t ht hx
  have hgt : g t = r ^ 2 := coord_sq_eq_of_mem_sphere hφ hx
  have hdisj := disjoint_image_ball_sphere (r := r) hφ
  have hrange : ∀ᶠ u in 𝓝 t, u ∈ innerDomain (D.isArc i) ∧ D.curve i u ∈ range φ := by
    have ho : IsOpen (range φ) := hφ.isOpenMap.isOpen_range
    have hp : paramDomain (D.isArc i) ∈ 𝓝 t :=
      mem_of_superset ((isOpen_innerDomain _).mem_nhds ht) (innerDomain_subset _)
    filter_upwards [(isOpen_innerDomain (D.isArc i)).mem_nhds ht,
      ((D.continuousOn_curve i).continuousAt hp).preimage_mem_nhds (ho.mem_nhds hxr)] with u h1 h2
    exact ⟨h1, h2⟩
  have hball : ∀ u, D.curve i u ∈ range φ →
      (D.curve i u ∈ φ '' ball 0 r ↔ g u < g t) := fun u ⟨z, hz⟩ => by
    simp only [hgt, g, ← hz, leftInverse_invFun hφ.2.1 z, hφ.2.1.mem_set_image,
      mem_ball_zero_iff]
    exact ⟨fun h => pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero,
      fun h => lt_of_pow_lt_pow_left₀ 2 hr h⟩
  -- the parameters near `t` on the side `σ` are inside exactly when `g` decreases there
  have hside : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ᶠ h in 𝓝[>] (0 : ℝ),
      t + σ * h ∈ innerDomain (D.isArc i) ∧
        (D.curve i (t + σ * h) ∈ φ '' ball 0 r ↔ σ * deriv g t < 0) := fun σ hσ => by
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have htend : Tendsto (fun h => t + σ * h) (𝓝[>] (0 : ℝ)) (𝓝[≠] t) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
        (((tendsto_id (α := ℝ) (x := 𝓝 0)).const_mul σ).const_add t |>.trans (by simp)),
        eventually_nhdsWithin_of_forall fun h (hh : 0 < h) => by
          rcases hσ with rfl | rfl <;>
          · show t + _ * h ≠ t
            linarith⟩
    have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hsign : ∀ᶠ y in 𝓝 (σ * deriv g t), (y < 0 ↔ σ * deriv g t < 0) := by
      rcases (mul_ne_zero hσ0 hg0).lt_or_gt with h | h
      · filter_upwards [eventually_lt_nhds h] with y hy using iff_of_true hy h
      · filter_upwards [eventually_gt_nhds h] with y hy using iff_of_false hy.le.not_gt h.le.not_gt
    have hs := ((hasDerivAt_iff_tendsto_slope.1 hg).comp htend).const_mul σ
    filter_upwards [self_mem_nhdsWithin, htend.eventually (hrange.filter_mono nhdsWithin_le_nhds),
      hs.eventually hsign] with h hh hu hsl
    refine ⟨hu.1, (hball _ hu.2).trans ?_⟩
    have e : σ * slope g t (t + σ * h) = (g (t + σ * h) - g t) / h := by
      rw [slope_def_field, add_sub_cancel_left]
      field_simp
    simp only [Function.comp_apply, e] at hsl
    rw [← hsl, div_lt_iff₀ (show (0 : ℝ) < h from hh), zero_mul, sub_neg]
  obtain ⟨σ, hσ, hσd⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * deriv g t < 0 := by
    rcases hg0.lt_or_gt with h | h
    · exact ⟨1, .inl rfl, by linarith⟩
    · exact ⟨-1, .inr rfl, by linarith⟩
  -- the interval round a parameter just inside
  obtain ⟨h₁, hh₁, hw⟩ : ∃ h₁ > (0 : ℝ), ∀ h ∈ Ioc 0 h₁,
      D.curve i (t + σ * h) ∈ φ '' ball 0 r ∧ t + σ * h ∈ innerDomain (D.isArc i) := by
    obtain ⟨ε, hε, hsub⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).1 (hside σ hσ)
    exact ⟨ε, hε, fun h hh => ⟨(hsub hh).2.2 hσd, (hsub hh).1⟩⟩
  obtain ⟨hin, hdom⟩ := hw h₁ ⟨hh₁, le_rfl⟩
  rcases exists_isDiscInterval hφ hdom hin with ⟨-, hall⟩ | ⟨a, b, hab, hmem⟩
  · exact absurd (hall t) fun h => hdisj.le_bot ⟨h, hx⟩
  have huniq : ∀ p : ℝ × ℝ, D.IsDiscInterval φ r i p.1 p.2 ∧ (p.1 = t ∨ p.2 = t) →
      p.1 = t ∧ σ = 1 ∨ p.2 = t ∧ σ = -1 := by
    rintro ⟨p, q⟩ ⟨⟨hpq, -, hmid, -, -⟩, he⟩
    have hσ' : ∀ τ : ℝ, τ = 1 ∨ τ = -1 → (∀ᶠ h in 𝓝[>] (0 : ℝ), t + τ * h ∈ Ioo p q) → τ = σ := by
      intro τ hτ hev
      obtain ⟨h, hI, -, hiff⟩ := (hev.and (hside τ hτ)).exists
      have := hiff.1 (hmid hI)
      rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> first | rfl | linarith
    rcases he with e | e <;> dsimp only at e <;> subst e
    · refine .inl ⟨rfl, (hσ' 1 (.inl rfl) ?_).symm⟩
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hpq)] with h hh
      constructor <;> linarith [hh.1, hh.2]
    · refine .inr ⟨rfl, (hσ' (-1) (.inr rfl) ?_).symm⟩
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hpq)] with h hh
      constructor <;> linarith [hh.1, hh.2]
  -- no rim point strictly between `t` and that parameter
  have hend : a = t ∧ σ = 1 ∨ b = t ∧ σ = -1 := by
    rcases hσ with rfl | rfl
    · refine .inl ⟨le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_), rfl⟩
      · refine hdisj.le_bot ⟨?_, hab.2.2.2.1⟩
        simpa using (hw (a - t) ⟨sub_pos.2 h, by linarith [hmem.1]⟩).1
      · exact hdisj.le_bot ⟨hab.2.2.1 ⟨h, by linarith [hmem.2]⟩, hx⟩
    · refine .inr ⟨le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_), rfl⟩
      · exact hdisj.le_bot ⟨hab.2.2.1 ⟨by linarith [hmem.1], h⟩, hx⟩
      · refine hdisj.le_bot ⟨?_, hab.2.2.2.2⟩
        simpa using (hw (t - b) ⟨sub_pos.2 h, by linarith [hmem.2]⟩).1
  refine ⟨(a, b), ⟨hab, hend.imp And.left And.left⟩, fun ⟨p, q⟩ hp => ?_⟩
  -- both intervals have an inner parameter next to `t`
  obtain ⟨hpq, hp'⟩ : p < q ∧ D.IsDiscInterval φ r i p q := ⟨hp.1.1, hp.1⟩
  have hs : ∀ x ∈ Ioo (0 : ℝ) (min (b - a) (q - p)),
      t + σ * x ∈ Ioo a b ∧ t + σ * x ∈ Ioo p q := fun x hx => by
    have h1 := hx.2.trans_le (min_le_left _ _)
    have h2 := hx.2.trans_le (min_le_right _ _)
    rcases hend with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> rcases huniq _ hp with ⟨e', s⟩ | ⟨e', s⟩ <;>
      dsimp only at e' <;> constructor <;> constructor <;> linarith [hx.1]
  obtain ⟨x, hx'⟩ := exists_between (lt_min (sub_pos.2 hab.1) (sub_pos.2 hpq))
  obtain ⟨e1, e2⟩ := hp'.eq_of_mem hφ hab (hs x hx').2 (hs x hx').1
  exact Prod.ext e1 e2

variable (D) in
/-- The rim points of a diagram are finite in number. -/
theorem finite_image_inter_rim (hφ : IsPlanarWindow S φ) (hD : D.IsRimTransverse φ r) :
    (D.image ∩ φ '' sphere 0 r).Finite := by
  refine (finite_iUnion fun j : Fin D.numCurves =>
    (finite_rimParams (i := j) hφ hD 0 1).image (D.curve j)).subset ?_
  rintro _ ⟨hx, hrim⟩
  obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨k, hk, hkd, hke⟩ := exists_unit_translate j
    (mem_innerDomain_of_mem_range hφ hu (image_subset_range _ _ hrim))
  exact mem_iUnion.2 ⟨j, u + k, ⟨⟨hk, innerDomain_subset _ hkd⟩,
    show D.curve j (u + k) ∈ _ from hke.symm ▸ hrim⟩, hke⟩

omit D i in
omit D i in
lemma polarPlane_mem_sphere (hr : 0 ≤ r) (θ : ℝ) : polarPlane r θ ∈ sphere 0 r := by
  rw [mem_sphere_zero_iff_norm, norm_polarPlane, abs_of_nonneg hr]

omit D i in
lemma exists_polarPlane_eq {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ sphere 0 r) :
    ∃ θ ∈ Ico 0 (2 * Real.pi), polarPlane r θ = z := by
  rcases eq_or_ne r 0 with rfl | hr
  · refine ⟨0, ⟨le_rfl, Real.two_pi_pos⟩, ?_⟩
    rw [norm_eq_zero.1 (mem_sphere_zero_iff_norm.1 hz)]
    ext m
    fin_cases m <;> simp [polarPlane, planePoint_zero, planePoint_one]
  have hn : z 0 ^ 2 + z 1 ^ 2 = r ^ 2 := by
    rw [← mem_sphere_zero_iff_norm.1 hz, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  set w : ℂ := ⟨z 0 / r, z 1 / r⟩
  have hw : ‖w‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
    simp only [w]
    field_simp
    linarith
  have hw0 : w ≠ 0 := fun e => by simp [e] at hw
  refine ⟨toIcoMod Real.two_pi_pos 0 (Complex.arg w), by
    simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg w), ?_⟩
  have hc := Complex.cos_arg hw0
  have hs := Complex.sin_arg w
  rw [hw, div_one] at hc hs
  rw [polarPlane, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, Real.cos_sub_int_mul_two_pi,
    Real.sin_sub_int_mul_two_pi, hc, hs]
  ext m
  fin_cases m <;> simp [w, planePoint_zero, planePoint_one, mul_div_cancel₀ _ hr]

variable (D) in
/-- The rim points of a diagram are numbered along the rim. -/
theorem exists_rimEnumeration (hφ : IsPlanarWindow S φ) (hr : 0 < r)
    (hD : D.IsRimTransverse φ r) :
    ∃ (l : ℕ) (θ : Fin l → ℝ), StrictMono θ ∧ (∀ a, θ a ∈ Ico 0 (2 * Real.pi)) ∧
      Injective (fun a => φ (polarPlane r (θ a))) ∧
      range (fun a => φ (polarPlane r (θ a))) = D.image ∩ φ '' sphere 0 r := by
  have hinj : InjOn (fun θ => φ (polarPlane r θ)) (Ico 0 (2 * Real.pi)) := by
    intro a ha b hb e
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) (hφ.2.1 e)
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) (hφ.2.1 e)
    simp only [polarPlane, planePoint_zero, planePoint_one,
      mul_right_inj' hr.ne'] at h0 h1
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h0 h1)
    have h2 := Real.two_pi_pos
    have hk0 : k = 0 := by
      have hlt : (k : ℝ) < 1 := by nlinarith [ha.2, hb.1]
      have hgt : (-1 : ℝ) < k := by nlinarith [ha.1, hb.2]
      have h1 : k < 1 := by exact_mod_cast hlt
      have h2 : -1 < k := by exact_mod_cast hgt
      omega
    rw [hk0, Int.cast_zero, mul_zero, sub_eq_zero] at hk
    exact hk
  set A := Ico (0 : ℝ) (2 * Real.pi) ∩ (fun θ => φ (polarPlane r θ)) ⁻¹' D.image
  have hA : A.Finite := Finite.of_finite_image ((finite_image_inter_rim D hφ hD).subset
    (image_subset_iff.2 fun θ hθ => ⟨hθ.2, mem_image_of_mem φ (polarPlane_mem_sphere hr.le θ)⟩))
    (hinj.mono inter_subset_left)
  refine ⟨hA.toFinset.card, hA.toFinset.orderEmbOfFin rfl, OrderEmbedding.strictMono _,
    fun a => ?_, fun a b e => ?_, ?_⟩
  · exact (hA.mem_toFinset.1 (Finset.orderEmbOfFin_mem _ _ a)).1
  · exact (hA.toFinset.orderEmbOfFin rfl).injective (hinj
      (hA.mem_toFinset.1 (Finset.orderEmbOfFin_mem _ _ a)).1
      (hA.mem_toFinset.1 (Finset.orderEmbOfFin_mem _ _ b)).1 e)
  · refine (range_comp (fun θ => φ (polarPlane r θ)) _).trans ?_
    rw [Finset.range_orderEmbOfFin, hA.coe_toFinset]
    ext x
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      exact ⟨hθ.2, mem_image_of_mem φ (polarPlane_mem_sphere hr.le θ)⟩
    · rintro ⟨hx, z, hz, rfl⟩
      obtain ⟨θ, hθ, rfl⟩ := exists_polarPlane_eq hz
      exact ⟨θ, ⟨hθ, hx⟩, rfl⟩

/-- A point of a window in the coordinate in which the disc is the unit disc. -/
def discCoord (φ : EuclideanSpace ℝ (Fin 2) → S.carrier) (r : ℝ) (x : S.carrier) : ℂ :=
  r⁻¹ • Complex.orthonormalBasisOneI.repr.symm (invFun φ x)

omit D i in
lemma norm_discCoord (hr : 0 ≤ r) (x : S.carrier) :
    ‖discCoord φ r x‖ = ‖invFun φ x‖ / r := by
  rw [discCoord, norm_smul, LinearIsometryEquiv.norm_map, norm_inv, Real.norm_of_nonneg hr,
    div_eq_inv_mul]

omit D i in
lemma discCoord_polarPlane (hφ : IsPlanarWindow S φ) (hr : r ≠ 0) (θ : ℝ) :
    discCoord φ r (φ (polarPlane r θ)) = Complex.exp (θ * Complex.I) := by
  rw [discCoord, leftInverse_invFun hφ.2.1, ← map_smul]
  apply Complex.orthonormalBasisOneI.repr.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext m
  fin_cases m <;> simp [polarPlane, planePoint_zero, planePoint_one, hr,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- A span across the disc in the coordinate, over the unit interval. -/
lemma IsSpan.chord (hφ : IsPlanarWindow S φ) (hr : 0 < r) {s t : ℝ}
    (h : D.IsSpan (φ '' ball 0 r) (φ '' ball 0 r) (φ '' ball 0 r) i s t)
    (hs : D.curve i s ∈ φ '' sphere 0 r) (ht : D.curve i t ∈ φ '' sphere 0 r) :
    let u := fun x => discCoord φ r (D.curve i (s + (t - s) * x))
    ContinuousOn u (Icc 0 1) ∧ (∀ x ∈ Ioo (0 : ℝ) 1, s + (t - s) * x ∈ uIoo s t ∧ ‖u x‖ < 1) ∧
      ‖u 0‖ = 1 ∧ ‖u 1‖ = 1 := by
  intro u
  have hI : ∀ x ∈ Icc (0 : ℝ) 1, s + (t - s) * x ∈ uIcc s t := fun x hx => by
    rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨x, hx, by simp [mul_comm]⟩
  have hO : ∀ x ∈ Ioo (0 : ℝ) 1, s + (t - s) * x ∈ uIoo s t := fun x hx => by
    rcases h.1.lt_or_gt with e | e
    · exact mem_uIoo_of_lt (by nlinarith [hx.1]) (by nlinarith [hx.2])
    · exact mem_uIoo_of_gt (by nlinarith [hx.2]) (by nlinarith [hx.1])
  have hn : ∀ {y}, D.curve i y ∈ φ '' sphere 0 r → ‖discCoord φ r (D.curve i y)‖ = 1 := by
    rintro y ⟨z, hz, e⟩
    rw [norm_discCoord hr.le, ← e, leftInverse_invFun hφ.2.1 z, mem_sphere_zero_iff_norm.1 hz,
      div_self hr.ne']
  refine ⟨fun x hx => ?_, fun x hx => ⟨hO x hx, ?_⟩, by simpa [u] using hn hs,
    by simpa [u] using hn ht⟩
  · have hrange : D.curve i (s + (t - s) * x) ∈ range φ := by
      rcases hx.1.eq_or_lt with rfl | h0
      · exact image_subset_range _ _ (by rw [mul_zero, add_zero]; exact hs)
      rcases hx.2.eq_or_lt with rfl | h1
      · exact image_subset_range _ _ (by rw [mul_one, add_sub_cancel]; exact ht)
      exact image_subset_range _ _ (h.2.2.1 (hO x ⟨h0, h1⟩))
    refine (((continuous_const_smul r⁻¹).comp
      Complex.orthonormalBasisOneI.repr.symm.continuous).continuousAt.comp ?_).continuousWithinAt
    exact (contDiffAt_coord hφ (h.2.1 (hI x hx)) hrange).continuousAt.comp
      (f := fun x : ℝ => s + (t - s) * x) (by fun_prop)
  · obtain ⟨z, hz, e⟩ := h.2.2.1 (hO x hx)
    simp only [u]
    rw [norm_discCoord hr.le, ← e, leftInverse_invFun hφ.2.1 z, div_lt_one hr]
    exact mem_ball_zero_iff.1 hz

/-- Two spans in a set, with ends outside it, that meet inside at a point which is no crossing
have the same interval of one curve up to periods, so an end in common. -/
lemma IsSpan.ends_eq_of_meet {U : Set S.carrier} {j : Fin D.numCurves} {s t s' t' x y : ℝ}
    (h : D.IsSpan U U U i s t) (h' : D.IsSpan U U U j s' t') (hx : x ∈ uIoo s t)
    (hy : y ∈ uIoo s' t') (e : D.curve i x = D.curve j y) (hc : D.curve i x ∉ D.crossingPoints)
    (hs : D.curve i s ∉ U) (ht : D.curve i t ∉ U) (hs' : D.curve j s' ∉ U)
    (ht' : D.curve j t' ∉ U) :
    D.curve i s = D.curve j s' ∨ D.curve i s = D.curve j t' := by
  obtain ⟨rfl, k, hk, rfl⟩ := place_unique (h.2.1 (uIoo_subset_uIcc_self hx))
    (h'.2.1 (uIoo_subset_uIcc_self hy)) hc e
  have hh := h.shift hk
  have es := D.isTransverse.apply_add_int hk s
  have et := D.isTransverse.apply_add_int hk t
  rw [← Ioo_min_max] at hx hy
  -- neither span has an end inside the other
  have hout : ∀ {a b a' b' : ℝ}, D.IsSpan U U U i a' b' → D.curve i a ∉ U → D.curve i b ∉ U →
      min a b ≤ min a' b' ∨ max a' b' ≤ min a b := fun {a b a' b'} hspan ha hb => by
    by_contra! hcon
    have hm := hspan.2.2.1 (Ioo_min_max.subset ⟨hcon.1, hcon.2⟩)
    rcases min_choice a b with e | e <;> rw [e] at hm
    exacts [ha hm, hb hm]
  have houtM : ∀ {a b a' b' : ℝ}, D.IsSpan U U U i a' b' → D.curve i a ∉ U → D.curve i b ∉ U →
      max a b ≤ min a' b' ∨ max a' b' ≤ max a b := fun {a b a' b'} hspan ha hb => by
    by_contra! hcon
    have hm := hspan.2.2.1 (Ioo_min_max.subset ⟨hcon.1, hcon.2⟩)
    rcases max_choice a b with e | e <;> rw [e] at hm
    exacts [ha hm, hb hm]
  have hxk : x + k ∈ Ioo (min (s + k) (t + k)) (max (s + k) (t + k)) := by
    rw [min_add_add_right, max_add_add_right]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmin : min (s + k) (t + k) = min s' t' := by
    have h1 := hout h' (es.symm ▸ hs) (et.symm ▸ ht)
    have h2 := hout hh hs' ht'
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      linarith [hxk.1, hxk.2, hy.1, hy.2]
  have hmax : max (s + k) (t + k) = max s' t' := by
    have h1 := houtM h' (es.symm ▸ hs) (et.symm ▸ ht)
    have h2 := houtM hh hs' ht'
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith [hxk.1, hxk.2, hy.1, hy.2]
  rcases le_total s t with hle | hle
  · rw [min_eq_left (by linarith)] at hmin
    rw [← es, hmin]
    rcases min_choice s' t' with e | e <;> rw [e] <;> simp
  · rw [max_eq_left (by linarith)] at hmax
    rw [← es, hmax]
    rcases max_choice s' t' with e | e <;> rw [e] <;> simp

/-- A span in a set between different points outside it is shorter than a period. -/
lemma IsSpan.abs_sub_lt_one {U : Set S.carrier} {s t : ℝ} (h : D.IsSpan U U U i s t)
    (hs : D.curve i s ∉ U) (ht : D.curve i t ∉ U) (hne : D.curve i s ≠ D.curve i t) :
    |t - s| < 1 := by
  by_contra! hle
  rw [← max_sub_min_eq_abs] at hle
  cases hA : D.isArc i
  · have hper := (D.isTransverse.periodic hA (min s t))
    rcases (show min s t + 1 ≤ max s t by linarith).lt_or_eq with hlt | heq
    · have hm := h.2.2.1 (Ioo_min_max.subset ⟨lt_add_one _, hlt⟩)
      rw [hper] at hm
      rcases min_choice s t with e | e <;> rw [e] at hm
      exacts [hs hm, ht hm]
    · rw [heq] at hper
      rcases le_total s t with h' | h'
      · rw [min_eq_left h', max_eq_right h'] at hper
        exact hne hper.symm
      · rw [min_eq_right h', max_eq_left h'] at hper
        exact hne hper
  · have h1 := h.2.1 (show min s t ∈ uIcc s t from ⟨le_rfl, min_le_max⟩)
    have h2 := h.2.1 (show max s t ∈ uIcc s t from ⟨min_le_max, le_rfl⟩)
    rw [hA] at h1 h2
    linarith [h1.1, h2.2]

/-- **Without crossings in the disc the runs across it are not interlaced.** -/
theorem exists_planarMatching_of_runs (hφ : IsPlanarWindow S φ) (hr : 0 < r) {l : ℕ}
    {θ : Fin l → ℝ} (hθ : StrictMono θ) (hθI : ∀ a, θ a ∈ Ico 0 (2 * Real.pi))
    {π : Fin l → Fin l} (hπ : Involutive π) (hne : ∀ a, π a ≠ a)
    (hruns : ∀ a, D.Runs (φ '' ball 0 r) (φ '' ball 0 r) (φ '' ball 0 r)
      (φ (polarPlane r (θ a))) (φ (polarPlane r (θ (π a)))))
    (hc : Disjoint (φ '' ball 0 r) D.crossingPoints) :
    ∃ Q : PlanarMatching l 0, π = Q.mate := by
  suffices hnc : ∀ a b, a < b → b < π a → π a < π b → False by
    refine ⟨⟨Sum.elim (fun a => .inl (π a)) Fin.elim0, ?_, ?_, ?_⟩, funext fun a => rfl⟩
    · rintro (a | a)
      exacts [congrArg Sum.inl (hπ a), a.elim0]
    · rintro (a | a) e
      exacts [hne a (Sum.inl.inj e), a.elim0]
    · rintro (a | a) (b | b) h
      all_goals first
        | exact hnc a b h.1 h.2.1 h.2.2
        | exact a.elim0
        | exact b.elim0
  intro a b hab hba hπab
  set P := fun c => φ (polarPlane r (θ c))
  obtain ⟨i, s, t, h, e₀, e₁⟩ := hruns a
  obtain ⟨j, s', t', h', e₀', e₁'⟩ := hruns b
  have hS : ∀ c, P c ∈ φ '' sphere 0 r := fun c =>
    mem_image_of_mem φ (polarPlane_mem_sphere hr.le _)
  obtain ⟨hu, hu', hu₀, hu₁⟩ := h.chord hφ hr (e₀ ▸ hS a) (e₁ ▸ hS _)
  obtain ⟨hv, hv', hv₀, hv₁⟩ := h'.chord hφ hr (e₀' ▸ hS b) (e₁' ▸ hS _)
  set u := fun x => discCoord φ r (D.curve i (s + (t - s) * x))
  set v := fun x => discCoord φ r (D.curve j (s' + (t' - s') * x))
  have hexp : ∀ c, discCoord φ r (P c) = Complex.exp (θ c * Complex.I) := fun c =>
    discCoord_polarPlane hφ hr.ne' _
  have eu₀ : u 0 = Complex.exp (θ a * Complex.I) := by simp [u, e₀, ← hexp a, P]
  have eu₁ : u 1 = Complex.exp (θ (π a) * Complex.I) := by simp [u, e₁, ← hexp (π a), P]
  have ev₀ : v 0 = Complex.exp (θ b * Complex.I) := by simp [v, e₀', ← hexp b, P]
  have ev₁ : v 1 = Complex.exp (θ (π b) * Complex.I) := by simp [v, e₁', ← hexp (π b), P]
  have hends : u 0 ≠ v 0 ∧ u 0 ≠ v 1 := by
    have hI : ∀ c d, θ c < θ d → Complex.exp (θ c * Complex.I) ≠ Complex.exp (θ d * Complex.I) :=
      fun c d hcd e => by
        obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
        have hn' : θ c = θ d + n * (2 * Real.pi) := by simpa using congrArg Complex.im hn
        have h₁ := hθI c; have h₂ := hθI d
        have hn0 : n < 0 := by
          rify; nlinarith [Real.pi_pos]
        have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
        nlinarith [h₁.1, h₂.2, Real.pi_pos]
    rw [eu₀, ev₀, ev₁]
    exact ⟨hI _ _ (hθ hab), hI _ _ ((hθ hab).trans ((hθ hba).trans (hθ hπab)))⟩
  -- the two chords do not meet, as their spans would then be one
  have hemp : ChordParity.meetings u v = ∅ := by
    refine eq_empty_of_forall_notMem fun ⟨x, y⟩ ⟨hx, hy, e⟩ => ?_
    have hxU := h.2.2.1 (hu' x hx).1
    have hyU := h'.2.2.1 (hv' y hy).1
    obtain ⟨p, hp, ep⟩ := hxU
    obtain ⟨q, hq, eq⟩ := hyU
    have hpq : p = q := by
      have := Complex.orthonormalBasisOneI.repr.symm.injective
        (smul_right_injective ℂ (inv_ne_zero hr.ne') e)
      simpa only [← ep, ← eq, leftInverse_invFun hφ.2.1 _] using this
    have hsame := ep.symm.trans ((congrArg φ hpq).trans eq)
    have hout : ∀ c, P c ∉ φ '' ball 0 r := fun c hin =>
      (disjoint_image_ball_sphere hφ).le_bot ⟨hin, hS c⟩
    have hmeet := h.ends_eq_of_meet h' (hu' x hx).1 (hv' y hy).1 hsame
      (disjoint_left.1 hc (ep ▸ mem_image_of_mem φ hp)) (by rw [e₀]; exact hout a)
      (by rw [e₁]; exact hout (π a)) (by rw [e₀']; exact hout b) (by rw [e₁']; exact hout (π b))
    rw [e₀, e₀', e₁'] at hmeet
    rcases hmeet with hmeet | hmeet <;> replace hmeet := congrArg (discCoord φ r) hmeet
    · exact hends.1 (by rw [eu₀, ev₀, ← hexp a, ← hexp b, hmeet])
    · exact hends.2 (by rw [eu₀, ev₁, ← hexp a, ← hexp (π b), hmeet])
  refine ((ChordParity.meetings_nonempty_of_interlaced hu hv (fun x hx => (hu' x hx).2)
    (fun x hx => (hv' x hx).2) (hθ hab) (hθ hba) (hθ hπab) ?_ eu₀ eu₁ ev₀ ev₁).ne_empty) hemp
  linarith [(hθI a).1, (hθI (π b)).2]

end Canon.MarkedSurface.CurveDiagram

end
