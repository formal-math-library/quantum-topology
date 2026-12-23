/-
Tests for embedded smooth curves and for systems of curves.
-/
import Canon.CobordismLow.Framed.Surface.Sanity
import Canon.Published2.EmbeddedCurve
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Tests for embedded smooth curves

* Near a point: the zero set of a regular function in the plane, charts, one-dimensional
  submanifolds; a cross, a corner, the end of a half-line and a single point are excluded.
* Systems of curves: the notion in elementary terms, the union of the curves as a closed
  one-dimensional submanifold, closed curves and lines told apart by compactness; the unit circle
  and a grid of lines are systems, accumulating lines, a line that is not closed, a circle run
  through twice, a curve that stops and two crossing lines are not.
-/

namespace Published2.EmbeddedCurveSanity

open EmbeddedCurve Set Filter Topology
open scoped ContDiff

section Near

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Link. In the plane a set is an embedded smooth curve near a point of it exactly when near this
point it is the zero set of a smooth real function whose differential there is not zero. -/
theorem isCurveAt_plane_iff (hE : Module.finrank ℝ E = 2) {S : Set E} {p : E} :
    IsCurveAt S p ↔ p ∈ S ∧ ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ fderiv ℝ g p ≠ 0 ∧
      ∀ᶠ x in 𝓝 p, x ∈ S ↔ g x = 0 := by
  refine and_congr_right fun hp => ⟨?_, ?_⟩
  · rintro ⟨U, hU, h⟩
    obtain ⟨c, F, hc, hF, hs, V, hVo, hpV, hV⟩ := h p ⟨hp, mem_of_mem_nhds hU⟩
    obtain rfl : c = 1 := by omega
    refine ⟨fun x => F x 0, (contDiff_apply ℝ ℝ 0).comp hF, fun h0 => ?_, ?_⟩
    · obtain ⟨v, hv⟩ := hs fun _ => 1
      have h1 : fderiv ℝ (fun x => F x 0) p v = fderiv ℝ F p v 0 := by
        rw [fderiv_apply (hF.differentiable (by simp) p)]
        rfl
      rw [h0, hv] at h1
      exact zero_ne_one h1
    · filter_upwards [hU, hVo.mem_nhds hpV] with x hxU hxV
      have h1 := Set.ext_iff.1 hV x
      simp only [mem_inter_iff, hxU, hxV, and_true, mem_preimage, mem_singleton_iff] at h1
      exact h1.trans ⟨fun h => congrFun h 0, fun h => funext fun i => by rwa [Subsingleton.elim i 0]⟩
  · rintro ⟨g, hg, hgp, h⟩
    have hd : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
    obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1
      (h.and (hd.continuousAt.eventually_ne hgp))
    refine ⟨V, hVo.mem_nhds hpV, fun x hx => ⟨1, fun y _ => g y, by omega,
      contDiff_pi.2 fun _ => hg, fun w => ?_, V, hVo, hx.2, ?_⟩⟩
    · obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (hV x hx.2).2
      refine ⟨(w 0 / fderiv ℝ g x v) • v, funext fun i => ?_⟩
      have h1 : fderiv ℝ (fun (y : E) (_ : Fin 1) => g y) x =
          ContinuousLinearMap.pi fun _ => fderiv ℝ g x :=
        (hasFDerivAt_pi.2 fun _ => (hg.differentiable (by simp) x).hasFDerivAt).fderiv
      rw [h1]
      have h2 : fderiv ℝ g x v ≠ 0 := hv
      simp [Subsingleton.elim i 0, h2]
    · ext y
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
      refine ⟨fun hy => ⟨funext fun _ => (hV y hy.2).1.1 hy.1.1, hy.2⟩,
        fun hy => ⟨⟨(hV y hy.2).1.2 (congrFun hy.1 0), hy.2⟩, hy.2⟩⟩

/-- Link. In a finite-dimensional space a set is an embedded smooth curve near a point of it exactly
when the point lies in the source of a one-dimensional chart of the set. -/
theorem isCurveAt_iff_exists_chart [FiniteDimensional ℝ E] {S : Set E} {p : E} :
    IsCurveAt S p ↔ p ∈ S ∧ ∃ φ : CobordismLow.SubmanifoldChart 1 S, p ∈ φ.source := by
  refine and_congr_right fun hp => ⟨fun ⟨U, hU, h⟩ => ?_, fun ⟨φ, hφ⟩ => ?_⟩
  · obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.1 hU
    have hpU : p ∈ S ∩ U := ⟨hp, hVU hpV⟩
    obtain ⟨φ, hφ⟩ := CobordismLow.SurfaceSanity.isSubmanifold_of_localEquations h p hpU
    exact ⟨φ.congr hV fun q hq => ⟨fun h => h.1, fun h => ⟨h, hVU hq⟩⟩,
      φ.mem_congr_source hV _ ⟨hpU, hφ⟩ hpV⟩
  · exact ⟨φ.source, φ.isOpen_source.mem_nhds hφ,
      CobordismLow.SurfaceSanity.higherBord_isSubmanifold fun x hx => ⟨{ φ with
        param_mem := fun a ha => ⟨φ.param_mem a ha, (φ.param_mem a ha).2⟩
        param_coord := fun q hq => φ.param_coord q ⟨hq.1.1, hq.2⟩ }, hx.2⟩⟩

/-- Link. A set is a one-dimensional submanifold exactly when it is an embedded smooth curve near
each of its points. -/
theorem isSubmanifold_iff [FiniteDimensional ℝ E] {S : Set E} :
    HigherBord.IsSubmanifold 1 S ↔ ∀ p ∈ S, IsCurveAt S p := by
  refine ⟨fun h p hp => ⟨hp, univ, univ_mem, by rwa [inter_univ]⟩, fun h => ?_⟩
  exact CobordismLow.SurfaceSanity.higherBord_isSubmanifold fun p hp =>
    (isCurveAt_iff_exists_chart.1 (h p hp)).2

/-- Non-example. The union of the two axes of the plane is no embedded curve near the origin. -/
theorem not_isCurveAt_cross : ¬ IsCurveAt {p : ℝ × ℝ | p.1 * p.2 = 0} 0 := fun h =>
  (isCurveAt_iff_exists_chart.1 h).2.elim CobordismLow.SurfaceSanity.no_chart_cross

/-- Non-example. The graph of the absolute value is no smooth curve near its corner. -/
theorem not_isCurveAt_corner : ¬ IsCurveAt {p : ℝ × ℝ | p.2 = |p.1|} 0 := fun h =>
  (isCurveAt_iff_exists_chart.1 h).2.elim CobordismLow.SurfaceSanity.no_chart_corner

/-- Non-example. A closed half-line is no embedded curve near its end. -/
theorem not_isCurveAt_halfLine : ¬ IsCurveAt {x : ℝ | 0 ≤ x} 0 := fun h =>
  (isCurveAt_iff_exists_chart.1 h).2.elim CobordismLow.SurfaceSanity.no_chart_halfLine

/-- Non-example. A single point is no curve. -/
theorem not_isCurveAt_singleton : ¬ IsCurveAt ({0} : Set ℝ) 0 := fun h =>
  (isCurveAt_iff_exists_chart.1 h).2.elim CobordismLow.SurfaceSanity.no_chart_one_point

end Near

section System

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} {T : ι → ℝ}
  {c : ι → ℝ → E}

/-- Two parameters give the same point of the circle `ℝ / p ℤ`, or of the line if `p = 0`, when
they differ by a multiple of `p`. -/
theorem coe_eq_coe_iff {p s t : ℝ} :
    (s : AddCircle p) = (t : AddCircle p) ↔ ∃ n : ℤ, t = s + n * p := by
  rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine exists_congr fun n => ?_
  rw [zsmul_eq_mul, eq_sub_iff_add_eq, add_comm, eq_comm]

/-- Property. Two parameters of a system of curves name the same point exactly when they belong to
one curve and differ by a multiple of its period: no curve has a double point, and no two curves
have a common point. -/
theorem eq_iff (h : IsCurveSystem T c) {i j : ι} {s t : ℝ} :
    c i s = c j t ↔ i = j ∧ ∃ n : ℤ, t = s + n * T i := by
  have h1 := h.isClosedEmbedding.injective.eq_iff
    (a := (⟨i, (s : AddCircle (T i))⟩ : Σ i, AddCircle (T i))) (b := ⟨j, (t : AddCircle (T j))⟩)
  simp only [Function.Periodic.lift_coe] at h1
  rw [h1]
  constructor
  · intro h2
    obtain rfl : i = j := congrArg Sigma.fst h2
    exact ⟨rfl, coe_eq_coe_iff.1 (eq_of_heq (Sigma.mk.inj h2).2)⟩
  · rintro ⟨rfl, h2⟩
    rw [coe_eq_coe_iff.2 h2]

/-- Property. A compact set meets only finitely many curves of a system, and each of them, up to
its period, in a bounded set of parameters. -/
theorem exists_bound (h : IsCurveSystem T c) {K : Set E} (hK : IsCompact K) :
    ∃ (F : Finset ι) (R : ℝ), ∀ i t, c i t ∈ K → i ∈ F ∧ ∃ n : ℤ, |t + n * T i| ≤ R := by
  classical
  have hP := h.isClosedEmbedding.isCompact_preimage hK
  let V : Finset ι × ℕ → Set (Σ i, AddCircle (T i)) := fun a =>
    ⋃ i ∈ a.1, Sigma.mk i '' ((fun t : ℝ => (t : AddCircle (T i))) '' Ioo (-a.2 : ℝ) a.2)
  have hV : ∀ a, IsOpen (V a) := fun a => isOpen_biUnion fun i _ =>
    isOpenMap_sigmaMk _ (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo)
  have hmono : Monotone V := fun a b hab => by
    refine biUnion_subset_biUnion_left hab.1 |>.trans
      (iUnion₂_mono fun i _ => image_mono (image_mono (Ioo_subset_Ioo ?_ ?_)))
    · exact neg_le_neg (Nat.cast_le.2 hab.2)
    · exact Nat.cast_le.2 hab.2
  obtain ⟨⟨F, R⟩, hFR⟩ := hP.elim_directed_cover V hV (fun x _ => by
    obtain ⟨i, x⟩ := x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨n, hn⟩ := exists_nat_gt |t|
    exact mem_iUnion.2 ⟨⟨{i}, n⟩, mem_iUnion₂.2 ⟨i, Finset.mem_singleton_self i, _,
      ⟨t, abs_lt.1 hn, rfl⟩, rfl⟩⟩) hmono.directed_le
  refine ⟨F, R, fun i t hit => ?_⟩
  have h1 : (⟨i, (t : AddCircle (T i))⟩ : Σ i, AddCircle (T i)) ∈ V (F, R) := hFR (by
    simpa only [mem_preimage, Function.Periodic.lift_coe] using hit)
  obtain ⟨j, hj, _, ⟨s, hs, rfl⟩, h2⟩ := mem_iUnion₂.1 h1
  obtain rfl : j = i := congrArg Sigma.fst h2
  obtain ⟨n, rfl⟩ := coe_eq_coe_iff.1 (eq_of_heq (Sigma.mk.inj h2).2).symm
  exact ⟨hj, n, (abs_lt.2 hs).le⟩

/-- Link. The notion in elementary terms, in a finite-dimensional space. -/
theorem isCurveSystem_iff [FiniteDimensional ℝ E] :
    IsCurveSystem T c ↔ (∀ i, ContDiff ℝ ∞ (c i)) ∧ (∀ i t, deriv (c i) t ≠ 0) ∧
      (∀ i j s t, c i s = c j t ↔ i = j ∧ ∃ n : ℤ, t = s + n * T i) ∧
      ∀ K : Set E, IsCompact K →
        ∃ (F : Finset ι) (R : ℝ), ∀ i t, c i t ∈ K → i ∈ F ∧ ∃ n : ℤ, |t + n * T i| ≤ R := by
  refine ⟨fun h => ⟨h.contDiff, h.deriv_ne_zero, fun _ _ _ _ => eq_iff h,
    fun _ => exists_bound h⟩, fun ⟨h1, h2, h3, h4⟩ => ?_⟩
  have hp : ∀ i, Function.Periodic (c i) (T i) := fun i t =>
    ((h3 i i t (t + T i)).2 ⟨rfl, 1, by simp⟩).symm
  have hc : Continuous fun x : Σ i, AddCircle (T i) => (hp x.1).lift x.2 :=
    continuous_sigma fun i => (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 (h1 i).continuous
  refine ⟨h1, h2, hp, .of_continuous_injective_isClosedMap hc ?_ ?_⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ hxy
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨rfl, h5⟩ := (h3 i j s t).1 hxy
    exact congrArg (Sigma.mk i) (coe_eq_coe_iff.2 h5)
  · have : ProperSpace E := FiniteDimensional.proper ℝ E
    refine (isProperMap_iff_isCompact_preimage.2 ⟨hc, fun K hK => ?_⟩).isClosedMap
    obtain ⟨F, R, hFR⟩ := h4 K hK
    have hF : IsCompact (⋃ i ∈ F, Sigma.mk i '' ((fun t : ℝ => (t : AddCircle (T i))) ''
        Icc (-R) R)) := F.isCompact_biUnion fun i _ =>
      (isCompact_Icc.image (AddCircle.continuous_mk' _)).image continuous_sigmaMk
    refine hF.of_isClosed_subset (hK.isClosed.preimage hc) ?_
    rintro ⟨i, x⟩ hx
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨hi, n, hn⟩ := hFR i t hx
    exact mem_iUnion₂.2 ⟨i, hi, _, ⟨_, abs_le.1 hn, (coe_eq_coe_iff.2 ⟨n, rfl⟩).symm⟩, rfl⟩

/-- Property. The union of the curves of a system is closed. -/
theorem isClosed_iUnion_range (h : IsCurveSystem T c) : IsClosed (⋃ i, range (c i)) := by
  convert h.isClosedEmbedding.isClosed_range
  ext x
  simp only [mem_iUnion, mem_range, Sigma.exists]
  refine exists_congr fun i => ⟨fun ⟨t, ht⟩ => ⟨t, by rwa [Function.Periodic.lift_coe]⟩, ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact ⟨t, by rwa [← Function.Periodic.lift_coe (h.periodic i)]⟩

/-- Link. The union of the curves of a system is an embedded smooth curve near each of its
points. -/
theorem isCurveAt_iUnion_range [FiniteDimensional ℝ E] (h : IsCurveSystem T c) (i : ι) (t : ℝ) :
    IsCurveAt (⋃ i, range (c i)) (c i t) := by
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) (h.deriv_ne_zero i t)
  have hlc : ContDiff ℝ ∞ (l ∘ c i) := l.contDiff.comp (h.contDiff i)
  have hd : ∀ s, HasDerivAt (l ∘ c i) (l (deriv (c i) s)) s := fun s =>
    l.hasFDerivAt.comp_hasDerivAt s ((h.contDiff i).differentiable (by simp) s).hasDerivAt
  have hdc : Continuous fun s => l (deriv (c i) s) :=
    l.continuous.comp ((h.contDiff i).continuous_deriv (by simp))
  have h0 : l (deriv (c i) t) ≠ 0 := hl.trans_ne one_ne_zero
  let Ψ := hlc.contDiffAt.toOpenPartialHomeomorph (l ∘ c i) ((hd t).hasFDerivAt_equiv h0) (by simp)
  let J : Set ℝ := Ψ.source ∩ {s | l (deriv (c i) s) ≠ 0}
  have hJ : IsOpen J := Ψ.open_source.inter (isOpen_ne_fun hdc continuous_const)
  have htJ : t ∈ J := ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ (by simp), h0⟩
  obtain ⟨W, hW, hWJ⟩ := h.isClosedEmbedding.isInducing.isOpen_iff.1 (isOpenMap_sigmaMk (i := i) _
    (QuotientAddGroup.isOpenMap_coe (N := AddSubgroup.zmultiples (T i)) _ hJ))
  have hcW : ∀ s, s ∈ J → c i s ∈ W := fun s hs => by
    have h1 : (⟨i, (s : AddCircle (T i))⟩ : Σ i, AddCircle (T i)) ∈
        (fun x : Σ i, AddCircle (T i) => (h.periodic x.1).lift x.2) ⁻¹' W :=
      hWJ ▸ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    simpa only [mem_preimage, Function.Periodic.lift_coe] using h1
  have hWc : ∀ q ∈ (⋃ i, range (c i)) ∩ W, ∃ s ∈ J, c i s = q := by
    rintro _ ⟨hq, hqW⟩
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hq
    have h1 : (⟨j, (s : AddCircle (T j))⟩ : Σ i, AddCircle (T i)) ∈
        (fun x : Σ i, AddCircle (T i) => (h.periodic x.1).lift x.2) ⁻¹' W := by
      simpa only [mem_preimage, Function.Periodic.lift_coe] using hqW
    rw [hWJ] at h1
    obtain ⟨_, ⟨r, hr, rfl⟩, h2⟩ := h1
    obtain rfl : i = j := congrArg Sigma.fst h2
    exact ⟨r, hr, (eq_iff h).2 ⟨rfl, coe_eq_coe_iff.1 (eq_of_heq (Sigma.mk.inj h2).2)⟩⟩
  have hΨ : ∀ s, s ∈ J → Ψ.symm (l (c i s)) = s := fun s hs => Ψ.left_inv hs.1
  refine isCurveAt_iff_exists_chart.2 ⟨mem_iUnion.2 ⟨i, t, rfl⟩, {
    domain := {a | a 0 ∈ J}
    source := W ∩ l ⁻¹' (Ψ '' J)
    param := fun a => c i (a 0)
    coord := fun q _ => Ψ.symm (l q)
    isOpen_domain := hJ.preimage (continuous_apply 0)
    isOpen_source := hW.inter ((Ψ.isOpen_image_of_subset_source hJ inter_subset_left).preimage
      l.continuous)
    contDiffOn_param := ((h.contDiff i).comp (contDiff_apply ℝ ℝ 0)).contDiffOn
    contDiffOn_coord := contDiffOn_pi.2 fun _ => ?_
    param_mem := fun a ha => ⟨mem_iUnion.2 ⟨i, _, rfl⟩, hcW _ ha, _, ha, rfl⟩
    coord_mem := ?_
    coord_param := fun a ha => funext fun k => by rw [hΨ _ ha, Subsingleton.elim k 0]
    param_coord := ?_ }, hcW t htJ, t, htJ, rfl⟩
  · rintro q ⟨-, s, hs, hq⟩
    refine ContDiffAt.contDiffWithinAt (ContDiffAt.comp q ?_ l.contDiff.contDiffAt)
    have h1 : Ψ.symm (l q) = s := by rw [← hq]; exact Ψ.left_inv hs.1
    refine Ψ.contDiffAt_symm_deriv hs.2 (hq ▸ Ψ.map_source hs.1) ?_ ?_
    · rw [h1]
      exact hd s
    · exact hlc.contDiffAt
  · rintro q ⟨-, s, hs, hq⟩
    show Ψ.symm (l q) ∈ J
    rw [← hq]
    exact (Ψ.left_inv hs.1).symm ▸ hs
  · rintro q hq
    obtain ⟨s, hs, rfl⟩ := hWc q ⟨hq.1, hq.2.1⟩
    exact congrArg (c i) (hΨ s hs)

/-- Property. A curve of a system has compact image when its period is not zero, and only then: it
is a closed curve or a closed line. -/
theorem isCompact_range_iff (h : IsCurveSystem T c) (i : ι) :
    IsCompact (range (c i)) ↔ T i ≠ 0 := by
  refine ⟨fun hK h0 => ?_, fun h0 =>
    (h.periodic i).compact_of_continuous h0 (h.contDiff i).continuous⟩
  obtain ⟨F, R, hFR⟩ := exists_bound h hK
  obtain ⟨-, n, hn⟩ := hFR i (|R| + 1) (mem_range_self _)
  rw [h0, mul_zero, add_zero, abs_of_pos (by positivity)] at hn
  linarith [le_abs_self R]

end System

open Complex in
/-- Example. The unit circle of the complex plane, with the angle as parameter, is a system of one
closed curve. -/
theorem circle : IsCurveSystem (fun _ : Unit => 2 * Real.pi) fun _ t => exp (t * I) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => exp (t * I)) (exp (t * I) * I) t := fun t => by
    simpa using ((hasDerivAt_id t).ofReal_comp.mul_const I).cexp
  refine isCurveSystem_iff.2 ⟨fun _ => (ofRealCLM.contDiff.mul contDiff_const).cexp, fun _ t => ?_,
    fun _ _ s t => ?_, fun K _ => ⟨Finset.univ, 2 * Real.pi, fun _ t _ => ⟨Finset.mem_univ _,
      -⌊t / (2 * Real.pi)⌋, ?_⟩⟩⟩
  · rw [(hd t).deriv]
    exact mul_ne_zero (exp_ne_zero _) I_ne_zero
  · rw [eq_comm, exp_eq_exp_iff_exists_int, and_iff_right rfl]
    refine exists_congr fun n => ?_
    rw [← mul_assoc, ← add_mul, mul_left_inj' I_ne_zero]
    exact_mod_cast Iff.rfl
  · have h1 : t + ((-⌊t / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) =
        Int.fract (t / (2 * Real.pi)) * (2 * Real.pi) := by
      rw [Int.fract, sub_mul, div_mul_cancel₀ _ Real.two_pi_pos.ne']
      push_cast
      ring
    rw [h1, abs_of_nonneg (mul_nonneg (Int.fract_nonneg _) Real.two_pi_pos.le)]
    exact mul_le_of_le_one_left Real.two_pi_pos.le (Int.fract_lt_one _).le

/-- Example. The horizontal lines of integral height in the plane are a system of lines. -/
theorem lines : IsCurveSystem (fun _ : ℤ => 0) fun n t => (t, (n : ℝ)) := by
  have hd : ∀ (n : ℤ) (t : ℝ), HasDerivAt (fun t : ℝ => (t, (n : ℝ))) (1, 0) t := fun n t =>
    (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
  refine isCurveSystem_iff.2 ⟨fun _ => contDiff_id.prodMk contDiff_const, fun n t h => ?_,
    fun m n s t => ?_, fun K hK => ?_⟩
  · rw [(hd n t).deriv] at h
    exact one_ne_zero (congrArg Prod.fst h)
  · simp [and_comm, eq_comm]
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    refine ⟨Finset.Icc (-⌈R⌉) ⌈R⌉, R, fun n t hnt => ?_⟩
    obtain ⟨h1, h2⟩ := max_le_iff.1 (hR _ hnt)
    have h3 : -(⌈R⌉ : ℝ) ≤ n ∧ (n : ℝ) ≤ ⌈R⌉ := abs_le.1 (h2.trans (Int.le_ceil R))
    exact ⟨Finset.mem_Icc.2 ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩, 0, by simpa using h1⟩

/-- Non-example. The lines of height `1 / (n + 1)` accumulate, so that they are no system of
curves. -/
theorem not_accumulating : ¬ IsCurveSystem (fun _ : ℕ => 0) fun n t => (t, 1 / ((n : ℝ) + 1)) := by
  intro h
  obtain ⟨F, R, hFR⟩ := exists_bound h ((isCompact_singleton (x := (0 : ℝ))).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset F
  refine hn (hFR n 0 ⟨rfl, by positivity, ?_⟩).1
  exact div_le_one_of_le₀ (by simp) (by positivity)

/-- Non-example. The exponential function embeds the line in the line as an open half-line, which
is not closed. -/
theorem not_exp : ¬ IsCurveSystem (fun _ : Unit => 0) fun _ => Real.exp := by
  intro h
  have h1 := (isClosed_iUnion_range h).closure_eq
  rw [iUnion_const, Real.range_exp, closure_Ioi] at h1
  exact lt_irrefl (0 : ℝ) (h1.subset self_mem_Ici)

/-- Non-example. With the period `4π` the unit circle is run through twice, and as a line
infinitely often. -/
theorem not_circle {p : ℝ} (hp : p = 4 * Real.pi ∨ p = 0) :
    ¬ IsCurveSystem (fun _ : Unit => p) fun _ t => Complex.exp (t * Complex.I) := by
  intro h
  obtain ⟨-, n, hn⟩ := (eq_iff h (i := ()) (j := ()) (s := 0) (t := 2 * Real.pi)).1 (by simp)
  rcases hp with rfl | rfl
  · have h1 : (1 : ℝ) = 2 * n := by
      apply mul_right_cancel₀ Real.two_pi_pos.ne'
      linarith
    have h2 : (1 : ℤ) = 2 * n := by exact_mod_cast h1
    omega
  · linarith [Real.pi_pos]

/-- Non-example. The cube parametrises the line, but it stops at the origin. -/
theorem not_cube : ¬ IsCurveSystem (fun _ : Unit => 0) fun _ (t : ℝ) => t ^ 3 := fun h =>
  h.deriv_ne_zero () 0 (by simp)

/-- Non-example. A line and a second line that crosses it are no system of curves. -/
theorem not_cross :
    ¬ IsCurveSystem (fun _ : Bool => 0) fun b (t : ℝ) => if b then (t, (0 : ℝ)) else (0, t) := by
  intro h
  exact Bool.noConfusion ((eq_iff h (i := true) (j := false) (s := 0) (t := 0)).1 (by simp)).1

end Published2.EmbeddedCurveSanity
