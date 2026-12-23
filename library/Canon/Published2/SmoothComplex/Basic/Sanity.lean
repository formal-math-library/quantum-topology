/-
Tests for maps of class `C^r` from simplicial complexes to manifolds.
-/
import Canon.Lemmas.SharedLemmasB.SmoothTriangulations
import Canon.Lemmas.Checks.WhiteheadTriangulation
import Canon.Lemmas.Manifold.SphereTriangulationClass
import Canon.Lemmas.PiecewiseLinear.InfiniteComplexes
import Canon.Lemmas.PiecewiseLinear.LineTriangulation
import Canon.Published2.SmoothComplex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Tests for smooth complexes in a manifold

* On a simplex: faces, classes, linear maps, functions of one variable, and the description of
  smooth nondegenerate maps by smooth extensions in charts.
* On a complex: inverse charts embed complexes in a manifold; two edges with a common tangent are
  nondegenerate and homeomorphic to their image but not immersed.
* Triangulations: the two notions of a smooth triangulation of the library are special cases; smooth
  triangulations are the smooth embeddings of a complex onto the manifold; the line and the spheres.
-/

namespace Published2.SmoothComplex.Sanity

open Set Filter Topology Geometry
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*} [NormedAddCommGroup G]
  [NormedSpace ℝ G] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ G H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {r : WithTop ℕ∞} [IsManifold I r M]
  {f g : E → M} {s t : Finset E} {K : SimplicialComplex ℝ E}

/-! ### Derivatives within a convex set -/

omit [IsManifold I r M] in
/-- A derivative within a subset of a normed space, read in the chart at the image of the point. -/
theorem hasMFDerivWithinAt_iff {C : Set E} {x : E} {L : E →L[ℝ] G} :
    HasMFDerivWithinAt 𝓘(ℝ, E) I f C x L ↔
      ContinuousWithinAt f C x ∧ HasFDerivWithinAt (extChartAt I (f x) ∘ f) L C x := by
  simp only [HasMFDerivWithinAt, writtenInExtChartAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id, id_eq,
    modelWithCornersSelf_coe, range_id, preimage_id, inter_univ]
  rfl

/-- Two derivatives within a convex set agree on its directions. -/
theorem eq_of_hasMFDerivWithinAt {C : Set E} (hC : Convex ℝ C) {x : E} (hx : x ∈ C)
    {L L' : E →L[ℝ] G} (h : HasMFDerivWithinAt 𝓘(ℝ, E) I f C x L)
    (h' : HasMFDerivWithinAt 𝓘(ℝ, E) I f C x L') {v : E} (hv : v ∈ vectorSpan ℝ C) :
    L v = L' v := by
  have key : ∀ y ∈ C, L (y - x) = L' (y - x) := fun y hy =>
    (hasMFDerivWithinAt_iff.1 h).2.unique_on (hasMFDerivWithinAt_iff.1 h').2
      (mem_tangentConeAt_of_segment_subset (hC.segment_subset hx hy))
  rw [vectorSpan_eq_span_vsub_set_right ℝ hx] at hv
  induction hv using Submodule.span_induction with
  | mem v hv => obtain ⟨y, hy, rfl⟩ := hv; exact key y hy
  | zero => simp
  | add v w _ _ hv hw => rw [map_add, map_add, hv, hw]
  | smul c v _ hv => rw [map_smul, map_smul, hv]

/-- A map of class `C^r`, `r ≥ 1`, has a derivative. -/
theorem exists_hasMFDerivWithinAt (hr : 1 ≤ r) {C : Set E} (hf : ContMDiffOn 𝓘(ℝ, E) I r f C)
    {x : E} (hx : x ∈ C) : ∃ L : E →L[ℝ] G, HasMFDerivWithinAt 𝓘(ℝ, E) I f C x L :=
  ⟨_, ((hf x hx).mdifferentiableWithinAt (by rintro rfl; simp at hr)).hasMFDerivWithinAt⟩

/-! ### Nondegenerate maps of a simplex -/

/-- Only the values on the simplex matter. -/
theorem isNondegenerateOn_congr (hfg : EqOn f g (convexHull ℝ (s : Set E)))
    (h : IsNondegenerateOn I r f s) : IsNondegenerateOn I r g s := by
  refine ⟨h.1, h.2.1.congr fun y hy => (hfg hy).symm, fun x hx L hL v hv hv0 => ?_⟩
  exact h.2.2 x hx L (hL.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall hfg) (hfg hx)) v hv
    hv0

/-- A nondegenerate map is nondegenerate on each face. -/
theorem isNondegenerateOn_face (h : IsNondegenerateOn I r f s) (hts : t ⊆ s) :
    IsNondegenerateOn I r f t := by
  have hC := convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.2 hts)
  refine ⟨h.1, h.2.1.mono hC, fun x hx L hL v hv hv0 => ?_⟩
  obtain ⟨L', hL'⟩ := exists_hasMFDerivWithinAt h.1 h.2.1 (hC hx)
  refine h.2.2 x (hC hx) L' hL' v (vectorSpan_mono ℝ (Finset.coe_subset.2 hts) hv) ?_
  rw [← hv0]
  exact eq_of_hasMFDerivWithinAt (convex_convexHull ℝ _) hx (hL'.mono hC) hL
    (vectorSpan_mono ℝ (subset_convexHull ℝ _) hv)

/-- Every map is nondegenerate on a vertex. -/
theorem isNondegenerateOn_singleton (hr : 1 ≤ r) (v : E) : IsNondegenerateOn I r f {v} := by
  refine ⟨hr, ?_, fun x _ L _ w hw _ => by simpa using hw⟩
  rw [Finset.coe_singleton, convexHull_singleton]
  rintro x rfl
  refine (contMDiffWithinAt_iff_target (I' := I)).2 ⟨continuousWithinAt_singleton, ?_⟩
  exact contMDiffWithinAt_iff_contDiffWithinAt.2 contDiffWithinAt_singleton

/-- A map of class `C^r` is of every lower class, down to the first. -/
theorem isNondegenerateOn_of_le {k : WithTop ℕ∞} [IsManifold I k M] (h : IsNondegenerateOn I r f s)
    (hk : 1 ≤ k) (hkr : k ≤ r) : IsNondegenerateOn I k f s :=
  ⟨hk, h.2.1.of_le hkr, h.2.2⟩

/-- A linear map is nondegenerate on a simplex exactly when it is injective there. -/
theorem isNondegenerateOn_linear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) :
    IsNondegenerateOn 𝓘(ℝ, F) ω A s ↔ InjOn A (convexHull ℝ (s : Set E)) := by
  have hA : ∀ x, HasMFDerivWithinAt 𝓘(ℝ, E) 𝓘(ℝ, F) A (convexHull ℝ (s : Set E)) x A := fun x =>
    A.hasMFDerivWithinAt
  constructor
  · intro h y hy z hz hyz
    have hv : y - z ∈ vectorSpan ℝ (s : Set E) := by
      rw [← direction_affineSpan, ← affineSpan_convexHull (𝕜 := ℝ)]
      exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hy) (subset_affineSpan ℝ _ hz)
    have h0 : A (y - z) = 0 := by rw [map_sub, hyz, sub_self]
    exact sub_eq_zero.1 (h.2.2 y hy A (hA y) _ hv h0)
  · intro h
    refine ⟨by simp, A.contDiff.contMDiff.contMDiffOn, fun x hx L hL v hv hv0 => ?_⟩
    have hv' := vectorSpan_mono ℝ (subset_convexHull ℝ (s : Set E)) hv
    obtain ⟨c, -, y, hy, z, hz, rfl⟩ := Checks.WhiteheadTriangulation.exists_smul_sub_eq
      (convex_convexHull ℝ (s : Set E)) hx hv'
    have h0 : A (c • (y - z)) = 0 :=
      (eq_of_hasMFDerivWithinAt (convex_convexHull ℝ _) hx (hA x) hL hv').trans hv0
    rw [map_smul, map_sub] at h0
    rcases smul_eq_zero.1 h0 with rfl | h0
    · rw [zero_smul]
    · rw [h hy hz (sub_eq_zero.1 h0), sub_self, smul_zero]

/-- On an interval, the nondegenerate maps to the line are the functions of class `C^r` whose
derivative has no zero. -/
theorem isNondegenerateOn_pair {a b : ℝ} (hab : a < b) {φ : ℝ → ℝ} :
    IsNondegenerateOn 𝓘(ℝ, ℝ) r φ {a, b} ↔
      1 ≤ r ∧ ContDiffOn ℝ r φ (Icc a b) ∧ ∀ x ∈ Icc a b, derivWithin φ (Icc a b) x ≠ 0 := by
  have hC : convexHull ℝ (({a, b} : Finset ℝ) : Set ℝ) = Icc a b := by
    rw [Finset.coe_pair, convexHull_pair, segment_eq_Icc hab.le]
  rw [IsNondegenerateOn, hC, contMDiffOn_iff_contDiffOn]
  refine and_congr_right fun hr => and_congr_right fun hφ => forall₂_congr fun x hx => ?_
  have hd : HasDerivWithinAt φ (derivWithin φ (Icc a b) x) (Icc a b) x :=
    ((hφ x hx).differentiableWithinAt (by rintro rfl; simp at hr)).hasDerivWithinAt
  constructor
  · intro h h0
    rw [h0] at hd
    have h1 : (1 : ℝ) ∈ vectorSpan ℝ (({a, b} : Finset ℝ) : Set ℝ) := by
      have := vsub_mem_vectorSpan ℝ (s := (({a, b} : Finset ℝ) : Set ℝ)) (p₁ := b) (p₂ := a)
        (by simp) (by simp)
      have h2 := Submodule.smul_mem _ (b - a)⁻¹ this
      rwa [vsub_eq_sub, smul_eq_mul, inv_mul_cancel₀ (sub_ne_zero.2 hab.ne')] at h2
    refine one_ne_zero (α := ℝ) (h (0 : ℝ →L[ℝ] ℝ) ?_ 1 h1 rfl)
    simpa using hd.hasFDerivWithinAt.hasMFDerivWithinAt
  · intro h L hL v _ hv
    let L₁ : ℝ →L[ℝ] ℝ := L
    have hL₁ : HasFDerivWithinAt φ L₁ (Icc a b) x := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hL
    have h1 : L₁ 1 = derivWithin φ (Icc a b) x :=
      (uniqueDiffOn_Icc hab x hx).eq_deriv _ hL₁.hasDerivWithinAt hd
    have h2 : L₁ v = v * L₁ 1 := by
      have := L₁.map_smul v 1
      simpa using this
    have h3 : v * L₁ 1 = 0 := h2.symm.trans hv
    rw [h1] at h3
    exact (mul_eq_zero.1 h3).resolve_right h

/-- Squaring is nondegenerate on `[1, 2]` but not on `[0, 1]`, where its derivative vanishes at an
end, nor on `[-1, 1]`, where it vanishes inside. -/
theorem isNondegenerateOn_square : IsNondegenerateOn 𝓘(ℝ, ℝ) ω (fun x : ℝ => x ^ 2) {1, 2} ∧
    ¬ IsNondegenerateOn 𝓘(ℝ, ℝ) 1 (fun x : ℝ => x ^ 2) {0, 1} ∧
    ¬ IsNondegenerateOn 𝓘(ℝ, ℝ) 1 (fun x : ℝ => x ^ 2) {-1, 1} := by
  have hd : ∀ {a b x : ℝ}, a < b → x ∈ Icc a b →
      derivWithin (fun x : ℝ => x ^ 2) (Icc a b) x = 2 * x := fun hab hx => by
    simpa using ((hasDerivAt_pow 2 _).hasDerivWithinAt (s := Icc _ _)).derivWithin
      (uniqueDiffOn_Icc hab _ hx)
  have h1 : (-1 : ℝ) < 1 := by norm_num
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  rw [isNondegenerateOn_pair one_lt_two, isNondegenerateOn_pair zero_lt_one,
    isNondegenerateOn_pair h1]
  refine ⟨⟨by simp, by fun_prop, fun x hx => ?_⟩, fun h => h.2.2 0 ⟨le_rfl, zero_le_one⟩ ?_,
    fun h => h.2.2 0 h0 ?_⟩
  · rw [hd one_lt_two hx]
    linarith [hx.1]
  · rw [hd zero_lt_one ⟨le_rfl, zero_le_one⟩, mul_zero]
  · rw [hd h1 h0, mul_zero]

/-- The absolute value is nondegenerate on `[-1, 0]` and on `[0, 1]` but not on `[-1, 1]`: a map of
a complex may have a kink at a vertex, though not inside an edge. -/
theorem isNondegenerateOn_abs : IsNondegenerateOn 𝓘(ℝ, ℝ) ω (fun x : ℝ => |x|) {-1, 0} ∧
    IsNondegenerateOn 𝓘(ℝ, ℝ) ω (fun x : ℝ => |x|) {0, 1} ∧
    ¬ IsNondegenerateOn 𝓘(ℝ, ℝ) 1 (fun x : ℝ => |x|) {-1, 1} := by
  have hlin : ∀ (c a b : ℝ), c ≠ 0 → IsNondegenerateOn 𝓘(ℝ, ℝ) ω (fun x : ℝ => c * x) {a, b} :=
    fun c a b hc => (isNondegenerateOn_linear (c • ContinuousLinearMap.id ℝ ℝ)).2 fun x _ y _ h =>
      mul_left_cancel₀ hc (by simpa using h)
  have hC : ∀ {a b : ℝ}, a ≤ b → convexHull ℝ (({a, b} : Finset ℝ) : Set ℝ) = Icc a b :=
    fun h => by rw [Finset.coe_pair, convexHull_pair, segment_eq_Icc h]
  refine ⟨isNondegenerateOn_congr (fun x hx => ?_) (hlin (-1) _ _ (by norm_num)),
    isNondegenerateOn_congr (fun x hx => ?_) (hlin 1 _ _ one_ne_zero), fun h => ?_⟩
  · rw [hC (by norm_num)] at hx
    simp [abs_of_nonpos hx.2]
  · rw [hC zero_le_one] at hx
    simp [abs_of_nonneg hx.1]
  · have h1 := ((isNondegenerateOn_pair (by norm_num)).1 h).2.1.contDiffAt (x := 0)
      (Icc_mem_nhds (by norm_num) (by norm_num))
    exact not_differentiableAt_abs_zero (h1.differentiableAt one_ne_zero)

/-- The function `x + x |x|` is nondegenerate of class `C^1` on `[-1, 1]` but not of class `C^2`. -/
theorem isNondegenerateOn_class :
    IsNondegenerateOn 𝓘(ℝ, ℝ) 1 (fun x : ℝ => x + x * |x|) {-1, 1} ∧
      ¬ IsNondegenerateOn 𝓘(ℝ, ℝ) 2 (fun x : ℝ => x + x * |x|) {-1, 1} := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x + x * |x|) (1 + 2 * |x|) x := fun x => by
    refine (hasDerivAt_id x).add ?_
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · refine ((hasDerivAt_id' x).fun_mul (hasDerivAt_abs_neg hx)).congr_deriv ?_
      rw [abs_of_neg hx]
      ring
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using this.congr' (eventually_nhdsWithin_of_forall fun t ht => by
        simp [inv_mul_cancel_left₀ (show t ≠ 0 from ht)])
    · refine ((hasDerivAt_id' x).fun_mul (hasDerivAt_abs_pos hx)).congr_deriv ?_
      rw [abs_of_pos hx]
      ring
  have hd' : ∀ x ∈ Icc (-1 : ℝ) 1,
      derivWithin (fun x : ℝ => x + x * |x|) (Icc (-1) 1) x = 1 + 2 * |x| := fun x hx =>
    (hd x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) x hx)
  rw [isNondegenerateOn_pair (by norm_num), isNondegenerateOn_pair (by norm_num)]
  refine ⟨⟨le_rfl, (contDiff_one_iff_deriv.2 ⟨fun x => (hd x).differentiableAt, ?_⟩).contDiffOn,
    fun x hx => ?_⟩, fun h => ?_⟩
  · rw [funext fun x => (hd x).deriv]
    fun_prop
  · rw [hd' x hx]
    positivity
  · have h1 := h.2.1
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc (by norm_num))] at h1
    have h2 := ((h1.2.2.congr fun x hx => (hd' x hx).symm).contDiffAt (x := 0)
      (Icc_mem_nhds (by norm_num) (by norm_num))).differentiableAt one_ne_zero
    refine not_differentiableAt_abs_zero ?_
    have h3 := (h2.sub_const 1).const_mul (1 / 2 : ℝ)
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    ring

/-! ### Immersions and embeddings of complexes -/

/-- An immersion is nondegenerate. -/
theorem isNondegenerate_of_isImmersion (h : IsImmersion I r K f) : IsNondegenerate I r K f := by
  refine fun s hs => ⟨h.1, h.2.1 s hs, fun x hx L hL v hv hv0 => ?_⟩
  obtain ⟨c, -, y, hy, z, hz, rfl⟩ := Checks.WhiteheadTriangulation.exists_smul_sub_eq
    (convex_convexHull ℝ (s : Set E)) hx (vectorSpan_mono ℝ (subset_convexHull ℝ (s : Set E)) hv)
  let L₁ : E →L[ℝ] G := L
  have h0 : c • L₁ (y - z) = 0 := (L₁.map_smul c _).symm.trans hv0
  rcases smul_eq_zero.1 h0 with rfl | h0
  · rw [zero_smul]
  · have h1 : L₁ (y - x) = L₁ (z - x) := by
      rw [← sub_eq_zero, ← map_sub, sub_sub_sub_cancel_right, h0]
    rw [h.2.2 x s hs s hs hx hx L L hL hL y hy z hz h1, sub_self, smul_zero]

/-- The cube map of the integer line is smooth and injective but degenerate: its derivative vanishes
at a vertex. -/
theorem not_isNondegenerate_cube :
    ¬ IsNondegenerate 𝓘(ℝ, ℝ) 1 SimplicialComplex.intLine (fun x : ℝ => x ^ 3) := by
  intro h
  have h1 := h _ (SimplicialComplex.pair_mem_faces_intLine 0)
  rw [isNondegenerateOn_pair (by simp)] at h1
  refine h1.2.2 0 (by simp) ?_
  simpa using ((hasDerivAt_pow 3 (0 : ℝ)).hasDerivWithinAt (s := Icc _ _)).derivWithin
    (uniqueDiffOn_Icc (by simp) (0 : ℝ) (by simp))

/-- A map of class `C^r` with a differentiable left inverse is an immersion. -/
theorem isImmersion_of_leftInverse (hr : 1 ≤ r)
    (hf : ∀ s ∈ K.faces, ContMDiffOn 𝓘(ℝ, E) I r f (convexHull ℝ (s : Set E))) {q : M → E}
    (hq : ∀ x ∈ K.space, MDifferentiableAt I 𝓘(ℝ, E) q (f x)) (hqf : ∀ x ∈ K.space, q (f x) = x) :
    IsImmersion I r K f := by
  have key : ∀ u ∈ K.faces, ∀ x ∈ convexHull ℝ (u : Set E), ∀ L : E →L[ℝ] G,
      HasMFDerivWithinAt 𝓘(ℝ, E) I f (convexHull ℝ (u : Set E)) x L →
      ∀ w ∈ convexHull ℝ (u : Set E), mfderiv I 𝓘(ℝ, E) q (f x) (L (w - x)) = w - x := by
    intro u hu x hx L hL w hw
    have hsub := K.convexHull_subset_space hu
    have h1 := (hq x (hsub hx)).hasMFDerivAt.comp_hasMFDerivWithinAt x hL
    have h2 : HasMFDerivWithinAt 𝓘(ℝ, E) 𝓘(ℝ, E) (q ∘ f) (convexHull ℝ (u : Set E)) x
        (ContinuousLinearMap.id ℝ E) :=
      (hasMFDerivWithinAt_id _ x).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun y hy => hqf y (hsub hy)) (hqf x (hsub hx))
    refine eq_of_hasMFDerivWithinAt (convex_convexHull ℝ _) hx h1 h2 ?_
    exact vsub_mem_vectorSpan ℝ hw hx
  refine ⟨hr, hf, fun x s hs t ht hxs hxt L L' hL hL' y hy z hz hyz => ?_⟩
  have h1 := key s hs x hxs L hL y hy
  have h2 := key t ht x hxt L' hL' z hz
  exact sub_left_injective (h1.symm.trans ((congrArg _ hyz).trans h2))

/-- A complex of the model vector space that lies in the target of a chart is mapped to the manifold
by an immersion, the inverse of the chart. -/
theorem isImmersion_extChartAt_symm (hr : 1 ≤ r) (p : M) {K : SimplicialComplex ℝ G}
    (hK : K.space ⊆ (extChartAt I p).target) : IsImmersion I r K (extChartAt I p).symm := by
  refine isImmersion_of_leftInverse hr (fun s hs => (contMDiffOn_extChartAt_symm p).mono
    ((K.convexHull_subset_space hs).trans hK)) (q := extChartAt I p) (fun x hx => ?_)
      fun x hx => (extChartAt I p).right_inv (hK hx)
  have : IsManifold I 1 M := .of_le hr
  refine mdifferentiableAt_extChartAt ?_
  rw [← extChartAt_source I]
  exact (extChartAt I p).map_target (hK hx)

/-- An injective map of a finite complex that is continuous on each simplex is a homeomorphism onto
its image. -/
theorem isEmbedding_polyhedron {X : Type*} [TopologicalSpace X] [T2Space X] {φ : E → X}
    (hK : K.faces.Finite) (hφ : ∀ s ∈ K.faces, ContinuousOn φ (convexHull ℝ (s : Set E)))
    (hinj : InjOn φ K.space) : Topology.IsEmbedding fun x : K.Polyhedron => φ x.1 := by
  have := hK.to_subtype
  have hs : ∀ s : K.faces, CompactSpace (convexHull ℝ (s.1 : Set E)) := fun s =>
    isCompact_iff_compactSpace.1 (s.1.finite_toSet.isCompact_convexHull ℝ)
  have : CompactSpace K.Polyhedron := by
    refine ⟨?_⟩
    have : (univ : Set K.Polyhedron) = ⋃ s : K.faces,
        range (Checks.WhiteheadTriangulation.simplexPoint s.2) := by
      refine (eq_univ_of_forall fun x => ?_).symm
      obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 x.2
      exact mem_iUnion.2 ⟨⟨s, hs⟩, ⟨x.1, hx⟩, rfl⟩
    rw [this]
    exact isCompact_iUnion fun s => isCompact_range
      (continuous_iSup_rng (i := s) continuous_coinduced_rng)
  refine (Continuous.isClosedEmbedding (f := fun x : K.Polyhedron => φ x.1) ?_ fun x y hxy =>
    Subtype.ext (hinj x.2 y.2 hxy)).isEmbedding
  exact continuous_iSup_dom.2 fun s => continuous_coinduced_dom.2
    (continuousOn_iff_continuous_domRestrict.1 (hφ s.1 s.2))

/-- An injective immersion of a finite complex is an embedding. -/
theorem isEmbedding_of_finite [T2Space M] (hK : K.faces.Finite) (h : IsImmersion I r K f)
    (hinj : InjOn f K.space) : IsEmbedding I r K f :=
  ⟨h, isEmbedding_polyhedron hK (fun s hs => (h.2.1 s hs).continuousOn) hinj⟩

/-- Every finite complex of a normed space is embedded in this space by the inclusion. -/
theorem isEmbedding_id (hK : K.faces.Finite) : IsEmbedding 𝓘(ℝ, E) ω K id :=
  isEmbedding_of_finite hK (isImmersion_of_leftInverse (by simp) (fun _ _ => contMDiffOn_id)
    (q := id) (fun _ _ => mdifferentiableAt_id) fun _ _ => rfl) (injOn_id _)

/-- Every finite complex in the target of a chart of a manifold is embedded in the manifold. -/
theorem isEmbedding_extChartAt_symm [T2Space M] (hr : 1 ≤ r) (p : M) {K : SimplicialComplex ℝ G}
    (hfin : K.faces.Finite) (hK : K.space ⊆ (extChartAt I p).target) :
    IsEmbedding I r K (extChartAt I p).symm :=
  isEmbedding_of_finite hfin (isImmersion_extChartAt_symm hr p hK)
    ((extChartAt I p).symm.injOn.mono hK)

/-- A map of class `C^r` of the whole space with injective differentials at the points of a complex
is an immersion of the complex. -/
theorem isImmersion_of_injective (hr : 1 ≤ r) (hf : ContMDiff 𝓘(ℝ, E) I r f)
    (hinj : ∀ x ∈ K.space, Function.Injective (mfderiv 𝓘(ℝ, E) I f x)) : IsImmersion I r K f := by
  refine ⟨hr, fun s _ => hf.contMDiffOn, fun x s hs t _ hxs hxt L L' hL hL' y hy z hz hyz => ?_⟩
  have hD : HasMFDerivAt 𝓘(ℝ, E) I f x (mfderiv 𝓘(ℝ, E) I f x) :=
    ((hf x).mdifferentiableAt (by rintro rfl; simp at hr)).hasMFDerivAt
  have h1 := eq_of_hasMFDerivWithinAt (convex_convexHull ℝ _) hxs hD.hasMFDerivWithinAt hL
    (vsub_mem_vectorSpan ℝ hy hxs)
  have h2 := eq_of_hasMFDerivWithinAt (convex_convexHull ℝ _) hxt hD.hasMFDerivWithinAt hL'
    (vsub_mem_vectorSpan ℝ hz hxt)
  exact sub_left_injective (hinj x (K.convexHull_subset_space hs hxs)
    (h1.trans (hyz.trans h2.symm)))

/-- The inclusion embeds the integer line in the real line. -/
theorem isEmbedding_intLine : IsEmbedding 𝓘(ℝ, ℝ) ω SimplicialComplex.intLine id :=
  ⟨isImmersion_of_leftInverse (by simp) (fun _ _ => contMDiffOn_id) (q := id)
    (fun _ _ => mdifferentiableAt_id) fun _ _ => rfl,
    (SimplicialComplex.IntLineTriangulation.triangulation (Homeomorph.refl ℝ)).homeo.isEmbedding⟩

/-- Wound around the circle, the integer line is immersed in the plane but not embedded. -/
theorem not_isEmbedding_circle :
    IsImmersion 𝓘(ℝ, ℝ × ℝ) ω SimplicialComplex.intLine (fun t : ℝ => (Real.cos t, Real.sin t)) ∧
    ¬ IsEmbedding 𝓘(ℝ, ℝ × ℝ) 1 SimplicialComplex.intLine
      (fun t : ℝ => (Real.cos t, Real.sin t)) := by
  constructor
  · refine isImmersion_of_injective (by simp)
      (Real.contDiff_cos.prodMk Real.contDiff_sin).contMDiff fun t _ u v huv => ?_
    have hd : fderiv ℝ (fun t : ℝ => (Real.cos t, Real.sin t)) t 1 = (-Real.sin t, Real.cos t) :=
      ((Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)).deriv
    let D := fderiv ℝ (fun t : ℝ => (Real.cos t, Real.sin t)) t
    have hD : ∀ w : ℝ, D w = w • (-Real.sin t, Real.cos t) := fun w => by
      rw [← hd, ← D.map_smul, smul_eq_mul, mul_one]
    rw [mfderiv_eq_fderiv] at huv
    have h1 : (show ℝ from u) • (-Real.sin t, Real.cos t) =
        (show ℝ from v) • (-Real.sin t, Real.cos t) := (hD u).symm.trans (huv.trans (hD v))
    have h2 : (-Real.sin t, Real.cos t) ≠ 0 := fun h => by
      have h3 := Real.sin_sq_add_cos_sq t
      simp only [Prod.mk_eq_zero, neg_eq_zero] at h
      rw [h.1, h.2] at h3
      norm_num at h3
    exact smul_left_injective ℝ h2 h1
  · intro h
    have h0 : ∀ x : ℝ, x ∈ SimplicialComplex.intLine.space := fun x =>
      SimplicialComplex.space_intLine.ge (mem_univ x)
    have h1 := h.2.injective (a₁ := ⟨0, h0 0⟩) (a₂ := ⟨2 * Real.pi, h0 _⟩) (by simp)
    have h2 : (0 : ℝ) = 2 * Real.pi := congrArg Subtype.val h1
    linarith [Real.pi_pos]

/-- The absolute value folds the integer line at a vertex: it is nondegenerate but no immersion. -/
theorem not_isImmersion_abs :
    IsNondegenerate 𝓘(ℝ, ℝ) ω SimplicialComplex.intLine (fun x : ℝ => |x|) ∧
    ¬ IsImmersion 𝓘(ℝ, ℝ) 1 SimplicialComplex.intLine (fun x : ℝ => |x|) := by
  have hlin : ∀ (c : ℝ) (s : Finset ℝ), c ≠ 0 →
      IsNondegenerateOn 𝓘(ℝ, ℝ) ω (fun x : ℝ => c * x) s := fun c s hc =>
    (isNondegenerateOn_linear (c • ContinuousLinearMap.id ℝ ℝ)).2 fun x _ y _ h =>
      mul_left_cancel₀ hc (by simpa using h)
  constructor
  · rintro s ⟨-, k, hk⟩
    have hx : ∀ x ∈ convexHull ℝ (s : Set ℝ), x ∈ Icc (k : ℝ) (k + 1) := fun x hx =>
      (SimplicialComplex.convexHull_pair_intLine k).le (convexHull_mono (Finset.coe_subset.2 hk) hx)
    rcases le_or_gt 0 k with h | h
    · refine isNondegenerateOn_congr (fun x hxs => ?_) (hlin 1 s one_ne_zero)
      have : (0 : ℝ) ≤ k := by exact_mod_cast h
      simp [abs_of_nonneg (this.trans (hx x hxs).1)]
    · refine isNondegenerateOn_congr (fun x hxs => ?_) (hlin (-1) s (by norm_num))
      have : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : k + 1 ≤ 0)
      simp [abs_of_nonpos ((hx x hxs).2.trans this)]
  · intro h
    have hC := SimplicialComplex.convexHull_pair_intLine
    have h1 : HasDerivWithinAt (fun x : ℝ => |x|) (-1) (Icc (-1) 0) 0 :=
      (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt.congr (fun x hx => abs_of_nonpos hx.2) (by simp)
    have h2 : HasDerivWithinAt (fun x : ℝ => |x|) 1 (Icc 0 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr (fun x hx => abs_of_nonneg hx.1) (by simp)
    have h3 := h.2.2 0 _ (SimplicialComplex.pair_mem_faces_intLine (-1)) _
      (SimplicialComplex.pair_mem_faces_intLine 0) (by rw [hC]; simp) (by rw [hC]; simp) _ _
      (by rw [hC]; simpa using h1.hasFDerivWithinAt.hasMFDerivWithinAt)
      (by rw [hC]; simpa using h2.hasFDerivWithinAt.hasMFDerivWithinAt)
      (-1) (by rw [hC]; simp) 1 (by rw [hC]; simp)
    have h4 : (-1 : ℝ) = 1 := h3 (by
      change ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ) (-1 - 0) =
        ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) (1 - 0)
      simp)
    norm_num at h4

/-! ### Two edges with a common tangent -/

/-- The complex of the two edges from the origin to `(1, 0)` and to `(1, 1)`. -/
noncomputable def corner : SimplicialComplex ℝ (ℝ × ℝ) where
  faces := {s | s.Nonempty ∧ ∃ n < 2, s ⊆ {0, SimplicialComplex.fanEnd n}}
  isRelLowerSet_faces := fun _ ⟨h, n, hn, hs⟩ =>
    ⟨h, fun _ hts ht => ⟨ht, n, hn, hts.trans hs⟩⟩
  indep := fun ⟨h, n, _, hs⟩ => SimplicialComplex.fan.indep ⟨h, n, hs⟩
  inter_subset_convexHull := fun ⟨h, n, _, hs⟩ ⟨h', m, _, ht⟩ =>
    SimplicialComplex.fan.inter_subset_convexHull ⟨h, n, hs⟩ ⟨h', m, ht⟩

/-- The map `(x, y) ↦ (x, x y)`, which sends the lines through the origin to parabolas with the same
tangent. -/
def bend (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, p.1 * p.2)

/-- Two edges with a common tangent at their common vertex: the map is nondegenerate of class `C^ω`
and a homeomorphism onto its image but no immersion. -/
theorem not_isImmersion_bend : IsNondegenerate 𝓘(ℝ, ℝ × ℝ) ω corner bend ∧
    (Topology.IsEmbedding fun x : corner.Polyhedron => bend x.1) ∧
    ¬ IsImmersion 𝓘(ℝ, ℝ × ℝ) 1 corner bend := by
  have hd : ∀ p, HasFDerivAt bend ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := fun p =>
    hasFDerivAt_fst.prodMk (hasFDerivAt_fst.mul hasFDerivAt_snd)
  have hsm : ContDiff ℝ ω bend := by unfold bend; fun_prop
  have hmem : ∀ p ∈ corner.space, ∃ n : ℕ, ∃ t : ℝ, p = t • SimplicialComplex.fanEnd n := by
    intro p hp
    obtain ⟨s, ⟨-, n, -, hs⟩, hps⟩ := SimplicialComplex.mem_space_iff.1 hp
    obtain ⟨t, -, ht⟩ := SimplicialComplex.mem_convexHull_fanEdge.1
      (convexHull_mono (Finset.coe_subset.2 hs) hps)
    exact ⟨n, t, ht⟩
  refine ⟨fun s hs => ⟨by simp, hsm.contMDiff.contMDiffOn, fun x hx L hL v hv hv0 => ?_⟩,
    isEmbedding_polyhedron ?_ (fun _ _ => hsm.continuous.continuousOn) fun p hp q hq hpq => ?_,
    fun h => ?_⟩
  · have h1 := eq_of_hasMFDerivWithinAt (convex_convexHull ℝ _) hx
      (hd x).hasFDerivWithinAt.hasMFDerivWithinAt hL
      (vectorSpan_mono ℝ (subset_convexHull ℝ (s : Set (ℝ × ℝ))) hv)
    obtain ⟨-, n, -, hsn⟩ := hs
    have h2 := vectorSpan_mono ℝ (Finset.coe_subset.2 hsn) hv
    rw [Finset.coe_pair, vectorSpan_pair_rev] at h2
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h2
    have h3 : c * (SimplicialComplex.fanEnd n - 0).1 = 0 := congrArg Prod.fst (h1.trans hv0)
    have h4 : c = 0 := by simpa [SimplicialComplex.fanEnd] using h3
    rw [h4, zero_smul]
  · refine ((finite_Iio 2).biUnion fun n _ => (Finset.finite_toSet
      ({0, SimplicialComplex.fanEnd n} : Finset (ℝ × ℝ)).powerset)).subset ?_
    rintro s ⟨-, n, hn, hs⟩
    exact mem_biUnion (x := n) hn (Finset.mem_coe.2 (Finset.mem_powerset.2 hs))
  · obtain ⟨n, t, rfl⟩ := hmem p hp
    obtain ⟨m, u, rfl⟩ := hmem q hq
    have h1 : t = u := by simpa [bend, SimplicialComplex.fanEnd] using congrArg Prod.fst hpq
    subst h1
    have h2 : t * (t * n) = t * (t * m) := by
      simpa [bend, SimplicialComplex.fanEnd] using congrArg Prod.snd hpq
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · ext
      · simp [SimplicialComplex.fanEnd]
      · simpa [SimplicialComplex.fanEnd] using mul_left_cancel₀ ht h2
  · have hedge : ∀ n < 2, ({0, SimplicialComplex.fanEnd n} : Finset (ℝ × ℝ)) ∈ corner.faces :=
      fun n hn => ⟨Finset.insert_nonempty _ _, n, hn, Finset.Subset.rfl⟩
    have h0 : ∀ n, (0 : ℝ × ℝ) ∈ convexHull ℝ
        (({0, SimplicialComplex.fanEnd n} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := fun n =>
      subset_convexHull ℝ _ (by simp)
    have h1 : ∀ n, SimplicialComplex.fanEnd n ∈ convexHull ℝ
        (({0, SimplicialComplex.fanEnd n} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) := fun n =>
      subset_convexHull ℝ _ (by simp)
    have h2 : fderiv ℝ bend 0 (SimplicialComplex.fanEnd 0 - 0) =
        fderiv ℝ bend 0 (SimplicialComplex.fanEnd 1 - 0) := by
      rw [(hd 0).fderiv]
      ext <;> simp [SimplicialComplex.fanEnd]
    have h3 := (hd 0).differentiableAt.hasFDerivAt
    have h2 := h.2.2 0 _ (hedge 0 (by norm_num)) _ (hedge 1 (by norm_num)) (h0 0) (h0 1) _ _
      h3.hasFDerivWithinAt.hasMFDerivWithinAt h3.hasFDerivWithinAt.hasMFDerivWithinAt
      _ (h1 0) _ (h1 1) h2
    simpa [SimplicialComplex.fanEnd] using congrArg Prod.snd h2

/-! ### Smooth maps of a simplex as restrictions of smooth maps -/

/-- A simplex is the image of the standard simplex under a linear map with a left inverse. -/
theorem exists_coordinates (hs : AffineIndependent ℝ ((↑) : s → E)) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) :
    ∃ (P : (Fin s.card → ℝ) →L[ℝ] E) (Q : E → Fin s.card → ℝ), ContDiff ℝ ω Q ∧
      P '' AbstractSimplicialComplex.closedFace Finset.univ = convexHull ℝ (s : Set E) ∧
      ∀ y ∈ AbstractSimplicialComplex.closedFace Finset.univ, Q (P y) = y := by
  classical
  let Φ : Fin s.card → E := fun i => (s.equivFin.symm i : E)
  have hΦ : Φ '' (Finset.univ : Finset (Fin s.card)) = s := by
    rw [Finset.coe_univ, image_univ]
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact (s.equivFin.symm i).2
    · exact fun hz => ⟨s.equivFin ⟨z, hz⟩, by simp [Φ]⟩
  let A : AbstractSimplicialComplex (Fin s.card) :=
    { faces := {t | t.Nonempty}
      isRelLowerSet_faces := fun _ h => ⟨h, fun _ _ h' => h'⟩
      singleton_mem := fun _ => Finset.singleton_nonempty _ }
  let L : SimplicialComplex ℝ E :=
    { faces := {t | t.Nonempty ∧ t ⊆ s}
      isRelLowerSet_faces := fun _ h => ⟨h.1, fun _ h' h'' => ⟨h'', h'.trans h.2⟩⟩
      indep := fun h => hs.mono (Finset.coe_subset.2 h.2)
      inter_subset_convexHull := fun h h' => (hs.convexHull_inter h.2 h'.2).ge }
  have h : Checks.GluedSimplices.IsPlacement A L Φ := by
    refine ⟨fun i j hij => by simpa [Φ, Subtype.ext_iff] using hij, fun t => ⟨fun ht => ?_, ?_⟩⟩
    · have : (t : Set E) = Φ '' (Finset.univ.filter fun i => Φ i ∈ t : Finset (Fin s.card)) := by
        ext z
        constructor
        · intro hz
          obtain ⟨i, -, rfl⟩ := hΦ.ge (ht.2 hz)
          exact ⟨i, by simpa using hz, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          simpa using hi
      refine ⟨_, ?_, this⟩
      obtain ⟨z, hz⟩ := ht.1
      obtain ⟨i, hi, -⟩ := this.le hz
      exact ⟨i, hi⟩
    · rintro ⟨u, ⟨i, hi⟩, htu⟩
      exact ⟨⟨Φ i, htu.ge (mem_image_of_mem Φ hi)⟩, fun z hz =>
        hΦ.le (image_mono (Finset.coe_subset.2 (Finset.subset_univ u)) (htu.le hz))⟩
  have hmem : ∀ z, z ∈ convexHull ℝ (s : Set E) ↔
      ∃ y ∈ AbstractSimplicialComplex.closedFace Finset.univ, ∑ i, y i • Φ i = z := fun z => by
    rw [← hΦ]
    exact SharedLemmasB.SmoothTriangulations.mem_convexHull_iff h
  obtain ⟨y₀, hy₀, hyx⟩ := (hmem x).1 hx
  obtain ⟨i₀⟩ : Nonempty (Fin s.card) := by
    by_contra hn
    have := not_nonempty_iff.1 hn
    simpa using hy₀.1.2
  obtain ⟨q, hq⟩ := SharedLemmasB.SmoothTriangulations.exists_coordinates h
    (s := Finset.univ) ⟨i₀, Finset.mem_univ _⟩
  let P : (Fin s.card → ℝ) →L[ℝ] E :=
    LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ Φ)
  have hP : ∀ y, P y = ∑ i, y i • Φ i := fun _ => rfl
  refine ⟨P, fun z => y₀ + q (z - x), by fun_prop, ?_, fun y hy => ?_⟩
  · ext z
    rw [hmem]
    rfl
  · have : P y - x = ∑ i, (y - y₀) i • Φ i := by rw [← hP, map_sub, hP y₀, hyx]
    simp only
    rw [this, hq _ (by simp) (by simp [Finset.sum_sub_distrib, hy.1.2, hy₀.1.2]), add_sub_cancel]

omit [IsManifold I r M] in
/-- **Smoothness read in charts.**  A map is nondegenerate of class `C^∞` on a simplex exactly when
near each point of the simplex its expression in a chart is there the restriction of a smooth map
whose derivative at the point is injective on the directions of the simplex. -/
theorem isNondegenerateOn_top_iff [FiniteDimensional ℝ G] [IsManifold I ∞ M]
    (hs : AffineIndependent ℝ ((↑) : s → E)) :
    IsNondegenerateOn I ∞ f s ↔ ∀ x ∈ convexHull ℝ (s : Set E), ∃ g : E → G, ∃ U ∈ 𝓝 x,
      ContDiffOn ℝ ∞ g U ∧
      (∀ y ∈ U ∩ convexHull ℝ (s : Set E),
        f y ∈ (extChartAt I (f x)).source ∧ g y = extChartAt I (f x) (f y)) ∧
      ∀ v ∈ vectorSpan ℝ (s : Set E), fderiv ℝ g x v = 0 → v = 0 := by
  constructor
  · intro h x hx
    obtain ⟨P, Q, hQ, hP, hQP⟩ := exists_coordinates hs hx
    obtain ⟨y₀, hy₀, hyx⟩ := hP.ge hx
    have hQx : Q x = y₀ := by rw [← hyx, hQP y₀ hy₀]
    obtain ⟨U, hU, hUeq⟩ := continuousOn_iff'.1 h.2.1.continuousOn _ (chartAt H (f x)).open_source
    have hxU : x ∈ U := (hUeq.subset ⟨by simp, hx⟩).1
    have hF : ContDiffOn ℝ ∞ (extChartAt I (f x) ∘ f) (convexHull ℝ (s : Set E) ∩ U) :=
      contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (n := ∞)).comp
        (h.2.1.mono inter_subset_left) fun y hy => (hUeq.symm.subset ⟨hy.2, hy.1⟩).1)
    have hFP : ContDiffOn ℝ ∞ ((extChartAt I (f x) ∘ f) ∘ P)
        (AbstractSimplicialComplex.closedFace Finset.univ ∩ P ⁻¹' U) :=
      hF.comp P.contDiff.contDiffOn fun y hy => ⟨hP.le (mem_image_of_mem P hy.1), hy.2⟩
    obtain ⟨k, hk, hkF⟩ := Checks.exists_contDiff_extension_closedFace hy₀
      ((hU.preimage P.continuous).mem_nhds (show P y₀ ∈ U by rwa [hyx])) hFP
    obtain ⟨V, hV, hVk⟩ := (hQ.continuous.tendsto' x y₀ hQx |>.eventually hkF).exists_mem
    have hg : ContDiff ℝ ∞ (k ∘ Q) := hk.comp (hQ.of_le (by simp))
    have heq : ∀ y ∈ V ∩ convexHull ℝ (s : Set E), (k ∘ Q) y = extChartAt I (f x) (f y) := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := hP.ge hy.2
      have := hVk _ hy.1
      rw [hQP w hw] at this
      rw [Function.comp_apply, hQP w hw, this hw]
      rfl
    refine ⟨k ∘ Q, U ∩ V, inter_mem (hU.mem_nhds hxU) hV, hg.contDiffOn, fun y hy =>
      ⟨?_, heq y ⟨hy.1.2, hy.2⟩⟩, fun v hv hv0 => h.2.2 x hx _ (hasMFDerivWithinAt_iff.2
        ⟨h.2.1.continuousOn x hx, ?_⟩) v hv hv0⟩
    · rw [extChartAt_source]
      exact (hUeq.symm.subset ⟨hy.1.1, hy.2⟩).1
    · refine ((hg.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt).congr_of_eventuallyEq
        ?_ (heq x ⟨mem_of_mem_nhds hV, hx⟩).symm
      filter_upwards [mem_nhdsWithin_of_mem_nhds hV, self_mem_nhdsWithin] with y hy hy'
      exact (heq y ⟨hy, hy'⟩).symm
  · intro h
    have key : ∀ x ∈ convexHull ℝ (s : Set E), ∃ g : E → G, ContDiffAt ℝ ∞ g x ∧
        extChartAt I (f x) ∘ f =ᶠ[𝓝[convexHull ℝ (s : Set E)] x] g ∧
        ContinuousWithinAt f (convexHull ℝ (s : Set E)) x ∧
        ∀ v ∈ vectorSpan ℝ (s : Set E), fderiv ℝ g x v = 0 → v = 0 := by
      intro x hx
      obtain ⟨g, U, hU, hg, hgf, hinj⟩ := h x hx
      have hev : ∀ᶠ y in 𝓝[convexHull ℝ (s : Set E)] x,
          y ∈ U ∩ convexHull ℝ (s : Set E) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with y hy hy'
        exact ⟨hy, hy'⟩
      refine ⟨g, hg.contDiffAt hU, hev.mono fun y hy => (hgf y hy).2.symm, ?_, hinj⟩
      have h1 : Tendsto (fun y => (extChartAt I (f x)).symm (g y))
          (𝓝[convexHull ℝ (s : Set E)] x) (𝓝 (f x)) := by
        have h2 := (hg.contDiffAt hU).continuousAt.mono_left
          (nhdsWithin_le_nhds (s := convexHull ℝ (s : Set E)))
        rw [(hgf x ⟨mem_of_mem_nhds hU, hx⟩).2] at h2
        have h3 := continuousAt_extChartAt_symm (I := I) (f x)
        rw [ContinuousAt, extChartAt_to_inv] at h3
        exact h3.comp h2
      refine h1.congr' (hev.mono fun y hy => ?_)
      rw [(hgf y hy).2, (extChartAt I (f x)).left_inv (hgf y hy).1]
    refine ⟨by simp, fun x hx => ?_, fun x hx L hL v hv hv0 => ?_⟩
    · obtain ⟨g, hg, hgf, hc, -⟩ := key x hx
      exact (contMDiffWithinAt_iff_target (I' := I)).2 ⟨hc,
        hg.contMDiffAt.contMDiffWithinAt.congr_of_eventuallyEq hgf (hgf.self_of_nhdsWithin hx)⟩
    · obtain ⟨g, hg, hgf, hc, hinj⟩ := key x hx
      refine hinj v hv ((eq_of_hasMFDerivWithinAt (I := I) (f := f) (convex_convexHull ℝ _) hx
        (hasMFDerivWithinAt_iff.2 ⟨hc, ?_⟩) hL
          (vectorSpan_mono ℝ (subset_convexHull ℝ _) hv)).trans hv0)
      exact (hg.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq hgf
        (hgf.self_of_nhdsWithin hx)

/-! ### Triangulations of class `C^r` -/

/-- The triangulations by finite abstract complexes of the library are the case of a finite complex:
a triangulation of this kind that is the same as one by a geometric complex, up to placing the
vertices, is of class `C^r` exactly when the other one is. -/
theorem isOfClass_iff_of_agree {T : TriangulationB M} {S : SpaceTriangulation M E}
    {Φ : Fin T.numVertices → E} (h : SharedLemmasB.FiniteTriangulations.Agree T S Φ) :
    T.IsOfClass I r ↔ 1 ≤ r ∧ IsOfClass I r S := by
  classical
  refine and_congr_right fun hr => ?_
  let P : (Fin T.numVertices → ℝ) →L[ℝ] E :=
    LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ Φ)
  have hP : ∀ y, P y = ∑ i, y i • Φ i := fun _ => rfl
  -- the affine inverse of `P` on a simplex
  have hQ : ∀ s ∈ T.complex.faces, ∃ (Q : E → Fin T.numVertices → ℝ)
      (q : E →L[ℝ] Fin T.numVertices → ℝ), (∀ x, HasFDerivAt Q q x) ∧ ContDiff ℝ ω Q ∧
      (∀ y ∈ AbstractSimplicialComplex.closedFace s, Q (P y) = y) ∧
      ∀ v : Fin T.numVertices → ℝ, (∀ i, i ∉ s → v i = 0) → ∑ i, v i = 0 → q (P v) = v := by
    intro s hs
    obtain ⟨q, hq⟩ := SharedLemmasB.SmoothTriangulations.exists_coordinates h.isPlacement hs
    obtain ⟨i, hi⟩ := T.nonempty_of_mem s hs
    refine ⟨fun z => Pi.single i 1 + q (z - P (Pi.single i 1)), q, fun x => ?_, by fun_prop,
      fun y hy => ?_, fun v h0 h1 => hq v h0 h1⟩
    · have := (q.hasFDerivAt (x := x - P (Pi.single i 1))).comp x
        ((hasFDerivAt_id x).sub_const (P (Pi.single i 1)))
      simpa using this.const_add (Pi.single i 1)
    · have : P y - P (Pi.single i 1) = P (y - Pi.single i 1) := (map_sub P _ _).symm
      simp only
      rw [this, hP, hq, add_sub_cancel]
      · intro j hj
        rw [Pi.sub_apply, hy.2 j hj, Pi.single_eq_of_ne (by rintro rfl; exact hj hi), sub_zero]
      · simp [Finset.sum_sub_distrib, hy.1.2]
  have hPmem : ∀ (s : Finset (Fin T.numVertices)) z, z ∈ convexHull ℝ (Φ '' s) ↔
      ∃ y ∈ AbstractSimplicialComplex.closedFace s, P y = z := fun s z =>
    SharedLemmasB.SmoothTriangulations.mem_convexHull_iff h.isPlacement
  constructor
  · intro hT t ht
    obtain ⟨s, hs, hst⟩ := (h.isPlacement.2 t).1 ht
    obtain ⟨g, hg, hgsm, hginj⟩ := hT s hs
    obtain ⟨Q, q, hQd, hQsm, hQP, hqP⟩ := hQ s hs
    have hQm : MapsTo Q (convexHull ℝ (t : Set E)) (AbstractSimplicialComplex.closedFace s) := by
      intro z hz
      rw [hst] at hz
      obtain ⟨y, hy, rfl⟩ := (hPmem s z).1 hz
      rwa [hQP y hy]
    refine ⟨g ∘ Q, fun x hx => ?_, hr, hgsm.comp (hQsm.of_le le_top).contMDiff.contMDiffOn hQm,
      fun x hx L hL v hv hv0 => ?_⟩
    · rw [hst] at hx
      obtain ⟨y, hy, hyx⟩ := (hPmem s x.1).1 hx
      have hy' : y ∈ T.complex.stdRealization := mem_biUnion hs hy
      rw [Function.comp_apply, ← hyx, hQP y hy, hg ⟨y, hy'⟩ hy]
      exact (h.homeo_eq ⟨y, hy'⟩ x hyx.symm).symm
    · rw [hst] at hx hv
      obtain ⟨y, hy, rfl⟩ := (hPmem s x).1 hx
      obtain ⟨u, hu0, hu1, rfl⟩ := SharedLemmasB.SmoothTriangulations.mem_vectorSpan_iff.1 hv
      have hL' := hL.comp y P.hasMFDerivWithinAt (s := AbstractSimplicialComplex.closedFace s)
        fun z hz => by
          rw [mem_preimage, hst]
          exact (hPmem s _).2 ⟨z, hz, rfl⟩
      have hL'' := hL'.congr_of_eventuallyEq (f₁ := g) (eventually_nhdsWithin_of_forall fun z hz =>
        (congrArg g (hQP z hz)).symm) (congrArg g (hQP y hy)).symm
      have := hginj y hy _ hL'' u hu0 hu1 hv0
      simp [this]
  · intro hS s hs
    have hst : ((s.image Φ : Finset E) : Set E) = Φ '' s := Finset.coe_image
    obtain ⟨f, hf, -, hfsm, hfinj⟩ := hS _ ((h.isPlacement.2 _).2 ⟨s, hs, hst⟩)
    obtain ⟨Q, q, hQd, hQsm, hQP, hqP⟩ := hQ s hs
    rw [hst] at hf hfsm hfinj
    have hPm : MapsTo P (AbstractSimplicialComplex.closedFace s) (convexHull ℝ (Φ '' s)) :=
      fun z hz => (hPmem s _).2 ⟨z, hz, rfl⟩
    refine ⟨f ∘ P, fun y hy => ?_, hfsm.comp P.contDiff.contMDiff.contMDiffOn hPm,
      fun y hy L hL v hv0 hv1 hLv => ?_⟩
    · have hx : P y.1 ∈ S.complex.space := S.complex.convexHull_subset_space
        ((h.isPlacement.2 _).2 ⟨s, hs, hst⟩) (by rw [hst]; exact hPm hy)
      exact (hf ⟨P y.1, hx⟩ (hPm hy)).trans (h.homeo_eq y ⟨P y.1, hx⟩ rfl)
    · have hPy : Q (P y) = y := hQP y hy
      have hL' : HasMFDerivWithinAt 𝓘(ℝ, E) I ((f ∘ P) ∘ Q) (convexHull ℝ (Φ '' s)) (P y)
          (ContinuousLinearMap.comp (show (Fin T.numVertices → ℝ) →L[ℝ] G from L) q) := by
        refine HasMFDerivWithinAt.comp (u := AbstractSimplicialComplex.closedFace s) (P y) ?_
          (hQd (P y)).hasFDerivWithinAt.hasMFDerivWithinAt fun z hz => ?_
        · rw [hPy]
          exact hL
        · obtain ⟨w, hw, rfl⟩ := (hPmem s z).1 hz
          rwa [mem_preimage, hQP w hw]
      have hL'' := hL'.congr_of_eventuallyEq (f₁ := f) (eventually_nhdsWithin_of_forall
        fun z hz => by
        obtain ⟨w, hw, rfl⟩ := (hPmem s z).1 hz
        simp only [Function.comp_apply, hQP w hw]) (by simp only [Function.comp_apply, hPy])
      have h0 := hfinj _ (hPm hy) _ hL'' (P v) (by
        rw [← hst, hst]
        exact SharedLemmasB.SmoothTriangulations.mem_vectorSpan_iff.2 ⟨v, hv0, hv1, rfl⟩) (by
        rw [← hqP v hv0 hv1] at hLv
        exact hLv)
      rw [← hqP v hv0 hv1, h0, map_zero]

/-- A triangulation extends to a map of the ambient vector space. -/
theorem exists_extension [Nonempty M] (T : SpaceTriangulation M E) :
    ∃ F : E → M, ∀ x : T.complex.Polyhedron, F x.1 = T.homeo x := by
  classical
  exact ⟨fun x => if h : x ∈ T.complex.space then T.homeo ⟨x, h⟩ else Classical.arbitrary M,
    fun x => dif_pos x.2⟩

/-- A triangulation is of class `C^r` exactly when its homeomorphism is nondegenerate of this
class. -/
theorem isOfClass_iff_isNondegenerate {T : SpaceTriangulation M E} {F : E → M}
    (hF : ∀ x : T.complex.Polyhedron, F x.1 = T.homeo x) :
    IsOfClass I r T ↔ IsNondegenerate I r T.complex F := by
  refine forall₂_congr fun s hs => ⟨fun ⟨f, hf, h⟩ => isNondegenerateOn_congr (fun x hx => ?_) h,
    fun h => ⟨F, fun x _ => hF x, h⟩⟩
  have hx' := T.complex.convexHull_subset_space hs hx
  exact (hf ⟨x, hx'⟩ hx).trans (hF ⟨x, hx'⟩).symm

omit [IsManifold I r M] in
/-- The triangulations of class `C^∞` are the smooth triangulations of the library. -/
theorem isOfClass_top_iff [FiniteDimensional ℝ G] [IsManifold I ∞ M] {T : SpaceTriangulation M E} :
    IsOfClass I ∞ T ↔ T.IsSmooth I := by
  rcases isEmpty_or_nonempty M with hM | hM
  · have h0 : ∀ s, s ∉ T.complex.faces := fun s hs => by
      obtain ⟨v, hv⟩ := T.complex.nonempty_of_mem_faces hs
      exact hM.elim (T.homeo ⟨v, T.complex.subset_space hs hv⟩)
    exact ⟨fun _ s hs => (h0 s hs).elim, fun _ s hs => (h0 s hs).elim⟩
  obtain ⟨F, hF⟩ := exists_extension T
  rw [isOfClass_iff_isNondegenerate hF]
  refine forall₂_congr fun s hs => ?_
  have hsub := T.complex.convexHull_subset_space hs
  rw [isNondegenerateOn_top_iff (T.complex.indep hs)]
  constructor
  · intro h x hx
    obtain ⟨g, U, hU, hg, hgF, hinj⟩ := h x hx
    refine ⟨g, U, hU, hg, fun y hy => ?_, hinj⟩
    have := hgF y hy
    rwa [hF x, hF y] at this
  · intro h x hx
    obtain ⟨g, U, hU, hg, hgF, hinj⟩ := h ⟨x, hsub hx⟩ hx
    refine ⟨g, U, hU, hg, fun y hy => ?_, hinj⟩
    have := hgF ⟨y, hsub hy.2⟩ hy
    beta_reduce at this
    rwa [← hF ⟨x, hsub hx⟩, ← hF ⟨y, hsub hy.2⟩] at this

omit [IsManifold I r M] in
/-- **Smooth triangulations are the smooth embeddings of a complex onto the manifold**, which is how
Munkres defines them. -/
theorem isOfClass_top_iff_isEmbedding [WeaklyLocallyCompactSpace M] [FiniteDimensional ℝ G]
    [IsManifold I ∞ M] {T : SpaceTriangulation M E} {F : E → M}
    (hF : ∀ x : T.complex.Polyhedron, F x.1 = T.homeo x) :
    IsOfClass I ∞ T ↔ IsEmbedding I ∞ T.complex F := by
  refine ⟨fun h => ⟨⟨by simp, fun s hs => ((isOfClass_iff_isNondegenerate hF).1 h s hs).2.1,
    fun x s hs t ht hxs hxt L L' hL hL' y hy z hz hyz => ?_⟩, ?_⟩, fun h =>
      (isOfClass_iff_isNondegenerate hF).2 (isNondegenerate_of_isImmersion h.1)⟩
  · have h1 := (Checks.WhiteheadTriangulation.isSmooth_iff_isImmersion.1 (isOfClass_top_iff.1 h)).2
    let p : T.complex.Polyhedron := ⟨x, T.complex.convexHull_subset_space hs hxs⟩
    have hread : ∀ v : T.complex.Polyhedron, Checks.WhiteheadTriangulation.reading I T p v.1 =
        extChartAt I (F x) (F v.1) := fun v => by
      rw [Checks.WhiteheadTriangulation.reading_val, hF v, show F x = T.homeo p from hF p]
    have key : ∀ u ∈ T.complex.faces, ∀ L : E →L[ℝ] G, x ∈ convexHull ℝ (u : Set E) →
        HasMFDerivWithinAt 𝓘(ℝ, E) I F (convexHull ℝ (u : Set E)) x L →
        ∀ w ∈ convexHull ℝ (u : Set E), HasDerivWithinAt (fun a : ℝ =>
          Checks.WhiteheadTriangulation.reading I T p (p.1 + a • (w - p.1))) (L (w - x))
            (Icc 0 1) 0 := by
      intro u hu L hxu hL w hw
      have hsub := T.complex.convexHull_subset_space hu
      have hc : HasDerivAt (fun a : ℝ => x + a • (w - x)) (w - x) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w - x)).const_add x
      have hm : MapsTo (fun a : ℝ => x + a • (w - x)) (Icc 0 1) (convexHull ℝ (u : Set E)) :=
        fun a ha => (convex_convexHull ℝ _).add_smul_sub_mem hxu hw ha
      exact ((hasMFDerivWithinAt_iff.1 hL).2.comp_hasDerivWithinAt_of_eq (0 : ℝ)
        hc.hasDerivWithinAt hm (by simp)).congr (fun a ha => hread ⟨_, hsub (hm ha)⟩)
          (hread ⟨_, hsub (hm ⟨le_rfl, zero_le_one⟩)⟩)
    exact h1 p s hs t ht hxs hxt y hy z hz _ (key s hs L hxs hL y hy)
      ((key t ht L' hxt hL' z hz).congr_deriv hyz.symm)
  · rw [funext hF]
    exact T.homeo.isEmbedding

/-- The integer line triangulates the real line analytically. -/
theorem isOfClass_line :
    IsOfClass 𝓘(ℝ, ℝ) ω
      (SimplicialComplex.IntLineTriangulation.triangulation (Homeomorph.refl ℝ)) :=
  fun _ _ => ⟨id, fun _ _ => rfl,
    (isNondegenerateOn_linear (ContinuousLinearMap.id ℝ ℝ)).2 (injOn_id _)⟩

/-- Followed by the homeomorphism `x ↦ x ^ 3` it is a triangulation of no class. -/
theorem not_isOfClass_cube :
    ¬ IsOfClass 𝓘(ℝ, ℝ) 1 (SimplicialComplex.IntLineTriangulation.triangulation
      SimplicialComplex.IntLineTriangulation.cube) := fun h =>
  not_isNondegenerate_cube ((isOfClass_iff_isNondegenerate fun _ => rfl).1 h)

/-- **The spheres are triangulated smoothly** by the boundary of a simplex. -/
theorem exists_isOfClass_sphere (n : ℕ) :
    ∃ S : SpaceTriangulation (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (EuclideanSpace ℝ (Fin (Manifold.sphereTriangulation n).numVertices)),
      IsOfClass (𝓡 n) ∞ S := by
  obtain ⟨S, hS⟩ := SharedLemmasB.FiniteTriangulations.exists_spaceTriangulation
    (Manifold.sphereTriangulation n)
  refine ⟨S, ((isOfClass_iff_of_agree hS).1 ⟨by simp, fun s hs =>
    ⟨Manifold.sphereTriangulationMap n, fun y _ => Manifold.sphereTriangulationMap_eq y, ?_,
      fun _ hy _ hL _ hv hsum hLv => ?_⟩⟩).2⟩
  · exact Manifold.contMDiffOn_sphereTriangulationMap.mono fun _ hw =>
      Manifold.simplexPoint_ne_zero (Manifold.closedFace_subset_simplexBoundary hs hw)
  · exact Manifold.eq_zero_of_hasMFDerivWithinAt_sphereTriangulation hs
      (fun w _ => Manifold.sphereTriangulationMap_eq w) hy hL hv hsum hLv

end Published2.SmoothComplex.Sanity
