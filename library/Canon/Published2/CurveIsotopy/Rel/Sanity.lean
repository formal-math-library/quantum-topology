/-
Tests for isotopy of curves relative to marked points.
-/
import Canon.Lemmas.Links2.AmbientIsotopy.Stages
import Canon.Published2.AmbientIsotopy.Flow
import Canon.Published2.AmbientIsotopy.Operations
import Canon.Published2.AmbientIsotopy.Supported
import Canon.Published2.CurveIsotopy.Rel
import Canon.Surface.SmoothRelMulticurve
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Homotopy.Lifting

/-!
# Tests for isotopy relative to marked points

* It is an equivalence relation; with fewer marked points more subsets are isotopic; isotopic
  subsets contain the same marked points.
* Without marked points, and relative to the boundary, it is the isotopy of multicurves of the
  library.
* Example in the plane: two concentric circles are isotopic relative to their centre, but not
  relative to a point between them.
* The marked points never move: a segment is not isotopic to the spiral with the same ends, relative
  to the ends and the centre, although a diffeomorphism that is isotopic to the identity fixes these
  points and carries the one onto the other.
-/

namespace Published2.CurveIsotopy.Sanity

open Set
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {P P' S T : Set M}

/-- The stages of a composite are the composites of the stages. -/
theorem stage_trans (F G : AmbientIsotopy I M) (t : ℝ) (x : M) :
    (F.trans G).stage t x = G.stage t (F.stage t x) :=
  congrArg (fun p => (G.track p).2) (F.track_apply t x)

/-- Isotopy relative to a set is an equivalence relation. -/
theorem equivalence : Equivalence (IsotopicRel I P) where
  refl S := ⟨AmbientIsotopy.refl I M, fun _ _ _ => rfl, image_id S⟩
  symm := by
    rintro S _ ⟨F, hP, rfl⟩
    refine ⟨F.symm, fun t p hp => ?_, ?_⟩
    · conv_lhs => rw [← hP t p hp]
      exact (F.stage t).symm_apply_apply p
    · change (F.stage 1).symm '' _ = S
      rw [← image_comp]
      simp
  trans := by
    rintro S _ _ ⟨F, hP, rfl⟩ ⟨G, hP', rfl⟩
    refine ⟨F.trans G, fun t p hp => ?_, ?_⟩
    · rw [stage_trans, hP t p hp, hP' t p hp]
    · rw [← image_comp]
      exact image_congr fun x _ => stage_trans F G 1 x

/-- With fewer marked points more subsets are isotopic. -/
theorem mono (h : P' ⊆ P) (hST : IsotopicRel I P S T) : IsotopicRel I P' S T := by
  obtain ⟨F, hP, hF⟩ := hST
  exact ⟨F, fun t p hp => hP t p (h hp), hF⟩

/-- Isotopic subsets contain the same marked points. -/
theorem inter_eq (hST : IsotopicRel I P S T) : S ∩ P = T ∩ P := by
  obtain ⟨F, hP, rfl⟩ := hST
  ext p
  refine and_congr_left fun hp => ⟨fun h => ⟨p, h, hP 1 p hp⟩, ?_⟩
  rintro ⟨q, hq, h⟩
  rwa [← (F.stage 1).injective (h.trans (hP 1 p hp).symm)]

/-- A subset of the marked points is isotopic only to itself. -/
theorem eq_of_subset (hS : S ⊆ P) (hST : IsotopicRel I P S T) : S = T := by
  obtain ⟨F, hP, rfl⟩ := hST
  rw [image_congr fun p hp => hP 1 p (hS hp), image_id']

/-- On a compact manifold every isotopy relative to `P` is given by an ambient isotopy with compact
support. -/
theorem isotopicRel_iff_isCompactlySupportedIn [CompactSpace M] :
    IsotopicRel I P S T ↔ ∃ F : AmbientIsotopy I M, F.IsCompactlySupportedIn univ ∧
      (∀ t, ∀ p ∈ P, F.stage t p = p) ∧ F.stage 1 '' S = T :=
  ⟨fun ⟨F, hP, hS⟩ => ⟨F, ⟨univ, subset_rfl, isCompact_univ, fun _ x hx => (hx (mem_univ x)).elim⟩,
    hP, hS⟩, fun ⟨F, _, hP, hS⟩ => ⟨F, hP, hS⟩⟩

/-- Sets that are isotopic by an isotopy supported in `U` are isotopic relative to the points
outside `U`. -/
theorem of_setIsotopicIn {U : Set M} (h : AmbientIsotopy.SetIsotopicIn I U S T) :
    IsotopicRel I Uᶜ S T := by
  obtain ⟨F, ⟨K, hK, -, hF⟩, hS⟩ := h
  exact ⟨F, fun t p hp => hF t p fun h => hp (hK h), hS⟩

end General

section Multicurve

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F] {C D : Set F}

/-- Without marked points this is the isotopy of multicurves. -/
theorem isotopicRel_empty : IsotopicRel (𝓡∂ 2) ∅ C D ↔ Surface.SmoothIsotopic C D :=
  ⟨fun ⟨G, _, h⟩ => ⟨G.track, G.fst_track, G.track_zero, h⟩,
    fun ⟨Φ, h₁, h₂, h⟩ => ⟨⟨Φ, h₁, h₂⟩, fun _ _ h => h.elim, h⟩⟩

/-- Relative to the boundary this is the isotopy of relative multicurves. -/
theorem isotopicRel_boundary :
    IsotopicRel (𝓡∂ 2) ((𝓡∂ 2).boundary F) C D ↔ Surface.SmoothIsotopicRelBoundary C D :=
  ⟨fun ⟨G, hG, h⟩ => ⟨G.track, G.fst_track, G.track_zero,
      fun t p hp => by rw [G.track_apply, hG t p hp], h⟩,
    fun ⟨Φ, h₁, h₂, h₃, h⟩ => ⟨⟨Φ, h₁, h₂⟩, fun t p hp => congrArg Prod.snd (h₃ t p hp), h⟩⟩

end Multicurve

/-! ### Circles in the plane -/

/-- The flow that expands the plane by the factor `exp t`. -/
noncomputable def expansion : Flow ℝ ℂ where
  toFun t z := Real.exp t • z
  cont' := by fun_prop
  map_add' s t z := by rw [Real.exp_add, mul_smul]
  map_zero' z := by rw [Real.exp_zero, one_smul]

/-- The expansion is smooth. -/
theorem contMDiff_expansion :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × ℂ => expansion p.1 p.2 :=
  (Real.contDiff_exp.contMDiff.comp contMDiff_fst).smul contMDiff_snd

/-- Example. The circles of radius `1` and `e` are isotopic relative to their centre. -/
theorem isotopicRel_centre :
    IsotopicRel 𝓘(ℝ, ℂ) {0} (Metric.sphere (0 : ℂ) 1) (Metric.sphere 0 (Real.exp 1)) := by
  refine ⟨AmbientIsotopy.ofFlow expansion contMDiff_expansion, fun t p hp => ?_, ?_⟩
  · rw [mem_singleton_iff.1 hp]
    exact smul_zero (Real.exp t)
  · change (fun z : ℂ => Real.exp 1 • z) '' _ = _
    rw [image_smul, smul_sphere' (Real.exp_ne_zero 1), smul_zero, mul_one, Real.norm_eq_abs,
      Real.abs_exp]

/-- They are not isotopic relative to the point `2` between them: a homeomorphism of the plane that
carries the one onto the other and fixes this point would exchange inside and outside. -/
theorem not_isotopicRel_between :
    ¬ IsotopicRel 𝓘(ℝ, ℂ) {2} (Metric.sphere (0 : ℂ) 1) (Metric.sphere 0 (Real.exp 1)) := by
  rintro ⟨F, hP, hF⟩
  set r := Real.exp 1 with hr
  have hr₂ : 2 < r := Real.exp_one_gt_two
  let g : ℂ ≃ₜ ℂ := (F.stage 1).toHomeomorph
  have hg (z : ℂ) : ‖g z‖ = r ↔ ‖z‖ = 1 := by
    rw [← mem_sphere_zero_iff_norm, ← mem_sphere_zero_iff_norm, ← hF]
    exact g.injective.mem_set_image
  have h₂ : g 2 = 2 := hP 1 2 rfl
  have h₀ : r < ‖g 0‖ := by
    by_contra! h
    have h' : ‖g 0‖ < r := lt_of_le_of_ne h fun h => by simpa using (hg 0).1 h
    have hc : IsPreconnected (g.symm '' Metric.ball 0 r) :=
      (convex_ball (0 : ℂ) r).isPreconnected.image _ g.symm.continuous.continuousOn
    have ha : (0 : ℂ) ∈ g.symm '' Metric.ball 0 r := ⟨g 0, by simpa using h', g.symm_apply_apply 0⟩
    have hb : (2 : ℂ) ∈ g.symm '' Metric.ball 0 r :=
      ⟨g 2, by simpa [h₂] using hr₂, g.symm_apply_apply 2⟩
    obtain ⟨z, ⟨w, hw, rfl⟩, hz⟩ := hc.intermediate_value ha hb continuous_norm.continuousOn
      (show (1 : ℝ) ∈ Icc ‖(0 : ℂ)‖ ‖(2 : ℂ)‖ by simp)
    have := (hg _).2 hz
    rw [g.apply_symm_apply] at this
    exact (mem_ball_zero_iff.1 hw).ne this
  obtain ⟨z, hz, hm⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn ⟨0, by simp⟩
    (continuous_norm.comp g.continuous).continuousOn
  have hz₀ : r < ‖g z‖ := h₀.trans_le (hm (Metric.mem_closedBall_self zero_le_one))
  have hz₁ : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) fun h => hz₀.ne' ((hg z).2 h)
  have hs : g '' Metric.ball 0 1 ⊆ Metric.ball 0 ‖g z‖ := by
    rw [← interior_closedBall _ (by linarith : ‖g z‖ ≠ 0)]
    refine interior_maximal ?_ (g.isOpenMap _ Metric.isOpen_ball)
    rintro _ ⟨w, hw, rfl⟩
    exact mem_closedBall_zero_iff.2 (hm (Metric.ball_subset_closedBall hw))
  exact lt_irrefl _ (mem_ball_zero_iff.1 (hs ⟨z, hz₁, rfl⟩))

/-! ### A segment and a spiral in the plane -/

/-- The flow that turns the circle of radius `r` with the speed `2π (r² - 1)`. -/
noncomputable def shear : Flow ℝ ℂ where
  toFun t z := Complex.exp ((2 * Real.pi * (‖z‖ ^ 2 - 1) * t : ℝ) * Complex.I) * z
  cont' := by fun_prop
  map_add' s t z := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← mul_assoc, ← Complex.exp_add, mul_add,
      Complex.ofReal_add, add_mul]
  map_zero' z := by simp

/-- The shear is smooth. -/
theorem contMDiff_shear :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × ℂ => shear p.1 p.2 := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
  have h : ContDiff ℝ ∞ fun p : ℝ × ℂ => 2 * Real.pi * (‖p.2‖ ^ 2 - 1) * p.1 :=
    (contDiff_const.mul ((contDiff_snd.norm_sq ℝ).sub contDiff_const)).mul contDiff_fst
  exact ((Complex.ofRealCLM.contDiff.comp h).mul contDiff_const).cexp.mul contDiff_snd

/-- The segment from `1` to `√2`. -/
def spoke : Set ℂ := Complex.ofReal '' Icc 1 √2

/-- Example. The segment from `1` to `√2` is isotopic to the spiral `shear 1 '' spoke` relative to
the points `0` and `1`. -/
theorem isotopicRel_spiral : IsotopicRel 𝓘(ℝ, ℂ) {0, 1} spoke (shear 1 '' spoke) := by
  refine ⟨AmbientIsotopy.ofFlow shear contMDiff_shear, fun t p hp => ?_, rfl⟩
  change Complex.exp _ * _ = _
  obtain rfl | rfl := hp <;> simp

/-- They are not isotopic relative to `0`, `1` and `√2`, although the shear ends with a map that
fixes these three points: the spiral winds around `0`, and the segment does not. -/
theorem not_isotopicRel_spiral :
    ¬ IsotopicRel 𝓘(ℝ, ℂ) {0, 1, (√2 : ℂ)} spoke (shear 1 '' spoke) := by
  rintro ⟨F, hP, hF⟩
  have cov := Complex.isCoveringMap_exp
  have eqOn {A : Type} [TopologicalSpace A] {u : Set A} (hu : IsPreconnected u) {f g : A → ℂ}
      (hf : Continuous f) (hg : Continuous g) (h : ∀ x ∈ u, Complex.exp (f x) = Complex.exp (g x))
      {x : A} (hx : x ∈ u) (hfg : f x = g x) : EqOn f g u :=
    cov.eqOn_of_comp_eqOn hu hf.continuousOn hg.continuousOn (fun x hx => Subtype.ext (h x hx)) hx
      hfg
  have h0 (x : ℂ) : F.stage 0 x = x := congrArg Prod.snd (F.track_zero x)
  -- a logarithm of the points of the moving segment
  have hne (q : ℝ × ℝ) : F.stage q.1 (Complex.exp q.2) ≠ 0 := fun h =>
    Complex.exp_ne_zero _ ((F.stage q.1).injective (h.trans (hP q.1 0 (by simp)).symm))
  have hcont : Continuous fun q : ℝ × ℝ => F.stage q.1 (Complex.exp q.2) :=
    F.contMDiff_stage.continuous.comp (f := fun q : ℝ × ℝ => (q.1, Complex.exp q.2)) (by fun_prop)
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := cov.existsUnique_continuousMap_lifts
    (⟨fun q => ⟨F.stage q.1 (Complex.exp q.2), hne q⟩, hcont.subtype_mk hne⟩ :
      C(ℝ × ℝ, {z : ℂ // z ≠ 0})) (0, 0) 0 (Subtype.ext (by simp [h0]))
  have hexp (t s : ℝ) : Complex.exp (L (t, s)) = F.stage t (Complex.exp s) :=
    congrArg Subtype.val (congrFun hL (t, s))
  -- it does not change at the ends of the segment
  have hs (s : ℝ) : L (0, s) = s :=
    eqOn isPreconnected_univ (f := fun s => L (0, s)) (g := fun s => (s : ℂ)) (by fun_prop)
      (by fun_prop) (fun s _ => by rw [hexp, h0]) (mem_univ 0) (by simpa using hL0) (mem_univ s)
  have ht {s : ℝ} (h : Complex.exp s ∈ ({0, 1, (√2 : ℂ)} : Set ℂ)) (t : ℝ) : L (t, s) = s :=
    eqOn isPreconnected_univ (f := fun t => L (t, s)) (g := fun _ => (s : ℂ)) (by fun_prop)
      (by fun_prop) (fun t _ => by rw [hexp, hP t _ h]) (mem_univ 0) (hs s) (mem_univ t)
  -- at the end it is the logarithm along the spiral, which turns once
  have ha : Real.exp (Real.log √2) = √2 := Real.exp_log (by positivity)
  have h1 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 one_le_two
  have key := eqOn (isPreconnected_Icc (a := 0) (b := Real.log √2)) (f := fun s => L (1, s))
    (g := fun s => (L (1, s)).re +
      (2 * Real.pi * (Real.exp (L (1, s)).re ^ 2 - 1) : ℝ) * Complex.I)
    (by fun_prop) (by fun_prop) (fun s hs => ?_) (left_mem_Icc.2 (Real.log_nonneg h1))
    (by simp [ht (s := 0) (by simp) 1]) (right_mem_Icc.2 (Real.log_nonneg h1))
  · have h2 := ht (s := Real.log √2) (by simp [← Complex.ofReal_exp, ha]) 1
    simp only [h2, Complex.ofReal_re, ha] at key
    norm_num at key
  · have hmem : F.stage 1 (Complex.exp s) ∈ shear 1 '' spoke := by
      rw [← hF]
      refine mem_image_of_mem _ ⟨Real.exp s, ⟨Real.one_le_exp hs.1, ?_⟩, Complex.ofReal_exp s⟩
      rw [← ha]
      exact Real.exp_le_exp.2 hs.2
    obtain ⟨_, ⟨r, hr, rfl⟩, h⟩ := hmem
    have h : Complex.exp ((2 * Real.pi * (‖(r : ℂ)‖ ^ 2 - 1) * 1 : ℝ) * Complex.I) * r =
      Complex.exp (L (1, s)) := h.trans (hexp 1 s).symm
    have hr : Real.exp (L (1, s)).re = r := by
      rw [← Complex.norm_exp, ← h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hr.1)]
    rw [← h, Complex.exp_add, ← Complex.ofReal_exp, hr, mul_comm, Complex.norm_real, mul_one,
      Real.norm_eq_abs, sq_abs]

end Published2.CurveIsotopy.Sanity
