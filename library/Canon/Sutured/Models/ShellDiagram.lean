/-
Balanced diagrams of the shell with one circle of each kind.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Bridge
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Canon.Sutured.Diagram
import Canon.Sutured.Models.ShellCircles
import Canon.Sutured.Models.ShellEquator
import Canon.Sutured.Models.ShellFlow
import Canon.Sutured.Models.ShellGradient

/-!
# Diagrams of the shell

The surface of `Sutured.Shell.diagram a b` is the equatorial annulus, parametrised by the punctured
plane.  In the coordinates `u = log |w|`, `x = Re w / |w|` its lower circle is `u = a x + b` and
its upper circle is `u = -(a x + b)`; they cross transversally as soon as `|a| ≠ |b|`.  For
`(a, b) = (a, 0)` they cross at `± i` only and the diagram is admissible; for `(0, b)`
they are disjoint and bound an annulus, and the diagram is not admissible.

## Main definitions and results

* `Sutured.Shell.diagram`: the diagram.
* `Sutured.Shell.isAdmissible_crossed`, `Sutured.Shell.not_isAdmissible_parallel`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace Sutured.Shell

attribute [local instance] finrank_real_complex_fact'

/-- The hyperbolic tangent of a logarithm. -/
theorem tanh_log {r : ℝ} (hr : 0 < r) :
    Real.tanh (Real.log r) = (r ^ 2 - 1) / (r ^ 2 + 1) := by
  rw [Real.tanh_eq, Real.exp_neg, Real.exp_log hr]
  field_simp

/-- The level of a point of the annulus is `tanh` of the logarithm of its distance from the
origin. -/
theorem level_equator_eq_tanh (w : Equator) :
    level (equator w).val = Real.tanh (logRadius (w : ℂ)) := by
  rw [level_equator, logRadius, tanh_log (norm_pos_iff.2 w.ne_zero), Complex.normSq_eq_norm_sq]

/-- The circle `u = a x + b` of the annulus. -/
def equatorCircle (a b : ℝ) (z : Circle) : Equator :=
  ⟨graphCircle a b z, graphCircle_ne_zero a b z⟩

/-- A circle of the annulus in the plane. -/
theorem coe_equatorCircle (a b : ℝ) (z : Circle) :
    (equatorCircle a b z : ℂ) = graphCircle a b z := rfl

/-- The points of a circle of the annulus. -/
theorem mem_range_equatorCircle {a b : ℝ} {w : Equator} :
    w ∈ range (equatorCircle a b) ↔ logRadius (w : ℂ) = a * cosArg w + b := by
  refine (exists_congr fun z => Subtype.ext_iff).trans ?_
  exact (Set.ext_iff.1 (range_graphCircle a b) w).trans (and_iff_right w.ne_zero)

/-- The circles of the annulus are smooth. -/
theorem contMDiff_equatorCircle (a b : ℝ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (equatorCircle a b) :=
  (ContMDiff.subtypeVal_comp_iff equatorOpens (equatorCircle a b)).1 (contMDiff_graphCircle a b)

/-- The circles of the annulus are simple. -/
theorem injective_equatorCircle (a b : ℝ) : Function.Injective (equatorCircle a b) :=
  fun _ _ h => injective_graphCircle a b (congrArg Subtype.val h)

/-- A graph circle has injective differentials. -/
theorem injective_mfderiv_graphCircle (a b : ℝ) (z : Circle) :
    Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (graphCircle a b) z) := by
  obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
  refine injective_mfderiv_of_comp_circleExp
    ((contMDiff_graphCircle a b).mdifferentiableAt (by simp)) fun h0 => ?_
  have h : HasDerivAt (graphCircle a b ∘ Circle.exp)
      (graphCircle a b (Circle.exp t) * (((-(a * (Circle.exp t : ℂ).im) : ℝ) : ℂ) + Complex.I))
      t := by
    have h1 := hasDerivAt_graphCircle a b (Circle.exp t)
    rw [← sub_self t] at h1
    refine (h1.comp_sub_const t t).congr_of_eventuallyEq (Eventually.of_forall fun θ => ?_)
    simp
  rw [mfderiv_eq_fderiv] at h0
  have h1 := h.deriv
  rw [← fderiv_apply_one_eq_deriv, h0] at h1
  rcases mul_eq_zero.1 (h1.symm.trans rfl) with h2 | h2
  · exact graphCircle_ne_zero a b _ h2
  · simpa using congrArg Complex.im h2

/-- The circles of the annulus are smoothly embedded. -/
theorem isSmoothEmbedding_equatorCircle (a b : ℝ) :
    IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (equatorCircle a b) := by
  have : IsManifold (𝓡 1) ∞ Circle := IsManifold.of_le (n := ω) le_top
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) (contMDiff_equatorCircle a b)
    (injective_equatorCircle a b) fun z => ?_
  have h := injective_mfderiv_graphCircle a b z
  have hc : mfderiv (𝓡 1) 𝓘(ℝ, ℂ) ((Subtype.val : Equator → ℂ) ∘ equatorCircle a b) z =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : Equator → ℂ) (equatorCircle a b z)).comp
        (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (equatorCircle a b) z) :=
    mfderiv_comp z ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      ((contMDiff_equatorCircle a b).mdifferentiableAt (by simp))
  rw [show graphCircle a b = (Subtype.val : Equator → ℂ) ∘ equatorCircle a b from rfl, hc] at h
  exact Function.Injective.of_comp h

/-- The velocity of a circle of the annulus. -/
theorem velocity_equatorCircle (a b : ℝ) (z : Circle) :
    HeegaardFloer.velocity (equatorCircle a b) z =
      graphCircle a b z * (((-(a * (z : ℂ).im) : ℝ) : ℂ) + Complex.I) := by
  refine (hasDerivAt_graphCircle a b z).deriv.symm.trans ?_ |>.symm
  simp [HeegaardFloer.velocity, TopologicalSpace.Opens.chartAt_eq]
  rfl

/-- The lower and the upper circle meet only at equal parameters, where `a x + b` is zero. -/
theorem equatorCircle_eq_neg {a b : ℝ} {s t : Circle}
    (h : equatorCircle a b s = equatorCircle (-a) (-b) t) :
    s = t ∧ a * (s : ℂ).re + b = 0 := by
  have h' : graphCircle a b s = graphCircle (-a) (-b) t := congrArg Subtype.val h
  have hx := congrArg cosArg h'
  have hu := congrArg logRadius h'
  rw [cosArg_graphCircle, cosArg_graphCircle] at hx
  rw [logRadius_graphCircle, logRadius_graphCircle, ← hx] at hu
  have h0 : a * (s : ℂ).re + b = 0 := by linarith
  refine ⟨Circle.ext ?_, h0⟩
  simpa [graphCircle, h0, ← hx, show -(a * (s : ℂ).re) + -b = 0 by linarith] using h'

/-- The lower and the upper circle cross transversally. -/
theorem transverse_equatorCircle {a b : ℝ} (hab : |a| ≠ |b|) {s t : Circle}
    (h : equatorCircle a b s = equatorCircle (-a) (-b) t) :
    ((starRingEnd ℂ) (HeegaardFloer.velocity (equatorCircle a b) s) *
      HeegaardFloer.velocity (equatorCircle (-a) (-b)) t).im ≠ 0 := by
  obtain ⟨rfl, h0⟩ := equatorCircle_eq_neg h
  have hn : (s : ℂ).re ^ 2 + (s : ℂ).im ^ 2 = 1 := by
    rw [← Complex.sq_norm_sub_sq_re, Circle.norm_coe]; ring
  have ha : a ≠ 0 := fun ha => hab (by
    rw [ha, zero_mul, zero_add] at h0
    simp [ha, h0])
  have hy : (s : ℂ).im ≠ 0 := fun hy => hab (by
    rw [hy, zero_pow two_ne_zero, add_zero] at hn
    have hb : b = -(a * (s : ℂ).re) := by linarith
    rw [hb, abs_neg, abs_mul, (sq_eq_one_iff.1 hn).elim (fun h => by rw [h, abs_one])
      (fun h => by rw [h, abs_neg, abs_one] : _ → |(s : ℂ).re| = 1), mul_one])
  have he : graphCircle (-a) (-b) s = graphCircle a b s := (congrArg Subtype.val h).symm
  rw [velocity_equatorCircle, velocity_equatorCircle, he, map_mul, mul_mul_mul_comm,
    ← Complex.normSq_eq_conj_mul_self, Complex.im_ofReal_mul]
  refine mul_ne_zero (Complex.normSq_pos.2 (graphCircle_ne_zero a b s)).ne' ?_
  simp [Complex.mul_im]
  exact ⟨ha, hy⟩

/-- The ascending disc of the south pole cuts the annulus in the lower circle. -/
theorem image_range_equatorCircle (a b : ℝ) :
    equator '' range (equatorCircle a b) =
      {q | q ∈ range equator ∧ ∃ c : ℝ → Shell, IsMIntegralCurveOn c (field a b) (Iic 0) ∧
        c 0 = q ∧ Tendsto c atBot (𝓝 southPole)} := by
  ext q
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨mem_range_self w, (exists_tendsto_southPole_iff a b _ (axial_equator w)).2 ?_⟩
    rw [level_equator_eq_tanh, dirCoord_zero_equator, mem_range_equatorCircle.1 hw]
    rfl
  · rintro ⟨⟨w, rfl⟩, hc⟩
    have h := (exists_tendsto_southPole_iff a b _ (axial_equator w)).1 hc
    rw [level_equator_eq_tanh, dirCoord_zero_equator] at h
    exact mem_image_of_mem _ (mem_range_equatorCircle.2 (Real.tanh_injective h))

/-- The descending disc of the north pole cuts the annulus in the upper circle. -/
theorem image_range_equatorCircle_neg (a b : ℝ) :
    equator '' range (equatorCircle (-a) (-b)) =
      {q | q ∈ range equator ∧ ∃ c : ℝ → Shell, IsMIntegralCurveOn c (field a b) (Ici 0) ∧
        c 0 = q ∧ Tendsto c atTop (𝓝 northPole)} := by
  ext q
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨mem_range_self w, (exists_tendsto_northPole_iff a b _ (axial_equator w)).2 ?_⟩
    rw [level_equator_eq_tanh, dirCoord_zero_equator, mem_range_equatorCircle.1 hw]
    rfl
  · rintro ⟨⟨w, rfl⟩, hc⟩
    have h := (exists_tendsto_northPole_iff a b _ (axial_equator w)).1 hc
    rw [level_equator_eq_tanh, dirCoord_zero_equator] at h
    exact mem_image_of_mem _ (mem_range_equatorCircle.2 (Real.tanh_injective h))

/-- Every point of the annulus lies on a ray. -/
theorem exists_eq_equatorRay (w : Equator) :
    ∃ u : Circle, w = equatorRay u (logRadius (w : ℂ)) ∧ (u : ℂ).re = cosArg w := by
  obtain ⟨u, hu⟩ : (w : ℂ) ∈ range (graphCircle 0 (logRadius (w : ℂ))) := by
    rw [range_graphCircle]; exact ⟨w.ne_zero, by simp⟩
  refine ⟨u, Subtype.ext ?_, by rw [← hu, cosArg_graphCircle]⟩
  rw [coe_equatorRay, Complex.real_smul]
  conv_lhs => rw [← hu]
  simp [graphCircle]

/-- The logarithmic radius along a ray. -/
theorem logRadius_equatorRay (u : Circle) (t : ℝ) :
    logRadius (equatorRay u t : ℂ) = t := by
  simp [coe_equatorRay, logRadius, Circle.norm_coe]

/-- The cosine of the argument along a ray. -/
theorem cosArg_equatorRay (u : Circle) (t : ℝ) :
    cosArg (equatorRay u t : ℂ) = (u : ℂ).re := by
  rw [coe_equatorRay, Complex.real_smul, cosArg_smul (Real.exp_pos t), cosArg, Circle.norm_coe,
    div_one]

/-- If the part of a ray on one side of a point lies in a set, the component of the point in
that set reaches the boundary. -/
theorem component_meets_boundary {U : Set Equator} {p : Equator} {u : Circle} {t₀ : ℝ}
    (hp : p = equatorRay u t₀)
    (h : (∀ t, t₀ ≤ t → equatorRay u t ∈ U) ∨ ∀ t ≤ t₀, equatorRay u t ∈ U) :
    (closure (equator '' connectedComponentIn U p) ∩ (𝓡∂ 3).boundary Shell).Nonempty := by
  rcases h with h | h
  · refine closure_meets_boundary_of_atTop u ((eventually_ge_atTop t₀).mono fun t ht =>
      (isPreconnected_Ici.image _ (continuous_equatorRay u).continuousOn).subset_connectedComponentIn
        ?_ ?_ (mem_image_of_mem _ (mem_Ici.2 ht)))
    exacts [⟨t₀, self_mem_Ici, hp.symm⟩, image_subset_iff.2 h]
  · refine closure_meets_boundary_of_atBot u ((eventually_le_atBot t₀).mono fun t ht =>
      (isPreconnected_Iic.image _ (continuous_equatorRay u).continuousOn).subset_connectedComponentIn
        ?_ ?_ (mem_image_of_mem _ (mem_Iic.2 ht)))
    exacts [⟨t₀, self_mem_Iic, hp.symm⟩, image_subset_iff.2 h]

/-- The set of a family of one circle. -/
theorem circleSet_equatorCircle (a b : ℝ) :
    Manifold3.circleSet (fun _ : Fin 1 => equatorCircle a b) = range (equatorCircle a b) :=
  iUnion_const _

/-- Every component of the complement of a circle of the annulus reaches the boundary. -/
theorem reaches_equatorCircle (a b : ℝ) {p : Equator}
    (hp : p ∉ Manifold3.circleSet (fun _ : Fin 1 => equatorCircle a b)) :
    (closure (equator '' connectedComponentIn
      (Manifold3.circleSet (fun _ : Fin 1 => equatorCircle a b))ᶜ p) ∩
        (𝓡∂ 3).boundary Shell).Nonempty := by
  rw [circleSet_equatorCircle] at hp ⊢
  obtain ⟨u, hu, hre⟩ := exists_eq_equatorRay p
  rw [mem_range_equatorCircle, ← hre] at hp
  refine component_meets_boundary hu ((lt_or_gt_of_ne hp).symm.imp (fun h t ht => ?_)
    fun h t ht => ?_) <;>
    rw [mem_compl_iff, mem_range_equatorCircle, logRadius_equatorRay, cosArg_equatorRay] <;>
    linarith

/-- The diagram of the shell with the circles `u = a x + b` and `u = -(a x + b)`. -/
def diagram (a b : ℝ) (hab : |a| ≠ |b|) : BalancedDiagram sutures where
  size := 1
  Surface := Equator
  inclusion := equator
  lower _ := equatorCircle a b
  upper _ := equatorCircle (-a) (-b)
  field := field a b
  height := height
  lowerZero _ := southPole
  upperZero _ := northPole
  tori_eq_empty := rfl
  isGradientLike := isGradientLike_field a b
  isEmbedding := isEmbedding_equator
  contMDiff := contMDiff_equator
  injective_mfderiv := injective_mfderiv_equator
  range_inclusion := range_equator
  positive := positive_equator a b
  lower_isSmoothEmbedding _ := isSmoothEmbedding_equatorCircle a b
  upper_isSmoothEmbedding _ := isSmoothEmbedding_equatorCircle (-a) (-b)
  range_lower _ := image_range_equatorCircle a b
  range_upper _ := image_range_equatorCircle_neg a b
  transverse _ _ _ _ := transverse_equatorCircle hab
  lower_reaches _ := reaches_equatorCircle a b
  upper_reaches _ := reaches_equatorCircle (-a) (-b)

/-- The circles of the diagram `(a, 0)` meet exactly at `± i`. -/
theorem circleSet_inter_eq {a : ℝ} (ha : |a| ≠ |(0 : ℝ)|) :
    Manifold3.circleSet (diagram a 0 ha).lower ∩ Manifold3.circleSet (diagram a 0 ha).upper =
      {w : Equator | (w : ℂ) = Complex.I ∨ (w : ℂ) = -Complex.I} := by
  show Manifold3.circleSet (fun _ : Fin 1 => equatorCircle a 0) ∩
    Manifold3.circleSet (fun _ : Fin 1 => equatorCircle (-a) (-0)) = _
  rw [circleSet_equatorCircle, circleSet_equatorCircle]
  have ha' : a ≠ 0 := fun h => ha (by rw [h])
  ext w
  simp only [mem_inter_iff, mem_range_equatorCircle, mem_ofPred_eq, neg_zero, add_zero]
  constructor
  · rintro ⟨h1, h2⟩
    have hx : cosArg (w : ℂ) = 0 :=
      (mul_eq_zero.1 (by linarith : a * cosArg (w : ℂ) = 0)).resolve_left ha'
    have hn : ‖(w : ℂ)‖ = 1 :=
      Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 w.ne_zero)
        (by rw [hx, mul_zero] at h1; exact h1)
    have hre : (w : ℂ).re = 0 := by rwa [cosArg, hn, div_one] at hx
    have him : (w : ℂ).im ^ 2 = 1 := by
      rw [← Complex.sq_norm_sub_sq_re, hn, hre]; norm_num
    rcases sq_eq_one_iff.1 him with h | h
    · exact Or.inl (Complex.ext (by simp [hre]) (by simp [h]))
    · exact Or.inr (Complex.ext (by simp [hre]) (by simp [h]))
  · rintro (h | h) <;> simp [h, logRadius, cosArg]

/-- The points outside the two bigons of the crossed diagram are in regions that reach the
boundary. -/
theorem mem_outerRegions_crossed {a : ℝ} {h : |a| ≠ |(0 : ℝ)|} {w : Equator}
    (hw : |a * cosArg (w : ℂ)| < |logRadius (w : ℂ)|) : w ∈ (diagram a 0 h).outerRegions := by
  show w ∉ Manifold3.circleSet (fun _ : Fin 1 => equatorCircle a 0) ∪
      Manifold3.circleSet (fun _ : Fin 1 => equatorCircle (-a) (-0)) ∧ (closure (equator ''
    connectedComponentIn (Manifold3.circleSet (fun _ : Fin 1 => equatorCircle a 0) ∪
      Manifold3.circleSet (fun _ : Fin 1 => equatorCircle (-a) (-0)))ᶜ w) ∩
        (𝓡∂ 3).boundary Shell).Nonempty
  rw [circleSet_equatorCircle, circleSet_equatorCircle]
  have key : ∀ v : Equator, |a * cosArg (v : ℂ)| < |logRadius (v : ℂ)| →
      v ∉ range (equatorCircle a 0) ∪ range (equatorCircle (-a) (-0)) := fun v hv h => by
    simp only [mem_union, mem_range_equatorCircle, neg_mul, neg_zero, add_zero] at h
    rcases h with h | h <;> simp [h] at hv
  obtain ⟨u, hu, hre⟩ := exists_eq_equatorRay w
  refine ⟨key w hw, component_meets_boundary hu ?_⟩
  rw [← hre] at hw
  rcases le_or_gt 0 (logRadius (w : ℂ)) with h0 | h0
  · refine Or.inl fun t ht => key _ ?_
    rw [cosArg_equatorRay, logRadius_equatorRay]
    rw [abs_of_nonneg h0] at hw
    exact hw.trans_le (ht.trans (le_abs_self t))
  · refine Or.inr fun t ht => key _ ?_
    rw [cosArg_equatorRay, logRadius_equatorRay]
    rw [abs_of_neg h0] at hw
    exact hw.trans_le ((neg_le_neg ht).trans (neg_le_abs t))

/-- The annulus between the parallel circles does not reach the boundary. -/
theorem not_mem_outerRegions_parallel {b : ℝ} {h : |(0 : ℝ)| ≠ |b|} {w : Equator}
    (hw : |logRadius (w : ℂ)| < |b|) : w ∉ (diagram 0 b h).outerRegions := by
  rintro ⟨hcirc, hne⟩
  change w ∉ Manifold3.circleSet (fun _ : Fin 1 => equatorCircle 0 b) ∪
    Manifold3.circleSet (fun _ : Fin 1 => equatorCircle (-0) (-b)) at hcirc
  change (closure (equator ''
    connectedComponentIn (Manifold3.circleSet (fun _ : Fin 1 => equatorCircle 0 b) ∪
      Manifold3.circleSet (fun _ : Fin 1 => equatorCircle (-0) (-b)))ᶜ w) ∩
        (𝓡∂ 3).boundary Shell).Nonempty at hne
  set C := connectedComponentIn (Manifold3.circleSet (fun _ : Fin 1 => equatorCircle 0 b) ∪
      Manifold3.circleSet (fun _ : Fin 1 => equatorCircle (-0) (-b)))ᶜ w
  have hlog : Continuous fun v : Equator => |logRadius (v : ℂ)| :=
    continuous_abs.comp (continuousOn_logRadius.comp_continuous continuous_subtype_val
      fun v => v.ne_zero)
  have hsub : ∀ v ∈ C, |logRadius (v : ℂ)| < |b| := by
    intro v hv
    by_contra hn
    obtain ⟨z, hz, hzb⟩ := (isPreconnected_connectedComponentIn.image _
      hlog.continuousOn).Icc_subset (mem_image_of_mem _ (mem_connectedComponentIn hcirc))
        (mem_image_of_mem _ hv) ⟨hw.le, not_lt.1 hn⟩
    refine connectedComponentIn_subset _ _ hz ?_
    simp only [circleSet_equatorCircle, mem_union, mem_range_equatorCircle, neg_zero, zero_mul,
      zero_add]
    exact abs_eq_abs.1 hzb
  set K := (fun p : Circle × ℝ => equator (equatorRay p.1 p.2)) '' (univ ×ˢ Icc (-|b|) |b|)
  have hcont : Continuous fun p : Circle × ℝ => equator (equatorRay p.1 p.2) :=
    contMDiff_equator.continuous.comp
      (((Real.continuous_exp.comp continuous_snd).smul
        (continuous_subtype_val.comp continuous_fst)).subtype_mk _)
  have hK : IsClosed K := ((isCompact_univ.prod isCompact_Icc).image hcont).isClosed
  obtain ⟨q, hq, hqb⟩ := hne
  have hmem : equator '' C ⊆ K := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, -⟩ := exists_eq_equatorRay v
    exact ⟨(u, logRadius (v : ℂ)), ⟨mem_univ _, abs_le.1 (hsub v hv).le⟩, congrArg equator hu.symm⟩
  obtain ⟨p, -, rfl⟩ := closure_minimal hmem hK hq
  exact Set.disjoint_left.1 ((𝓡∂ 3).disjoint_interior_boundary) (equator_mem_interior _) hqb

/-- The homeomorphism of the punctured plane that multiplies the logarithmic radius by `a`. -/
def radialScale {a : ℝ} (ha : a ≠ 0) : Equator ≃ₜ Equator where
  toFun w := ⟨(Real.exp ((a - 1) * logRadius (w : ℂ)) : ℂ) * w,
    mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') w.ne_zero⟩
  invFun w := ⟨(Real.exp ((a⁻¹ - 1) * logRadius (w : ℂ)) : ℂ) * w,
    mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') w.ne_zero⟩
  left_inv w := Subtype.ext (by
    simp only [logRadius_smul (Real.exp_pos _) w.ne_zero, Real.log_exp]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, show (a⁻¹ - 1) *
      ((a - 1) * logRadius (w : ℂ) + logRadius (w : ℂ)) + (a - 1) * logRadius (w : ℂ) = 0 by
        field_simp; ring, Real.exp_zero, Complex.ofReal_one, one_mul])
  right_inv w := Subtype.ext (by
    simp only [logRadius_smul (Real.exp_pos _) w.ne_zero, Real.log_exp]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, show (a - 1) *
      ((a⁻¹ - 1) * logRadius (w : ℂ) + logRadius (w : ℂ)) + (a⁻¹ - 1) * logRadius (w : ℂ) = 0 by
        field_simp; ring, Real.exp_zero, Complex.ofReal_one, one_mul])
  continuous_toFun := ((Complex.continuous_ofReal.comp (continuous_const.mul
    (continuousOn_logRadius.comp_continuous continuous_subtype_val
      fun v : Equator => v.ne_zero)).rexp).mul
      continuous_subtype_val).subtype_mk _
  continuous_invFun := ((Complex.continuous_ofReal.comp (continuous_const.mul
    (continuousOn_logRadius.comp_continuous continuous_subtype_val
      fun v : Equator => v.ne_zero)).rexp).mul
      continuous_subtype_val).subtype_mk _

/-- Scaling the logarithmic radius scales the slope of a circle through `± i`. -/
theorem radialScale_equatorCircle {a : ℝ} (ha : a ≠ 0) (c : ℝ) (z : Circle) :
    radialScale ha (equatorCircle c 0 z) = equatorCircle (a * c) 0 z := by
  refine Subtype.ext ?_
  show (Real.exp ((a - 1) * logRadius (graphCircle c 0 z)) : ℂ) * graphCircle c 0 z = _
  rw [logRadius_graphCircle, coe_equatorCircle, graphCircle, graphCircle, ← mul_assoc,
    ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  ring

/-- The diagrams with crossed circles are admissible. -/
theorem isAdmissible_crossed {a : ℝ} {h : |a| ≠ |(0 : ℝ)|} : (diagram a 0 h).IsAdmissible := by
  have ha : a ≠ 0 := fun ha => h (by rw [ha])
  set B : Set Equator := {w | |cosArg (w : ℂ)| < |logRadius (w : ℂ)|}
  have h1 : Manifold3.IsAdmissibleDiagram (univ : Set Equator)
      (fun _ : Fin 1 => equatorCircle 1 0) (fun _ : Fin 1 => equatorCircle (-1) 0) B := by
    refine (Manifold3.isAdmissibleDiagram_image_iff Topology.IsEmbedding.subtypeVal).1 ?_
    rw [image_univ, Subtype.range_coe_subtype]
    exact isAdmissibleDiagram_crossed fun w hw h' => ⟨⟨w, hw⟩, h', rfl⟩
  have h2 := h1.image (radialScale ha).isEmbedding
  rw [image_univ_of_surjective (radialScale ha).surjective] at h2
  have e : ∀ c : ℝ, (fun _ : Fin 1 => radialScale ha ∘ equatorCircle c 0) =
      fun _ : Fin 1 => equatorCircle (a * c) 0 :=
    fun c => funext fun _ => funext (radialScale_equatorCircle ha c)
  rw [e, e, mul_one, mul_neg_one] at h2
  show Manifold3.IsAdmissibleDiagram (univ : Set Equator) (fun _ : Fin 1 => equatorCircle a 0)
    (fun _ : Fin 1 => equatorCircle (-a) (-0)) (diagram a 0 h).outerRegions
  rw [neg_zero]
  refine fun φ hφ => h2 φ (hφ.mono (image_subset_iff.2 fun w hw =>
    mem_outerRegions_crossed ?_))
  change |cosArg (w : ℂ)| < |logRadius (w : ℂ)| at hw
  show |a * cosArg ((Real.exp ((a - 1) * logRadius (w : ℂ)) : ℂ) * w)| <
    |logRadius ((Real.exp ((a - 1) * logRadius (w : ℂ)) : ℂ) * w)|
  rw [cosArg_smul (Real.exp_pos _), logRadius_smul (Real.exp_pos _) w.ne_zero, Real.log_exp,
    show (a - 1) * logRadius (w : ℂ) + logRadius (w : ℂ) = a * logRadius (w : ℂ) by ring,
    abs_mul, abs_mul]
  exact mul_lt_mul_of_pos_left hw (abs_pos.2 ha)

/-- The diagram with parallel circles is not admissible. -/
theorem not_isAdmissible_parallel {b : ℝ} (hb : 0 < b) {h : |(0 : ℝ)| ≠ |b|} :
    ¬(diagram 0 b h).IsAdmissible := fun had => by
  have h' : Manifold3.IsAdmissibleDiagram (univ : Set Equator)
      (fun _ : Fin 1 => equatorCircle 0 b) (fun _ : Fin 1 => equatorCircle (-0) (-b))
      (diagram 0 b h).outerRegions := had
  have := h'.image (f := ((↑) : Equator → ℂ)) Topology.IsEmbedding.subtypeVal
  rw [image_univ, Subtype.range_coe_subtype, neg_zero] at this
  refine not_isAdmissibleDiagram_parallel hb ?_ this
  rintro _ ⟨v, hv, rfl⟩ hlt
  exact not_mem_outerRegions_parallel (by rwa [abs_of_pos hb]) hv

end Sutured.Shell
