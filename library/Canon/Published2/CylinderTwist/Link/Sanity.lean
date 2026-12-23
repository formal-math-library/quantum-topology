/-
Tests for full twists of links.
-/
import Canon.Knot.Standard
import Canon.Published2.CylinderTwist.Link
import Canon.Published2.CylinderTwist.Sanity

/-!
# Tests for full twists of links

* Properties: no twist changes nothing, twists add up, a link that misses the cylinder is kept, and
  up to isotopy the result does not depend on the profile.
* Example: a circle of the Hopf link with full twists along the disc that the other circle bounds.
  One twist moves a part of it across the axis.
-/

namespace Published2.CylinderTwist.LinkSanity

open Metric Set Topology
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {c : ℂ × ℝ → M} {φ ψ : ℝ → ℝ} (hc : IsCylinder I c) (hφ : IsProfile φ) (L : Knot.Link I M n)
  (hL : ∀ i t, L i t ∉ c '' (sphere 0 1 ×ˢ Icc 0 1))

/-- No full twist changes nothing. -/
theorem twistedLink_zero : twistedLink hc hφ 0 L hL = L :=
  Knot.Link.ext fun i t => twistMap_zero hc.isOpenEmbedding (L i t)

/-- **Values.** A strand of the link in the open cylinder is turned about the axis, counterclockwise
for `k > 0`. -/
theorem twistedLink_apply (k : ℤ) {i : Fin n} {t s : ℝ} {x : ℂ} (hx : ‖x‖ < 1)
    (h : L i t = c (x, s)) : twistedLink hc hφ k L hL i t =
      c (Complex.exp (2 * Real.pi * k * φ s * Complex.I) * x, s) :=
  (congrArg (twistMap _ φ k) h).trans (Sanity.twistMap_apply_mk hc.isOpenEmbedding k hx s)

/-- A link that misses the cylinder stays where it is. -/
theorem twistedLink_eq_self (k : ℤ) (h : ∀ i t, L i t ∉ c '' (closedBall 0 1 ×ˢ Icc 0 1)) :
    twistedLink hc hφ k L hL = L :=
  Knot.Link.ext fun i t => twistMap_eq_self hc.isOpenEmbedding hφ fun h' =>
    h i t (image_mono (prod_mono ball_subset_closedBall Ioo_subset_Icc_self) h')

/-- The twisted link misses the wall too, and further twists add up. -/
theorem twistedLink_twistedLink (k l : ℤ) :
    ∃ hL', twistedLink hc hφ k (twistedLink hc hφ l L hL) hL' = twistedLink hc hφ (k + l) L hL :=
  ⟨fun i t h => hL i t ((twistMap_mem_wall_iff hc.isOpenEmbedding l).1 h),
    Knot.Link.ext fun i t => twistMap_twistMap hc.isOpenEmbedding (L i t)⟩

/-- The profiles between two profiles. -/
theorem isProfile_add_mul (hφ : IsProfile φ) (hψ : IsProfile ψ) (u : ℝ) :
    IsProfile fun t => φ t + u * (ψ t - φ t) :=
  ⟨hφ.1.add (contDiff_const.mul (hψ.1.sub hφ.1)),
    fun t ht => by simp [hφ.2.1 t ht, hψ.2.1 t ht], fun t ht => by simp [hφ.2.2 t ht, hψ.2.2 t ht]⟩

/-- The turning depends smoothly on the profile. -/
theorem contDiff_turn_add_mul (hφ : IsProfile φ) (hψ : IsProfile ψ) (k : ℤ) :
    ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => turn (fun t => φ t + q.1 * (ψ t - φ t)) k q.2 := by
  have h2 : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => q.2.2 := contDiff_snd.comp contDiff_snd
  have h : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) =>
      2 * Real.pi * (k * (φ q.2.2 + q.1 * (ψ q.2.2 - φ q.2.2))) :=
    contDiff_const.mul (contDiff_const.mul ((hφ.1.comp h2).add
      (contDiff_fst.mul ((hψ.1.comp h2).sub (hφ.1.comp h2)))))
  exact (((Complex.ofRealCLM.contDiff.comp h).mul contDiff_const).cexp.mul
    (contDiff_fst.comp contDiff_snd)).prodMk h2

/-- **Up to isotopy the twisted link does not depend on the profile.** -/
theorem isotopicB_twistedLink (hψ : IsProfile ψ) (k : ℤ) :
    (twistedLink hc hφ k L hL).IsotopicB (twistedLink hc hψ k L hL) := by
  have := L.t2Space
  have := L.isManifold
  refine ⟨fun u => twistedLink hc (isProfile_add_mul hφ hψ u) k L hL, fun i => ?_, ?_, ?_⟩
  · rintro ⟨u, t⟩
    have h1 := ((L.contMDiff i).continuous.comp continuous_snd).continuousAt (x := (u, t))
    by_cases h : L i t ∈ c '' (ball 0 1 ×ˢ univ)
    · obtain ⟨p, ⟨hp, -⟩, hpL⟩ := h
      have hd := hc.1 p
      have he : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞
          (fun q : ℝ × ℝ => hd.localInverse (L i q.2)) (u, t) :=
        ContMDiffAt.comp (u, t) (hpL ▸ hd.localInverse_contMDiffAt)
          ((L.contMDiff i).comp contMDiff_snd _)
      refine ContMDiffAt.congr_of_eventuallyEq ((hc.1 _).contMDiffAt.comp (u, t)
        ((contDiff_turn_add_mul hφ hψ k).contMDiff.contMDiffAt.comp (u, t)
          (contMDiff_fst.contMDiffAt.prodMk_space he))) ?_
      have h2 := eventually_twistMap_eq hc.isOpenEmbedding hd (mem_ball_zero_iff.1 hp)
      rw [hpL] at h2
      filter_upwards [h1.eventually h2] with q hq using hq _ k
    · refine ContMDiffAt.congr_of_eventuallyEq (f := fun p : ℝ × ℝ => L i p.2)
        ((L.contMDiff i).comp contMDiff_snd _) ?_
      filter_upwards [h1.eventually
        (eventually_twistMap_eq_self hc.isOpenEmbedding h (hL i t))] with p hp
      exact hp _ (isProfile_add_mul hφ hψ p.1) k
  · refine Knot.Link.ext fun i t => ?_
    change twistMap _ (fun t => φ t + 0 * (ψ t - φ t)) k (L i t) = twistMap _ φ k (L i t)
    simp only [zero_mul, add_zero]
  · refine Knot.Link.ext fun i t => ?_
    change twistMap _ (fun t => φ t + 1 * (ψ t - φ t)) k (L i t) = twistMap _ ψ k (L i t)
    simp only [one_mul, add_sub_cancel]

/-- The twisted link is the image of the link under the twist. -/
theorem carrier_twistedLink (k : ℤ) : (twistedLink hc hφ k L hL).carrier =
    twistMap hc.isOpenEmbedding φ k '' L.carrier := by
  rw [Knot.Link.carrier, Knot.Link.carrier, image_iUnion]
  exact iUnion_congr fun i => range_comp (twistMap hc.isOpenEmbedding φ k) (L i)

end General

/-! ### The Hopf link -/

/-- The solid cylinder of height one half over the unit disc of the horizontal plane. -/
noncomputable def cylinder (p : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[p.1.re, p.1.im, p.2 / 2]

/-- The cylinder is a smooth embedding as an open subset. -/
theorem isCylinder_cylinder : IsCylinder 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cylinder := by
  let e : (ℂ × ℝ) ≃ₘ⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3) :=
    { toFun := cylinder
      invFun := fun y => (Complex.equivRealProdCLM.symm (y 0, y 1), 2 * y 2)
      left_inv := fun p => by
        refine Prod.ext (Complex.ext rfl rfl) ?_
        change 2 * (p.2 / 2) = p.2
        ring
      right_inv := fun y => by
        ext i
        fin_cases i
        · rfl
        · rfl
        · change 2 * y 2 / 2 = y 2
          ring
      contMDiff_toFun := by
        refine ContDiff.contMDiff (contDiff_euclidean.2 fun i => ?_)
        fin_cases i
        · exact Complex.reCLM.contDiff.comp contDiff_fst
        · exact Complex.imCLM.contDiff.comp contDiff_fst
        · exact contDiff_snd.div_const 2
      contMDiff_invFun := by
        refine ContDiff.contMDiff (ContDiff.prodMk ?_ ?_)
        · refine Complex.equivRealProdCLM.symm.contDiff.comp (ContDiff.prodMk ?_ ?_) <;> fun_prop
        · fun_prop }
  exact ⟨e.isLocalDiffeomorph, e.injective⟩

/-- The second circle of the Hopf link misses the wall of the cylinder. -/
theorem xzCircle_notMem (t : ℝ) : Knot.xzCircle 1 t ∉ cylinder '' (sphere 0 1 ×ˢ Icc 0 1) := by
  rintro ⟨⟨x, s⟩, ⟨hx, hs⟩, h⟩
  have h0 : x.re = 1 + Real.cos t := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : x.im = 0 := congrFun (congrArg WithLp.ofLp h) 1
  have h2 : s / 2 = Real.sin t := congrFun (congrArg WithLp.ofLp h) 2
  have hn : x.re * x.re + x.im * x.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hx, one_pow]
  have ht := Real.sin_sq_add_cos_sq t
  have hc := Real.neg_one_le_cos t
  obtain ⟨hs0, hs1⟩ := hs
  rw [h1, h0, mul_zero, add_zero] at hn
  have hcos : Real.cos t = 0 := by nlinarith
  rw [hcos] at ht
  nlinarith

/-- The first circle of the Hopf link bounds the bottom of the cylinder. -/
theorem range_hopfLink_zero : range (Knot.hopfLink 0) = cylinder '' (sphere 0 1 ×ˢ {0}) := by
  change range (Knot.hopfCurve 0) = _
  rw [Knot.hopfCurve_zero, Knot.unknotCurve_eq_xyCircle, Knot.range_xyCircle]
  ext y
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(⟨y 0, y 1⟩, 0), ⟨?_, rfl⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
        Complex.normSq_mk]
      nlinarith
    · ext i
      fin_cases i
      · rfl
      · rfl
      · change (0 : ℝ) / 2 = y 2
        rw [zero_div, h2]
  · rintro ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
    have hn : x.re * x.re + x.im * x.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hx, one_pow]
    refine ⟨?_, ?_⟩
    · change (x.re - 0) ^ 2 + x.im ^ 2 = 1
      nlinarith
    · change s / 2 = 0
      rw [show s = 0 from hs, zero_div]

/-- Example. The second circle of the Hopf link with `k` full twists along the disc that the first
circle bounds. -/
noncomputable def twistedHopf (k : ℤ) : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  twistedLink isCylinder_cylinder Sanity.isProfile_smoothTransition k
    (Knot.hopfLink.sublink (Fin.succEmb 1)) fun j t => by
      obtain rfl := Subsingleton.elim j 0
      change Knot.hopfCurve 1 t ∉ _
      rw [Knot.hopfCurve_one]
      exact xzCircle_notMem t

/-- Value. The second circle of the Hopf link lies on one side of the plane `x = 0`, and one full
twist carries a part of it to the other side. -/
theorem exists_twistedHopf_neg :
    (∀ t, 0 ≤ Knot.hopfLink 1 t 0) ∧ ∃ t, twistedHopf 1 0 t 0 < 0 := by
  have h1 : Knot.hopfLink 1 = Knot.xzCircle 1 := Knot.hopfCurve_one
  refine ⟨fun t => ?_, ?_⟩
  · rw [h1, Knot.xzCircle_apply_zero]
    linarith [Real.neg_one_le_cos t]
  obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    Real.smoothTransition.continuous.continuousOn
    (show (1 / 2 : ℝ) ∈ Icc (Real.smoothTransition 0) (Real.smoothTransition 1) by
      rw [Real.smoothTransition.zero, Real.smoothTransition.one]
      norm_num)
  have hs' : 0 < s := hs0.lt_of_ne fun h => by
    rw [← h, Real.smoothTransition.zero] at hs
    norm_num at hs
  have hsin : Real.sin (Real.pi - Real.arcsin (s / 2)) = s / 2 := by
    rw [Real.sin_pi_sub, Real.sin_arcsin (by linarith) (by linarith)]
  have hcos : Real.cos (Real.pi - Real.arcsin (s / 2)) < 0 := by
    rw [Real.cos_pi_sub, neg_lt_zero, Real.cos_arcsin, Real.sqrt_pos]
    nlinarith
  have hsq := Real.sin_sq_add_cos_sq (Real.pi - Real.arcsin (s / 2))
  rw [hsin] at hsq
  set t := Real.pi - Real.arcsin (s / 2)
  refine ⟨t, ?_⟩
  have h2 : Knot.hopfLink 1 t = cylinder (((1 + Real.cos t : ℝ) : ℂ), s) := by
    rw [h1]
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact hsin
  have h3 : twistedHopf 1 0 t =
      cylinder (Complex.exp (2 * Real.pi * (1 : ℤ) * Real.smoothTransition s * Complex.I) *
        ((1 + Real.cos t : ℝ) : ℂ), s) := by
    refine (congrArg (twistMap _ _ 1) h2).trans (Sanity.twistMap_apply_mk _ 1 ?_ s)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> nlinarith [Real.neg_one_le_cos t]
  have h4 : 2 * Real.pi * ((1 : ℤ) : ℂ) * ((Real.smoothTransition s : ℝ) : ℂ) * Complex.I =
      Real.pi * Complex.I := by
    rw [hs]
    push_cast
    ring
  rw [h3, h4, Complex.exp_pi_mul_I]
  change (-1 * ((1 + Real.cos t : ℝ) : ℂ)).re < 0
  rw [neg_one_mul, Complex.neg_re, Complex.ofReal_re]
  nlinarith

end Published2.CylinderTwist.LinkSanity
