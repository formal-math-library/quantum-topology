import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.CrossingChart
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HandleCrossing

/-!
# Two simple loops of a handle in a crossing chart

The curve across a hole and a circle of the upper sheet about it, both started at the top of the
circle, are simple loops that give the loop across the hole and the loop about it, and near that
point they run along the two axes of the chart there.

## Main results

* `Canon.StandardSurface.exists_crossingLoops`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval
open Path.Homotopic.Quotient (mk)
open Canon.CharacterVariety.HandlebodyDensity

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g k : ℕ} {r : ℝ}

/-- Parameters of the unit interval other than one are not whole turns apart. -/
theorem eq_of_coe_sub_eq {a b : I} (ha : a ≠ 1) (hb : b ≠ 1) (m : ℤ)
    (h : (b : ℝ) - a = m) : a = b := by
  have ha' : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 fun e => ha (Subtype.ext e)
  have hb' : (b : ℝ) < 1 := lt_of_le_of_ne b.2.2 fun e => hb (Subtype.ext e)
  have hm : (-1 : ℝ) < m ∧ (m : ℝ) < 1 := by constructor <;> linarith [a.2.1, b.2.1]
  have hm' : -1 < m ∧ m < 1 := by exact_mod_cast hm
  obtain rfl : m = 0 := by omega
  exact Subtype.ext (by push_cast at h; linarith)

/-- The circle about a hole lies over the open planar region. -/
theorem mem_openRegion_circle (hk : k < g) (hr : r ∈ Ioo (1 : ℝ) 2) (τ : ℝ) :
    (⟨holeAbscissa k + r * Real.sin (2 * Real.pi * τ), r * Real.cos (2 * Real.pi * τ)⟩ : ℂ) ∈
      openRegion g := fun l => by
  have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  set a := r * Real.sin (2 * Real.pi * τ)
  set b := r * Real.cos (2 * Real.pi * τ)
  have hab : a ^ 2 + b ^ 2 = r ^ 2 := by
    simp only [a, b]; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * τ)
  have ha2r : a ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg b]
  obtain ⟨ha1, ha2⟩ := abs_le.1 (abs_le_of_sq_le_sq ha2r (by linarith [hr.1]))
  cases l with
  | none =>
    simp [planeFactor, factor, holeAbscissa]
    nlinarith [hr.1, hr.2, k.cast_nonneg (α := ℝ)]
  | some i =>
    rcases eq_or_ne (i : ℕ) k with e | e
    · simp [planeFactor, factor, holeAbscissa, e]
      nlinarith [hr.1]
    · have h3 : (1 : ℝ) ≤ |((k : ℝ) - (i : ℕ))| := by
        exact_mod_cast Int.one_le_abs (show ((k : ℤ) - (i : ℕ)) ≠ 0 by omega)
      simp [planeFactor, factor, holeAbscissa]
      rcases le_abs.1 h3 with h | h <;> nlinarith [sq_nonneg b, hr.2]

/-- The horizontal coordinates of a point of the circle. -/
theorem planeC_handleCircle (hk : k < g) (hr : r ∈ Ioo (1 : ℝ) 2) (τ : ℝ) :
    planeC (handleCircle g k r τ) =
      ⟨holeAbscissa k + r * Real.sin (2 * Real.pi * τ), r * Real.cos (2 * Real.pi * τ)⟩ :=
  planeC_liftC true fun l => (mem_openRegion_circle hk hr τ l).le

/-- The circle is periodic. -/
theorem handleCircle_periodic (g k : ℕ) (r : ℝ) : Function.Periodic (handleCircle g k r) 1 :=
  fun τ => by simp [handleCircle, mul_add, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- The circle is continuous. -/
theorem continuous_handleCircle (hk : k < g) (hr : r ∈ Ioo (1 : ℝ) 2) :
    Continuous (handleCircle g k r) := by
  refine continuous_liftC true ?_ fun τ l => (mem_openRegion_circle hk hr τ l).le
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (show Continuous fun τ : ℝ => (holeAbscissa k + r * Real.sin (2 * Real.pi * τ),
      r * Real.cos (2 * Real.pi * τ)) by fun_prop)

/-- The circle, read forwards, based by a path in the front upper quarter, is the loop about the
hole backwards. -/
theorem fromPath_handleCircle (hk : k < g) (hr : r ∈ Ioo (1 : ℝ) 2) {x : Surface g}
    (c : Path (base g) x) (hc : range c ⊆ quarter g (true, true)) (ℓ : Path x x)
    (hℓ : ∀ t : I, ℓ t = handleCircle g k r (-t)) :
    FundamentalGroup.fromPath (mk ((c.trans ℓ).trans c.symm)) = ((loops g).x k)⁻¹ := by
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  have hreg : ∀ τ, InRegion g
      (holeAbscissa k + r * Real.sin (2 * Real.pi * τ), r * Real.cos (2 * Real.pi * τ)) :=
    fun τ => inRegion_iff.2 fun l => (mem_openRegion_circle hk hr τ l).le
  -- read a quarter turn earlier, it changes its side at the parameters zero and one half
  set γ : ℝ → Surface g := fun τ => handleCircle g k r (1 / 4 - τ) with hγ
  have hγeq : ∀ τ, γ τ = lift g true (holeAbscissa k + r * Real.cos (2 * Real.pi * τ),
      r * Real.sin (2 * Real.pi * τ)) := fun τ => by
    have e : 2 * Real.pi * (1 / 4 - τ) = Real.pi / 2 - 2 * Real.pi * τ := by ring
    simp only [γ, handleCircle, liftC, e, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  have hregγ : ∀ τ, InRegion g (holeAbscissa k + r * Real.cos (2 * Real.pi * τ),
      r * Real.sin (2 * Real.pi * τ)) := fun τ => by
    have := hreg (1 / 4 - τ)
    rwa [show 2 * Real.pi * (1 / 4 - τ) = Real.pi / 2 - 2 * Real.pi * τ by ring,
      Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub] at this
  have hq : ∀ (s : Bool) τ, 0 ≤ sign s * Real.sin (2 * Real.pi * τ) →
      γ τ ∈ quarter g (s, true) := fun s τ h => by
    rw [hγeq]
    refine lift_mem (q := (s, true)) (hregγ τ) ?_
    show 0 ≤ sign s * (r * Real.sin (2 * Real.pi * τ))
    nlinarith [hr.1]
  have h0 : ∀ s, 0 ≤ sign s * Real.sin (2 * Real.pi * 0) := fun s => by simp
  have h2 : ∀ s, 0 ≤ sign s * Real.sin (2 * Real.pi * (1 / 2)) := fun s => by
    rw [sin_turn_half, mul_zero]
  rw [fromPath_two_quarters (γ := γ) (q := (true, true)) (q' := (false, true))
    ((continuous_handleCircle hk hr).comp (by fun_prop))
    (fun τ => by
      show handleCircle g k r (1 / 4 - (τ + 1)) = handleCircle g k r (1 / 4 - τ)
      rw [← handleCircle_periodic g k r (1 / 4 - (τ + 1)),
        show 1 / 4 - (τ + 1) + 1 = 1 / 4 - τ by ring])
    (fun τ hτ => hq true τ (by simpa [sign] using sin_turn_nonneg hτ))
    (fun τ hτ => hq false τ (by simpa [sign] using sin_turn_nonpos hτ))
    (hq true 0 (h0 _)) (hq false 0 (h0 _)) (hq true _ (h2 _)) (hq false _ (h2 _))
    (t₀ := 1 / 4) ⟨by norm_num, by norm_num⟩ c hc ℓ
    (fun t => (hℓ t).trans (congrArg (handleCircle g k r) (by ring))),
    show (loops g).x k = upperLoop g k from rfl, upperLoop, mul_inv_rev, inv_inv,
    show (crossing g (true, true) (false, true) k)⁻¹ = crossing g (false, true) (true, true) k
      from switch_inv _ _]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine switch_eq_of_joinedIn ?_ _ _ _ _
    rw [hγeq]
    simp only [mul_zero, Real.cos_zero, mul_one, Real.sin_zero, mul_zero]
    refine (joinedIn_segment hk ?_ (Or.inr ?_) ?_ true false true).symm <;>
      simp only [holeAbscissa] <;> push_cast <;> linarith [hr.1, hr.2]
  · refine switch_eq_of_joinedIn ?_ _ _ _ _
    rw [hγeq, show 2 * Real.pi * (1 / 2) = Real.pi by ring]
    simp only [Real.cos_pi, Real.sin_pi, mul_zero, mul_neg, mul_one]
    refine (joinedIn_segment hk.le ?_ (Or.inr ?_) ?_ false true true).symm <;>
      simp only [holeAbscissa] <;> linarith [hr.1, hr.2]

/-- At the top of a circle about a hole start two simple loops, in the curve across the hole and
in the circle, that give the loop across the hole and the loop about it and run along the axes of
the chart there. -/
theorem exists_crossingLoops (hk : k < g) (hr : r ∈ Icc (5 / 4 : ℝ) (3 / 2)) :
    ∃ (c : Path (base g) (crossingChart g k r 0))
      (p q : Path (crossingChart g k r 0) (crossingChart g k r 0)),
      range c ⊆ quarter g (true, true) ∧
      FundamentalGroup.fromPath (mk ((c.trans p).trans c.symm)) = (loops g).s k ∧
      FundamentalGroup.fromPath (mk ((c.trans q).trans c.symm)) = (loops g).x k ∧
      range p ⊆ (arcCurve g true hk).range ∧
      (∀ t, |incl (q t) 0 - holeAbscissa k| ≤ r) ∧
      InjOn p {t | t ≠ 1} ∧ InjOn q {t | t ≠ 1} ∧
      range p ∩ range q = {crossingChart g k r 0} ∧
      ∀ᶠ t : I in 𝓝[≠] 0, (∃ s : ℝ, 0 < s ∧ p t = crossingChart g k r s) ∧
        (∃ s : ℝ, 0 < s ∧ p (σ t) = crossingChart g k r (-s : ℝ)) ∧
        (∃ s : ℝ, 0 < s ∧ q t = crossingChart g k r (s * Complex.I)) ∧
        ∃ s : ℝ, 0 < s ∧ q (σ t) = crossingChart g k r ((-s : ℝ) * Complex.I) := by
  have hr0 : 0 < r := by linarith [hr.1]
  have hr' : r ∈ Ioo (1 : ℝ) 2 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  have hc : arcAbscissa k 0 = holeAbscissa k := by simp [arcAbscissa]
  -- the parameter of the top on the curve across the hole
  obtain ⟨t₀, ht₀, hy₀⟩ : ∃ t₀ ∈ Ioo (0 : ℝ) (1 / 2), (arcPlane g k (t₀, 0)).2 = r := by
    obtain ⟨-, hab, -, -⟩ := holeEdge_lt_rim hk (abs_arcAbscissa (k := k) 0)
    have hrad : 0 < arcRadius g k (arcAbscissa k 0) := by unfold arcRadius; linarith
    have hlo : holeEdge k (arcAbscissa k 0) = 1 := by simp [hc, holeEdge]
    have hhi : r < rim g (arcAbscissa k 0) := by
      rw [hc]
      refine Real.lt_sqrt_of_sq_lt ?_
      simp only [holeAbscissa]
      nlinarith [hr.2]
    set e := (r - arcMiddle g k (arcAbscissa k 0)) / arcRadius g k (arcAbscissa k 0) with he
    have he' : -1 < e ∧ e < 1 := by
      rw [he, lt_div_iff₀ hrad, div_lt_one hrad]
      simp only [arcMiddle, arcRadius, hlo]
      constructor <;> linarith [hr.1]
    have hψ : 2 * Real.pi * (Real.arccos e / (2 * Real.pi)) = Real.arccos e := by field_simp
    refine ⟨Real.arccos e / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
    · exact div_pos (Real.arccos_pos.2 he'.2) Real.two_pi_pos
    · rw [div_lt_iff₀ Real.two_pi_pos]
      have : Real.arccos e ≠ Real.pi := fun h => by
        have := Real.arccos_eq_pi.1 h; linarith
      linarith [lt_of_le_of_ne (Real.arccos_le_pi e) this]
    · simp only [arcPlane, hψ]
      rw [Real.cos_arccos he'.1.le he'.2.le, he]
      field_simp
      ring
  set A := arcCurve g true hk
  have hmid : ∀ t ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ sign true * incl (A t) 2 := fun t ht => by
    obtain ⟨-, -, hrad', -⟩ := arcPlane_mem hk (t, 0)
    show 0 ≤ sign true * incl (arcBand g k true (t, 0)) 2
    simp only [incl_arcBand hk, arcPoint, Matrix.cons_val, sign, if_true, one_mul]
    exact mul_nonneg (mul_nonneg hrad'.le (sin_turn_nonneg ht)) (Real.sqrt_nonneg _)
  have hA0 : A t₀ = crossingChart g k r 0 := by
    rw [← lift_plane (hmid t₀ (Ioo_subset_Icc_self ht₀))]
    show lift g true (plane (arcBand g k true (t₀, 0))) = _
    rw [crossingChart, crossingPlane_zero hr0.le, liftC, ← hy₀]
    simp [plane, incl_arcBand hk, arcPoint, arcPlane, sign, hc]
  have hC0 : handleCircle g k r 0 = crossingChart g k r 0 := by
    simp [handleCircle, crossingChart, crossingPlane_zero hr0.le]
  have hmem : crossingChart g k r 0 ∈ quarter g (true, true) := by
    rw [crossingChart]
    refine lift_mem (q := (true, true)) ?_ ?_
    · exact inRegion_iff.2 fun l => (topStrip_subset (crossingPlane_mem hk hr 0) l).le
    · have := (crossingPlane_mem hk hr (0 : ℂ)).2.1
      simp [sign]; linarith
  set c := (joinedIn_base hmem).somePath
  have hcr : range c ⊆ quarter g (true, true) :=
    range_subset_iff.2 (joinedIn_base hmem).somePath_mem
  let la : Path (crossingChart g k r 0) (crossingChart g k r 0) :=
    ⟨⟨fun t => A (t₀ + t), A.contMDiff_toFun.continuous.comp (by fun_prop)⟩,
      by simpa using hA0, by simpa using (A.periodic t₀).trans hA0⟩
  let lb : Path (crossingChart g k r 0) (crossingChart g k r 0) :=
    ⟨⟨fun t => handleCircle g k r t, (continuous_handleCircle hk hr').comp (by fun_prop)⟩,
      by simpa using hC0, by
        show handleCircle g k r ((1 : I) : ℝ) = _
        rw [Icc.coe_one, show (1 : ℝ) = 0 + 1 by ring, handleCircle_periodic, hC0]⟩
  have hlb : ∀ t, lb.symm t = handleCircle g k r (-(t : ℝ)) := fun t => by
    show handleCircle g k r (1 - (t : ℝ)) = _
    rw [show 1 - (t : ℝ) = -(t : ℝ) + 1 by ring, handleCircle_periodic]
  have hq : ∀ t : I, planeC (lb t) =
      ⟨holeAbscissa k + r * Real.sin (2 * Real.pi * t), r * Real.cos (2 * Real.pi * t)⟩ :=
    fun t => planeC_handleCircle hk hr' t
  refine ⟨c, la, lb, hcr, fromPath_arcCurve hk (Ioo_subset_Icc_self ht₀) c hcr la fun t => rfl,
    ?_, range_subset_iff.2 fun t => ⟨t₀ + t, rfl⟩, fun t => ?_,
    fun a ha b hb h => ?_, fun a ha b hb h => ?_, ?_, ?_⟩
  · rw [← inv_inv ((loops g).x k), ← fromPath_handleCircle hk hr' c hcr lb.symm hlb]
    simp only [FundamentalGroup.inv_def, FundamentalGroup.fromPath,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, symm_trans]
    simp only [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm,
      Path.Homotopic.Quotient.trans_assoc]
  · rw [show incl (lb t) 0 = (planeC (lb t)).re from rfl, hq]
    simp only [add_sub_cancel_left, abs_mul, abs_of_pos hr0]
    exact mul_le_of_le_one_right hr0.le (Real.abs_sin_le_one _)
  · obtain ⟨m, hm⟩ := A.injective_mod _ _ h
    exact eq_of_coe_sub_eq ha hb m (by linarith)
  · have h' := congrArg planeC h
    rw [hq, hq, Complex.ext_iff] at h'
    simp only [add_right_inj, mul_eq_mul_left_iff, hr0.ne', or_false] at h'
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h'.2 h'.1)
    exact eq_of_coe_sub_eq ha hb (-m) (by
      push_cast
      have := Real.pi_pos
      nlinarith)
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨0, la.source⟩, ⟨0, lb.source⟩⟩)
    rintro x ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    obtain ⟨hx, hy⟩ := arcCurve_coord hk (s := true) (p := la a) ⟨t₀ + a, rfl⟩
    rw [← hb, show incl (lb b) 0 = (planeC (lb b)).re from rfl, hq] at hx
    rw [← hb, show incl (lb b) 1 = (planeC (lb b)).im from rfl, hq] at hy
    simp [sign, hr0.ne'] at hx hy
    have hcos : Real.cos (2 * Real.pi * (b : ℝ)) = 1 := by
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * (b : ℝ))
      rw [hx] at this
      nlinarith
    show la a = crossingChart g k r 0
    refine hb.symm.trans (Eq.trans ?_ hC0)
    simp [lb, handleCircle, hx, hcos]
  · have hA := eventually_arcCurve_eq hk hr0.le ht₀ hy₀
    have hC := eventually_handleCircle_eq g k hr0
    have hA' : ∀ᶠ τ : ℝ in 𝓝 0, -τ ≠ 0 → ∃ s : ℝ, 0 < s * -τ ∧
        A (t₀ + -τ) = crossingChart g k r s :=
      (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hA
    have hC' : ∀ᶠ τ : ℝ in 𝓝 0, -τ ≠ 0 → ∃ s : ℝ, 0 < s * -τ ∧
        handleCircle g k r (-τ) = crossingChart g k r (s * Complex.I) :=
      (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hC
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((continuous_subtype_val.tendsto' (0 : I) 0 rfl).eventually
        ((hA.and hA').and (hC.and hC')))] with t (ht : t ≠ 0) ⟨⟨e1, e2⟩, e3, e4⟩
    have ht' : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun e => ht (Subtype.ext e.symm)
    obtain ⟨s1, h1, e1⟩ := e1 ht'.ne'
    obtain ⟨s2, h2, e2⟩ := e2 (neg_ne_zero.2 ht'.ne')
    obtain ⟨s3, h3, e3⟩ := e3 ht'.ne'
    obtain ⟨s4, h4, e4⟩ := e4 (neg_ne_zero.2 ht'.ne')
    refine ⟨⟨s1, pos_of_mul_pos_left h1 ht'.le, e1⟩, ⟨-s2, ?_, ?_⟩,
      ⟨s3, pos_of_mul_pos_left h3 ht'.le, e3⟩, ⟨-s4, ?_, ?_⟩⟩
    · exact pos_of_mul_pos_left (b := (t : ℝ)) (by linarith) ht'.le
    · rw [neg_neg, ← e2]
      show A (t₀ + (1 - (t : ℝ))) = _
      rw [show t₀ + (1 - (t : ℝ)) = t₀ + -(t : ℝ) + 1 by ring]
      exact A.periodic _
    · exact pos_of_mul_pos_left (b := (t : ℝ)) (by linarith) ht'.le
    · rw [neg_neg, ← e4, ← hlb]
      rfl

end Canon.StandardSurface

end
