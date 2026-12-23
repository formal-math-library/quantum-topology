import Canon.Other.Proofs.Lemmas.Skein.ClosedCrossing
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.SpaceKnot
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Circles

/-!
# Ovals in which upright planes cut the standard surface

A vertical plane across the first axis cuts the standard surface in ovals
`t ↦ (c, q (cos 2πt), sin 2πt · Φ (cos 2πt))`. Pushed a little along the gradient of the rounded
profile they stay graphs over their cosines, off the plane of the gradient and of the first axis,
and inside the collar.

## Main definitions

* `Canon.StandardSurface.UprightOval`: the data of such an oval.

## Main results

* `Canon.StandardSurface.UprightOval.exists_curve`, `Canon.StandardSurface.UprightOval.range_eq`
* `Canon.StandardSurface.UprightOval.exists_isSmallPush`
-/

noncomputable section

open Set Filter Function
open scoped Topology Manifold ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction
open Skein (IsSpaceKnot)
open Skein.Closure (cn sn)

variable {g : ℕ}

/-- The flat part of a point of space. -/
def flatten : Space →L[ℝ] Space :=
  ContinuousLinearMap.id ℝ Space -
    (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).smulRight (EuclideanSpace.single 2 1)

lemma flatten_apply (q : Space) : flatten q = !₂[q 0, q 1, 0] := by
  ext i; fin_cases i <;> simp [flatten, EuclideanSpace.proj]

/-- The derivative of the rounded profile by the derivative of the profile over the plane. -/
lemma fderiv_rounded (q v : Space) :
    fderiv ℝ (rounded g) q v = fderiv ℝ (profile g) (flatten q) (flatten v) - 2 * q 2 * v 2 := by
  have hp : profile g = profile g ∘ flatten := funext fun x =>
    profile_congr (by simp [flatten_apply]) (by simp [flatten_apply])
  have h1 : HasFDerivAt (profile g) ((fderiv ℝ (profile g) (flatten q)).comp flatten) q := by
    have := (((contDiff_profile g).differentiable (by simp)) (flatten q)).hasFDerivAt.comp q
      flatten.hasFDerivAt
    rwa [← hp] at this
  have h2 : HasFDerivAt (fun x : Space => x 2 ^ 2)
      ((2 * q 2) • (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ)) q := by
    simpa using ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt (x := q)).pow 2
  rw [show rounded g = fun x => profile g x - x 2 ^ 2 from rfl, (h1.fun_sub h2).fderiv]
  simp [EuclideanSpace.proj]

/-- The data of the oval in which an upright plane cuts the standard surface: the ordinate and
the stretch of the height, as functions of the cosine. -/
structure UprightOval (g : ℕ) where
  /-- The abscissa of the plane. -/
  abscissa : ℝ
  /-- The ordinate. -/
  ordinate : ℝ → ℝ
  /-- The stretch of the height. -/
  stretch : ℝ → ℝ
  contDiff_ordinate : ContDiff ℝ ∞ ordinate
  deriv_ordinate_pos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < deriv ordinate a
  contDiffAt_stretch : ∀ a ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ ∞ stretch a
  stretch_pos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < stretch a
  profile_eq : ∀ a ∈ Icc (-1 : ℝ) 1,
    profile g !₂[abscissa, ordinate a, 0] = (1 - a ^ 2) * stretch a ^ 2

lemma cn_mem (t : ℝ) : cn t ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

namespace UprightOval

variable (σ : UprightOval g)

/-- A point of the plane over the oval. -/
def base (a : ℝ) : Space := !₂[σ.abscissa, σ.ordinate a, 0]

/-- The point of the oval. -/
def point (t : ℝ) : Space :=
  !₂[σ.abscissa, σ.ordinate (cn t), sn t * σ.stretch (cn t)]

lemma rounded_point (t : ℝ) : rounded g (σ.point t) = 0 := by
  rw [rounded, profile_congr (q' := σ.base (cn t)) (by simp [point, base])
    (by simp [point, base]), base, σ.profile_eq _ (cn_mem t)]
  simp [point]
  linear_combination (σ.stretch (cn t)) ^ 2 * (-Skein.Closure.sn_sq_add_cn_sq t)

lemma strictMonoOn_ordinate : StrictMonoOn σ.ordinate (Icc (-1 : ℝ) 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) σ.contDiff_ordinate.continuous.continuousOn
    fun a ha => σ.deriv_ordinate_pos a (interior_subset ha)

/-- The horizontal part of the gradient over the oval. -/
def push (i : Fin 3) (a : ℝ) : ℝ := StandardCollar.gradient g (σ.base a) i

lemma contDiff_push (i : Fin 3) : ContDiff ℝ ∞ (σ.push i) :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp
    ((StandardCollar.contDiff_gradient g).comp (contDiff_piLp' 2 fun j => by
      fin_cases j <;> simp [base] <;> first | exact contDiff_const | exact σ.contDiff_ordinate))

lemma gradient_point (t : ℝ) :
    StandardCollar.gradient g (σ.point t) =
      !₂[σ.push 0 (cn t), σ.push 1 (cn t), -2 * (sn t * σ.stretch (cn t))] := by
  have e : flatten (σ.point t) = flatten (σ.base (cn t)) := by
    simp [flatten_apply, point, base]
  ext i
  fin_cases i <;> simp [push, StandardCollar.gradient, fderiv_rounded, e, flatten_apply]
  simp [point, base, show (!₂[(0 : ℝ), 0, 0] : Space) = 0 by ext j; fin_cases j <;> simp]

/-- Along the oval the profile climbs with the second component of the gradient. -/
lemma push_one_mul_deriv {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    σ.push 1 a * deriv σ.ordinate a =
      -2 * a * σ.stretch a ^ 2 + (1 - a ^ 2) * (2 * σ.stretch a * deriv σ.stretch a) := by
  have hq := (σ.contDiff_ordinate.differentiable (by simp) a).hasDerivAt
  have hb : HasDerivAt σ.base (deriv σ.ordinate a • EuclideanSpace.single 1 1) a := by
    have h := ((hq.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).const_add
      (!₂[σ.abscissa, 0, 0] : Space))
    refine h.congr_of_eventuallyEq (.of_forall fun x => ?_)
    ext i; fin_cases i <;> simp [base]
  have hl : HasDerivAt (fun x => profile g (σ.base x)) (σ.push 1 a * deriv σ.ordinate a) a := by
    refine (((contDiff_profile g).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt a hb
      |>.congr_deriv ?_
    have e : flatten (σ.base a) = σ.base a := by simp [flatten_apply, base]
    have e1 : flatten (EuclideanSpace.single 1 1) = EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
      ext i; fin_cases i <;> simp [flatten_apply]
    simp [push, StandardCollar.gradient, fderiv_rounded, e, e1, mul_comm]
  have hs := ((σ.contDiffAt_stretch a ha).differentiableAt (by simp)).hasDerivAt
  have hr : HasDerivAt (fun x => (1 - x ^ 2) * σ.stretch x ^ 2)
      (-2 * a * σ.stretch a ^ 2 + (1 - a ^ 2) * (2 * σ.stretch a * deriv σ.stretch a)) a := by
    refine ((((hasDerivAt_id a).pow 2).const_sub 1).mul (hs.pow 2)).congr_deriv ?_
    simp
  exact (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) a ha).eq_deriv _
    (hl.hasDerivWithinAt.congr (fun x hx => (σ.profile_eq x hx).symm) (σ.profile_eq a ha).symm)
    hr.hasDerivWithinAt

lemma push_one_end : σ.push 1 (-1) > 0 ∧ σ.push 1 1 < 0 := by
  have h1 := σ.push_one_mul_deriv (a := -1) (by norm_num)
  have h2 := σ.push_one_mul_deriv (a := 1) (by norm_num)
  have p1 := σ.deriv_ordinate_pos (-1) (by norm_num)
  have p2 := σ.deriv_ordinate_pos 1 (by norm_num)
  have s1 := σ.stretch_pos (-1) (by norm_num)
  have s2 := σ.stretch_pos 1 (by norm_num)
  constructor
  · refine pos_of_mul_pos_left ?_ p1.le
    rw [h1]; nlinarith
  · refine neg_of_mul_neg_left ?_ p2.le
    rw [h2]; nlinarith
end UprightOval

lemma contraction_arg_pos {K : ℝ} (hK : 1 ≤ K) (a : ℝ) : 0 < 1 + (K ^ 2 - 1) * a ^ 2 := by
  have : (0 : ℝ) ≤ K ^ 2 - 1 := by nlinarith
  positivity

lemma contDiff_contraction {K : ℝ} (hK : 1 ≤ K) :
    ContDiff ℝ ∞ fun a => K * a / √(1 + (K ^ 2 - 1) * a ^ 2) :=
  (contDiff_const.mul contDiff_id).div
    (contDiff_iff_contDiffAt.2 fun a => (contDiffAt_const.add
      (contDiffAt_const.mul (contDiffAt_id.pow 2))).sqrt (contraction_arg_pos hK a).ne')
    fun a => (Real.sqrt_pos.2 (contraction_arg_pos hK a)).ne'

lemma hasDerivAt_contraction {K : ℝ} (hK : 1 ≤ K) (a : ℝ) :
    HasDerivAt (fun a => K * a / √(1 + (K ^ 2 - 1) * a ^ 2))
      (K / ((1 + (K ^ 2 - 1) * a ^ 2) * √(1 + (K ^ 2 - 1) * a ^ 2))) a := by
  have h := contraction_arg_pos hK a
  have hs := (Real.sqrt_pos.2 h).ne'
  have h1 : HasDerivAt (fun a => 1 + (K ^ 2 - 1) * a ^ 2) ((K ^ 2 - 1) * (2 * a)) a := by
    simpa using (((hasDerivAt_id a).pow 2).const_mul (K ^ 2 - 1)).const_add 1
  refine (((hasDerivAt_id a).const_mul K).div (h1.sqrt h.ne') hs).congr_deriv ?_
  rw [mul_one, id_eq, Real.sq_sqrt h.le]
  field_simp
  linear_combination Real.sq_sqrt h.le

lemma contraction_mem {K : ℝ} (hK : 1 ≤ K) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    K * a / √(1 + (K ^ 2 - 1) * a ^ 2) ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_Icc, ← abs_le, ← sq_le_one_iff_abs_le_one, div_pow,
    Real.sq_sqrt (contraction_arg_pos hK a).le, div_le_one (contraction_arg_pos hK a)]
  have : a ^ 2 ≤ 1 := by nlinarith [ha.1, ha.2]
  nlinarith

/-- A continuous function which is positive over a compact set stays so near it. -/
lemma exists_forall_pos {α : Type*} [TopologicalSpace α] [T2Space α] {S : Set α} (hS : IsCompact S)
    {F : ℝ × α → ℝ} (hF : ContinuousOn F (Icc (-1) 1 ×ˢ S)) (h : ∀ x ∈ S, 0 < F (0, x)) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ w, |w| ≤ δ → ∀ x ∈ S, 0 < F (w, x) := by
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ S) := isCompact_Icc.prod hS
  have hB : IsCompact ((Icc (-1 : ℝ) 1 ×ˢ S) ∩ F ⁻¹' Iic 0) :=
    hK.of_isClosed_subset (hF.preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic)
      inter_subset_left
  obtain ⟨δ, hδ, hmin⟩ := (hB.image (continuous_abs.comp continuous_fst)).exists_forall_le'
    (a := 0) continuousOn_id (by
      rintro _ ⟨⟨w, x⟩, ⟨hx, hle⟩, rfl⟩
      exact abs_pos.2 fun hw => (h x hx.2).not_ge (by rwa [show w = 0 from hw] at hle))
  refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) one_pos, min_le_right _ _, fun w hw x hx => ?_⟩
  by_contra hle
  have := hmin _ ⟨(w, x), ⟨⟨abs_le.1 (hw.trans (min_le_right _ _)), hx⟩, not_lt.1 hle⟩, rfl⟩
  simp only [id_eq, comp_apply] at this
  linarith [min_le_left (δ / 2) 1]

/-- A curve over an oval, framed by the first axis tilted vertically, is a framed knot. -/
lemma isSpaceKnot_oval {X Y Z β : ℝ → ℝ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (hZ : ContDiff ℝ ∞ Z) (hβ : ContDiff ℝ ∞ β)
    (hper : ∀ t, X (t + 1) = X t ∧ Z (t + 1) = Z t ∧ β (t + 1) = β t)
    (hY' : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < deriv Y a) (hpos : ∀ t, 0 < sn t → Z (-t) < Z t)
    (hpole : ∀ t, sn t = 0 → deriv Z t ≠ 0) (hflat : ∀ t, β t = 0 ∨ deriv X t = 0) :
    IsSpaceKnot (fun t => !₂[X t, Y (cn t), Z t]) fun t => !₂[1, 0, β t] := by
  have hYc : ContDiff ℝ ∞ fun t => Y (cn t) := hY.comp Skein.Closure.contDiff_cn
  refine ⟨contDiff_piLp' 2 fun i => by fin_cases i <;> simpa, contDiff_piLp' 2 fun i => by
    fin_cases i <;> simp <;> first | exact contDiff_const | exact hβ, fun t => ?_, fun s t e => ?_,
    fun t => ?_⟩
  · obtain ⟨e0, e1, e2⟩ := hper t
    simp only [e0, e1, e2, Skein.Closure.cn_add_one, and_self]
  · have e1 := congrArg (· 1) e
    have e2 := congrArg (· 2) e
    simp at e1 e2
    have hc : cn s = cn t := (strictMonoOn_of_deriv_pos (convex_Icc (-1 : ℝ) 1)
      hY.continuous.continuousOn fun a ha => hY' a (interior_subset ha)).injOn
      (cn_mem s) (cn_mem t) e1
    have h2 := Skein.Closure.sn_sq_add_cn_sq s
    rw [hc, ← Skein.Closure.sn_sq_add_cn_sq t, add_left_inj] at h2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h2 | h2
    · exact Skein.Closure.exists_eq_add_int h2 hc
    have hneg : ∀ r, sn (-r) = -sn r ∧ cn (-r) = cn r := fun r => by
      simp [sn, cn]
    have hp : Periodic Z 1 := fun r => (hper r).2.1
    rcases lt_trichotomy (sn t) 0 with h | h | h
    · obtain ⟨k, hk⟩ := Skein.Closure.exists_eq_add_int (s := -s) (t := t)
        (by rw [(hneg s).1, h2, neg_neg]) (by rw [(hneg s).2, hc])
      have h3 := hpos s (by rw [h2]; linarith)
      have h4 := hp.int_mul k (-s)
      rw [mul_one, ← hk] at h4
      exact absurd (e2.symm ▸ h4 : Z s = Z (-s)) h3.ne'
    · exact Skein.Closure.exists_eq_add_int (by rw [h2, h, neg_zero]) hc
    · obtain ⟨k, hk⟩ := Skein.Closure.exists_eq_add_int (s := -t) (t := s)
        (by rw [(hneg t).1, h2]) (by rw [(hneg t).2, hc])
      have h4 := hp.int_mul k (-t)
      rw [mul_one, ← hk] at h4
      exact absurd (e2 ▸ h4 : Z t = Z (-t)) (hpos t h).ne'
  · have hd : ∀ i : Fin 3, deriv (fun t => !₂[X t, Y (cn t), Z t]) t i =
        deriv (fun t => (!₂[X t, Y (cn t), Z t] : Space) i) t := fun i =>
      ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
        (((contDiff_piLp' 2 fun i => by fin_cases i <;> simpa) : ContDiff ℝ ∞
          fun t => !₂[X t, Y (cn t), Z t]).differentiable (by simp) t).hasDerivAt).deriv.symm
    have h1 : deriv (fun t => !₂[X t, Y (cn t), Z t]) t 1 =
        deriv Y (cn t) * -(2 * Real.pi * sn t) := by
      rw [hd 1]
      simpa [Function.comp_def] using ((hY.differentiable (by simp) _).hasDerivAt.comp t
        (Skein.Closure.hasDerivAt_cn t)).deriv
    by_cases hs : sn t = 0
    · refine Skein.linearIndependent_pair_of_minor 0 2 ?_
      rw [hd 0, hd 2]
      rcases hflat t with h | h <;> simpa [h] using hpole t hs
    · refine Skein.linearIndependent_pair_of_minor 0 1 ?_
      rw [h1]
      simpa [Real.pi_ne_zero, hs] using (hY' _ (cn_mem t)).ne'

namespace UprightOval

variable (σ : UprightOval g)

lemma contDiff_stretch_cn : ContDiff ℝ ∞ fun t => σ.stretch (cn t) :=
  contDiff_iff_contDiffAt.2 fun t =>
    (σ.contDiffAt_stretch _ (cn_mem t)).comp t Skein.Closure.contDiff_cn.contDiffAt

lemma height_pos {t : ℝ} (ht : 0 < sn t) :
    sn (-t) * σ.stretch (cn (-t)) < sn t * σ.stretch (cn t) := by
  have : sn (-t) = -sn t ∧ cn (-t) = cn t := by simp [sn, cn]
  rw [this.1, this.2]
  nlinarith [σ.stretch_pos _ (cn_mem t)]

lemma deriv_height_pole {t : ℝ} (ht : sn t = 0) :
    deriv (fun t => sn t * σ.stretch (cn t)) t ≠ 0 := by
  rw [((Skein.Closure.hasDerivAt_sn t).fun_mul
    ((σ.contDiff_stretch_cn.differentiable (by simp)) t).hasDerivAt).deriv, ht, zero_mul, add_zero]
  have h := Skein.Closure.sn_sq_add_cn_sq t
  refine mul_ne_zero (mul_ne_zero (by positivity) fun hc => ?_) (σ.stretch_pos _ (cn_mem t)).ne'
  norm_num [ht, hc] at h

lemma isSpaceKnot_point : IsSpaceKnot σ.point fun _ => !₂[1, 0, 0] :=
  isSpaceKnot_oval contDiff_const σ.contDiff_ordinate
    (Skein.Closure.contDiff_sn.mul σ.contDiff_stretch_cn) contDiff_const
    (fun t => by simp [Skein.Closure.sn_add_one, Skein.Closure.cn_add_one]) σ.deriv_ordinate_pos
    (fun _ => σ.height_pos) (fun _ => σ.deriv_height_pole) fun _ => .inl rfl

/-- The oval is a simple closed curve of the surface. -/
theorem exists_curve :
    ∃ γ : SimpleClosedCurve (𝓡 2) (Surface g), ∀ t, incl (γ t) = σ.point t :=
  exists_simpleClosedCurve_of_incl σ.isSpaceKnot_point.smooth σ.rounded_point
    (fun t => (σ.isSpaceKnot_point.periodic t).1) σ.isSpaceKnot_point.injective
    fun t => by simpa using (σ.isSpaceKnot_point.independent t).ne_zero 0

/-- The points of the oval are those of the surface over the segment of the plane. -/
theorem range_eq {γ : SimpleClosedCurve (𝓡 2) (Surface g)} (hγ : ∀ t, incl (γ t) = σ.point t) :
    γ.range = {p | incl p 0 = σ.abscissa ∧ incl p 1 ∈ σ.ordinate '' Icc (-1) 1} := by
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨t, rfl⟩
    show incl (γ t) 0 = _ ∧ incl (γ t) 1 ∈ _
    rw [hγ]
    exact ⟨by simp [point], cn t, cn_mem t, by simp [point]⟩
  · obtain ⟨hx, a, ha, hy⟩ := hp
    have hΦ := σ.stretch_pos a ha
    have h0 : rounded g (incl p) = 0 := toFun_incl p
    rw [rounded, profile_congr (q' := σ.base a) (by simp [hx, base]) (by simp [hy, base]), base,
      σ.profile_eq a ha] at h0
    obtain ⟨t, hs, hc⟩ := Skein.Closure.exists_sn_cn (S := incl p 2 / σ.stretch a) (C := a) (by
      rw [div_pow, show incl p 2 ^ 2 = (1 - a ^ 2) * σ.stretch a ^ 2 by linarith]
      field_simp
      ring)
    refine ⟨t, isEmbedding_incl.injective ?_⟩
    rw [hγ, point, hs, hc]
    ext i
    fin_cases i <;> simp [hx, hy, hΦ.ne']

/-- The oval passed faster round its ends. -/
def contract (K : ℝ) (hK : 1 ≤ K) : UprightOval g where
  abscissa := σ.abscissa
  ordinate a := σ.ordinate (K * a / √(1 + (K ^ 2 - 1) * a ^ 2))
  stretch a := σ.stretch (K * a / √(1 + (K ^ 2 - 1) * a ^ 2)) / √(1 + (K ^ 2 - 1) * a ^ 2)
  contDiff_ordinate := σ.contDiff_ordinate.comp (contDiff_contraction hK)
  deriv_ordinate_pos a ha := by
    have hd := hasDerivAt_contraction hK a
    rw [show (fun a => σ.ordinate (K * a / √(1 + (K ^ 2 - 1) * a ^ 2))) =
      σ.ordinate ∘ fun a => K * a / √(1 + (K ^ 2 - 1) * a ^ 2) from rfl,
      ((σ.contDiff_ordinate.differentiable (by simp) _).hasDerivAt.comp a hd).deriv]
    exact mul_pos (σ.deriv_ordinate_pos _ (contraction_mem hK ha)) (by
      have := contraction_arg_pos hK a; positivity)
  contDiffAt_stretch a ha :=
    ((σ.contDiffAt_stretch _ (contraction_mem hK ha)).comp a
      (contDiff_contraction hK).contDiffAt).div
      ((contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.pow 2))).sqrt
        (contraction_arg_pos hK a).ne') (Real.sqrt_pos.2 (contraction_arg_pos hK a)).ne'
  stretch_pos a ha := div_pos (σ.stretch_pos _ (contraction_mem hK ha))
    (Real.sqrt_pos.2 (contraction_arg_pos hK a))
  profile_eq a ha := by
    have h := contraction_arg_pos hK a
    rw [σ.profile_eq _ (contraction_mem hK ha), div_pow, div_pow, Real.sq_sqrt h.le,
      one_sub_div h.ne', div_mul_eq_mul_div, mul_div_assoc']
    congr 1
    ring


/-- The point of the oval pushed along the gradient, the horizontal part of the push across the
plane scaled. -/
def pushed (u w t : ℝ) : Space :=
  !₂[σ.abscissa + (1 - u) * w * σ.push 0 (cn t), σ.ordinate (cn t) + w * σ.push 1 (cn t),
    sn t * σ.stretch (cn t) * (1 - 2 * w)]

lemma normalMap_eq_pushed {γ : SimpleClosedCurve (𝓡 2) (Surface g)}
    (hγ : ∀ t, incl (γ t) = σ.point t) (w t : ℝ) :
    StandardCollar.normalMap g (γ t, w) = σ.pushed 0 w t := by
  rw [StandardCollar.normalMap, hγ, gradient_point]
  ext i
  fin_cases i <;> simp [point, pushed]
  ring

lemma pushed_zero (u t : ℝ) : σ.pushed u 0 t = σ.point t := by simp [pushed, point]

/-- The minor that keeps the pushed oval from the plane of the gradient and of the first axis. -/
def pushMinor (w t : ℝ) : ℝ :=
  2 * sn t ^ 2 * σ.stretch (cn t) * (deriv σ.ordinate (cn t) + w * deriv (σ.push 1) (cn t)) -
    σ.push 1 (cn t) * (1 - 2 * w) *
      (cn t * σ.stretch (cn t) - sn t ^ 2 * deriv σ.stretch (cn t))

lemma pushMinor_zero_pos (t : ℝ) : 0 < σ.pushMinor 0 t := by
  have ha := cn_mem t
  have hq := σ.deriv_ordinate_pos _ ha
  have hΦ := σ.stretch_pos _ ha
  have h := σ.push_one_mul_deriv ha
  rw [show 1 - cn t ^ 2 = sn t ^ 2 by linarith [Skein.Closure.sn_sq_add_cn_sq t]] at h
  refine pos_of_mul_pos_left (b := deriv σ.ordinate (cn t)) ?_ hq.le
  have e : σ.pushMinor 0 t * deriv σ.ordinate (cn t) =
      2 * σ.stretch (cn t) * (sn t ^ 2 * deriv σ.ordinate (cn t) ^ 2 +
        (cn t * σ.stretch (cn t) - sn t ^ 2 * deriv σ.stretch (cn t)) ^ 2) := by
    rw [pushMinor]
    linear_combination -(cn t * σ.stretch (cn t) - sn t ^ 2 * deriv σ.stretch (cn t)) * h
  rw [e]
  refine mul_pos (by linarith) ?_
  rcases eq_or_ne (sn t) 0 with hs | hs
  · have hc : cn t ≠ 0 := fun hc => by
      have := Skein.Closure.sn_sq_add_cn_sq t
      norm_num [hs, hc] at this
    simp [hs, hc, hΦ.ne', sq_pos_iff]
  · positivity

lemma push_one_or_height_ne_zero (t : ℝ) :
    σ.push 1 (cn t) ≠ 0 ∨ sn t * σ.stretch (cn t) ≠ 0 := by
  by_contra! h
  obtain ⟨h1, h2⟩ := h
  have := σ.pushMinor_zero_pos t
  rw [pushMinor, h1, (mul_eq_zero.1 h2).resolve_right (σ.stretch_pos _ (cn_mem t)).ne'] at this
  simp at this

/-- A push small against the oval. -/
structure IsSmallPush (w : ℝ) : Prop where
  pos : 0 < w
  lt_half : w < 1 / 2
  rounded_mem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, rounded g (σ.pushed u w t) ∈
    Ioo 0 (StandardCollar.level g)
  minor_pos : ∀ t, 0 < σ.pushMinor w t
  deriv_pos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < deriv σ.ordinate a + w * deriv (σ.push 1) a
  inside : ∀ a ∈ Icc (-1 : ℝ) 1,
    σ.ordinate a + w * σ.push 1 a ∈ Ioo (σ.ordinate (-1)) (σ.ordinate 1)

lemma continuous_comp_cn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) :
    Continuous fun t => f (cn t) :=
  hf.comp_continuous Skein.Closure.contDiff_cn.continuous cn_mem

/-- All small pushes are small against the oval, and keep the profile below a given height. -/
theorem exists_isSmallPush {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, δ ≤ StandardCollar.width g ∧
      ∀ w ∈ Ioc 0 δ, σ.IsSmallPush w ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
        rounded g (σ.pushed u w t) < η := by
  have hL := (StandardCollar.level_spec g).1
  have hR := contDiff_rounded g
  have hst : ContinuousOn σ.stretch (Icc (-1) 1) :=
    fun a ha => (σ.contDiffAt_stretch a ha).continuousAt.continuousWithinAt
  have hdst : ContinuousOn (deriv σ.stretch) (Icc (-1) 1) := fun a ha =>
    (((σ.contDiffAt_stretch a ha).derivWithin (m := 0) (by simp)).continuousAt.congr ?_
      ).continuousWithinAt
  swap
  · exact .of_forall fun x => by simp
  have hdq := σ.contDiff_ordinate.continuous_deriv (by simp)
  have hp0 := (σ.contDiff_push 0).continuous
  have hp1 := (σ.contDiff_push 1).continuous
  have hdp := (σ.contDiff_push 1).continuous_deriv (by simp)
  have hsn := Skein.Closure.contDiff_sn.continuous
  have hcn := Skein.Closure.contDiff_cn.continuous
  have hq := σ.contDiff_ordinate.continuous
  have hΦ : Continuous fun t => σ.stretch (cn t) := continuous_comp_cn hst
  have hdΦ : Continuous fun t => deriv σ.stretch (cn t) := continuous_comp_cn hdst
  have hP : Continuous fun p : ℝ × ℝ × ℝ => σ.pushed p.2.1 p.1 p.2.2 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp
    · fun_prop
    · fun_prop
    · exact ((hsn.comp (by fun_prop)).mul
          (hΦ.comp (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => p.2.2))).mul
        (by fun_prop)
  let v : ℝ × ℝ → Space := fun x =>
    !₂[(1 - x.1) * σ.push 0 (cn x.2), σ.push 1 (cn x.2), -2 * (sn x.2 * σ.stretch (cn x.2))]
  have hv : Continuous v := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp
    · fun_prop
    · fun_prop
    · exact (continuous_const.mul ((hsn.comp continuous_snd).mul (hΦ.comp continuous_snd))).neg
  have hpv : ∀ u w t, σ.pushed u w t = σ.point t + w • v (u, t) := fun u w t => by
    ext i
    fin_cases i <;> simp [pushed, point, v] <;> ring
  have hline : ∀ u w t, HasDerivAt (fun w => rounded g (σ.pushed u w t))
      (fderiv ℝ (rounded g) (σ.pushed u w t) (v (u, t))) w := fun u w t => by
    have h := ((hR.differentiable (by simp)) (σ.pushed u w t)).hasFDerivAt
    refine h.comp_hasDerivAt (f := fun w => σ.pushed u w t) w ?_
    simp only [hpv]
    simpa using ((hasDerivAt_id w).smul_const (v (u, t))).const_add (σ.point t)
  have hclimb : ∀ x : ℝ × ℝ, x.1 ∈ Icc (0 : ℝ) 1 →
      0 < fderiv ℝ (rounded g) (σ.pushed x.1 0 x.2) (v x) := fun x hx => by
    rw [σ.pushed_zero, show v x = v x 0 • EuclideanSpace.single 0 1 +
      v x 1 • EuclideanSpace.single 1 1 + v x 2 • EuclideanSpace.single 2 1 by
        ext i; fin_cases i <;> simp]
    simp only [map_add, map_smul, smul_eq_mul]
    rw [show ∀ i, fderiv ℝ (rounded g) (σ.point x.2) (EuclideanSpace.single i 1) =
      StandardCollar.gradient g (σ.point x.2) i from fun i => rfl,
      show ∀ i, fderiv ℝ (rounded g) (σ.point x.2) (EuclideanSpace.single i 1) =
      StandardCollar.gradient g (σ.point x.2) i from fun i => rfl,
      show ∀ i, fderiv ℝ (rounded g) (σ.point x.2) (EuclideanSpace.single i 1) =
      StandardCollar.gradient g (σ.point x.2) i from fun i => rfl, gradient_point]
    simp [v]
    have h0 : 0 ≤ (1 - x.1) * σ.push 0 (cn x.2) * σ.push 0 (cn x.2) := by
      nlinarith [hx.2, sq_nonneg (σ.push 0 (cn x.2))]
    rcases σ.push_one_or_height_ne_zero x.2 with h | h
    · nlinarith [mul_self_pos.2 h, sq_nonneg (sn x.2 * σ.stretch (cn x.2))]
    · nlinarith [mul_self_pos.2 h, sq_nonneg (σ.push 1 (cn x.2))]
  have hS : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hA : IsCompact (Icc (-1 : ℝ) 1) := isCompact_Icc
  obtain ⟨d1, h1, h1', H1⟩ := exists_forall_pos hS (F := fun p =>
    fderiv ℝ (rounded g) (σ.pushed p.2.1 p.1 p.2.2) (v p.2))
    (((hR.continuous_fderiv (by simp)).comp hP).clm_apply (hv.comp continuous_snd)).continuousOn
    fun x hx => hclimb x hx.1
  obtain ⟨d2, h2, -, H2⟩ := exists_forall_pos hS (F := fun p =>
    min (StandardCollar.level g) η - rounded g (σ.pushed p.2.1 p.1 p.2.2))
    (continuous_const.sub (hR.continuous.comp hP)).continuousOn fun x _ => by
    rw [σ.pushed_zero, σ.rounded_point, sub_zero]
    exact lt_min hL hη
  obtain ⟨d3, h3, -, H3⟩ := exists_forall_pos (S := Icc (0 : ℝ) 1) isCompact_Icc
    (F := fun p => σ.pushMinor p.1 p.2) (by
      have hs : Continuous fun p : ℝ × ℝ => sn p.2 := hsn.comp continuous_snd
      have hc : Continuous fun p : ℝ × ℝ => cn p.2 := hcn.comp continuous_snd
      exact (((((continuous_const.mul (hs.pow 2)).mul (hΦ.comp continuous_snd)).mul
        ((hdq.comp hc).add (continuous_fst.mul (hdp.comp hc)))).sub
        (((hp1.comp hc).mul (continuous_const.sub (continuous_const.mul continuous_fst))).mul
          ((hc.mul (hΦ.comp continuous_snd)).sub
            ((hs.pow 2).mul (hdΦ.comp continuous_snd)))))).continuousOn)
    fun x _ => σ.pushMinor_zero_pos x
  obtain ⟨d4, h4, -, H4⟩ := exists_forall_pos hA
    (F := fun p => deriv σ.ordinate p.2 + p.1 * deriv (σ.push 1) p.2) (by fun_prop)
    fun a ha => by simpa using σ.deriv_ordinate_pos a ha
  obtain ⟨hlo, hhi⟩ := σ.push_one_end
  refine ⟨min (min (min d1 d2) (min d3 d4)) (min (StandardCollar.width g) (1 / 4)),
    lt_min (lt_min (lt_min h1 h2) (lt_min h3 h4))
      (lt_min (StandardCollar.width_spec g).1 (by norm_num)),
    (min_le_right _ _).trans (min_le_left _ _), fun w hw => ?_⟩
  obtain ⟨hw0, hwd⟩ := hw
  simp only [le_min_iff] at hwd
  obtain ⟨⟨⟨hw1, hw2⟩, hw3, hw4⟩, -, hw5⟩ := hwd
  have habs : |w| = w := abs_of_pos hw0
  -- everything has period one
  have hper : ∀ u w t, σ.pushed u w t = σ.pushed u w (Int.fract t) ∧
      σ.pushMinor w t = σ.pushMinor w (Int.fract t) := fun u w t => by
    have hc : cn (Int.fract t) = cn t := by
      rw [cn, cn, show 2 * Real.pi * Int.fract t = 2 * Real.pi * t - ⌊t⌋ * (2 * Real.pi) by
        rw [← Int.self_sub_floor]; ring, Real.cos_periodic.sub_int_mul_eq]
    have hs : sn (Int.fract t) = sn t := by
      rw [sn, sn, show 2 * Real.pi * Int.fract t = 2 * Real.pi * t - ⌊t⌋ * (2 * Real.pi) by
        rw [← Int.self_sub_floor]; ring, Real.sin_periodic.sub_int_mul_eq]
    simp [pushed, pushMinor, hc, hs]
  have hfr : ∀ t : ℝ, Int.fract t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hkey : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 < rounded g (σ.pushed u w t) ∧
      rounded g (σ.pushed u w t) < min (StandardCollar.level g) η := fun u hu t => by
    rw [(hper u w t).1]
    refine ⟨?_, sub_pos.1 (H2 w (by rw [habs]; exact hw2) (u, Int.fract t) ⟨hu, hfr t⟩)⟩
    have hmono : StrictMonoOn (fun w => rounded g (σ.pushed u w (Int.fract t))) (Icc 0 d1) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun x _ => (hline u x _).continuousAt.continuousWithinAt) fun x hx => by
          rw [(hline u x _).deriv]
          obtain ⟨e1, e2⟩ := interior_subset hx
          exact H1 x (by rw [abs_of_nonneg e1]; exact e2) (u, Int.fract t) ⟨hu, hfr t⟩
    have := hmono ⟨le_rfl, h1.le⟩ ⟨hw0.le, hw1⟩ hw0
    simpa [σ.pushed_zero, σ.rounded_point] using this
  have hder : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < deriv σ.ordinate a + w * deriv (σ.push 1) a :=
    fun a ha => H4 w (by rw [habs]; exact hw4) a ha
  refine ⟨⟨hw0, by linarith, fun u hu t => ⟨(hkey u hu t).1,
    (hkey u hu t).2.trans_le (min_le_left _ _)⟩, fun t => ?_, hder, ?_⟩,
    fun u hu t => (hkey u hu t).2.trans_le (min_le_right _ _)⟩
  · rw [(hper 0 w t).2]
    exact H3 w (by rw [habs]; exact hw3) _ (hfr t)
  · intro a ha
    have hm : StrictMonoOn (fun a => σ.ordinate a + w * σ.push 1 a) (Icc (-1 : ℝ) 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (σ.contDiff_ordinate.continuous.add (continuous_const.mul hp1)).continuousOn fun x hx => ?_
      rw [((σ.contDiff_ordinate.differentiable (by simp) x).hasDerivAt.fun_add
        (((σ.contDiff_push 1).differentiable (by simp) x).hasDerivAt.const_mul w)).deriv]
      exact hder x (interior_subset hx)
    have e1 := hm.monotoneOn ⟨le_rfl, by norm_num⟩ ha ha.1
    have e2 := hm.monotoneOn ha ⟨by norm_num, le_rfl⟩ ha.2
    constructor
    · nlinarith [mul_pos hw0 hlo]
    · nlinarith [mul_neg_of_pos_of_neg hw0 hhi]

end UprightOval

end Canon.StandardSurface

end
