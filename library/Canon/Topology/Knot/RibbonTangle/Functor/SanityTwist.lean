import Canon.Topology.Knot.RibbonTangle.Functor
import Canon.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Companions of the standard twist

Sanity file of the definitions `RibbonTangle.stdTwistPoint` and `RibbonTangle.IsStdTwist`
(`Canon.Topology.Knot.RibbonTangle.Functor`): companions of the definitions, not theorems of the
library.

* The value `1/2` of Mathlib's smooth step `Real.smoothTransition` at `1/2`, restated from
  `Canon.Lemmas.Analysis.SmoothTransition` under the name this file uses.
* (a) CONSTRUCTION: for every `Lab` and `a : Lab` a `RibbonTangle` `stdTwist a` with source and
  target `[(a, true)]` that passes `IsStdTwist`; every field of `RibbonTangle` is proved. It is
  one member `turnsTangle a n` (with `n = 1`) of a family of ribbon tangles turning `n` times, and
  `turnsTangle_isStdTwist_iff` says it is the only member of the family that passes the test.
  `map_twist_applies`: the field `map_twist` of `RibbonTangleFunctor` applies to it.
* (b) NON-INSTANCE: the straight strand `turnsTangle a 0` is a ribbon tangle that is not
  `IsStdTwist`; every standard twist takes the value `(-1/4, 0, 1/2)` at `(t, s) = (1/2, 1)`.
* SENSE: at `t = 1/2` the edge `s = 1` is at `x = -1/4` and its `y` decreases in `t` with
  derivative `-3π` (`stdTwistPoint_edge_y_hasDerivAt`), so seen from above (from large `z`) the
  band turns anticlockwise as the height grows.
* SIDE: the normal `∂p/∂t × ∂p/∂s` is horizontal-part `(-sin θ / 2, cos θ / 2)`, the band
  direction turned by a quarter turn anticlockwise; its `y` component is `1/2` near both levels
  and `-1/2` at `t = 1/2`; for `t ≤ 1/3` and `t ≥ 2/3` the full normal is `(0, 1/2, 0)`.
* (c) WRONG VERSIONS CAPTURED: (i) the piecewise linear clamp formula (angle
  `2π · max 0 (min 1 (3t - 1))`) is met by no ribbon tangle; (ii) the twist by zero turns: no
  standard twist passes the zero-turn test, while the straight strand passes it (so the zero-turn
  test is not vacuous either).

Original citation: Turaev, Quantum Invariants of Knots and 3-Manifolds.
See more: Brochier, Virtual tangles and fiber functors, arXiv:1602.03080, Definition 1.2; Theorem 1.3
(after Reshetikhin and Turaev, 1990); Selinger, A survey of graphical languages for monoidal
categories, arXiv:0908.3347; Bärenz and Barrett, Dichromatic state sum models for four-manifolds
from pivotal functors, arXiv:1601.03580.
-/

open Set Topology CategoryTheory MonoidalCategory Limits
open scoped unitInterval ContDiff

universe w w₁ w₂ w₃

noncomputable section

namespace RibbonTangle.TwistSanity

/-! ### The smooth step (the library's lemma, restated) -/

/-- `Real.smoothTransition (1/2) = 1/2`. -/
theorem smoothStep_half : Real.smoothTransition (1 / 2) = 1 / 2 :=
  Real.smoothTransition_half

/-! ### The family of bands turning `n` times -/

/-- The angle of the band turning `n` times at height `t`:
`2π n · Real.smoothTransition (3t - 1)`. -/
def turnsAngle (n : ℤ) (t : ℝ) : ℝ := 2 * Real.pi * n * Real.smoothTransition (3 * t - 1)

/-- The band turning `n` times about the vertical axis, on all of `ℝ × ℝ`:
`(t, s) ↦ (cos θ · w(s), sin θ · w(s), t)` with `θ = turnsAngle n t`, `w(s) = (s - 1/2)/2`. -/
def turnsMap (n : ℤ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos (turnsAngle n q.1) * ((q.2 - 1 / 2) / 2),
    Real.sin (turnsAngle n q.1) * ((q.2 - 1 / 2) / 2), q.1)

/-- With one turn the band is the standard twist. -/
theorem turnsMap_one (p : I × I) : turnsMap 1 ((p.1 : ℝ), (p.2 : ℝ)) = stdTwistPoint p := by
  simp [turnsMap, turnsAngle, stdTwistPoint]

/-- With zero turns the band is the straight strand `(t, s) ↦ (w(s), 0, t)`. -/
theorem turnsMap_zero (q : ℝ × ℝ) : turnsMap 0 q = ((q.2 - 1 / 2) / 2, 0, q.1) := by
  simp [turnsMap, turnsAngle]

theorem turnsAngle_of_le (n : ℤ) {t : ℝ} (ht : t ≤ 1 / 3) : turnsAngle n t = 0 := by
  simp [turnsAngle, Real.smoothTransition.zero_of_nonpos (by linarith : 3 * t - 1 ≤ 0)]

theorem turnsAngle_of_ge (n : ℤ) {t : ℝ} (ht : 2 / 3 ≤ t) :
    turnsAngle n t = (n : ℝ) * (2 * Real.pi) := by
  rw [turnsAngle, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3 * t - 1)]
  ring

/-- Below height `1/3` and above height `2/3` the band is the vertical strip over the standard
upward end at `x = 0`. -/
theorem turnsMap_of_end (n : ℤ) {t : ℝ} (s : ℝ) (ht : t ≤ 1 / 3 ∨ 2 / 3 ≤ t) :
    turnsMap n (t, s) = ((s - 1 / 2) / 2, 0, t) := by
  rcases ht with ht | ht
  · simp [turnsMap, turnsAngle_of_le n ht]
  · have hs : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
      have := Real.sin_int_mul_pi (2 * n)
      push_cast at this
      rw [← this]; ring_nf
    simp [turnsMap, turnsAngle_of_ge n ht, Real.cos_int_mul_two_pi, hs]

theorem contDiff_turnsAngle (n : ℤ) : ContDiff ℝ ∞ (turnsAngle n) :=
  contDiff_const.mul ((Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- The band turning `n` times is smooth on all of `ℝ × ℝ`. -/
theorem contDiff_turnsMap (n : ℤ) : ContDiff ℝ ∞ (turnsMap n) := by
  have hA := (contDiff_turnsAngle n).comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hW : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (q.2 - 1 / 2) / 2) :=
    (contDiff_snd.sub contDiff_const).div_const 2
  exact ((Real.contDiff_cos.comp hA).mul hW).prodMk
    (((Real.contDiff_sin.comp hA).mul hW).prodMk contDiff_fst)

/-- The derivative of the band turning `n` times is injective at every point of `ℝ × ℝ`: the
partial derivatives are `(·, ·, 1)` and `(cos θ / 2, sin θ / 2, 0)`. -/
theorem fderiv_turnsMap_injective (n : ℤ) (q : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (turnsMap n) q) := by
  have hd : Differentiable ℝ (turnsAngle n) :=
    (contDiff_turnsAngle n).differentiable (by simp)
  have hc := ((hd q.1).hasDerivAt.cos).comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  have hs := ((hd q.1).hasDerivAt.sin).comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  have hW : HasFDerivAt (fun p : ℝ × ℝ => (p.2 - 1 / 2) / 2)
      ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).sub_const (1 / 2 : ℝ)).const_smul
      (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  have h := (hc.mul hW).prodMk ((hs.mul hW).prodMk (hasFDerivAt_fst (𝕜 := ℝ) (p := q)))
  have h' : HasFDerivAt (turnsMap n) _ q := h
  rw [h'.fderiv]
  intro u v huv
  simp at huv
  obtain ⟨e1, e2, e3⟩ := huv
  rw [e3] at e1 e2
  have c := Real.sin_sq_add_cos_sq (turnsAngle n q.1)
  have e4 : u.2 = v.2 := by
    have : (u.2 - v.2) * (Real.sin (turnsAngle n q.1) ^ 2 + Real.cos (turnsAngle n q.1) ^ 2)
        = 0 := by
      linear_combination (2 * Real.cos (turnsAngle n q.1)) * e1 +
        (2 * Real.sin (turnsAngle n q.1)) * e2
    rw [c, mul_one] at this
    linarith
  exact Prod.ext e3 e4

/-! ### (a) Construction -/

/-- The parametrisation of the band turning `n` times, as a map of the parameter domain of a
ribbon tangle with one band and no annulus. -/
def turnsFun (n : ℤ) : C((Fin 1 × I × I) ⊕ (Fin 0 × Circle × I), ℝ × ℝ × ℝ) where
  toFun := Sum.elim (fun x => turnsMap n ((x.2.1 : ℝ), (x.2.2 : ℝ))) (fun x => x.1.elim0)
  continuous_toFun := by
    refine Continuous.sumElim ?_ ?_
    · exact (contDiff_turnsMap n).continuous.comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
    · exact (continuous_of_discreteTopology
        (f := fun j : Fin 0 => (j.elim0 : ℝ × ℝ × ℝ))).comp continuous_fst

@[local simp] theorem turnsFun_inl (n : ℤ) (b : Fin 1) (t s : I) :
    turnsFun n (.inl (b, t, s)) = turnsMap n ((t : ℝ), (s : ℝ)) := rfl

theorem turnsFun_injective (n : ℤ) : Function.Injective (turnsFun n) := by
  rintro (⟨b, t, s⟩ | ⟨j, _⟩) (⟨b', t', s'⟩ | ⟨j', _⟩) h
  · simp only [turnsFun_inl, turnsMap, Prod.mk.injEq] at h
    obtain ⟨e1, e2, e3⟩ := h
    have ht : t = t' := Subtype.ext e3
    subst ht
    have c := Real.sin_sq_add_cos_sq (turnsAngle n t)
    have : (s : ℝ) = s' := by
      have : ((s : ℝ) - s') * (Real.sin (turnsAngle n t) ^ 2 + Real.cos (turnsAngle n t) ^ 2)
          = 0 := by
        linear_combination (2 * Real.cos (turnsAngle n t)) * e1 +
          (2 * Real.sin (turnsAngle n t)) * e2
      rw [c, mul_one] at this
      linarith
    rw [Subsingleton.elim b b', Subtype.ext this]
  · exact j'.elim0
  · exact j.elim0
  · exact j.elim0

/-- The slots of a one-band tangle from slot `0` of the bottom level to slot `0` of the top
level: the end `t = 0` (`e = false`) is at the bottom, the end `t = 1` (`e = true`) at the top. -/
def oneSlot {Lab : Type*} (x y : List (Lab × Bool)) (hx : x.length = 1) (hy : y.length = 1) :
    Fin 1 × Bool ≃ Fin x.length ⊕ Fin y.length where
  toFun p := if p.2 then .inr ⟨0, by omega⟩ else .inl ⟨0, by omega⟩
  invFun q := match q with
    | .inl _ => (0, false)
    | .inr _ => (0, true)
  left_inv := by
    rintro ⟨b, e⟩
    cases e <;> simp [Subsingleton.elim b 0]
  right_inv := by
    rintro (k | k)
    · simp only [Bool.false_eq_true, if_false, Sum.inl.injEq]
      ext; simp; omega
    · simp only [if_true, Sum.inr.injEq]
      ext; simp; omega

/-- The ribbon tangle with one band, pointing upwards, coloured `a`, from slot `0` of the bottom
level to slot `0` of the top level, that turns `n` times about the vertical axis. -/
def turnsTangle {Lab : Type*} (a : Lab) (n : ℤ) : RibbonTangle Lab where
  source := [(a, true)]
  target := [(a, true)]
  bands := 1
  annuli := 0
  toFun := turnsFun n
  isEmbedding :=
    ((turnsFun n).continuous.isClosedEmbedding (turnsFun_injective n)).isEmbedding
  smooth_band := fun _ => ⟨turnsMap n, contDiff_turnsMap n, fun _ _ => rfl,
    fun _ _ => fderiv_turnsMap_injective n _⟩
  smooth_annulus := fun j => j.elim0
  label := fun _ => a
  slot := oneSlot _ _ rfl rfl
  slot_spec := by
    intro b e
    cases e
    · refine ⟨rfl, fun s => ?_⟩
      show turnsMap n (((0 : I) : ℝ), (s : ℝ)) = _
      rw [turnsMap_of_end n _ (Or.inl (by simp))]
      simp [ribbonEnd]
    · refine ⟨rfl, fun s => ?_⟩
      show turnsMap n (((1 : I) : ℝ), (s : ℝ)) = _
      rw [turnsMap_of_end n _ (Or.inr (by simp; norm_num))]
      simp [ribbonEnd]
  mem_Icc := by
    rintro (⟨b, t, s⟩ | ⟨j, _⟩)
    · exact t.2
    · exact j.elim0
  mem_Ioo := by
    rintro (⟨b, t, s⟩ | ⟨j, _⟩)
    · show (t : ℝ) ∈ Ioo 0 1 ∨ _
      rcases eq_or_ne t 0 with h0 | h0
      · exact Or.inr ⟨b, false, s, by simp [h0]⟩
      rcases eq_or_ne t 1 with h1 | h1
      · exact Or.inr ⟨b, true, s, by simp [h1]⟩
      left
      refine ⟨lt_of_le_of_ne t.2.1 ?_, lt_of_le_of_ne t.2.2 ?_⟩
      · exact fun h => h0 (Subtype.ext h.symm)
      · exact fun h => h1 (Subtype.ext h)
    · exact j.elim0
  straight := by
    refine ⟨1 / 3, by norm_num, ?_, ?_⟩
    · intro b e t s ht
      cases e
      · simp only [Bool.false_eq_true, if_false, sub_zero] at ht ⊢
        have h0 : (0 : ℝ) ≤ t := t.2.1
        rw [abs_of_nonneg h0] at ht ⊢
        show turnsMap n ((t : ℝ), (s : ℝ)) = _
        rw [turnsMap_of_end n _ (Or.inl ht.le)]
        simp [ribbonEnd]
      · simp only [if_true] at ht ⊢
        have h1 : (t : ℝ) ≤ 1 := t.2.2
        rw [abs_of_nonpos (by linarith)] at ht ⊢
        show turnsMap n ((t : ℝ), (s : ℝ)) = _
        rw [turnsMap_of_end n _ (Or.inr (by linarith))]
        simp [ribbonEnd]
    · rintro (⟨b, t, s⟩ | ⟨j, _⟩) h
      · change (t : ℝ) < 1 / 3 ∨ 1 - 1 / 3 < (t : ℝ) at h
        have h0 : (0 : ℝ) ≤ t := t.2.1
        have h1 : (t : ℝ) ≤ 1 := t.2.2
        rcases h with h | h
        · exact ⟨b, false, t, s, by simp [abs_of_nonneg h0]; linarith, rfl⟩
        · refine ⟨b, true, t, s, ?_, rfl⟩
          simp only [if_true]
          rw [abs_of_nonpos (by linarith)]
          linarith
      · exact j.elim0

@[local simp] theorem turnsTangle_source {Lab : Type*} (a : Lab) (n : ℤ) :
    (turnsTangle a n).source = [(a, true)] := rfl

@[local simp] theorem turnsTangle_target {Lab : Type*} (a : Lab) (n : ℤ) :
    (turnsTangle a n).target = [(a, true)] := rfl

/-- (a) The standard full twist of a ribbon coloured `a`, as a ribbon tangle. -/
def stdTwist {Lab : Type*} (a : Lab) : RibbonTangle Lab := turnsTangle a 1

theorem stdTwist_source {Lab : Type*} (a : Lab) : (stdTwist a).source = [(a, true)] := rfl

theorem stdTwist_target {Lab : Type*} (a : Lab) : (stdTwist a).target = [(a, true)] := rfl

theorem stdTwist_isStdTwist {Lab : Type*} (a : Lab) : (stdTwist a).IsStdTwist :=
  ⟨rfl, rfl, fun _ p => turnsMap_one p⟩

/-- (a) For every colour `a` there is a ribbon tangle with source and target `[(a, true)]` that
passes the test `IsStdTwist`. -/
theorem exists_isStdTwist {Lab : Type*} (a : Lab) :
    ∃ T : RibbonTangle Lab, T.source = [(a, true)] ∧ T.target = [(a, true)] ∧ T.IsStdTwist :=
  ⟨stdTwist a, rfl, rfl, stdTwist_isStdTwist a⟩

/-! ### (b) Non-instance: the straight strand -/

/-- The point `(t, s) = (1/2, 1)` of the parameter square. -/
def midTop : I × I := (⟨1 / 2, by constructor <;> norm_num⟩, 1)

/-- The standard twist at `(t, s) = (1/2, 1)`: there
`Real.smoothTransition (3t - 1) = Real.smoothTransition (1/2) = 1/2`, the
angle is `π`, and the point is `(-1/4, 0, 1/2)`. -/
theorem stdTwistPoint_midTop : stdTwistPoint midTop = (-1 / 4, 0, 1 / 2) := by
  have h : (3 : ℝ) * (1 / 2) - 1 = 1 / 2 := by norm_num
  simp only [stdTwistPoint, midTop, Set.Icc.coe_one, h, smoothStep_half]
  have : 2 * Real.pi * (1 / 2) = Real.pi := by ring
  rw [this, Real.cos_pi, Real.sin_pi]
  norm_num

/-- Every standard twist takes the value `(-1/4, 0, 1/2)` at `(t, s) = (1/2, 1)`. -/
theorem IsStdTwist.toFun_midTop {Lab : Type*} {T : RibbonTangle Lab} (hT : T.IsStdTwist)
    (b : Fin T.bands) : T.toFun (.inl (b, midTop)) = (-1 / 4, 0, 1 / 2) := by
  rw [hT.2.2 b midTop, stdTwistPoint_midTop]

/-- The straight strand `(t, s) ↦ (w(s), 0, t)` coloured `a`, as a ribbon tangle. -/
def straightStrand {Lab : Type*} (a : Lab) : RibbonTangle Lab := turnsTangle a 0

theorem straightStrand_apply {Lab : Type*} (a : Lab) (b : Fin (straightStrand a).bands)
    (t s : I) : (straightStrand a).toFun (.inl (b, t, s)) = (((s : ℝ) - 1 / 2) / 2, 0, (t : ℝ)) :=
  turnsMap_zero _

/-- (b) The straight strand, a ribbon tangle with the same ends as the standard twist, is not a
standard twist: at `(t, s) = (1/2, 1)` it is at `(1/4, 0, 1/2)`, the standard twist at
`(-1/4, 0, 1/2)`. -/
theorem straightStrand_not_isStdTwist {Lab : Type*} (a : Lab) :
    ¬ (straightStrand a).IsStdTwist := by
  intro h
  have h1 := IsStdTwist.toFun_midTop h ⟨0, Nat.one_pos⟩
  have h2 := straightStrand_apply a ⟨0, Nat.one_pos⟩ midTop.1 midTop.2
  rw [show ((midTop.1, midTop.2) : I × I) = midTop from rfl, h1] at h2
  simp only [midTop, Set.Icc.coe_one, Prod.mk.injEq] at h2
  norm_num at h2

/-! ### (c)(i) The clamp formula is met by no ribbon tangle -/

/-- The piecewise linear clamp `u ↦ max 0 (min 1 u)`, used only by the clamp formula below. -/
def stdClamp (u : ℝ) : ℝ := max 0 (min 1 u)

/-- The clamp formula of the twist: the formula of `stdTwistPoint` with the piecewise linear clamp
`stdClamp` in place of the smooth step; a wrong version, to be captured. -/
def clampTwistPoint (p : I × I) : ℝ × ℝ × ℝ :=
  (Real.cos (2 * Real.pi * stdClamp (3 * (p.1 : ℝ) - 1)) * (((p.2 : ℝ) - 1 / 2) / 2),
    Real.sin (2 * Real.pi * stdClamp (3 * (p.1 : ℝ) - 1)) * (((p.2 : ℝ) - 1 / 2) / 2), (p.1 : ℝ))

/-- The test `IsStdTwist` with the clamp formula. -/
def IsClampTwist {Lab : Type*} (T : RibbonTangle Lab) : Prop :=
  T.bands = 1 ∧ T.annuli = 0 ∧
    ∀ (b : Fin T.bands) (p : I × I), T.toFun (.inl (b, p)) = clampTwistPoint p

/-- (c)(i) No band of a ribbon tangle is parametrised by the clamp formula: its second coordinate
at `s = 1` has a corner at `t = 1/3` (left derivative `0`, right derivative `3π/2`), against the
smooth extension that `smooth_band` provides. -/
theorem not_clamp_band {Lab : Type*} (T : RibbonTangle Lab) (b : Fin T.bands) :
    ¬ ∀ p : I × I, T.toFun (.inl (b, p)) = clampTwistPoint p := by
  intro hT
  obtain ⟨g, hg, hgT, -⟩ := T.smooth_band b
  set h : ℝ → ℝ := fun x => (g (x, 1)).2.1 with hh
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hdiff : DifferentiableAt ℝ h (1 / 3) := by
    have : DifferentiableAt ℝ (fun x : ℝ => g (x, 1)) (1 / 3) :=
      (hgd _).comp _ (differentiableAt_id.prodMk (differentiableAt_const _))
    exact (differentiableAt_fst.comp _ (differentiableAt_snd.comp _ this))
  have hD := hdiff.hasDerivAt
  -- values of `h` on `[0, 2/3]`
  have hval : ∀ x : ℝ, (hx : x ∈ Icc (0 : ℝ) 1) →
      h x = Real.sin (2 * Real.pi * stdClamp (3 * x - 1)) * ((1 - 1 / 2) / 2) := by
    intro x hx
    have e : g (x, 1) = clampTwistPoint (⟨x, hx⟩, 1) := by rw [← hT]; exact hgT ⟨x, hx⟩ 1
    show (g (x, 1)).2.1 = _
    rw [e]
    rfl
  have hthird : (1 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- left: `h = 0` on `[0, 1/3]`
  have hL : HasDerivWithinAt h 0 (Icc 0 (1 / 3)) (1 / 3) := by
    refine (hasDerivWithinAt_const (1 / 3 : ℝ) (Icc 0 (1 / 3)) (0 : ℝ)).congr ?_ ?_
    · intro x hx
      rw [hval x ⟨hx.1, by linarith [hx.2]⟩]
      have : stdClamp (3 * x - 1) = 0 := by
        simp only [stdClamp]; rw [max_eq_left]; exact min_le_of_right_le (by linarith [hx.2])
      simp [this]
    · rw [hval _ hthird]
      have : stdClamp (3 * (1 / 3) - 1) = 0 := by norm_num [stdClamp]
      rw [this]
      simp
  -- right: `h = sin (2π(3x - 1)) / 4` on `[1/3, 2/3]`
  have hk : HasDerivAt (fun x : ℝ => Real.sin (2 * Real.pi * (3 * x - 1)) * ((1 - 1 / 2) / 2))
      (Real.cos (2 * Real.pi * (3 * (1 / 3) - 1)) * (2 * Real.pi * (3 * 1)) * ((1 - 1 / 2) / 2))
      (1 / 3) := by
    have := ((((hasDerivAt_id (1 / 3 : ℝ)).const_mul 3).sub_const 1).const_mul
      (2 * Real.pi)).sin.mul_const ((1 - 1 / 2 : ℝ) / 2)
    simpa using this
  have hR : HasDerivWithinAt h
      (Real.cos (2 * Real.pi * (3 * (1 / 3) - 1)) * (2 * Real.pi * (3 * 1)) * ((1 - 1 / 2) / 2))
      (Icc (1 / 3) (2 / 3)) (1 / 3) := by
    refine hk.hasDerivWithinAt.congr ?_ ?_
    · intro x hx
      rw [hval x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
      have : stdClamp (3 * x - 1) = 3 * x - 1 := by
        simp only [stdClamp]
        rw [min_eq_right (by linarith [hx.2]), max_eq_right (by linarith [hx.1])]
      rw [this]
    · rw [hval _ hthird]
      have : stdClamp (3 * (1 / 3) - 1) = 3 * (1 / 3) - 1 := by norm_num [stdClamp]
      rw [this]
  have e1 : deriv h (1 / 3) = 0 :=
    ((uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1 / 3)) _ ⟨by norm_num, le_rfl⟩).eq_deriv _
      hD.hasDerivWithinAt hL
  have e2 := ((uniqueDiffOn_Icc (by norm_num : (1 / 3 : ℝ) < 2 / 3)) _
    ⟨le_rfl, by norm_num⟩).eq_deriv _ hD.hasDerivWithinAt hR
  rw [e1] at e2
  have : (3 * (1 / 3 : ℝ) - 1) = 0 := by norm_num
  rw [this, mul_zero, Real.cos_zero] at e2
  have := Real.pi_pos
  nlinarith

/-- (c)(i) No ribbon tangle passes the clamp test. -/
theorem not_isClampTwist {Lab : Type*} (T : RibbonTangle Lab) : ¬ IsClampTwist T := by
  rintro ⟨hb, -, h⟩
  exact not_clamp_band T ⟨0, by omega⟩ (h _)

/-! ### (c)(ii) The twist by zero turns -/

/-- The formula of the twist with the angle `θ = 0` (zero turns). -/
def zeroTurnPoint (p : I × I) : ℝ × ℝ × ℝ :=
  (Real.cos 0 * (((p.2 : ℝ) - 1 / 2) / 2), Real.sin 0 * (((p.2 : ℝ) - 1 / 2) / 2), (p.1 : ℝ))

/-- The test of the twist by zero turns: the wrong version to be captured. -/
def IsZeroTurnTwist {Lab : Type*} (T : RibbonTangle Lab) : Prop :=
  T.bands = 1 ∧ T.annuli = 0 ∧
    ∀ (b : Fin T.bands) (p : I × I), T.toFun (.inl (b, p)) = zeroTurnPoint p

/-- (c)(ii) A ribbon tangle that passes the test `IsStdTwist` does not pass the zero-turn
test. -/
theorem IsStdTwist.not_isZeroTurnTwist {Lab : Type*} {T : RibbonTangle Lab}
    (hT : T.IsStdTwist) : ¬ IsZeroTurnTwist T := by
  rintro ⟨hb, -, h⟩
  have h1 := IsStdTwist.toFun_midTop hT ⟨0, by omega⟩
  rw [h] at h1
  simp only [zeroTurnPoint, midTop, Set.Icc.coe_one, Real.cos_zero, Real.sin_zero,
    Prod.mk.injEq] at h1
  norm_num at h1

/-- The zero-turn test is not vacuous: the straight strand passes it. -/
theorem straightStrand_isZeroTurnTwist {Lab : Type*} (a : Lab) :
    IsZeroTurnTwist (straightStrand a) :=
  ⟨rfl, rfl, fun b p => by
    rw [show p = (p.1, p.2) from rfl, straightStrand_apply]
    simp [zeroTurnPoint]⟩

/-- The standard twist fails the zero-turn test. -/
theorem stdTwist_not_isZeroTurnTwist {Lab : Type*} (a : Lab) :
    ¬ IsZeroTurnTwist (stdTwist a) :=
  IsStdTwist.not_isZeroTurnTwist (stdTwist_isStdTwist a)

/-! ### The number of turns and the sense of the twist -/

theorem turnsAngle_half (n : ℤ) : turnsAngle n (1 / 2) = n * Real.pi := by
  rw [turnsAngle, show (3 : ℝ) * (1 / 2) - 1 = 1 / 2 by norm_num, Real.smoothTransition_half]
  ring

/-- The angle of the band turning `n` times has derivative `12πn` at `t = 1/2`. -/
theorem hasDerivAt_turnsAngle_half (n : ℤ) :
    HasDerivAt (turnsAngle n) (12 * Real.pi * n) (1 / 2) := by
  have h1 : HasDerivAt (fun t : ℝ => 3 * t - 1) 3 (1 / 2) := by
    simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 3).sub_const 1
  have h2 : HasDerivAt Real.smoothTransition 2 (3 * (1 / 2) - 1) := by
    rw [show (3 : ℝ) * (1 / 2) - 1 = 1 / 2 by norm_num]
    exact Real.smoothTransition_hasDerivAt_half
  have h3 := (h2.comp (1 / 2 : ℝ) h1).const_mul (2 * Real.pi * n)
  have e : turnsAngle n =
      fun t => 2 * Real.pi * n * (Real.smoothTransition ∘ fun t => 3 * t - 1) t :=
    rfl
  rw [e]
  exact h3.congr_deriv (by ring)

/-- The `y` coordinate of the edge `s = 1` of the band turning `n` times has derivative
`3πn cos(nπ)` in `t` at `t = 1/2`. -/
theorem hasDerivAt_turnsMap_edge_y (n : ℤ) :
    HasDerivAt (fun t : ℝ => (turnsMap n (t, 1)).2.1)
      (3 * Real.pi * n * Real.cos (n * Real.pi)) (1 / 2) := by
  have h := ((hasDerivAt_turnsAngle_half n).sin).mul_const (((1 : ℝ) - 1 / 2) / 2)
  rw [turnsAngle_half] at h
  exact h.congr_deriv (by ring)

/-- A formula `F` on the parameter square that is the restriction of a map `G` of the plane agrees
with `G` near `t = 1/2` along every line `s = const`, once `t` is clamped to `[0, 1]`. -/
theorem eventuallyEq_projIcc {F : I × I → ℝ × ℝ × ℝ} {G : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hFG : ∀ p : I × I, F p = G ((p.1 : ℝ), (p.2 : ℝ))) (s : I) (c : ℝ × ℝ × ℝ → ℝ) :
    (fun t : ℝ => c (F (projIcc 0 1 zero_le_one t, s))) =ᶠ[𝓝 (1 / 2)]
      fun t => c (G (t, (s : ℝ))) := by
  filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
    with t ht
  rw [hFG, Set.projIcc_of_mem _ ht]

/-- SENSE OF THE TWIST. At `t = 1/2` the edge `s = 1` of the standard twist is at `x = -1/4`
(`stdTwistPoint_midTop`), and its `y` coordinate is strictly decreasing in `t` there, with
derivative `-3π`. So the edge passes the negative `x` axis from `y > 0` to `y < 0`: seen from
above (from large `z`), the band turns anticlockwise as the height grows. The formula is read
on `[0, 1]` (the parameter is clamped by `projIcc`). -/
theorem stdTwistPoint_edge_y_hasDerivAt :
    HasDerivAt (fun t : ℝ => (stdTwistPoint (projIcc 0 1 zero_le_one t, 1)).2.1)
      (-(3 * Real.pi)) (1 / 2) := by
  have h := hasDerivAt_turnsMap_edge_y 1
  simp only [Int.cast_one, one_mul, Real.cos_pi, mul_neg, mul_one] at h
  refine h.congr_of_eventuallyEq ?_
  have := eventuallyEq_projIcc (F := stdTwistPoint) (G := turnsMap 1)
    (fun p => (turnsMap_one p).symm) 1 (fun x => x.2.1)
  simpa using this

/-- NUMBER OF TURNS AND SENSE. Among the ribbon tangles `turnsTangle a n`, which turn `n` times
about the vertical axis (`n < 0`: in the other sense) and all have the ends of the standard
twist, exactly the one with `n = 1` passes the test `IsStdTwist`. The proof reads the value of
the edge `s = 1` at `t = 1/2` (forcing `cos (nπ) = -1`) and its slope there (`3πn cos (nπ)`
against `-3π`). -/
theorem turnsTangle_isStdTwist_iff {Lab : Type*} (a : Lab) (n : ℤ) :
    (turnsTangle a n).IsStdTwist ↔ n = 1 := by
  constructor
  · rintro ⟨-, -, h⟩
    have hp : ∀ p : I × I, turnsMap n ((p.1 : ℝ), (p.2 : ℝ)) = turnsMap 1 ((p.1 : ℝ), (p.2 : ℝ)) :=
      fun p => (h ⟨0, Nat.one_pos⟩ p).trans (turnsMap_one p).symm
    have hx := congrArg Prod.fst (hp midTop)
    simp only [turnsMap, midTop, Set.Icc.coe_one, turnsAngle_half, Int.cast_one, one_mul,
      Real.cos_pi] at hx
    have hc : Real.cos (n * Real.pi) = -1 := by linarith
    have heq : (fun t : ℝ => (turnsMap n (t, 1)).2.1) =ᶠ[𝓝 (1 / 2)]
        fun t => (turnsMap 1 (t, 1)).2.1 := by
      filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
      have := congrArg (fun x => x.2.1) (hp (⟨t, ht⟩, 1))
      simpa using this
    have hd := (hasDerivAt_turnsMap_edge_y n).unique
      ((hasDerivAt_turnsMap_edge_y 1).congr_of_eventuallyEq heq)
    rw [hc] at hd
    simp only [Int.cast_one, one_mul, Real.cos_pi] at hd
    have hpi := Real.pi_pos
    have : (n : ℝ) = 1 := by nlinarith
    exact_mod_cast this
  · rintro rfl
    exact stdTwist_isStdTwist a

/-- In particular the twist turning once in the other sense, which has the same value as the
standard twist at `(t, s) = (1/2, 1)`, does not pass the test. -/
theorem turnsTangle_neg_one_not_isStdTwist {Lab : Type*} (a : Lab) :
    ¬ (turnsTangle a (-1)).IsStdTwist := by
  rw [turnsTangle_isStdTwist_iff]; decide

/-- In particular the twist turning three times, which has the same value as the standard twist
at `(t, s) = (1/2, 1)`, does not pass the test. -/
theorem turnsTangle_three_not_isStdTwist {Lab : Type*} (a : Lab) :
    ¬ (turnsTangle a 3).IsStdTwist := by
  rw [turnsTangle_isStdTwist_iff]; decide

/-- The core of the standard twist is the vertical segment over slot `0`: the core `s = 1/2`
is at `(0, 0, t)`; the band turns about it and the core itself does not move. -/
theorem stdTwistPoint_core_vertical (t : I) :
    stdTwistPoint (t, ⟨1 / 2, by norm_num, by norm_num⟩) = (0, 0, (t : ℝ)) := by
  simp [stdTwistPoint]

/-! ### The preferred side -/

/-- The derivative of the band turning `n` times, as an explicit linear map. -/
theorem hasFDerivAt_turnsMap (n : ℤ) (q : ℝ × ℝ) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ, HasFDerivAt (turnsMap n) L q ∧
      (L (1, 0)).2.2 = 1 ∧
      L (0, 1) = (Real.cos (turnsAngle n q.1) / 2, Real.sin (turnsAngle n q.1) / 2, 0) := by
  have hd : Differentiable ℝ (turnsAngle n) :=
    (contDiff_turnsAngle n).differentiable (by simp)
  have hc := ((hd q.1).hasDerivAt.cos).comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  have hs := ((hd q.1).hasDerivAt.sin).comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  have hW : HasFDerivAt (fun p : ℝ × ℝ => (p.2 - 1 / 2) / 2)
      ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).sub_const (1 / 2 : ℝ)).const_smul
      (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  have h := (hc.mul hW).prodMk ((hs.mul hW).prodMk (hasFDerivAt_fst (𝕜 := ℝ) (p := q)))
  refine ⟨_, h, ?_, ?_⟩
  · simp
  · simp
    constructor <;> ring

/-- SIDE. At every point `q` of the plane, the horizontal part of the normal
`∂p/∂t × ∂p/∂s` of the band turning `n` times is `(-sin θ / 2, cos θ / 2)`, `θ = turnsAngle n t`:
the band direction `(cos θ / 2, sin θ / 2)` turned by a quarter turn anticlockwise seen from
above. So the preferred side turns with the band. -/
theorem turnsMap_normal (n : ℤ) (q : ℝ × ℝ) :
    let a := fderiv ℝ (turnsMap n) q (1, 0)
    let b := fderiv ℝ (turnsMap n) q (0, 1)
    a.2.1 * b.2.2 - a.2.2 * b.2.1 = -(Real.sin (turnsAngle n q.1) / 2) ∧
      a.2.2 * b.1 - a.1 * b.2.2 = Real.cos (turnsAngle n q.1) / 2 := by
  obtain ⟨L, hL, h1, h2⟩ := hasFDerivAt_turnsMap n q
  simp only [hL.fderiv, h1, h2]
  constructor <;> ring

/-- SIDE, `y` component, for the standard twist: the `y` component of `∂p/∂t × ∂p/∂s` is
`cos θ / 2`; it is `1/2 > 0` for `t ≤ 1/3` and for `t ≥ 2/3` (the preferred side faces the front
`y > 0` near both levels), and `-1/2` at `t = 1/2`, where the band has turned by half a turn.
So it is NOT positive at every point of the twist. -/
theorem stdTwist_normal_y :
    (∀ t s : ℝ, (t ≤ 1 / 3 ∨ 2 / 3 ≤ t) →
      (fderiv ℝ (turnsMap 1) (t, s) (1, 0)).2.2 * (fderiv ℝ (turnsMap 1) (t, s) (0, 1)).1 -
        (fderiv ℝ (turnsMap 1) (t, s) (1, 0)).1 * (fderiv ℝ (turnsMap 1) (t, s) (0, 1)).2.2
          = 1 / 2) ∧
    ∀ s : ℝ,
      (fderiv ℝ (turnsMap 1) (1 / 2, s) (1, 0)).2.2 * (fderiv ℝ (turnsMap 1) (1 / 2, s) (0, 1)).1 -
        (fderiv ℝ (turnsMap 1) (1 / 2, s) (1, 0)).1 * (fderiv ℝ (turnsMap 1) (1 / 2, s) (0, 1)).2.2
          = -(1 / 2) := by
  refine ⟨fun t s ht => ?_, fun s => ?_⟩
  · have := (turnsMap_normal 1 (t, s)).2
    simp only at this
    rw [this]
    rcases ht with ht | ht
    · rw [turnsAngle_of_le 1 ht, Real.cos_zero]
    · rw [turnsAngle_of_ge 1 ht]; simp
  · have := (turnsMap_normal 1 (1 / 2, s)).2
    simp only at this
    rw [this, turnsAngle_half]; simp; norm_num

/-- Near both levels the angle of the standard twist does not move: for `t ≤ 1/3` and for
`t ≥ 2/3` the angle `turnsAngle 1` has derivative `0` (the smooth step is at its minimum `0` or
at its maximum `1` there). -/
theorem turnsAngle_one_hasDerivAt_of_end {t : ℝ} (ht : t ≤ 1 / 3 ∨ 2 / 3 ≤ t) :
    HasDerivAt (turnsAngle 1) 0 t := by
  have hd : DifferentiableAt ℝ Real.smoothTransition (3 * t - 1) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _
  have hst : HasDerivAt Real.smoothTransition 0 (3 * t - 1) := by
    rcases ht with ht | ht
    · have hmin : IsLocalMin Real.smoothTransition (3 * t - 1) :=
        Filter.Eventually.of_forall fun y => by
          show Real.smoothTransition (3 * t - 1) ≤ Real.smoothTransition y
          rw [Real.smoothTransition.zero_of_nonpos (show 3 * t - 1 ≤ 0 by linarith)]
          exact Real.smoothTransition.nonneg y
      rw [← hmin.deriv_eq_zero]
      exact hd.hasDerivAt
    · have hmax : IsLocalMax Real.smoothTransition (3 * t - 1) :=
        Filter.Eventually.of_forall fun y => by
          show Real.smoothTransition y ≤ Real.smoothTransition (3 * t - 1)
          rw [Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * t - 1 by linarith)]
          exact Real.smoothTransition.le_one y
      rw [← hmax.deriv_eq_zero]
      exact hd.hasDerivAt
  have h1 : HasDerivAt (fun t : ℝ => 3 * t - 1) 3 t := by
    simpa using ((hasDerivAt_id t).const_mul 3).sub_const 1
  have h3 := (hst.comp t h1).const_mul (2 * Real.pi * ((1 : ℤ) : ℝ))
  have e : turnsAngle 1 =
      fun t => 2 * Real.pi * ((1 : ℤ) : ℝ) * (Real.smoothTransition ∘ fun t => 3 * t - 1) t :=
    rfl
  rw [e]
  exact h3.congr_deriv (by ring)

/-- SIDE, the full normal at the ends of the standard twist: for `t ≤ 1/3` and for `t ≥ 2/3`,
`∂p/∂t × ∂p/∂s = (0, 1/2, 0)` (with `∂p/∂t = (0, 0, 1)` and `∂p/∂s = (1/2, 0, 0)` there). -/
theorem stdTwist_normal_ends (t s : ℝ) (ht : t ≤ 1 / 3 ∨ 2 / 3 ≤ t) :
    ((fderiv ℝ (turnsMap 1) (t, s) (1, 0)).2.1 * (fderiv ℝ (turnsMap 1) (t, s) (0, 1)).2.2 -
        (fderiv ℝ (turnsMap 1) (t, s) (1, 0)).2.2 * (fderiv ℝ (turnsMap 1) (t, s) (0, 1)).2.1,
      (fderiv ℝ (turnsMap 1) (t, s) (1, 0)).2.2 * (fderiv ℝ (turnsMap 1) (t, s) (0, 1)).1 -
        (fderiv ℝ (turnsMap 1) (t, s) (1, 0)).1 * (fderiv ℝ (turnsMap 1) (t, s) (0, 1)).2.2,
      (fderiv ℝ (turnsMap 1) (t, s) (1, 0)).1 * (fderiv ℝ (turnsMap 1) (t, s) (0, 1)).2.1 -
        (fderiv ℝ (turnsMap 1) (t, s) (1, 0)).2.1 * (fderiv ℝ (turnsMap 1) (t, s) (0, 1)).1) =
      ((0 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) := by
  have hθ' := turnsAngle_one_hasDerivAt_of_end ht
  have hline : HasDerivAt (fun τ : ℝ => turnsMap 1 (τ, s)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) t := by
    have hc := hθ'.cos.mul_const ((s - 1 / 2) / 2)
    have hs := hθ'.sin.mul_const ((s - 1 / 2) / 2)
    exact HasDerivAt.congr_deriv (HasDerivAt.prodMk hc (HasDerivAt.prodMk hs (hasDerivAt_id t)))
      (by simp)
  have hdiff : DifferentiableAt ℝ (turnsMap 1) (t, s) :=
    ((contDiff_turnsMap 1).differentiable (by simp)) _
  have hl : HasDerivAt (fun τ : ℝ => (τ, s)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt t hl
  have ha : fderiv ℝ (turnsMap 1) (t, s) (1, 0) = ((0 : ℝ), (0 : ℝ), (1 : ℝ)) :=
    hcomp.unique hline
  obtain ⟨L, hL, -, h2⟩ := hasFDerivAt_turnsMap 1 (t, s)
  have hb : fderiv ℝ (turnsMap 1) (t, s) (0, 1) =
      (Real.cos (turnsAngle 1 t) / 2, Real.sin (turnsAngle 1 t) / 2, 0) := by
    rw [hL.fderiv]; exact h2
  have hcs : Real.cos (turnsAngle 1 t) = 1 ∧ Real.sin (turnsAngle 1 t) = 0 := by
    rcases ht with ht | ht
    · rw [turnsAngle_of_le 1 ht]; simp
    · rw [turnsAngle_of_ge 1 ht]; simp
  rw [ha, hb, hcs.1, hcs.2]
  norm_num

/-! ### The field `map_twist` applies -/

/-- The constructed standard twist carries exactly the ends that the field `map_twist` of
`RibbonTangleFunctor` names: the field applies to it with `hx` and `hy` closed by `rfl`. -/
theorem map_twist_applies {D : Type w} [Category.{w₂} D] [MonoidalCategory D]
    [RightRigidCategory D] [BraidedCategory D] [RibbonCategory D] [Preadditive D]
    [HasBinaryBiproducts D] {C : Type w₁} [Category.{w₃} C] [MonoidalCategory C]
    {Tang : RibbonTangleCategory D C} (F : RibbonTangleFunctor Tang) (a : D) :
    F.toFunctor.map (Tang.toHom (stdTwist a)) =
      eqToHom (congrArg (F.toFunctor.obj ∘ Tang.obj) (stdTwist_source a)) ≫
        (F.toTangleFunctor.objIso [(a, true)]).hom ≫ (BalancedCategory.twist aᘁ).hom ▷ 𝟙_ D ≫
        (F.toTangleFunctor.objIso [(a, true)]).inv ≫
        eqToHom (congrArg (F.toFunctor.obj ∘ Tang.obj) (stdTwist_target a).symm) :=
  F.map_twist _ a rfl rfl (stdTwist_isStdTwist a)

end RibbonTangle.TwistSanity
