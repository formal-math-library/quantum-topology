import Canon.Topology.Knot.RibbonTangle.Functor
import Canon.Topology.Knot.RibbonTangle.Functor.SanityTwist
import Canon.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Companions of the standard crossing

Sanity file for `RibbonTangle.stdCrossHeight`, `RibbonTangle.stdCrossAngle`,
`RibbonTangle.stdCrossPoint` and `RibbonTangle.IsStdCrossing` in
`Canon.Topology.Knot.RibbonTangle.Functor` (definitions and companions only; no theorem of
the library is stated or proved here).

* The value `1/2` of Mathlib's smooth step `Real.smoothTransition` at `1/2`, restated from
  `Canon.Lemmas.Analysis.SmoothTransition` under the name this file uses.
* (a) CONSTRUCTION: `crossingTangle a b ε d₀ d₁`, a ribbon tangle with source
  `[(a, d₀), (b, d₁)]`, target `[(b, d₁), (a, d₀)]` that passes `IsStdCrossing ε d₀ d₁`, for
  every colour type, every two colours and each of the eight choices of `ε d₀ d₁`; the field
  `map_crossing` applies to it.
* (b) NON-INSTANCE: a crossing of sign `ε` is not one of sign `!ε`.
* SENSE: for `ε = true`, at height `1/2` the core of strand `1` has `y = 1/2` and its `x`
  decreases in the height with derivative `-3π`; for `ε = false` it has `y = -1/2` (the mirror
  picture). `crossing_twist_same_sense`: seen from above, the pair of strands of the crossing of
  sign `true` and the band of the standard twist both turn anticlockwise as the height grows.
* SIDE: at every point of each strand the `y` component of `∂p/∂t × ∂p/∂s` is `1/2`.
* (c) WRONG VERSIONS CAPTURED: (i) the piecewise linear clamp formula is met by no ribbon tangle
  (corner at height `1/3`); (ii) the flat crossing (angle identically `0`) is met by an actual
  ribbon tangle `flatTangle` (`exists_isFlatCrossing`, its strands keep their slots), and by no
  ribbon tangle that passes `IsStdCrossing`.

Original citation: Turaev, Quantum Invariants of Knots and 3-Manifolds.
See more: Brochier, Virtual tangles and fiber functors, arXiv:1602.03080, Definition 1.2; Theorem 1.3
(after Reshetikhin and Turaev, 1990).
-/

open Set Topology CategoryTheory MonoidalCategory Limits

noncomputable section

universe w w₁ w₂ w₃

namespace RibbonTangle.CrossingSanity

/-! ## The smooth step (the library's lemma, restated) -/

/-- The smooth step takes the value `1/2` at `1/2`. -/
theorem smoothTransition_half : Real.smoothTransition (1 / 2) = 1 / 2 :=
  Real.smoothTransition_half

/-! ## The angle and the height -/

theorem stdCrossAngle_of_le {z : ℝ} (hz : z ≤ 1 / 3) : stdCrossAngle z = 0 := by
  simp only [stdCrossAngle]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem stdCrossAngle_of_ge {z : ℝ} (hz : 2 / 3 ≤ z) : stdCrossAngle z = Real.pi := by
  simp only [stdCrossAngle]
  rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem stdCrossAngle_half : stdCrossAngle (1 / 2) = Real.pi / 2 := by
  simp only [stdCrossAngle]
  rw [show (3 : ℝ) * (1 / 2) - 1 = 1 / 2 by norm_num, smoothTransition_half]
  ring

theorem contDiff_stdCrossAngle : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) stdCrossAngle := by
  unfold stdCrossAngle
  exact contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- `+1` for a strand directed upwards, `-1` for one directed downwards. -/
def dirSign (d : Bool) : ℝ := if d then 1 else -1

theorem dirSign_sq (d : Bool) : dirSign d ^ 2 = 1 := by cases d <;> norm_num [dirSign]

theorem stdCrossHeight_eq (d : Bool) (t : ℝ) :
    stdCrossHeight d t = (if d then 0 else 1) + dirSign d * t := by
  cases d <;> simp [stdCrossHeight, dirSign]; ring

theorem hasDerivAt_stdCrossHeight (d : Bool) (t : ℝ) :
    HasDerivAt (stdCrossHeight d) (dirSign d) t := by
  have : stdCrossHeight d = fun t => (if d then 0 else 1) + dirSign d * t :=
    funext (stdCrossHeight_eq d)
  rw [this]
  simpa using ((hasDerivAt_id t).const_mul (dirSign d)).const_add (if d then (0 : ℝ) else 1)

theorem contDiff_stdCrossHeight (d : Bool) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (stdCrossHeight d) := by
  have : stdCrossHeight d = fun t => (if d then 0 else 1) + dirSign d * t :=
    funext (stdCrossHeight_eq d)
  rw [this]
  exact contDiff_const.add (contDiff_const.mul contDiff_id)

theorem stdCrossHeight_mem (d : Bool) (t : unitInterval) :
    stdCrossHeight d t ∈ Icc (0 : ℝ) 1 := by
  have := t.2
  cases d <;> simp only [stdCrossHeight, Bool.false_eq_true, if_false, if_true] at this ⊢ <;>
    constructor <;> linarith [this.1, this.2]


/-! ## The strands as maps of the plane -/

/-- The formula of `stdCrossPoint` on all of `ℝ²`: the smooth extension of a strand. -/
def crossReal (ε : Bool) (i : Fin 2) (d : Bool) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((1 / 2 + (if i = 0 then -1 else 1) * Real.cos (stdCrossAngle (stdCrossHeight d q.1)) / 2) +
      (if d then 1 else -1) * (q.2 - 1 / 2) / 2,
    (if decide (i = 0) = ε then -1 else 1) * Real.sin (stdCrossAngle (stdCrossHeight d q.1)) / 2,
    stdCrossHeight d q.1)

theorem stdCrossPoint_eq_crossReal (ε : Bool) (i : Fin 2) (d : Bool)
    (p : unitInterval × unitInterval) :
    stdCrossPoint ε i d p = crossReal ε i d ((p.1 : ℝ), (p.2 : ℝ)) := rfl

/-- The horizontal and the front coordinates of the core of strand `i` at core parameter `t`. -/
def coreX (i : Fin 2) (d : Bool) (t : ℝ) : ℝ :=
  1 / 2 + (if i = 0 then -1 else 1) * Real.cos (stdCrossAngle (stdCrossHeight d t)) / 2

/-- The front coordinate `y` of the core of strand `i` of the crossing of sign `ε` at core
parameter `t`: `∓ sin φ / 2` with `φ` the angle at the height of the point (`-` when
`decide (i = 0) = ε`). -/
def coreY (ε : Bool) (i : Fin 2) (d : Bool) (t : ℝ) : ℝ :=
  (if decide (i = 0) = ε then -1 else 1) * Real.sin (stdCrossAngle (stdCrossHeight d t)) / 2

theorem crossReal_eq (ε : Bool) (i : Fin 2) (d : Bool) :
    crossReal ε i d = fun q => (coreX i d q.1 + dirSign d / 2 * (q.2 - 1 / 2), coreY ε i d q.1,
      stdCrossHeight d q.1) := by
  funext q
  simp only [crossReal, coreX, coreY, dirSign, Prod.mk.injEq, and_true]
  ring

theorem contDiff_angleHeight (d : Bool) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => stdCrossAngle (stdCrossHeight d t)) :=
  contDiff_stdCrossAngle.comp (contDiff_stdCrossHeight d)

theorem contDiff_coreX (i : Fin 2) (d : Bool) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (coreX i d) := by
  unfold coreX
  exact contDiff_const.add
    ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_angleHeight d))).div_const _)

theorem contDiff_coreY (ε : Bool) (i : Fin 2) (d : Bool) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (coreY ε i d) := by
  unfold coreY
  exact (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_angleHeight d))).div_const _

theorem contDiff_crossReal (ε : Bool) (i : Fin 2) (d : Bool) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (crossReal ε i d) := by
  rw [crossReal_eq]
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)
  · exact ((contDiff_coreX i d).comp contDiff_fst).add
      (contDiff_const.mul (contDiff_snd.sub contDiff_const))
  · exact (contDiff_coreY ε i d).comp contDiff_fst
  · exact (contDiff_stdCrossHeight d).comp contDiff_fst

/-- The derivative of a strand: `∂/∂t = (·, ·, ±1)` and `∂/∂s = (±1/2, 0, 0)`. -/
theorem hasFDerivAt_crossReal (ε : Bool) (i : Fin 2) (d : Bool) (q : ℝ × ℝ) :
    HasFDerivAt (crossReal ε i d)
      ((deriv (coreX i d) q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (dirSign d / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((deriv (coreY ε i d) q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (dirSign d • ContinuousLinearMap.fst ℝ ℝ ℝ))) q := by
  rw [crossReal_eq]
  have hX : HasDerivAt (coreX i d) (deriv (coreX i d) q.1) q.1 :=
    ((contDiff_coreX i d).differentiable (by simp)).differentiableAt.hasDerivAt
  have hY : HasDerivAt (coreY ε i d) (deriv (coreY ε i d) q.1) q.1 :=
    ((contDiff_coreY ε i d).differentiable (by simp)).differentiableAt.hasDerivAt
  have hfst : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun q : ℝ × ℝ => dirSign d / 2 * (q.2 - 1 / 2))
      ((dirSign d / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    have h0 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
      hasFDerivAt_snd
    exact (h0.sub_const (1 / 2 : ℝ)).const_mul (dirSign d / 2)
  refine HasFDerivAt.prodMk ?_ (HasFDerivAt.prodMk ?_ ?_)
  · exact (hX.comp_hasFDerivAt q hfst).add hsnd
  · exact hY.comp_hasFDerivAt q hfst
  · exact (hasDerivAt_stdCrossHeight d q.1).comp_hasFDerivAt q hfst

theorem injective_fderiv_crossReal (ε : Bool) (i : Fin 2) (d : Bool) (q : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (crossReal ε i d) q) := by
  rw [(hasFDerivAt_crossReal ε i d q).fderiv]
  rw [injective_iff_map_eq_zero]
  rintro ⟨u, v⟩ h
  simp only [ContinuousLinearMap.prod_apply, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.mk_eq_zero] at h
  obtain ⟨h1, -, h3⟩ := h
  have hs := dirSign_sq d
  have hu : u = 0 := by
    have : dirSign d * (dirSign d * u) = 0 := by rw [h3, mul_zero]
    nlinarith
  subst hu
  have hv : v = 0 := by
    have h1' : dirSign d / 2 * v = 0 := by simpa using h1
    have : dirSign d * (dirSign d / 2 * v) = 0 := by rw [h1', mul_zero]
    nlinarith
  simp [hv]


/-! ## Near the levels: the vertical strips over the standard ends -/

theorem stdCrossPoint_low (ε : Bool) (i : Fin 2) (d : Bool) (p : unitInterval × unitInterval)
    (hz : stdCrossHeight d p.1 ≤ 1 / 3) :
    stdCrossPoint ε i d p =
      (((i : ℕ) : ℝ) + (if d then 1 else -1) * ((p.2 : ℝ) - 1 / 2) / 2, 0,
        stdCrossHeight d p.1) := by
  rw [stdCrossPoint, stdCrossAngle_of_le hz, Real.cos_zero, Real.sin_zero]
  fin_cases i <;> simp <;> norm_num

theorem stdCrossPoint_high (ε : Bool) (i : Fin 2) (d : Bool) (p : unitInterval × unitInterval)
    (hz : 2 / 3 ≤ stdCrossHeight d p.1) :
    stdCrossPoint ε i d p =
      (((i.rev : ℕ) : ℝ) + (if d then 1 else -1) * ((p.2 : ℝ) - 1 / 2) / 2, 0,
        stdCrossHeight d p.1) := by
  rw [stdCrossPoint, stdCrossAngle_of_ge hz, Real.cos_pi, Real.sin_pi]
  fin_cases i <;> simp <;> norm_num

/-- Near its bottom end (the end `e = !d`) a strand is the vertical strip over its bottom slot `i`,
at height `|t - e|`, as the field `straight` of `RibbonTangle` asks. -/
theorem stdCrossPoint_bottom (ε : Bool) (i : Fin 2) (d e : Bool) (he : e = !d)
    (t s : unitInterval) (ht : |(t : ℝ) - (if e then 1 else 0)| < 1 / 3) :
    stdCrossPoint ε i d (t, s) = ribbonEnd i (!e) |(t : ℝ) - (if e then 1 else 0)| s := by
  have h0 := t.2.1
  have h1 := t.2.2
  subst he
  cases d
  · simp only [Bool.not_false, if_true] at ht ⊢
    rw [abs_of_nonpos (by linarith)] at ht ⊢
    rw [stdCrossPoint_low _ _ _ _ (by simp [stdCrossHeight]; linarith)]
    simp [ribbonEnd, stdCrossHeight]
  · simp only [Bool.not_true, Bool.false_eq_true, if_false, sub_zero] at ht ⊢
    rw [abs_of_nonneg h0] at ht ⊢
    rw [stdCrossPoint_low _ _ _ _ (by simp [stdCrossHeight]; linarith)]
    simp [ribbonEnd, stdCrossHeight]

/-- Near its top end (the end `e = d`) a strand is the vertical strip over its top slot `1 - i`, at
height `1 - |t - e|`, as the field `straight` of `RibbonTangle` asks. -/
theorem stdCrossPoint_top (ε : Bool) (i : Fin 2) (d e : Bool) (he : e = d)
    (t s : unitInterval) (ht : |(t : ℝ) - (if e then 1 else 0)| < 1 / 3) :
    stdCrossPoint ε i d (t, s) = ribbonEnd i.rev e (1 - |(t : ℝ) - (if e then 1 else 0)|) s := by
  have h0 := t.2.1
  have h1 := t.2.2
  subst he
  cases e
  · simp only [Bool.false_eq_true, if_false, sub_zero] at ht ⊢
    rw [abs_of_nonneg h0] at ht ⊢
    rw [stdCrossPoint_high _ _ _ _ (by simp [stdCrossHeight]; linarith)]
    simp [ribbonEnd, stdCrossHeight]
  · simp only [if_true] at ht ⊢
    rw [abs_of_nonpos (by linarith)] at ht ⊢
    rw [stdCrossPoint_high _ _ _ _ (by simp [stdCrossHeight]; linarith)]
    simp [ribbonEnd, stdCrossHeight]

/-! ## The two strands are disjoint -/

/-- Two points at a common height on different strands differ: their cores are antipodal on the
circle of radius `1/2` about `(1/2, 0)`, and each band is a segment of half-width `1/4` in the
`x` direction about its core. -/
theorem strands_apart {φ w₀ w₁ sx₀ sx₁ sy₀ sy₁ : ℝ} (hsx : (sx₀ - sx₁) ^ 2 = 4) (hsy : sy₀ ≠ sy₁)
    (hw₀ : |w₀| ≤ 1 / 4) (hw₁ : |w₁| ≤ 1 / 4)
    (hx : 1 / 2 + sx₀ * Real.cos φ / 2 + w₀ = 1 / 2 + sx₁ * Real.cos φ / 2 + w₁)
    (hy : sy₀ * Real.sin φ / 2 = sy₁ * Real.sin φ / 2) : False := by
  have hsin : Real.sin φ = 0 := by
    have : (sy₀ - sy₁) * Real.sin φ = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hsy
    · exact h
  have hcos : Real.cos φ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq φ]
  have hdiff : (sx₀ - sx₁) * Real.cos φ = 2 * (w₁ - w₀) := by linarith
  have hsq : 4 * 1 = 4 * (w₁ - w₀) ^ 2 := by
    have := congrArg (· ^ 2) hdiff
    simp only [mul_pow] at this
    rw [hsx, hcos] at this
    linarith
  rw [abs_le] at hw₀ hw₁
  nlinarith [hw₀.1, hw₀.2, hw₁.1, hw₁.2]

theorem abs_offset_le (d : Bool) (s : unitInterval) :
    |(if d then 1 else -1) * ((s : ℝ) - 1 / 2) / 2| ≤ 1 / 4 := by
  have h0 := s.2.1
  have h1 := s.2.2
  rw [abs_le]
  cases d <;> simp <;> constructor <;> linarith

/-- The standard crossing as a map on the parameter domain of a tangle with two bands and no
annulus. -/
def crossFun (ε d₀ d₁ : Bool) :
    (Fin 2 × unitInterval × unitInterval) ⊕ (Fin 0 × Circle × unitInterval) → ℝ × ℝ × ℝ :=
  Sum.elim (fun x => stdCrossPoint ε x.1 (![d₀, d₁] x.1) x.2) (fun x => x.1.elim0)

theorem injective_crossFun (ε d₀ d₁ : Bool) : Function.Injective (crossFun ε d₀ d₁) := by
  rintro (⟨i, t, s⟩ | ⟨j, _⟩) (⟨i', t', s'⟩ | ⟨j', _⟩) h
  · simp only [crossFun, Sum.elim_inl, stdCrossPoint, Prod.mk.injEq] at h
    obtain ⟨hx, hy, hz⟩ := h
    by_cases hii : i = i'
    · subst hii
      have ht : t = t' := by
        apply Subtype.ext
        cases h : ![d₀, d₁] i <;> rw [h] at hz <;> simp [stdCrossHeight] at hz <;> linarith
      subst ht
      have hs : s = s' := by
        apply Subtype.ext
        cases h : ![d₀, d₁] i <;> rw [h] at hx <;> simp at hx <;> linarith
      subst hs
      rfl
    · rw [hz] at hx hy
      exfalso
      refine strands_apart ?_ ?_ (abs_offset_le _ s) (abs_offset_le _ s') hx hy
      · fin_cases i <;> fin_cases i' <;> simp_all <;> norm_num
      · fin_cases i <;> fin_cases i' <;> cases ε <;> simp_all <;> norm_num
  · exact j'.elim0
  · exact j.elim0
  · exact j.elim0


theorem continuous_crossFun (ε d₀ d₁ : Bool) : Continuous (crossFun ε d₀ d₁) := by
  refine Continuous.sumElim ?_ ?_
  · rw [continuous_prod_of_discrete_left]
    intro i
    simp_rw [stdCrossPoint_eq_crossReal]
    exact (contDiff_crossReal ε i _).continuous.comp (by fun_prop)
  · exact continuous_of_const fun x => x.1.elim0

/-! ## The matching of the ends with the slots -/

/-- End `e` of strand `i` (its `t = 1` end for `e = true`) goes to slot `i` of the bottom level if
it is the bottom end (`e = !d_i`), and to slot `1 - i` of the top level otherwise. -/
def crossSlotFun (d₀ d₁ : Bool) (x : Fin 2 × Bool) : Fin 2 ⊕ Fin 2 :=
  if x.2 = !(![d₀, d₁] x.1) then .inl x.1 else .inr x.1.rev

/-- The inverse of `crossSlotFun`: bottom slot `k` is the bottom end of strand `k`, top slot `k`
is the top end of strand `1 - k`. -/
def crossSlotInv (d₀ d₁ : Bool) : Fin 2 ⊕ Fin 2 → Fin 2 × Bool
  | .inl k => (k, !(![d₀, d₁] k))
  | .inr k => (k.rev, ![d₀, d₁] k.rev)

/-- The matching of the four ends of the two strands with the two slots of each level, as an
equivalence (`crossSlotFun` with inverse `crossSlotInv`); it is the field `slot` of
`crossingTangle`. -/
def crossSlot (d₀ d₁ : Bool) : Fin 2 × Bool ≃ Fin 2 ⊕ Fin 2 where
  toFun := crossSlotFun d₀ d₁
  invFun := crossSlotInv d₀ d₁
  left_inv := by
    rintro ⟨i, e⟩
    fin_cases i <;> cases e <;> cases d₀ <;> cases d₁ <;> rfl
  right_inv := by
    rintro (k | k) <;> fin_cases k <;> cases d₀ <;> cases d₁ <;> rfl

theorem crossSlot_bottom {d₀ d₁ : Bool} {i : Fin 2} {e : Bool} (he : e = !(![d₀, d₁] i)) :
    crossSlot d₀ d₁ (i, e) = .inl i := by
  simp [crossSlot, crossSlotFun, he]

theorem crossSlot_top {d₀ d₁ : Bool} {i : Fin 2} {e : Bool} (he : ¬ e = !(![d₀, d₁] i)) :
    crossSlot d₀ d₁ (i, e) = .inr i.rev := by
  simp only [crossSlot, Equiv.coe_fn_mk, crossSlotFun]
  rw [if_neg he]

theorem eq_of_not_eq_not {d e : Bool} (he : ¬ e = !d) : e = d := by
  cases d <;> cases e <;> simp_all

/-! ## (a) CONSTRUCTION -/

/-- The standard crossing of sign `ε` with strands coloured `a`, `b` and directed by `d₀`, `d₁`,
as a ribbon tangle: two bands, no annulus, every field of `RibbonTangle` proved. Its source is
`[(a, d₀), (b, d₁)]` and its target `[(b, d₁), (a, d₀)]`. -/
def crossingTangle {Lab : Type w} (a b : Lab) (ε d₀ d₁ : Bool) : RibbonTangle Lab where
  source := [(a, d₀), (b, d₁)]
  target := [(b, d₁), (a, d₀)]
  bands := 2
  annuli := 0
  toFun := ⟨crossFun ε d₀ d₁, continuous_crossFun ε d₀ d₁⟩
  isEmbedding :=
    ((continuous_crossFun ε d₀ d₁).isClosedEmbedding (injective_crossFun ε d₀ d₁)).isEmbedding
  smooth_band k := ⟨crossReal ε k (![d₀, d₁] k), contDiff_crossReal _ _ _, fun _ _ => rfl,
    fun _ _ => injective_fderiv_crossReal _ _ _ _⟩
  smooth_annulus j := j.elim0
  label := Sum.elim ![a, b] fun j => j.elim0
  slot := crossSlot d₀ d₁
  slot_spec k e := by
    by_cases he : e = !(![d₀, d₁] k)
    · rw [crossSlot_bottom he]
      refine ⟨?_, fun s => ?_⟩
      · fin_cases k <;> cases e <;> cases d₀ <;> cases d₁ <;> simp_all
      · have := stdCrossPoint_bottom ε k _ e he (if e then 1 else 0) s (by cases e <;> simp)
        cases e <;> simpa [crossFun] using this
    · rw [crossSlot_top he]
      have he' := eq_of_not_eq_not he
      refine ⟨?_, fun s => ?_⟩
      · rw [he']
        fin_cases k <;> rfl
      · have := stdCrossPoint_top ε k _ e he' (if e then 1 else 0) s (by cases e <;> simp)
        cases e <;> simpa [crossFun] using this
  mem_Icc := by
    rintro (⟨i, t, s⟩ | ⟨j, _⟩)
    · exact stdCrossHeight_mem _ t
    · exact j.elim0
  mem_Ioo := by
    rintro (⟨i, t, s⟩ | ⟨j, _⟩)
    · have h0 := t.2.1
      have h1 := t.2.2
      by_cases ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1
      · left
        show stdCrossHeight (![d₀, d₁] i) t ∈ Ioo 0 1
        generalize ![d₀, d₁] i = d
        rw [Set.mem_Ioo]
        cases d <;> simp only [stdCrossHeight, Bool.false_eq_true, if_false, if_true] <;>
          constructor <;> linarith [ht.1, ht.2]
      · right
        rcases not_and_or.1 ht with h | h
        · refine ⟨i, false, s, ?_⟩
          have : t = 0 := Subtype.ext (by rw [Set.Icc.coe_zero]; linarith [not_lt.1 h])
          subst this
          simp
        · refine ⟨i, true, s, ?_⟩
          have : t = 1 := Subtype.ext (by rw [Set.Icc.coe_one]; linarith [not_lt.1 h])
          subst this
          simp
    · exact j.elim0
  straight := by
    refine ⟨1 / 3, by norm_num, ?_, ?_⟩
    · intro k e t s ht
      by_cases he : e = !(![d₀, d₁] k)
      · rw [crossSlot_bottom he]
        exact stdCrossPoint_bottom ε k _ e he t s ht
      · rw [crossSlot_top he]
        exact stdCrossPoint_top ε k _ e (eq_of_not_eq_not he) t s ht
    · rintro (⟨i, t, s⟩ | ⟨j, _⟩) hz
      · have h0 := t.2.1
        have h1 := t.2.2
        change stdCrossHeight (![d₀, d₁] i) t < 1 / 3 ∨
          1 - 1 / 3 < stdCrossHeight (![d₀, d₁] i) t at hz
        have hz' : (t : ℝ) < 1 / 3 ∨ 2 / 3 < (t : ℝ) := by
          generalize ![d₀, d₁] i = d at hz
          cases d <;> simp only [stdCrossHeight, Bool.false_eq_true, if_false,
            if_true] at hz <;> rcases hz with hz | hz
          · right; linarith
          · left; linarith
          · left; linarith
          · right; linarith
        rcases hz' with hz' | hz'
        · refine ⟨i, false, t, s, ?_, rfl⟩
          simp only [Bool.false_eq_true, if_false, sub_zero]
          rw [abs_of_nonneg h0]
          exact hz'
        · refine ⟨i, true, t, s, ?_, rfl⟩
          simp only [if_true]
          rw [abs_of_nonpos (by linarith)]
          linarith
      · exact j.elim0

theorem crossingTangle_source {Lab : Type w} (a b : Lab) (ε d₀ d₁ : Bool) :
    (crossingTangle a b ε d₀ d₁).source = [(a, d₀), (b, d₁)] := rfl

theorem crossingTangle_target {Lab : Type w} (a b : Lab) (ε d₀ d₁ : Bool) :
    (crossingTangle a b ε d₀ d₁).target = [(b, d₁), (a, d₀)] := rfl

/-- (a) The constructed tangle passes the test `IsStdCrossing`, for every colour type `Lab`, all
`a b : Lab` and each of the eight choices of `ε d₀ d₁`. -/
theorem crossingTangle_isStdCrossing {Lab : Type w} (a b : Lab) (ε d₀ d₁ : Bool) :
    (crossingTangle a b ε d₀ d₁).IsStdCrossing ε d₀ d₁ :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

/-- (a) Every instance of the test with the ends that `map_crossing` names exists. -/
theorem exists_isStdCrossing {Lab : Type w} (a b : Lab) (ε d₀ d₁ : Bool) :
    ∃ T : RibbonTangle Lab, T.source = [(a, d₀), (b, d₁)] ∧ T.target = [(b, d₁), (a, d₀)] ∧
      T.IsStdCrossing ε d₀ d₁ :=
  ⟨crossingTangle a b ε d₀ d₁, rfl, rfl, crossingTangle_isStdCrossing a b ε d₀ d₁⟩


/-- (a) The constructed tangles carry exactly the ends that the field `map_crossing` of
`RibbonTangleFunctor` names: the field applies to them with `hx` and `hy` closed by `rfl`. -/
theorem map_crossing_applies {D : Type w} [Category.{w₂} D] [MonoidalCategory D]
    [RightRigidCategory D] [BraidedCategory D] [RibbonCategory D] [Preadditive D]
    [HasBinaryBiproducts D] {C : Type w₁} [Category.{w₃} C] [MonoidalCategory C]
    {Tang : RibbonTangleCategory D C} (F : RibbonTangleFunctor Tang) (a b : D) (ε d₀ d₁ : Bool) :
    F.toFunctor.map (Tang.toHom (crossingTangle a b ε d₀ d₁)) =
      eqToHom (congrArg (F.toFunctor.obj ∘ Tang.obj) (crossingTangle_source a b ε d₀ d₁)) ≫
        (F.toTangleFunctor.objIso [(a, d₀), (b, d₁)]).hom ≫
        (α_ (if d₀ then aᘁ else a) (if d₁ then bᘁ else b) (𝟙_ D)).inv ≫
        (if ε then (β_ (if d₀ then aᘁ else a) (if d₁ then bᘁ else b)).hom
          else (β_ (if d₁ then bᘁ else b) (if d₀ then aᘁ else a)).inv) ▷ 𝟙_ D ≫
        (α_ (if d₁ then bᘁ else b) (if d₀ then aᘁ else a) (𝟙_ D)).hom ≫
        (F.toTangleFunctor.objIso [(b, d₁), (a, d₀)]).inv ≫
        eqToHom (congrArg (F.toFunctor.obj ∘ Tang.obj) (crossingTangle_target a b ε d₀ d₁).symm) :=
  F.map_crossing _ ε d₀ d₁ a b rfl rfl (crossingTangle_isStdCrossing a b ε d₀ d₁)

/-! ## (b) NON-INSTANCE -/

/-- At the parameter `t = 1/2`, the front coordinate `y` of every point of strand `i` of the
crossing of sign `ε` is `-1/2` if `decide (i = 0) = ε` and `1/2` otherwise. -/
theorem stdCrossPoint_mid_y (ε : Bool) (i : Fin 2) (d : Bool) (s : unitInterval) :
    (stdCrossPoint ε i d (⟨1 / 2, by norm_num, by norm_num⟩, s)).2.1 =
      (if decide (i = 0) = ε then -1 else 1) / 2 := by
  have hh : stdCrossHeight d (1 / 2) = 1 / 2 := by cases d <;> norm_num [stdCrossHeight]
  simp only [stdCrossPoint, hh, stdCrossAngle_half, Real.sin_pi_div_two, mul_one]

/-- (b) A ribbon tangle that is a standard crossing of sign `ε` is not a standard crossing of sign
`!ε` with the same directions: at height `1/2` the front coordinate of strand `0` is `-1/2` for
one sign and `1/2` for the other. -/
theorem not_isStdCrossing_not {Lab : Type w} (T : RibbonTangle Lab) (ε d₀ d₁ : Bool)
    (hT : T.IsStdCrossing ε d₀ d₁) : ¬ T.IsStdCrossing (!ε) d₀ d₁ := by
  rintro ⟨h', -, H'⟩
  obtain ⟨h, -, H⟩ := hT
  let b : Fin T.bands := Fin.cast h.symm 0
  let p : unitInterval × unitInterval := (⟨1 / 2, by norm_num, by norm_num⟩, 0)
  have e1 : Fin.cast h b = 0 := Fin.ext rfl
  have hb := (H b p).symm.trans (H' b p)
  rw [e1] at hb
  have hy := congrArg (fun x => x.2.1) hb
  simp only [p, stdCrossPoint_mid_y] at hy
  cases ε <;> norm_num at hy

/-- (b) Sign `true` against sign `false`. -/
theorem not_isStdCrossing_false_of_true {Lab : Type w} (T : RibbonTangle Lab) (d₀ d₁ : Bool)
    (hT : T.IsStdCrossing true d₀ d₁) : ¬ T.IsStdCrossing false d₀ d₁ :=
  not_isStdCrossing_not T true d₀ d₁ hT

/-! ## (c) WRONG VERSIONS CAPTURED -/

/-- The piecewise linear clamp `u ↦ max 0 (min 1 u)`, used by the clamp formula below. -/
def stdClamp (u : ℝ) : ℝ := max 0 (min 1 u)

/-- (c)(i) The clamp angle: `π · max 0 (min 1 (3z - 1))`, with corners at the
heights `1/3` and `2/3`. -/
def clampCrossAngle (z : ℝ) : ℝ := Real.pi * stdClamp (3 * z - 1)

/-- (c)(i) The clamp formula of the crossing: the formula of `stdCrossPoint` with
`clampCrossAngle` for the angle. -/
def clampCrossPoint (ε : Bool) (i : Fin 2) (d : Bool) (p : unitInterval × unitInterval) :
    ℝ × ℝ × ℝ :=
  ((1 / 2 + (if i = 0 then -1 else 1) * Real.cos (clampCrossAngle (stdCrossHeight d p.1)) / 2) +
      (if d then 1 else -1) * ((p.2 : ℝ) - 1 / 2) / 2,
    (if decide (i = 0) = ε then -1 else 1) * Real.sin (clampCrossAngle (stdCrossHeight d p.1)) / 2,
    stdCrossHeight d p.1)

/-- (c)(i) The test `IsStdCrossing` with the clamp formula. -/
def IsClampCrossing {Lab : Type w} (T : RibbonTangle Lab) (ε d₀ d₁ : Bool) : Prop :=
  ∃ h : T.bands = 2, T.annuli = 0 ∧ ∀ (b : Fin T.bands) (p : unitInterval × unitInterval),
    T.toFun (.inl (b, p)) = clampCrossPoint ε (Fin.cast h b) (![d₀, d₁] (Fin.cast h b)) p

/-- A function with a derivative at `t₀` has the same one-sided slopes on both sides. -/
theorem slopes_eq {φ : ℝ → ℝ} {t₀ a b D D₁ D₂ : ℝ} (ha : a < t₀) (hb : t₀ < b)
    (hφ : HasDerivAt φ D t₀) (h₁ : HasDerivWithinAt φ D₁ (Icc a t₀) t₀)
    (h₂ : HasDerivWithinAt φ D₂ (Icc t₀ b) t₀) : D₁ = D₂ := by
  have u₁ : UniqueDiffWithinAt ℝ (Icc a t₀) t₀ := uniqueDiffOn_Icc ha t₀ ⟨ha.le, le_rfl⟩
  have u₂ : UniqueDiffWithinAt ℝ (Icc t₀ b) t₀ := uniqueDiffOn_Icc hb t₀ ⟨le_rfl, hb.le⟩
  have e₁ := u₁.eq_deriv _ h₁ hφ.hasDerivWithinAt
  have e₂ := u₂.eq_deriv _ h₂ hφ.hasDerivWithinAt
  rw [e₁, e₂]

theorem stdClamp_of_nonpos {u : ℝ} (hu : u ≤ 0) : stdClamp u = 0 := by
  simp only [stdClamp]
  rw [max_eq_left (le_trans (min_le_right _ _) hu)]

theorem stdClamp_of_mem {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : stdClamp u = u := by
  simp only [stdClamp]
  rw [min_eq_right h1, max_eq_right h0]

/-- (c)(i) No ribbon tangle passes the clamp test: the front coordinate of
strand `0`, along its core, has slope `0` on one side of height `1/3` and slope `± 3π/2` on the
other, while a ribbon tangle is smooth (`smooth_band`). -/
theorem not_isClampCrossing {Lab : Type w} (T : RibbonTangle Lab) (ε d₀ d₁ : Bool) :
    ¬ IsClampCrossing T ε d₀ d₁ := by
  rintro ⟨h, -, H⟩
  let b : Fin T.bands := Fin.cast h.symm 0
  have e1 : Fin.cast h b = 0 := Fin.ext rfl
  obtain ⟨g, hg, hgT, -⟩ := T.smooth_band b
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  set c : ℝ := if decide ((0 : Fin 2) = 0) = ε then -1 else 1 with hc
  have hc0 : c ≠ 0 := by rw [hc]; split_ifs <;> norm_num
  -- the front coordinate of the core of strand `0`
  let φ : ℝ → ℝ := fun t => (g (t, 1 / 2)).2.1
  have hφd : Differentiable ℝ φ := by
    intro t
    have : DifferentiableAt ℝ (fun t : ℝ => g (t, 1 / 2)) t :=
      (hgd _).comp t ((differentiableAt_id).prodMk (differentiableAt_const _))
    exact this.snd.fst
  have hφ : ∀ t (ht : t ∈ Icc (0 : ℝ) 1),
      φ t = c * Real.sin (clampCrossAngle (stdCrossHeight d₀ t)) / 2 := by
    intro t ht
    have := hgT ⟨t, ht⟩ ⟨1 / 2, by norm_num, by norm_num⟩
    simp only [φ]
    rw [this, H b, e1]
    rfl
  cases d₀
  · -- strand `0` points downwards: height `1 - t`, corner at `t = 2/3`
    have h₁ : HasDerivWithinAt φ (c * (Real.cos 0 * (Real.pi * (-3))) / 2) (Icc (1 / 3) (2 / 3))
        (2 / 3) := by
      have hd : HasDerivAt (fun t : ℝ => c * Real.sin (Real.pi * (3 * (1 - t) - 1)) / 2)
          (c * (Real.cos (Real.pi * (3 * (1 - 2 / 3) - 1)) * (Real.pi * (-3))) / 2) (2 / 3) := by
        have h0 : HasDerivAt (fun t : ℝ => Real.pi * (3 * (1 - t) - 1)) (Real.pi * (-3))
            (2 / 3) := by
          have := (((hasDerivAt_id (2 / 3 : ℝ)).const_sub 1).const_mul 3).sub_const 1
          simpa using this.const_mul Real.pi
        exact (h0.sin.const_mul c).div_const 2
      rw [show Real.pi * (3 * (1 - 2 / 3 : ℝ) - 1) = 0 by ring] at hd
      refine hd.hasDerivWithinAt.congr (fun t ht => ?_) ?_
      · rw [hφ t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
        simp only [clampCrossAngle, stdCrossHeight, Bool.false_eq_true, if_false]
        rw [stdClamp_of_mem (by linarith [ht.2]) (by linarith [ht.1])]
      · rw [hφ (2 / 3) ⟨by norm_num, by norm_num⟩]
        simp only [clampCrossAngle, stdCrossHeight, Bool.false_eq_true, if_false]
        rw [stdClamp_of_mem (by norm_num) (by norm_num)]
    have h₂ : HasDerivWithinAt φ 0 (Icc (2 / 3) 1) (2 / 3) := by
      refine (hasDerivWithinAt_const (2 / 3 : ℝ) _ (0 : ℝ)).congr (fun t ht => ?_) ?_
      · rw [hφ t ⟨by linarith [ht.1], ht.2⟩]
        simp only [clampCrossAngle, stdCrossHeight, Bool.false_eq_true, if_false]
        rw [stdClamp_of_nonpos (by linarith [ht.1]), mul_zero, Real.sin_zero, mul_zero,
          zero_div]
      · rw [hφ (2 / 3) ⟨by norm_num, by norm_num⟩]
        simp only [clampCrossAngle, stdCrossHeight, Bool.false_eq_true, if_false]
        rw [stdClamp_of_nonpos (by norm_num), mul_zero, Real.sin_zero, mul_zero, zero_div]
    have := slopes_eq (by norm_num) (by norm_num) (hφd (2 / 3)).hasDerivAt h₁ h₂
    rw [Real.cos_zero] at this
    have hpi := Real.pi_pos
    have : c * Real.pi = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact hc0 h
    · exact hpi.ne' h
  · -- strand `0` points upwards: height `t`, corner at `t = 1/3`
    have h₂ : HasDerivWithinAt φ (c * (Real.cos 0 * (Real.pi * 3)) / 2) (Icc (1 / 3) (2 / 3))
        (1 / 3) := by
      have hd : HasDerivAt (fun t : ℝ => c * Real.sin (Real.pi * (3 * t - 1)) / 2)
          (c * (Real.cos (Real.pi * (3 * (1 / 3) - 1)) * (Real.pi * 3)) / 2) (1 / 3) := by
        have h0 : HasDerivAt (fun t : ℝ => Real.pi * (3 * t - 1)) (Real.pi * 3) (1 / 3) := by
          have := (((hasDerivAt_id (1 / 3 : ℝ))).const_mul 3).sub_const 1
          simpa using this.const_mul Real.pi
        exact (h0.sin.const_mul c).div_const 2
      rw [show Real.pi * (3 * (1 / 3 : ℝ) - 1) = 0 by ring] at hd
      refine hd.hasDerivWithinAt.congr (fun t ht => ?_) ?_
      · rw [hφ t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
        simp only [clampCrossAngle, stdCrossHeight, if_true]
        rw [stdClamp_of_mem (by linarith [ht.1]) (by linarith [ht.2])]
      · rw [hφ (1 / 3) ⟨by norm_num, by norm_num⟩]
        simp only [clampCrossAngle, stdCrossHeight, if_true]
        rw [stdClamp_of_mem (by norm_num) (by norm_num)]
    have h₁ : HasDerivWithinAt φ 0 (Icc 0 (1 / 3)) (1 / 3) := by
      refine (hasDerivWithinAt_const (1 / 3 : ℝ) _ (0 : ℝ)).congr (fun t ht => ?_) ?_
      · rw [hφ t ⟨ht.1, by linarith [ht.2]⟩]
        simp only [clampCrossAngle, stdCrossHeight, if_true]
        rw [stdClamp_of_nonpos (by linarith [ht.2]), mul_zero, Real.sin_zero, mul_zero,
          zero_div]
      · rw [hφ (1 / 3) ⟨by norm_num, by norm_num⟩]
        simp only [clampCrossAngle, stdCrossHeight, if_true]
        rw [stdClamp_of_nonpos (by norm_num), mul_zero, Real.sin_zero, mul_zero, zero_div]
    have := slopes_eq (by norm_num) (by norm_num) (hφd (1 / 3)).hasDerivAt h₁ h₂
    rw [Real.cos_zero] at this
    have hpi := Real.pi_pos
    have : c * Real.pi = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact hc0 h
    · exact hpi.ne' h

/-- (c)(ii) The flat crossing: the same formula with the angle identically `0`, two parallel
vertical strands that do not exchange their places. -/
def flatCrossPoint (ε : Bool) (i : Fin 2) (d : Bool) (p : unitInterval × unitInterval) :
    ℝ × ℝ × ℝ :=
  ((1 / 2 + (if i = 0 then -1 else 1) * Real.cos 0 / 2) +
      (if d then 1 else -1) * ((p.2 : ℝ) - 1 / 2) / 2,
    (if decide (i = 0) = ε then -1 else 1) * Real.sin 0 / 2,
    stdCrossHeight d p.1)

/-- (c)(ii) The test with the flat crossing. -/
def IsFlatCrossing {Lab : Type w} (T : RibbonTangle Lab) (ε d₀ d₁ : Bool) : Prop :=
  ∃ h : T.bands = 2, T.annuli = 0 ∧ ∀ (b : Fin T.bands) (p : unitInterval × unitInterval),
    T.toFun (.inl (b, p)) = flatCrossPoint ε (Fin.cast h b) (![d₀, d₁] (Fin.cast h b)) p

/-- (c)(ii) A ribbon tangle that passes `IsStdCrossing` does not pass the flat one: at height
`1/2` strand `0` is at `y = ±1/2`, not at `y = 0`. -/
theorem not_isFlatCrossing {Lab : Type w} (T : RibbonTangle Lab) (ε d₀ d₁ : Bool)
    (hT : T.IsStdCrossing ε d₀ d₁) : ¬ IsFlatCrossing T ε d₀ d₁ := by
  rintro ⟨h', -, H'⟩
  obtain ⟨h, -, H⟩ := hT
  let b : Fin T.bands := Fin.cast h.symm 0
  let p : unitInterval × unitInterval := (⟨1 / 2, by norm_num, by norm_num⟩, 0)
  have e1 : Fin.cast h b = 0 := Fin.ext rfl
  have hb := (H b p).symm.trans (H' b p)
  rw [e1] at hb
  have hy := congrArg (fun x => x.2.1) hb
  simp only [p, stdCrossPoint_mid_y] at hy
  simp only [flatCrossPoint, Real.sin_zero, mul_zero, zero_div] at hy
  cases ε <;> norm_num at hy

/-- (c)(ii) The flat formula is genuinely different: as a map it differs from the standard
strand `0` (at height `1/2` its front coordinate is `0`, not `±1/2`). -/
theorem flatCrossPoint_ne (ε : Bool) (d : Bool) :
    flatCrossPoint ε 0 d ≠ stdCrossPoint ε 0 d := by
  intro hfun
  let p : unitInterval × unitInterval := (⟨1 / 2, by norm_num, by norm_num⟩, 0)
  have hy := congrArg (fun x => x.2.1) (congrFun hfun p)
  simp only [p, stdCrossPoint_mid_y, flatCrossPoint, Real.sin_zero, mul_zero, zero_div] at hy
  cases ε <;> norm_num at hy

/-! ## (c)(ii) The flat crossing is met by a ribbon tangle -/

/-- The flat crossing in closed form: strand `i` is the vertical strip over slot `i`. -/
theorem flatCrossPoint_eq (ε : Bool) (i : Fin 2) (d : Bool) (p : unitInterval × unitInterval) :
    flatCrossPoint ε i d p =
      (((i : ℕ) : ℝ) + dirSign d / 2 * ((p.2 : ℝ) - 1 / 2), 0, stdCrossHeight d p.1) := by
  simp only [flatCrossPoint, Real.cos_zero, Real.sin_zero, mul_zero, zero_div, dirSign]
  fin_cases i <;> cases d <;> simp <;> ring

/-- The flat crossing on all of the plane. -/
def flatReal (i : Fin 2) (d : Bool) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (((i : ℕ) : ℝ) + dirSign d / 2 * (q.2 - 1 / 2), 0, stdCrossHeight d q.1)

theorem hasFDerivAt_flatReal (i : Fin 2) (d : Bool) (q : ℝ × ℝ) :
    HasFDerivAt (flatReal i d)
      (((dirSign d / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (dirSign d • ContinuousLinearMap.fst ℝ ℝ ℝ))) q := by
  have h0 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_snd
  have hx : HasFDerivAt (fun q : ℝ × ℝ => ((i : ℕ) : ℝ) + dirSign d / 2 * (q.2 - 1 / 2))
      ((dirSign d / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    ((h0.sub_const (1 / 2 : ℝ)).const_mul (dirSign d / 2)).const_add _
  have hfst : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasFDerivAt_fst
  exact HasFDerivAt.prodMk hx (HasFDerivAt.prodMk (hasFDerivAt_const _ _)
    ((hasDerivAt_stdCrossHeight d q.1).comp_hasFDerivAt q hfst))

theorem contDiff_flatReal (i : Fin 2) (d : Bool) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (flatReal i d) := by
  unfold flatReal
  refine ContDiff.prodMk ?_ (ContDiff.prodMk contDiff_const ?_)
  · exact contDiff_const.add (contDiff_const.mul (contDiff_snd.sub contDiff_const))
  · exact (contDiff_stdCrossHeight d).comp contDiff_fst

theorem injective_fderiv_flatReal (i : Fin 2) (d : Bool) (q : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (flatReal i d) q) := by
  rw [(hasFDerivAt_flatReal i d q).fderiv, injective_iff_map_eq_zero]
  rintro ⟨u, v⟩ h
  simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.mk_eq_zero,
    zero_apply] at h
  obtain ⟨h1, -, h3⟩ := h
  have hs := dirSign_sq d
  have hu : u = 0 := by
    have : dirSign d * (dirSign d * u) = 0 := by rw [h3, mul_zero]
    nlinarith
  have hv : v = 0 := by
    have : dirSign d * (dirSign d / 2 * v) = 0 := by rw [h1, mul_zero]
    nlinarith
  simp [hu, hv]

/-- The flat crossing as a map on the parameter domain of a tangle with two bands. -/
def flatFun (ε d₀ d₁ : Bool) :
    (Fin 2 × unitInterval × unitInterval) ⊕ (Fin 0 × Circle × unitInterval) → ℝ × ℝ × ℝ :=
  Sum.elim (fun x => flatCrossPoint ε x.1 (![d₀, d₁] x.1) x.2) (fun x => x.1.elim0)

theorem continuous_flatFun (ε d₀ d₁ : Bool) : Continuous (flatFun ε d₀ d₁) := by
  refine Continuous.sumElim ?_ ?_
  · rw [continuous_prod_of_discrete_left]
    intro i
    have : (fun x : unitInterval × unitInterval => flatCrossPoint ε i (![d₀, d₁] i) x) =
        fun x => flatReal i (![d₀, d₁] i) ((x.1 : ℝ), (x.2 : ℝ)) :=
      funext fun x => flatCrossPoint_eq ε i _ x
    simp only at this ⊢
    rw [this]
    exact (contDiff_flatReal i _).continuous.comp (by fun_prop)
  · exact continuous_of_const fun x => x.1.elim0

theorem injective_flatFun (ε d₀ d₁ : Bool) : Function.Injective (flatFun ε d₀ d₁) := by
  rintro (⟨i, t, s⟩ | ⟨j, _⟩) (⟨i', t', s'⟩ | ⟨j', _⟩) h
  · simp only [flatFun, Sum.elim_inl, flatCrossPoint_eq, Prod.mk.injEq] at h
    obtain ⟨hx, -, hz⟩ := h
    have hs₀ := dirSign_sq (![d₀, d₁] i)
    have hs₁ := dirSign_sq (![d₀, d₁] i')
    have b0 := s.2.1
    have b1 := s.2.2
    have b0' := s'.2.1
    have b1' := s'.2.2
    by_cases hii : i = i'
    · subst hii
      have ht : t = t' := by
        apply Subtype.ext
        cases h : ![d₀, d₁] i <;> rw [h] at hz <;> simp [stdCrossHeight] at hz <;> linarith
      have hs : s = s' := by
        apply Subtype.ext
        have : dirSign (![d₀, d₁] i) * (dirSign (![d₀, d₁] i) / 2 * ((s : ℝ) - s')) = 0 := by
          rw [show dirSign (![d₀, d₁] i) / 2 * ((s : ℝ) - s') = 0 by linarith, mul_zero]
        nlinarith
      rw [ht, hs]
    · exfalso
      have e1 : |dirSign (![d₀, d₁] i) / 2 * ((s : ℝ) - 1 / 2)| ≤ 1 / 4 := by
        cases ![d₀, d₁] i <;> simp only [dirSign] <;> rw [abs_le] <;> constructor <;> norm_num <;>
          linarith
      have e2 : |dirSign (![d₀, d₁] i') / 2 * ((s' : ℝ) - 1 / 2)| ≤ 1 / 4 := by
        cases ![d₀, d₁] i' <;> simp only [dirSign] <;> rw [abs_le] <;> constructor <;> norm_num <;>
          linarith
      rw [abs_le] at e1 e2
      fin_cases i <;> fin_cases i' <;> simp_all <;> linarith
  · exact j'.elim0
  · exact j.elim0
  · exact j.elim0

/-- The ends of the flat crossing: end `e` of strand `i` is at slot `i` of the bottom level if it
is the bottom end (`e = !d_i`), and at slot `i` of the top level otherwise. -/
def flatSlot (d₀ d₁ : Bool) : Fin 2 × Bool ≃ Fin 2 ⊕ Fin 2 where
  toFun x := if x.2 = !(![d₀, d₁] x.1) then .inl x.1 else .inr x.1
  invFun
    | .inl k => (k, !(![d₀, d₁] k))
    | .inr k => (k, ![d₀, d₁] k)
  left_inv := by
    rintro ⟨i, e⟩
    fin_cases i <;> cases e <;> cases d₀ <;> cases d₁ <;> rfl
  right_inv := by
    rintro (k | k) <;> fin_cases k <;> cases d₀ <;> cases d₁ <;> rfl

theorem flatSlot_bottom {d₀ d₁ : Bool} {i : Fin 2} {e : Bool} (he : e = !(![d₀, d₁] i)) :
    flatSlot d₀ d₁ (i, e) = .inl i := by
  simp [flatSlot, he]

theorem flatSlot_top {d₀ d₁ : Bool} {i : Fin 2} {e : Bool} (he : ¬ e = !(![d₀, d₁] i)) :
    flatSlot d₀ d₁ (i, e) = .inr i := by
  simp only [flatSlot, Equiv.coe_fn_mk]
  rw [if_neg he]

theorem flatCrossPoint_bottom (ε : Bool) (i : Fin 2) (d e : Bool) (he : e = !d)
    (t s : unitInterval) :
    flatCrossPoint ε i d (t, s) = ribbonEnd i (!e) |(t : ℝ) - (if e then 1 else 0)| s := by
  have h0 := t.2.1
  have h1 := t.2.2
  subst he
  rw [flatCrossPoint_eq]
  cases d
  · simp only [Bool.not_false, if_true]
    rw [abs_of_nonpos (by linarith)]
    simp [ribbonEnd, stdCrossHeight, dirSign]; ring
  · simp only [Bool.not_true, Bool.false_eq_true, if_false, sub_zero]
    rw [abs_of_nonneg h0]
    simp [ribbonEnd, stdCrossHeight, dirSign]; ring

theorem flatCrossPoint_top (ε : Bool) (i : Fin 2) (d e : Bool) (he : e = d) (t s : unitInterval) :
    flatCrossPoint ε i d (t, s) = ribbonEnd i e (1 - |(t : ℝ) - (if e then 1 else 0)|) s := by
  have h0 := t.2.1
  have h1 := t.2.2
  subst he
  rw [flatCrossPoint_eq]
  cases e
  · simp only [Bool.false_eq_true, if_false, sub_zero]
    rw [abs_of_nonneg h0]
    simp [ribbonEnd, stdCrossHeight, dirSign]; ring
  · simp only [if_true]
    rw [abs_of_nonpos (by linarith)]
    simp [ribbonEnd, stdCrossHeight, dirSign]; ring

/-- The flat crossing (two parallel vertical strips that keep their slots) as a ribbon tangle,
with source and target `[(a, d₀), (b, d₁)]`. -/
def flatTangle {Lab : Type w} (a b : Lab) (ε d₀ d₁ : Bool) : RibbonTangle Lab where
  source := [(a, d₀), (b, d₁)]
  target := [(a, d₀), (b, d₁)]
  bands := 2
  annuli := 0
  toFun := ⟨flatFun ε d₀ d₁, continuous_flatFun ε d₀ d₁⟩
  isEmbedding :=
    ((continuous_flatFun ε d₀ d₁).isClosedEmbedding (injective_flatFun ε d₀ d₁)).isEmbedding
  smooth_band k := ⟨flatReal k (![d₀, d₁] k), contDiff_flatReal _ _,
    fun t s => (flatCrossPoint_eq ε k _ (t, s)).symm,
    fun _ _ => injective_fderiv_flatReal _ _ _⟩
  smooth_annulus j := j.elim0
  label := Sum.elim ![a, b] fun j => j.elim0
  slot := flatSlot d₀ d₁
  slot_spec k e := by
    by_cases he : e = !(![d₀, d₁] k)
    · rw [flatSlot_bottom he]
      refine ⟨?_, fun s => ?_⟩
      · fin_cases k <;> cases e <;> cases d₀ <;> cases d₁ <;> simp_all
      · have := flatCrossPoint_bottom ε k _ e he (if e then 1 else 0) s
        cases e <;> simpa [flatFun] using this
    · rw [flatSlot_top he]
      have he' := eq_of_not_eq_not he
      refine ⟨?_, fun s => ?_⟩
      · rw [he']
        fin_cases k <;> rfl
      · have := flatCrossPoint_top ε k _ e he' (if e then 1 else 0) s
        cases e <;> simpa [flatFun] using this
  mem_Icc := by
    rintro (⟨i, t, s⟩ | ⟨j, _⟩)
    · show (flatCrossPoint ε i (![d₀, d₁] i) (t, s)).2.2 ∈ Icc (0 : ℝ) 1
      rw [flatCrossPoint_eq]
      exact stdCrossHeight_mem _ t
    · exact j.elim0
  mem_Ioo := by
    rintro (⟨i, t, s⟩ | ⟨j, _⟩)
    · have h0 := t.2.1
      have h1 := t.2.2
      by_cases ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1
      · left
        show (flatCrossPoint ε i (![d₀, d₁] i) (t, s)).2.2 ∈ Ioo 0 1
        rw [flatCrossPoint_eq]
        generalize ![d₀, d₁] i = d
        rw [Set.mem_Ioo]
        cases d <;> simp only [stdCrossHeight, Bool.false_eq_true, if_false, if_true] <;>
          constructor <;> linarith [ht.1, ht.2]
      · right
        rcases not_and_or.1 ht with h | h
        · refine ⟨i, false, s, ?_⟩
          have : t = 0 := Subtype.ext (by rw [Set.Icc.coe_zero]; linarith [not_lt.1 h])
          subst this
          simp
        · refine ⟨i, true, s, ?_⟩
          have : t = 1 := Subtype.ext (by rw [Set.Icc.coe_one]; linarith [not_lt.1 h])
          subst this
          simp
    · exact j.elim0
  straight := by
    refine ⟨1 / 3, by norm_num, ?_, ?_⟩
    · intro k e t s _
      by_cases he : e = !(![d₀, d₁] k)
      · rw [flatSlot_bottom he]
        exact flatCrossPoint_bottom ε k _ e he t s
      · rw [flatSlot_top he]
        exact flatCrossPoint_top ε k _ e (eq_of_not_eq_not he) t s
    · rintro (⟨i, t, s⟩ | ⟨j, _⟩) hz
      · have h0 := t.2.1
        have h1 := t.2.2
        change (flatCrossPoint ε i (![d₀, d₁] i) (t, s)).2.2 < 1 / 3 ∨
          1 - 1 / 3 < (flatCrossPoint ε i (![d₀, d₁] i) (t, s)).2.2 at hz
        rw [flatCrossPoint_eq] at hz
        have hz' : (t : ℝ) < 1 / 3 ∨ 2 / 3 < (t : ℝ) := by
          generalize ![d₀, d₁] i = d at hz
          cases d <;> simp only [stdCrossHeight, Bool.false_eq_true, if_false,
            if_true] at hz <;> rcases hz with hz | hz
          · right; linarith
          · left; linarith
          · left; linarith
          · right; linarith
        rcases hz' with hz' | hz'
        · refine ⟨i, false, t, s, ?_, rfl⟩
          simp only [Bool.false_eq_true, if_false, sub_zero]
          rw [abs_of_nonneg h0]
          exact hz'
        · refine ⟨i, true, t, s, ?_, rfl⟩
          simp only [if_true]
          rw [abs_of_nonpos (by linarith)]
          linarith
      · exact j.elim0

/-- (c)(ii) The flat crossing is met by an actual ribbon tangle, for each of the eight choices of
`ε d₀ d₁`: the wrong version it stands for is not empty. Its target is `[(a, d₀), (b, d₁)]`, the
source again, not the target `[(b, d₁), (a, d₀)]` that `map_crossing` names. -/
theorem exists_isFlatCrossing {Lab : Type w} (a b : Lab) (ε d₀ d₁ : Bool) :
    ∃ T : RibbonTangle Lab, T.source = [(a, d₀), (b, d₁)] ∧ T.target = [(a, d₀), (b, d₁)] ∧
      IsFlatCrossing T ε d₀ d₁ :=
  ⟨flatTangle a b ε d₀ d₁, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

/-- (c)(ii) The flat tangle does not pass `IsStdCrossing`, for either sign. -/
theorem flatTangle_not_isStdCrossing {Lab : Type w} (a b : Lab) (ε ε' d₀ d₁ : Bool) :
    ¬ (flatTangle a b ε d₀ d₁).IsStdCrossing ε' d₀ d₁ := by
  intro h
  have := not_isFlatCrossing _ ε' d₀ d₁ h
  apply this
  refine ⟨rfl, rfl, fun k p => ?_⟩
  show flatCrossPoint ε _ _ p = flatCrossPoint ε' _ _ p
  rw [flatCrossPoint_eq, flatCrossPoint_eq]
  rfl

/-! ## SENSE: which strand passes in front, and the sense of turning -/

/-- The parameter `1/2` of the unit interval. -/
def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

theorem stdCrossHeight_half (d : Bool) : stdCrossHeight d (1 / 2) = 1 / 2 := by
  cases d <;> norm_num [stdCrossHeight]

theorem stdCrossHeight_stdCrossHeight (d : Bool) (z : ℝ) :
    stdCrossHeight d (stdCrossHeight d z) = z := by
  cases d <;> simp [stdCrossHeight]

/-- The angle of the crossing has derivative `6π` in the height at height `1/2`. -/
theorem stdCrossAngle_hasDerivAt_half : HasDerivAt stdCrossAngle (6 * Real.pi) (1 / 2) := by
  have h1 : HasDerivAt (fun z : ℝ => 3 * z - 1) 3 (1 / 2) := by
    simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 3).sub_const 1
  have h2 : HasDerivAt Real.smoothTransition 2 (3 * (1 / 2) - 1) := by
    rw [show (3 : ℝ) * (1 / 2) - 1 = 1 / 2 by norm_num]
    exact Real.smoothTransition_hasDerivAt_half
  have h3 := (h2.comp (1 / 2 : ℝ) h1).const_mul Real.pi
  have e : stdCrossAngle = fun z => Real.pi * (Real.smoothTransition ∘ fun z => 3 * z - 1) z := rfl
  rw [e]
  exact h3.congr_deriv (by ring)

/-- SENSE, sign `true`, front: at height `1/2` the core of strand `1` has `y = 1/2` (it is in the
front half-space `y > 0`). -/
theorem stdCrossPoint_true_one_mid_y (d : Bool) :
    (stdCrossPoint true 1 d (half, half)).2.1 = 1 / 2 := by
  simp only [stdCrossPoint, half]
  rw [stdCrossHeight_half, stdCrossAngle_half, Real.sin_pi_div_two]
  simp

/-- SENSE, sign `false`, front (the mirror statement): at height `1/2` the core of strand `1` has
`y = -1/2` (it is behind). -/
theorem stdCrossPoint_false_one_mid_y (d : Bool) :
    (stdCrossPoint false 1 d (half, half)).2.1 = -(1 / 2) := by
  simp only [stdCrossPoint, half]
  rw [stdCrossHeight_half, stdCrossAngle_half, Real.sin_pi_div_two]
  norm_num

/-- The cores at mid height, as plain values. At `t = 1/2` (height `1/2`) and `s = 1/2` (the
core), for sign `true` the core of strand `1` is at `(1/2, 1/2, 1/2)` and that of strand `0` at
`(1/2, -1/2, 1/2)`; for sign `false` strand `1` is at `(1/2, -1/2, 1/2)` and strand `0` at
`(1/2, 1/2, 1/2)`; for either direction of each strand. -/
theorem stdCrossPoint_mid_core (d₀ d₁ : Bool) :
    stdCrossPoint true 1 d₁ (half, half) = (1 / 2, 1 / 2, 1 / 2) ∧
      stdCrossPoint true 0 d₀ (half, half) = (1 / 2, -(1 / 2), 1 / 2) ∧
      stdCrossPoint false 1 d₁ (half, half) = (1 / 2, -(1 / 2), 1 / 2) ∧
      stdCrossPoint false 0 d₀ (half, half) = (1 / 2, 1 / 2, 1 / 2) := by
  simp only [stdCrossPoint, half]
  rw [stdCrossHeight_half, stdCrossHeight_half, stdCrossAngle_half, Real.sin_pi_div_two,
    Real.cos_pi_div_two]
  norm_num

/-- The `x` coordinate of the core of strand `1` at height `z`, read at the parameter
`t = stdCrossHeight d z` (clamped to `[0, 1]`), is `1/2 + cos (stdCrossAngle z) / 2` for
`z ∈ [0, 1]`. -/
theorem stdCrossPoint_one_core_x (ε d : Bool) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    (stdCrossPoint ε 1 d (projIcc 0 1 zero_le_one (stdCrossHeight d z), half)).1 =
      1 / 2 + Real.cos (stdCrossAngle z) / 2 := by
  have hm : stdCrossHeight d z ∈ Icc (0 : ℝ) 1 := by
    cases d <;> simp only [stdCrossHeight, Bool.false_eq_true, if_false, if_true] <;>
      exact ⟨by linarith [hz.1, hz.2], by linarith [hz.1, hz.2]⟩
  rw [Set.projIcc_of_mem _ hm]
  simp [stdCrossPoint, half, stdCrossHeight_stdCrossHeight]

/-- SENSE, the motion of strand `1`: as a function of the height `z`, the `x` coordinate of the
core of strand `1` has derivative `-3π` at height `1/2`, for either sign and either direction; so
it is strictly decreasing there. With `stdCrossPoint_true_one_mid_y`: for sign `true` the core of
strand `1` moves, at height `1/2`, in the front half-space `y > 0` towards decreasing `x`. -/
theorem stdCrossPoint_one_mid_x_hasDerivAt (ε d : Bool) :
    HasDerivAt
      (fun z : ℝ => (stdCrossPoint ε 1 d (projIcc 0 1 zero_le_one (stdCrossHeight d z), half)).1)
      (-(3 * Real.pi)) (1 / 2) := by
  have h := (stdCrossAngle_hasDerivAt_half.cos.div_const 2).const_add (1 / 2 : ℝ)
  rw [stdCrossAngle_half, Real.sin_pi_div_two] at h
  refine (h.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
    with z hz
  exact stdCrossPoint_one_core_x ε d hz

/-- The horizontal vector from the core of strand `0` to the core of strand `1` of the standard
crossing of sign `ε` (strands directed by `d₀`, `d₁`), at height `z`. -/
def crossPairVec (ε d₀ d₁ : Bool) (z : ℝ) : ℝ × ℝ :=
  ((crossReal ε 1 d₁ (stdCrossHeight d₁ z, 1 / 2)).1 -
      (crossReal ε 0 d₀ (stdCrossHeight d₀ z, 1 / 2)).1,
    (crossReal ε 1 d₁ (stdCrossHeight d₁ z, 1 / 2)).2.1 -
      (crossReal ε 0 d₀ (stdCrossHeight d₀ z, 1 / 2)).2.1)

theorem crossPairVec_eq (ε d₀ d₁ : Bool) :
    crossPairVec ε d₀ d₁ = fun z =>
      (Real.cos (stdCrossAngle z), (if ε then 1 else -1) * Real.sin (stdCrossAngle z)) := by
  funext z
  refine Prod.ext ?_ ?_ <;> cases ε <;>
    simp [crossPairVec, crossReal, stdCrossHeight_stdCrossHeight] <;> ring

/-- The horizontal direction of the band of the standard twist at height `t`: the vector from
its edge `s = 0` to its edge `s = 1`. -/
def twistBandVec (t : ℝ) : ℝ × ℝ :=
  ((TwistSanity.turnsMap 1 (t, 1)).1 - (TwistSanity.turnsMap 1 (t, 0)).1,
    (TwistSanity.turnsMap 1 (t, 1)).2.1 - (TwistSanity.turnsMap 1 (t, 0)).2.1)

theorem twistBandVec_eq : twistBandVec = fun t =>
    (Real.cos (TwistSanity.turnsAngle 1 t) / 2, Real.sin (TwistSanity.turnsAngle 1 t) / 2) := by
  funext t
  simp only [twistBandVec, TwistSanity.turnsMap, Prod.mk.injEq]
  constructor <;> ring

/-- For the crossing of sign `true` the vector from the core of strand `0` to the core of
strand `1` at height `z` is `(cos φ, sin φ)`, `φ = stdCrossAngle z`. -/
theorem crossPairVec_true (d₀ d₁ : Bool) :
    crossPairVec true d₀ d₁ =
      fun z => (Real.cos (stdCrossAngle z), Real.sin (stdCrossAngle z)) := by
  rw [crossPairVec_eq]; simp

/-- For the crossing of sign `false` that vector is `(cos φ, -sin φ)`. -/
theorem crossPairVec_false (d₀ d₁ : Bool) :
    crossPairVec false d₀ d₁ =
      fun z => (Real.cos (stdCrossAngle z), -Real.sin (stdCrossAngle z)) := by
  rw [crossPairVec_eq]; simp

theorem turnsAngle_one_half : TwistSanity.turnsAngle 1 (1 / 2) = Real.pi := by
  rw [TwistSanity.turnsAngle_half]; simp

/-- For a plane vector `v` moving with velocity `v'`, the numerator `v.1 v'.2 - v.2 v'.1` of the
derivative of its angle, measured anticlockwise from the positive `x` axis seen from above (from
large `z`): the angle increases where it is positive. -/
def angleRate (v v' : ℝ × ℝ) : ℝ := v.1 * v'.2 - v.2 * v'.1

/-- THE TWO SENSES AGREE. At height `1/2`, the vector from the core of strand `0` to the core of
strand `1` of the standard crossing of sign `true` is `(0, 1)` and moves with velocity `(-6π, 0)`
in the height; the band direction of the standard twist is `(-1/2, 0)` and moves with velocity
`(0, -6π)`. Both angles, measured anticlockwise from the positive `x` axis seen from above, have
positive derivative in the height (`angleRate` `6π` and `3π`): seen from above both turn
anticlockwise as they rise. This is the matching that the field `twist_tensor` of
`BalancedCategory` (twist of a tensor product = braiding, braiding, the two twists) needs between
the field `map_crossing` with `ε = true` and the field `map_twist`. The full check is a member
of `RibbonTangleFunctor` (rule R7), which needs the Reshetikhin–Turaev theorem and is not stated
here: this file gives the definitions' companions only. -/
theorem crossing_twist_same_sense (d₀ d₁ : Bool) :
    crossPairVec true d₀ d₁ (1 / 2) = (0, 1) ∧
      HasDerivAt (crossPairVec true d₀ d₁) (-(6 * Real.pi), 0) (1 / 2) ∧
      twistBandVec (1 / 2) = (-(1 / 2), 0) ∧
      HasDerivAt twistBandVec (0, -(6 * Real.pi)) (1 / 2) ∧
      0 < angleRate (crossPairVec true d₀ d₁ (1 / 2)) (-(6 * Real.pi), 0) ∧
      0 < angleRate (twistBandVec (1 / 2)) (0, -(6 * Real.pi)) := by
  have hc : crossPairVec true d₀ d₁ (1 / 2) = (0, 1) := by
    rw [crossPairVec_true]
    show (Real.cos (stdCrossAngle (1 / 2)), Real.sin (stdCrossAngle (1 / 2))) = _
    rw [stdCrossAngle_half, Real.sin_pi_div_two, Real.cos_pi_div_two]
  have ht : twistBandVec (1 / 2) = (-(1 / 2), 0) := by
    rw [twistBandVec_eq]
    show (Real.cos (TwistSanity.turnsAngle 1 (1 / 2)) / 2,
      Real.sin (TwistSanity.turnsAngle 1 (1 / 2)) / 2) = _
    rw [turnsAngle_one_half, Real.sin_pi, Real.cos_pi]
    norm_num
  have hpi := Real.pi_pos
  refine ⟨hc, ?_, ht, ?_, ?_, ?_⟩
  · rw [crossPairVec_true]
    refine HasDerivAt.congr_deriv (HasDerivAt.prodMk stdCrossAngle_hasDerivAt_half.cos
      stdCrossAngle_hasDerivAt_half.sin) ?_
    rw [stdCrossAngle_half, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp
  · rw [twistBandVec_eq]
    have hθ := TwistSanity.hasDerivAt_turnsAngle_half 1
    refine HasDerivAt.congr_deriv (HasDerivAt.prodMk (hθ.cos.div_const 2) (hθ.sin.div_const 2)) ?_
    rw [turnsAngle_one_half, Real.sin_pi, Real.cos_pi]
    ext <;> simp; ring
  · rw [hc, angleRate]; simp; positivity
  · rw [ht, angleRate]; simp; positivity

/-- The mirror: for the crossing of sign `false` the pair of strands turns clockwise seen from
above (`angleRate` `-6π < 0`), the opposite sense to the standard twist. -/
theorem crossing_false_opposite_sense (d₀ d₁ : Bool) :
    crossPairVec false d₀ d₁ (1 / 2) = (0, -1) ∧
      HasDerivAt (crossPairVec false d₀ d₁) (-(6 * Real.pi), 0) (1 / 2) ∧
      angleRate (crossPairVec false d₀ d₁ (1 / 2)) (-(6 * Real.pi), 0) < 0 := by
  have hc : crossPairVec false d₀ d₁ (1 / 2) = (0, -1) := by
    rw [crossPairVec_false]
    show (Real.cos (stdCrossAngle (1 / 2)), -Real.sin (stdCrossAngle (1 / 2))) = _
    rw [stdCrossAngle_half, Real.sin_pi_div_two, Real.cos_pi_div_two]
  have hpi := Real.pi_pos
  refine ⟨hc, ?_, ?_⟩
  · rw [crossPairVec_false]
    refine HasDerivAt.congr_deriv (HasDerivAt.prodMk stdCrossAngle_hasDerivAt_half.cos
      stdCrossAngle_hasDerivAt_half.sin.neg) ?_
    rw [stdCrossAngle_half, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp
  · rw [hc, angleRate]; simp; positivity

/-! ## SIDE -/

/-- SIDE. At every point of the plane, the `y` component of `∂p/∂t × ∂p/∂s` of each strand of the
standard crossing is `1/2`: the preferred side faces the front `y > 0` all along each strand. -/
theorem crossReal_normal_y (ε : Bool) (i : Fin 2) (d : Bool) (q : ℝ × ℝ) :
    (fderiv ℝ (crossReal ε i d) q (1, 0)).2.2 * (fderiv ℝ (crossReal ε i d) q (0, 1)).1 -
      (fderiv ℝ (crossReal ε i d) q (1, 0)).1 * (fderiv ℝ (crossReal ε i d) q (0, 1)).2.2 =
        1 / 2 := by
  rw [(hasFDerivAt_crossReal ε i d q).fderiv]
  simp
  linear_combination (1 / 2 : ℝ) * dirSign_sq d

end RibbonTangle.CrossingSanity
