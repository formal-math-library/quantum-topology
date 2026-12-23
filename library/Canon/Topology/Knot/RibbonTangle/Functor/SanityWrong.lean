import Canon.Topology.Knot.RibbonTangle.Functor.SanityCupCap
import Canon.Topology.Knot.RibbonTangle.Functor.SanityCrossing
import Canon.Topology.Knot.RibbonTangle.Functor.SanityTwist
import Canon.Topology.Knot.RibbonTangle.Functor.SanityUnseen

/-!
# Wrong versions of the four tests, each shown to fail a named companion statement

Record of wrong versions of `RibbonTangle.stdCupPoint`, `RibbonTangle.stdCapPoint`,
`RibbonTangle.stdCrossPoint`, `RibbonTangle.stdTwistPoint` and of the tests built from them
(`Canon.Topology.Knot.RibbonTangle.Functor`). For each wrong version: a definition of the wrong
formula or test (or a reference to the one already stated in a sanity file), and a theorem whose
statement is a NAMED statement of a companion file with the wrong version substituted, negated
and proved. The first line of each docstring names the statement that captures the wrong version.

Wrong versions W1 to W24:
* the four clamp formulas, built from the piecewise linear clamp (W1 to W4);
* the twist with angle `-2π·` (W5), `6π·` (W6), `π·` (W7) and `0` (W8); the crossing with the
  two signs exchanged (W9) and with angle `0` (W10); a smooth cup with height `1 - 2t` near
  `t = 0` (near `t = 1` its height is `t`) (W11); a cup with its ends on exchanged slots (W12);
  the cap equal to the cup (W13);
* the twist in the opposite sense by negating `y` (W14); by two full turns
  (W15); about a moving core, another representative of the twist (W16); the crossing that
  ignores its sign (W17), with no exchange of slots (W18), with height `t` for downward strands
  (W19); a cup driven by a flat step in `t` (W20); a cup leaving the plane `y = 0` (W21); a test
  weakened to `True` (W22 to W24).
W5 and W14 are ONE function (`twistNegPoint_eq_twistMirrorPoint`): W1 to W24 are 23 distinct
wrong versions.

Further wrong versions (W25 to W35): the crossing by three half turns (W25), by five half turns
(W26) and by minus three half turns (W27); the directions exchanged in the crossing test (W28);
the strand numbers exchanged (W29); a crossing strand carrying a full twist of its own band
(W30); the other cap, with the two reversals dropped (W31); a cup (W32) and a cap (W33) with the
transverse parameter alone reversed; the twist over slot `1` (W34); the cup test with the formula
clause dropped (W35). So 23 + 11 = 34 distinct wrong versions are captured here.

Further captures of earlier wrong versions: W6 against `turnsTangle_isStdTwist_iff`
(`w6_twistSixPi_turns`); W7 by `¬ ∃ T, IsHalfTwist T` (`w7_halfTwist_none`); W9
(`w9_crossSwap_sense`) and W5 = W14 (`w5_twistNeg_sense`) against the joint sense statement
`crossing_twist_same_sense`.

NOT AMONG THE WRONG VERSIONS:
* A real curl of the twist (a kink of the core, band facing the front, height not monotone in
  `t`). W16 is not one: its height is `t` and its core only moves sideways, so it is isotopic to
  the standard twist. A curl is not written here as an explicit formula; it would fail
  `RibbonTangle.TwistSanity.stdTwistPoint_core_vertical`.
* The cup test with `annuli = 0` dropped. It is captured by `cup_shape` only through a
  ribbon tangle that has a band and an annulus; no such tangle is constructed in the companions,
  so this wrong version is not recorded here.

NOT CAPTURED:
* `β` and `β⁻¹` exchanged in the field `map_crossing` of `RibbonTangleFunctor`.
* The inverse twist in the field `map_twist` of `RibbonTangleFunctor`.
Both change only the target of a field, not a test or a formula, so no companion of the
definitions can fail. They are captured only by a member of `RibbonTangleFunctor` over a ribbon
category whose twist has order not dividing `4`, which needs the Reshetikhin–Turaev theorem
itself.

Original citation: Turaev, Quantum Invariants of Knots and 3-Manifolds.
See more: Brochier, Virtual tangles and fiber functors, arXiv:1602.03080, Definition 1.2; Theorem 1.3
(after Reshetikhin and Turaev, 1990).
-/

open Set Topology Filter
open scoped unitInterval

noncomputable section

namespace RibbonTangle.Mutants

/-! ## W1 to W4: the clamp formulas -/

/-- Captured by `RibbonTangle.CupCap.exists_isStdCup`.
W1, the clamp formula of the cup (`CupCap.oldStdCupPoint`, test `CupCap.IsOldStdCup`): no ribbon
tangle with the ends of `map_cup` passes it. -/
theorem w1_oldCup {Lab : Type*} (a : Lab) :
    ¬ ∃ T : RibbonTangle Lab, T.source = [] ∧ T.target = [(a, false), (a, true)] ∧
      CupCap.IsOldStdCup T :=
  fun ⟨T, _, _, h⟩ => CupCap.not_isOldStdCup T h

/-- Captured by `RibbonTangle.CupCap.exists_isStdCap`.
W2, the clamp formula of the cap (`CupCap.oldStdCapPoint`, test `CupCap.IsOldStdCap`). -/
theorem w2_oldCap {Lab : Type*} (a : Lab) :
    ¬ ∃ T : RibbonTangle Lab, T.source = [(a, true), (a, false)] ∧ T.target = [] ∧
      CupCap.IsOldStdCap T :=
  fun ⟨T, _, _, h⟩ => CupCap.not_isOldStdCap T h

/-- Captured by `RibbonTangle.CrossingSanity.exists_isStdCrossing`.
W3, the clamp formula of the crossing (`CrossingSanity.clampCrossPoint`, test
`CrossingSanity.IsClampCrossing`), for each of the eight choices of `ε d₀ d₁`. -/
theorem w3_oldCrossing {Lab : Type*} (a b : Lab) (ε d₀ d₁ : Bool) :
    ¬ ∃ T : RibbonTangle Lab, T.source = [(a, d₀), (b, d₁)] ∧
      T.target = [(b, d₁), (a, d₀)] ∧ CrossingSanity.IsClampCrossing T ε d₀ d₁ :=
  fun ⟨T, _, _, h⟩ => CrossingSanity.not_isClampCrossing T ε d₀ d₁ h

/-- Captured by `RibbonTangle.TwistSanity.exists_isStdTwist`.
W4, the clamp formula of the twist (`TwistSanity.clampTwistPoint`, test
`TwistSanity.IsClampTwist`). -/
theorem w4_oldTwist {Lab : Type*} (a : Lab) :
    ¬ ∃ T : RibbonTangle Lab, T.source = [(a, true)] ∧ T.target = [(a, true)] ∧
      TwistSanity.IsClampTwist T :=
  fun ⟨T, _, _, h⟩ => TwistSanity.not_isClampTwist T h

/-! ## Twists -/

/-- A formula that agrees on `I × I` with the band turning `n` times has, for the edge `s = 1` at
`t = 1/2`, no slope other than `3πn cos(nπ)`. -/
theorem edge_y_slope {F : I × I → ℝ × ℝ × ℝ} (n : ℤ)
    (hF : ∀ p : I × I, F p = TwistSanity.turnsMap n ((p.1 : ℝ), (p.2 : ℝ))) {D : ℝ}
    (hD : HasDerivAt (fun t : ℝ => (F (projIcc 0 1 zero_le_one t, 1)).2.1) D (1 / 2)) :
    D = 3 * Real.pi * n * Real.cos (n * Real.pi) := by
  have he := TwistSanity.eventuallyEq_projIcc hF 1 (fun x => x.2.1)
  simp only [Set.Icc.coe_one] at he
  exact hD.unique ((TwistSanity.hasDerivAt_turnsMap_edge_y n).congr_of_eventuallyEq he)

/-- W5: the twist with angle `-2π · Real.smoothTransition (3t - 1)` (one turn the other way).
It is the same function as W14, `twistMirrorPoint` (`twistNegPoint_eq_twistMirrorPoint`). -/
def twistNegPoint (p : I × I) : ℝ × ℝ × ℝ :=
  (Real.cos (-(2 * Real.pi) * Real.smoothTransition (3 * (p.1 : ℝ) - 1)) *
      (((p.2 : ℝ) - 1 / 2) / 2),
    Real.sin (-(2 * Real.pi) * Real.smoothTransition (3 * (p.1 : ℝ) - 1)) *
      (((p.2 : ℝ) - 1 / 2) / 2),
    (p.1 : ℝ))

/-- Captured by `RibbonTangle.TwistSanity.stdTwistPoint_edge_y_hasDerivAt`.
W5, angle `-2π·`: the edge `s = 1` rises in `y` at `t = 1/2` (slope `3π`), not `-3π`. -/
theorem w5_twistNeg :
    ¬ HasDerivAt (fun t : ℝ => (twistNegPoint (projIcc 0 1 zero_le_one t, 1)).2.1)
      (-(3 * Real.pi)) (1 / 2) := by
  intro h
  have := edge_y_slope (-1) (fun p => by
    simp only [twistNegPoint, TwistSanity.turnsMap, TwistSanity.turnsAngle]; push_cast; ring_nf) h
  simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, Real.cos_neg, Real.cos_pi] at this
  linarith [Real.pi_pos]

/-- The horizontal direction of the band of W5 at height `t` (`t` clamped to `[0, 1]`): the
vector from its edge `s = 0` to its edge `s = 1`, as `CrossingSanity.twistBandVec` is for the
standard twist. -/
def twistNegBandVec (t : ℝ) : ℝ × ℝ :=
  ((twistNegPoint (projIcc 0 1 zero_le_one t, 1)).1 -
      (twistNegPoint (projIcc 0 1 zero_le_one t, 0)).1,
    (twistNegPoint (projIcc 0 1 zero_le_one t, 1)).2.1 -
      (twistNegPoint (projIcc 0 1 zero_le_one t, 0)).2.1)

/-- Captured by `RibbonTangle.CrossingSanity.crossing_twist_same_sense`, with the band vector of
W5 (angle `-2π·`, `twistNegBandVec`) in place of that of the standard twist: the joint sense
statement fails. Conjunct 4 fails (the band vector of W5 moves with velocity `(0, 6π)`, so its
`y` component would have to have two slopes at `t = 1/2`); conjunct 6 fails with it. -/
theorem w5_twistNeg_sense (d₀ d₁ : Bool) :
    ¬ (CrossingSanity.crossPairVec true d₀ d₁ (1 / 2) = (0, 1) ∧
      HasDerivAt (CrossingSanity.crossPairVec true d₀ d₁) (-(6 * Real.pi), 0) (1 / 2) ∧
      twistNegBandVec (1 / 2) = (-(1 / 2), 0) ∧
      HasDerivAt twistNegBandVec (0, -(6 * Real.pi)) (1 / 2) ∧
      0 < CrossingSanity.angleRate (CrossingSanity.crossPairVec true d₀ d₁ (1 / 2))
        (-(6 * Real.pi), 0) ∧
      0 < CrossingSanity.angleRate (twistNegBandVec (1 / 2)) (0, -(6 * Real.pi))) := by
  rintro ⟨-, -, -, h4, -, -⟩
  apply w5_twistNeg
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
    (p := twistNegBandVec (1 / 2))).comp_hasDerivAt (1 / 2 : ℝ) h4
  have h' := h.const_mul (1 / 2 : ℝ)
  have e : (fun t : ℝ => (twistNegPoint (projIcc 0 1 zero_le_one t, 1)).2.1) =
      fun t => 1 / 2 * (Prod.snd ∘ twistNegBandVec) t := by
    funext t
    simp only [Function.comp, twistNegBandVec, twistNegPoint, Set.Icc.coe_one, Set.Icc.coe_zero]
    ring
  rw [e]
  refine h'.congr_deriv ?_
  simp only [ContinuousLinearMap.coe_snd']
  ring

/-- W6: the twist with angle `6π · Real.smoothTransition (3t - 1)` (three turns). -/
def twistSixPiPoint (p : I × I) : ℝ × ℝ × ℝ :=
  (Real.cos (6 * Real.pi * Real.smoothTransition (3 * (p.1 : ℝ) - 1)) *
      (((p.2 : ℝ) - 1 / 2) / 2),
    Real.sin (6 * Real.pi * Real.smoothTransition (3 * (p.1 : ℝ) - 1)) *
      (((p.2 : ℝ) - 1 / 2) / 2),
    (p.1 : ℝ))

/-- Captured by `RibbonTangle.TwistSanity.stdTwistPoint_edge_y_hasDerivAt`, as a difference of
values only: W6, angle `6π·`, has slope `-9π` at `t = 1/2`, not `-3π` (the same sign). The real
captures of W6 are `w6_twistSixPi_turns` below, `TwistSanity.turnsTangle_three_not_isStdTwist`
and the blind `SanityBlind.twist_single_turn`. -/
theorem w6_twistSixPi :
    ¬ HasDerivAt (fun t : ℝ => (twistSixPiPoint (projIcc 0 1 zero_le_one t, 1)).2.1)
      (-(3 * Real.pi)) (1 / 2) := by
  intro h
  have := edge_y_slope 3 (fun p => by
    simp only [twistSixPiPoint, TwistSanity.turnsMap, TwistSanity.turnsAngle]; push_cast; ring_nf)
    h
  rw [Real.cos_int_mul_pi] at this
  norm_num at this

/-- The twist test with the formula of W6. -/
def IsTwistSixPi {Lab : Type*} (T : RibbonTangle Lab) : Prop :=
  T.bands = 1 ∧ T.annuli = 0 ∧
    ∀ (b : Fin T.bands) (p : I × I), T.toFun (.inl (b, p)) = twistSixPiPoint p

/-- Captured by `RibbonTangle.TwistSanity.turnsTangle_isStdTwist_iff`, with the test of W6 in
place of `IsStdTwist`: among the tangles `turnsTangle a n` it is the one with `n = 3`, not the
one with `n = 1`, that passes the test of W6. -/
theorem w6_twistSixPi_turns {Lab : Type*} (a : Lab) :
    ¬ ∀ n : ℤ, IsTwistSixPi (TwistSanity.turnsTangle a n) ↔ n = 1 := by
  intro h
  have h3 : IsTwistSixPi (TwistSanity.turnsTangle a 3) :=
    ⟨rfl, rfl, fun b p => by
      show TwistSanity.turnsMap 3 ((p.1 : ℝ), (p.2 : ℝ)) = twistSixPiPoint p
      simp only [twistSixPiPoint, TwistSanity.turnsMap, TwistSanity.turnsAngle]
      push_cast
      ring_nf⟩
  have := (h 3).1 h3
  norm_num at this

/-- W7: the twist with angle `π · Real.smoothTransition (3t - 1)` (half a turn). -/
def twistHalfPoint (p : I × I) : ℝ × ℝ × ℝ :=
  (Real.cos (Real.pi * Real.smoothTransition (3 * (p.1 : ℝ) - 1)) * (((p.2 : ℝ) - 1 / 2) / 2),
    Real.sin (Real.pi * Real.smoothTransition (3 * (p.1 : ℝ) - 1)) * (((p.2 : ℝ) - 1 / 2) / 2),
    (p.1 : ℝ))

/-- Captured by `RibbonTangle.TwistSanity.stdTwistPoint_midTop`, as a difference of values only:
W7, angle `π·`, is at `(0, 1/4, 1/2)` at `(t, s) = (1/2, 1)`, not at `(-1/4, 0, 1/2)`. The real
capture is `w7_halfTwist_none`: no ribbon tangle passes the test of W7 at all. -/
theorem w7_twistHalf : ¬ twistHalfPoint TwistSanity.midTop = (-1 / 4, 0, 1 / 2) := by
  intro h
  have hx := congrArg Prod.fst h
  simp only [twistHalfPoint, TwistSanity.midTop, Set.Icc.coe_one,
    show (3 : ℝ) * (1 / 2) - 1 = 1 / 2 by norm_num, Real.smoothTransition_half] at hx
  rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two] at hx
  norm_num at hx

/-- The twist test with the formula of W7. -/
def IsHalfTwist {Lab : Type*} (T : RibbonTangle Lab) : Prop :=
  T.bands = 1 ∧ T.annuli = 0 ∧
    ∀ (b : Fin T.bands) (p : I × I), T.toFun (.inl (b, p)) = twistHalfPoint p

/-- Captured by `RibbonTangle.TwistSanity.exists_isStdTwist` (and the blind
`SanityBlind.twist_exists`), with the test of W7: no ribbon tangle at all passes it. Its top end
`t = 1` is `s ↦ (-w(s), 0, 1)`, traversed towards decreasing `x` at the top level, which is no
standard end that leaves the slab upwards (`ribbonEnd k true 1`) and is not on the bottom level. -/
theorem w7_halfTwist_none {Lab : Type*} : ¬ ∃ T : RibbonTangle Lab, IsHalfTwist T := by
  rintro ⟨T, hb, -, hT⟩
  let b : Fin T.bands := ⟨0, by omega⟩
  have hv : ∀ s : I, T.toFun (.inl (b, 1, s)) = (-(((s : ℝ) - 1 / 2) / 2), 0, 1) := by
    intro s
    rw [hT]
    have h : Real.smoothTransition (3 * (1 : ℝ) - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [twistHalfPoint, Set.Icc.coe_one]
    rw [h]
    simp
  have key := T.slot_spec b true
  rcases hk : T.slot (b, true) with k | k <;> rw [hk] at key
  · obtain ⟨-, h2⟩ := key
    have h20 : T.toFun (.inl (b, 1, 0)) = ribbonEnd k (!true) 0 0 := h2 0
    have e := congrArg (fun q => q.2.2) (h20.symm.trans (hv 0))
    simp [ribbonEnd] at e
  · obtain ⟨-, h2⟩ := key
    have h20 : T.toFun (.inl (b, 1, 0)) = ribbonEnd k true 1 0 := h2 0
    have h21 : T.toFun (.inl (b, 1, 1)) = ribbonEnd k true 1 1 := h2 1
    have e0 := congrArg Prod.fst (h20.symm.trans (hv 0))
    have e1 := congrArg Prod.fst (h21.symm.trans (hv 1))
    simp [ribbonEnd] at e0 e1
    linarith

/-- The twist with angle `0` (no turn): the zero-turn formula `TwistSanity.zeroTurnPoint` of
the twist's sanity file, under the name of this record. -/
def twistZeroPoint (p : I × I) : ℝ × ℝ × ℝ := TwistSanity.zeroTurnPoint p

/-- Captured by `RibbonTangle.TwistSanity.stdTwistPoint_edge_y_hasDerivAt`.
W8, angle `0`: the slope of the edge at `t = 1/2` is `0`, not `-3π`. -/
theorem w8_twistZero :
    ¬ HasDerivAt (fun t : ℝ => (twistZeroPoint (projIcc 0 1 zero_le_one t, 1)).2.1)
      (-(3 * Real.pi)) (1 / 2) := by
  intro h
  have := edge_y_slope 0 (fun p => by
    simp [twistZeroPoint, TwistSanity.zeroTurnPoint, TwistSanity.turnsMap,
      TwistSanity.turnsAngle]) h
  simp at this

/-- W14 (blind list 3): the twist turned the other way by negating the `y` coordinate,
`(cos θ · w, -sin θ · w, t)`. It is the same function as W5 (`twistNegPoint_eq_twistMirrorPoint`),
so it is not counted as a distinct wrong version. -/
def twistMirrorPoint (p : I × I) : ℝ × ℝ × ℝ :=
  ((stdTwistPoint p).1, -(stdTwistPoint p).2.1, (stdTwistPoint p).2.2)

/-- W5 and W14 are one function: `(cos(-θ) w, sin(-θ) w, t) = (cos θ w, -sin θ w, t)`. -/
theorem twistNegPoint_eq_twistMirrorPoint : twistNegPoint = twistMirrorPoint := by
  funext p
  simp only [twistNegPoint, twistMirrorPoint, stdTwistPoint, neg_mul, Real.cos_neg, Real.sin_neg]

/-- Captured by `RibbonTangle.TwistSanity.stdTwistPoint_edge_y_hasDerivAt`.
W14, the mirror twist (= W5): the slope of the edge at `t = 1/2` is `3π`, not `-3π`. -/
theorem w14_twistMirror :
    ¬ HasDerivAt (fun t : ℝ => (twistMirrorPoint (projIcc 0 1 zero_le_one t, 1)).2.1)
      (-(3 * Real.pi)) (1 / 2) := by
  rw [← twistNegPoint_eq_twistMirrorPoint]
  exact w5_twistNeg

/-- The twist by two full turns, angle `4π · Real.smoothTransition (3t - 1)`. -/
def twistFourPiPoint (p : I × I) : ℝ × ℝ × ℝ :=
  (Real.cos (4 * Real.pi * Real.smoothTransition (3 * (p.1 : ℝ) - 1)) *
      (((p.2 : ℝ) - 1 / 2) / 2),
    Real.sin (4 * Real.pi * Real.smoothTransition (3 * (p.1 : ℝ) - 1)) *
      (((p.2 : ℝ) - 1 / 2) / 2),
    (p.1 : ℝ))

/-- Captured by `RibbonTangle.TwistSanity.stdTwistPoint_edge_y_hasDerivAt`.
W15, two turns: the slope of the edge at `t = 1/2` is `6π`, not `-3π`. -/
theorem w15_twistFourPi :
    ¬ HasDerivAt (fun t : ℝ => (twistFourPiPoint (projIcc 0 1 zero_le_one t, 1)).2.1)
      (-(3 * Real.pi)) (1 / 2) := by
  intro h
  have := edge_y_slope 2 (fun p => by
    simp only [twistFourPiPoint, TwistSanity.turnsMap, TwistSanity.turnsAngle]
    push_cast; ring_nf) h
  rw [Real.cos_int_mul_pi] at this
  norm_num at this
  linarith [Real.pi_pos]

/-- W16 (blind list 14): the twist about a moving core, another representative of the twist (not
a curl: its height is `t` and its core only moves sideways, to `x = sin (θ/2) / 4` and back). -/
def twistMovingCorePoint (p : I × I) : ℝ × ℝ × ℝ :=
  ((stdTwistPoint p).1 + Real.sin (Real.pi * Real.smoothTransition (3 * (p.1 : ℝ) - 1)) / 4,
    (stdTwistPoint p).2.1, (stdTwistPoint p).2.2)

/-- Captured by `RibbonTangle.TwistSanity.stdTwistPoint_core_vertical`.
W16, the moving core: at `t = 1/2` the core is at `x = 1/4`, off the vertical axis. -/
theorem w16_twistMovingCore :
    ¬ ∀ t : I, twistMovingCorePoint (t, ⟨1 / 2, by norm_num, by norm_num⟩) = (0, 0, (t : ℝ)) := by
  intro h
  have hx := congrArg Prod.fst (h ⟨1 / 2, by norm_num, by norm_num⟩)
  simp only [twistMovingCorePoint, stdTwistPoint,
    show (3 : ℝ) * (1 / 2) - 1 = 1 / 2 by norm_num, Real.smoothTransition_half] at hx
  rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two] at hx
  norm_num at hx

/-- W34: the twist over slot `1` of each level instead of slot `0`. -/
def twistSlotPoint (p : I × I) : ℝ × ℝ × ℝ :=
  ((stdTwistPoint p).1 + 1, (stdTwistPoint p).2.1, (stdTwistPoint p).2.2)

/-- The twist test with the formula of W34. -/
def IsTwistSlot {Lab : Type*} (T : RibbonTangle Lab) : Prop :=
  T.bands = 1 ∧ T.annuli = 0 ∧
    ∀ (b : Fin T.bands) (p : I × I), T.toFun (.inl (b, p)) = twistSlotPoint p

/-- Captured by `RibbonTangle.TwistSanity.exists_isStdTwist` (blind `SanityBlind.twist_shape`).
W34, the twist over slot `1`: its end `t = 0` is the standard end of slot `1` of the bottom level,
so no ribbon tangle with the ends `[(a, true)]` of `map_twist` (one slot per level) passes it. -/
theorem w34_twistSlot {Lab : Type*} (a : Lab) :
    ¬ ∃ T : RibbonTangle Lab, T.source = [(a, true)] ∧ T.target = [(a, true)] ∧
      IsTwistSlot T := by
  rintro ⟨T, hs, -, hb, -, hT⟩
  let b : Fin T.bands := ⟨0, by omega⟩
  obtain ⟨k, -, hk, -⟩ := SanityBlind.end_bot_aux T b false 0 rfl 1 (fun s => by
    rw [hT, twistSlotPoint, SanityBlind.twist_val0_aux]
    simp only [ribbonEnd, Nat.cast_zero, Nat.cast_one, Bool.not_false, Prod.mk.injEq, and_true]
    ring)
  have hl : T.source.length = 1 := by rw [hs]; rfl
  have := k.isLt
  omega

/-! ## Crossings -/

/-- W9: the crossing with the two signs exchanged: band `0` in front for `ε = true`. -/
def crossSwapPoint (ε : Bool) (i : Fin 2) (d : Bool) (p : I × I) : ℝ × ℝ × ℝ :=
  ((1 / 2 + (if i = 0 then -1 else 1) * Real.cos (stdCrossAngle (stdCrossHeight d p.1)) / 2) +
      (if d then 1 else -1) * ((p.2 : ℝ) - 1 / 2) / 2,
    (if decide (i = 0) = ε then 1 else -1) * Real.sin (stdCrossAngle (stdCrossHeight d p.1)) / 2,
    stdCrossHeight d p.1)

/-- W9 is the standard crossing of the other sign: it only exchanges the two signs. -/
theorem crossSwapPoint_eq (ε : Bool) (i : Fin 2) (d : Bool) (p : I × I) :
    crossSwapPoint ε i d p = stdCrossPoint (!ε) i d p := by
  simp only [crossSwapPoint, stdCrossPoint]
  cases ε <;> fin_cases i <;> simp

/-- Captured by `RibbonTangle.CrossingSanity.stdCrossPoint_true_one_mid_y`.
W9, signs exchanged: for `ε = true` the core of strand `1` is at `y = -1/2` at mid height. -/
theorem w9_crossSwap :
    ¬ ∀ d : Bool,
      (crossSwapPoint true 1 d (CrossingSanity.half, CrossingSanity.half)).2.1 = 1 / 2 := by
  intro h
  have := h true
  simp only [crossSwapPoint, CrossingSanity.half] at this
  rw [CrossingSanity.stdCrossHeight_half, CrossingSanity.stdCrossAngle_half,
    Real.sin_pi_div_two] at this
  norm_num at this

/-- At height `1/2` the clamped parameter `projIcc 0 1 (stdCrossHeight d (1/2))` is
`CrossingSanity.half`. -/
theorem projIcc_stdCrossHeight_half (d : Bool) :
    projIcc 0 1 zero_le_one (stdCrossHeight d (1 / 2)) = CrossingSanity.half := by
  rw [CrossingSanity.stdCrossHeight_half]
  exact Set.projIcc_of_mem _ ⟨by norm_num, by norm_num⟩

/-- The vector from the core of strand `0` to the core of strand `1` of W9 with `ε = true`, at
height `z` (the parameter clamped to `[0, 1]`), as `CrossingSanity.crossPairVec` is for the
standard crossing. -/
def crossSwapPairVec (d₀ d₁ : Bool) (z : ℝ) : ℝ × ℝ :=
  ((crossSwapPoint true 1 d₁ (projIcc 0 1 zero_le_one (stdCrossHeight d₁ z),
        CrossingSanity.half)).1 -
      (crossSwapPoint true 0 d₀ (projIcc 0 1 zero_le_one (stdCrossHeight d₀ z),
        CrossingSanity.half)).1,
    (crossSwapPoint true 1 d₁ (projIcc 0 1 zero_le_one (stdCrossHeight d₁ z),
        CrossingSanity.half)).2.1 -
      (crossSwapPoint true 0 d₀ (projIcc 0 1 zero_le_one (stdCrossHeight d₀ z),
        CrossingSanity.half)).2.1)

theorem crossSwapPairVec_half (d₀ d₁ : Bool) : crossSwapPairVec d₀ d₁ (1 / 2) = (0, -1) := by
  obtain ⟨-, -, f1, f0⟩ := CrossingSanity.stdCrossPoint_mid_core d₀ d₁
  simp only [crossSwapPairVec, projIcc_stdCrossHeight_half, crossSwapPoint_eq, Bool.not_true, f1,
    f0]
  norm_num

/-- Captured by `RibbonTangle.CrossingSanity.crossing_twist_same_sense`, with the pair vector of
W9 (`crossSwapPairVec`, built from `crossSwapPoint true`) in place of that of the standard
crossing of sign `true`: the joint sense statement fails. Conjunct 1 fails (the pair vector of W9
at height `1/2` is `(0, -1)`, not `(0, 1)`); conjunct 5 fails with it. -/
theorem w9_crossSwap_sense (d₀ d₁ : Bool) :
    ¬ (crossSwapPairVec d₀ d₁ (1 / 2) = (0, 1) ∧
      HasDerivAt (crossSwapPairVec d₀ d₁) (-(6 * Real.pi), 0) (1 / 2) ∧
      CrossingSanity.twistBandVec (1 / 2) = (-(1 / 2), 0) ∧
      HasDerivAt CrossingSanity.twistBandVec (0, -(6 * Real.pi)) (1 / 2) ∧
      0 < CrossingSanity.angleRate (crossSwapPairVec d₀ d₁ (1 / 2)) (-(6 * Real.pi), 0) ∧
      0 < CrossingSanity.angleRate (CrossingSanity.twistBandVec (1 / 2)) (0, -(6 * Real.pi))) := by
  rintro ⟨h1, -⟩
  rw [crossSwapPairVec_half] at h1
  norm_num [Prod.ext_iff] at h1

/-- Captured by `RibbonTangle.CrossingSanity.stdCrossPoint_true_one_mid_y`.
W10, the flat crossing (angle `0`, `CrossingSanity.flatCrossPoint`): at mid height the core of
strand `1` is at `y = 0`. -/
theorem w10_crossFlat :
    ¬ ∀ d : Bool,
      (CrossingSanity.flatCrossPoint true 1 d (CrossingSanity.half, CrossingSanity.half)).2.1 =
        1 / 2 := by
  intro h
  have := h true
  simp [CrossingSanity.flatCrossPoint] at this

/-- W17 (blind list 6): the crossing that ignores its sign: strand `1` in front for both signs. -/
def crossNoSignPoint (_ε : Bool) (i : Fin 2) (d : Bool) (p : I × I) : ℝ × ℝ × ℝ :=
  ((1 / 2 + (if i = 0 then -1 else 1) * Real.cos (stdCrossAngle (stdCrossHeight d p.1)) / 2) +
      (if d then 1 else -1) * ((p.2 : ℝ) - 1 / 2) / 2,
    (if i = 0 then -1 else 1) * Real.sin (stdCrossAngle (stdCrossHeight d p.1)) / 2,
    stdCrossHeight d p.1)

/-- Captured by `RibbonTangle.CrossingSanity.stdCrossPoint_false_one_mid_y`.
W17, sign ignored: for `ε = false` the core of strand `1` is at `y = 1/2`, not `-1/2`. -/
theorem w17_crossNoSign :
    ¬ ∀ d : Bool,
      (crossNoSignPoint false 1 d (CrossingSanity.half, CrossingSanity.half)).2.1 =
        -(1 / 2) := by
  intro h
  have := h true
  simp only [crossNoSignPoint, CrossingSanity.half] at this
  rw [CrossingSanity.stdCrossHeight_half, CrossingSanity.stdCrossAngle_half,
    Real.sin_pi_div_two] at this
  norm_num at this

/-- W18 (blind list 7): the crossing with no exchange of slots: strand `i` rises over its own
slot `i`, pushed to the front or the back in between and back to `y = 0` at the top. -/
def crossNoExPoint (ε : Bool) (i : Fin 2) (d : Bool) (p : I × I) : ℝ × ℝ × ℝ :=
  (((i : ℕ) : ℝ) + (if d then 1 else -1) * ((p.2 : ℝ) - 1 / 2) / 2,
    (if decide (i = 0) = ε then -1 else 1) *
      Real.sin (2 * stdCrossAngle (stdCrossHeight d p.1)) / 4,
    stdCrossHeight d p.1)

/-- Captured by `RibbonTangle.CrossingSanity.stdCrossPoint_high`.
W18, no exchange: near the top, strand `0` is over slot `0`, not over slot `1`. -/
theorem w18_crossNoEx :
    ¬ ∀ (ε : Bool) (i : Fin 2) (d : Bool) (p : I × I), 2 / 3 ≤ stdCrossHeight d p.1 →
      crossNoExPoint ε i d p =
        (((i.rev : ℕ) : ℝ) + (if d then 1 else -1) * ((p.2 : ℝ) - 1 / 2) / 2, 0,
          stdCrossHeight d p.1) := by
  intro h
  have := congrArg Prod.fst (h true 0 true (1, 0) (by norm_num [stdCrossHeight]))
  simp [crossNoExPoint] at this

/-- W19 (blind list 8): the crossing whose strands all use the height `t`, the direction `d`
ignored in the height. -/
def crossHeightTPoint (ε : Bool) (i : Fin 2) (d : Bool) (p : I × I) : ℝ × ℝ × ℝ :=
  ((1 / 2 + (if i = 0 then -1 else 1) * Real.cos (stdCrossAngle p.1) / 2) +
      (if d then 1 else -1) * ((p.2 : ℝ) - 1 / 2) / 2,
    (if decide (i = 0) = ε then -1 else 1) * Real.sin (stdCrossAngle p.1) / 2,
    (p.1 : ℝ))

/-- Captured by `RibbonTangle.CrossingSanity.stdCrossPoint_bottom`.
W19, height `t` for a downward strand: its bottom end `t = 1` is at height `1`, not `0`. -/
theorem w19_crossHeightT :
    ¬ ∀ (ε : Bool) (i : Fin 2) (d e : Bool), e = !d → ∀ (t s : I),
      |(t : ℝ) - (if e then 1 else 0)| < 1 / 3 →
        crossHeightTPoint ε i d (t, s) =
          ribbonEnd i (!e) |(t : ℝ) - (if e then 1 else 0)| s := by
  intro h
  have := congrArg (fun x => x.2.2) (h true 0 false true rfl 1 0 (by norm_num))
  simp [crossHeightTPoint, ribbonEnd] at this

/-- W25 to W27, and the standard crossing for `k = 1`: the crossing whose pair of strands turns
by `k` half turns, angle `k · stdCrossAngle z`. For odd `k` it has the ends of the standard
crossing. -/
def crossTurnsPoint (k : ℝ) (ε : Bool) (i : Fin 2) (d : Bool) (p : I × I) : ℝ × ℝ × ℝ :=
  ((1 / 2 + (if i = 0 then -1 else 1) *
        Real.cos (k * stdCrossAngle (stdCrossHeight d p.1)) / 2) +
      (if d then 1 else -1) * ((p.2 : ℝ) - 1 / 2) / 2,
    (if decide (i = 0) = ε then -1 else 1) *
      Real.sin (k * stdCrossAngle (stdCrossHeight d p.1)) / 2,
    stdCrossHeight d p.1)

/-- With `k = 1` the formula is the standard crossing. -/
theorem crossTurnsPoint_one : crossTurnsPoint 1 = stdCrossPoint := by
  funext ε i d p
  simp [crossTurnsPoint, stdCrossPoint]

/-- Captured by `RibbonTangle.CrossingSanity.stdCrossPoint_true_one_mid_y`.
W25, the crossing by three half turns (`k = 3`): for `ε = true` the core of strand `1` is at
`y = -1/2` at mid height (`sin (3π/2) = -1`). -/
theorem w25_crossThreeHalf :
    ¬ ∀ d : Bool,
      (crossTurnsPoint 3 true 1 d (CrossingSanity.half, CrossingSanity.half)).2.1 = 1 / 2 := by
  intro h
  have := h true
  simp only [crossTurnsPoint, CrossingSanity.half] at this
  rw [CrossingSanity.stdCrossHeight_half, CrossingSanity.stdCrossAngle_half,
    show (3 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_two] at this
  norm_num at this

/-- The `x` coordinate of the core of strand `1` of `crossTurnsPoint k`, as a function of the
height, has derivative `-sin (kπ/2) · k · 6π / 2` at height `1/2`. -/
theorem crossTurns_one_mid_x_hasDerivAt (k : ℝ) (ε d : Bool) :
    HasDerivAt
      (fun z : ℝ => (crossTurnsPoint k ε 1 d
        (projIcc 0 1 zero_le_one (stdCrossHeight d z), CrossingSanity.half)).1)
      (-Real.sin (k * (Real.pi / 2)) * (k * (6 * Real.pi)) / 2) (1 / 2) := by
  have h := ((CrossingSanity.stdCrossAngle_hasDerivAt_half.const_mul k).cos.div_const 2).const_add
    (1 / 2 : ℝ)
  rw [CrossingSanity.stdCrossAngle_half] at h
  refine (h.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
    with z hz
  have hm : stdCrossHeight d z ∈ Icc (0 : ℝ) 1 := by
    cases d <;> simp only [stdCrossHeight, Bool.false_eq_true, if_false, if_true] <;>
      exact ⟨by linarith [hz.1, hz.2], by linarith [hz.1, hz.2]⟩
  rw [Set.projIcc_of_mem _ hm]
  simp [crossTurnsPoint, CrossingSanity.half, CrossingSanity.stdCrossHeight_stdCrossHeight]

/-- Captured by `RibbonTangle.CrossingSanity.stdCrossPoint_one_mid_x_hasDerivAt`.
W26, the crossing by five half turns (`k = 5`; same ends and same mid-height `y` as the standard
crossing): the `x` coordinate of the core of strand `1` has derivative `-15π` at height `1/2`,
not `-3π`. -/
theorem w26_crossFiveHalf :
    ¬ ∀ ε d : Bool,
      HasDerivAt
        (fun z : ℝ => (crossTurnsPoint 5 ε 1 d
          (projIcc 0 1 zero_le_one (stdCrossHeight d z), CrossingSanity.half)).1)
        (-(3 * Real.pi)) (1 / 2) := by
  intro h
  have := (h true true).unique (crossTurns_one_mid_x_hasDerivAt 5 true true)
  rw [show (5 : ℝ) * (Real.pi / 2) = Real.pi / 2 + 2 * Real.pi by ring, Real.sin_add_two_pi,
    Real.sin_pi_div_two] at this
  linarith [Real.pi_pos]

/-- Captured by `RibbonTangle.CrossingSanity.stdCrossPoint_one_mid_x_hasDerivAt`.
W27, the crossing by minus three half turns (`k = -3`; same ends and same mid-height `y` as the
standard crossing): the derivative is `9π`, not `-3π`. -/
theorem w27_crossMinusThreeHalf :
    ¬ ∀ ε d : Bool,
      HasDerivAt
        (fun z : ℝ => (crossTurnsPoint (-3) ε 1 d
          (projIcc 0 1 zero_le_one (stdCrossHeight d z), CrossingSanity.half)).1)
        (-(3 * Real.pi)) (1 / 2) := by
  intro h
  have := (h true true).unique (crossTurns_one_mid_x_hasDerivAt (-3) true true)
  rw [show (-3 : ℝ) * (Real.pi / 2) = Real.pi / 2 - 2 * Real.pi by ring, Real.sin_sub_two_pi,
    Real.sin_pi_div_two] at this
  linarith [Real.pi_pos]

/-- W28: the crossing test with the two directions exchanged (`![d₁, d₀]` for `![d₀, d₁]`). -/
def IsCrossDirSwap {Lab : Type*} (T : RibbonTangle Lab) (ε d₀ d₁ : Bool) : Prop :=
  ∃ h : T.bands = 2, T.annuli = 0 ∧ ∀ (b : Fin T.bands) (p : I × I),
    T.toFun (.inl (b, p)) = stdCrossPoint ε (Fin.cast h b) (![d₁, d₀] (Fin.cast h b)) p

/-- Captured by `RibbonTangle.CrossingSanity.exists_isStdCrossing` (through the blind
`SanityBlind.crossing_shape`). W28, directions exchanged in the test: for `d₀ ≠ d₁` no ribbon
tangle with the ends `[(a, d₀), (b, d₁)]`, `[(b, d₁), (a, d₀)]` of `map_crossing` passes it. -/
theorem w28_crossDirSwap {Lab : Type*} (a b : Lab) (ε d₀ d₁ : Bool) (hd : d₀ ≠ d₁) :
    ¬ ∃ T : RibbonTangle Lab, T.source = [(a, d₀), (b, d₁)] ∧
      T.target = [(b, d₁), (a, d₀)] ∧ IsCrossDirSwap T ε d₀ d₁ := by
  rintro ⟨T, hs, -, hT⟩
  have hT' : T.IsStdCrossing ε d₁ d₀ := hT
  have hb : T.bands = 2 := hT'.1
  obtain ⟨-, -, hsrc, -⟩ :=
    SanityBlind.crossing_shape T ε d₁ d₀ hT' ⟨0, by omega⟩ ⟨1, by omega⟩ rfl rfl
  rw [hs] at hsrc
  simp only [List.cons.injEq, Prod.mk.injEq] at hsrc
  exact hd hsrc.1.2

/-- W29: the crossing with the strand numbers exchanged: strand `i` gets the formula of strand
`1 - i`. -/
def crossStrandSwapPoint (ε : Bool) (i : Fin 2) (d : Bool) (p : I × I) : ℝ × ℝ × ℝ :=
  stdCrossPoint ε i.rev d p

/-- Captured by `RibbonTangle.CrossingSanity.stdCrossPoint_low`.
W29, strand numbers exchanged: near the bottom, strand `0` is over slot `1`, not over slot `0`. -/
theorem w29_crossStrandSwap :
    ¬ ∀ (ε : Bool) (i : Fin 2) (d : Bool) (p : I × I), stdCrossHeight d p.1 ≤ 1 / 3 →
      crossStrandSwapPoint ε i d p =
        (((i : ℕ) : ℝ) + (if d then 1 else -1) * ((p.2 : ℝ) - 1 / 2) / 2, 0,
          stdCrossHeight d p.1) := by
  intro h
  have hz : stdCrossHeight true ((((0 : I), (0 : I)) : I × I).1 : ℝ) ≤ 1 / 3 := by
    norm_num [stdCrossHeight]
  have h1 := h true 0 true ((0 : I), (0 : I)) hz
  rw [crossStrandSwapPoint, CrossingSanity.stdCrossPoint_low _ _ _ _ hz] at h1
  have := congrArg Prod.fst h1
  simp at this

/-- W30: a strand of the crossing that carries a full twist of its own band, on all of `ℝ²`:
the transverse segment about the core of `crossReal` is turned by the angle
`2 · stdCrossAngle z` (a full turn between heights `1/3` and `2/3`). -/
def crossTwistReal (ε : Bool) (i : Fin 2) (d : Bool) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (CrossingSanity.coreX i d q.1 + CrossingSanity.dirSign d / 2 * (q.2 - 1 / 2) *
      Real.cos (2 * stdCrossAngle (stdCrossHeight d q.1)),
    CrossingSanity.coreY ε i d q.1 + CrossingSanity.dirSign d / 2 * (q.2 - 1 / 2) *
      Real.sin (2 * stdCrossAngle (stdCrossHeight d q.1)),
    stdCrossHeight d q.1)

/-- Detected by `RibbonTangle.CrossingSanity.crossReal_normal_y`.
A strand with a full twist of its band: at `(t, s) = (1/2, 1/2)` of strand `1` (sign and
direction `true`) the `y` component of `∂p/∂t × ∂p/∂s` is `-1/2`, not `1/2`: the preferred side
faces the back there. -/
theorem w30_crossBandTwist :
    ¬ ∀ (ε : Bool) (i : Fin 2) (d : Bool) (q : ℝ × ℝ),
      (fderiv ℝ (crossTwistReal ε i d) q (1, 0)).2.2 *
          (fderiv ℝ (crossTwistReal ε i d) q (0, 1)).1 -
        (fderiv ℝ (crossTwistReal ε i d) q (1, 0)).1 *
          (fderiv ℝ (crossTwistReal ε i d) q (0, 1)).2.2 = 1 / 2 := by
  intro h
  have H := h true 1 true (1 / 2, 1 / 2)
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (crossTwistReal true 1 true) := by
    have hA := CrossingSanity.contDiff_angleHeight true
    have hH := CrossingSanity.contDiff_stdCrossHeight true
    have hX := CrossingSanity.contDiff_coreX 1 true
    have hY := CrossingSanity.contDiff_coreY true 1 true
    refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)
    · exact (hX.comp contDiff_fst).add ((contDiff_const.mul (contDiff_snd.sub contDiff_const)).mul
        (Real.contDiff_cos.comp (contDiff_const.mul (hA.comp contDiff_fst))))
    · exact (hY.comp contDiff_fst).add ((contDiff_const.mul (contDiff_snd.sub contDiff_const)).mul
        (Real.contDiff_sin.comp (contDiff_const.mul (hA.comp contDiff_fst))))
    · exact hH.comp contDiff_fst
  have hdiff : DifferentiableAt ℝ (crossTwistReal true 1 true) (1 / 2, 1 / 2) :=
    (hcd.differentiable (by simp)) _
  have hlt : HasDerivAt (fun τ : ℝ => (τ, (1 / 2 : ℝ))) ((1 : ℝ), (0 : ℝ)) (1 / 2) :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have hls : HasDerivAt (fun v : ℝ => ((1 / 2 : ℝ), v)) ((0 : ℝ), (1 : ℝ)) (1 / 2) :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have ct := HasFDerivAt.comp_hasDerivAt (l := crossTwistReal true 1 true)
    (f := fun τ : ℝ => (τ, (1 / 2 : ℝ))) (1 / 2 : ℝ) hdiff.hasFDerivAt hlt
  have cs := HasFDerivAt.comp_hasDerivAt (l := crossTwistReal true 1 true)
    (f := fun v : ℝ => ((1 / 2 : ℝ), v)) (1 / 2 : ℝ) hdiff.hasFDerivAt hls
  have hX : Differentiable ℝ (CrossingSanity.coreX 1 true) :=
    (CrossingSanity.contDiff_coreX 1 true).differentiable (by simp)
  have hY : Differentiable ℝ (CrossingSanity.coreY true 1 true) :=
    (CrossingSanity.contDiff_coreY true 1 true).differentiable (by simp)
  have et : HasDerivAt (fun τ : ℝ => crossTwistReal true 1 true (τ, 1 / 2))
      (deriv (CrossingSanity.coreX 1 true) (1 / 2),
        deriv (CrossingSanity.coreY true 1 true) (1 / 2), CrossingSanity.dirSign true) (1 / 2) := by
    have e : (fun τ : ℝ => crossTwistReal true 1 true (τ, 1 / 2)) =
        fun τ => (CrossingSanity.coreX 1 true τ, CrossingSanity.coreY true 1 true τ,
          stdCrossHeight true τ) := by
      funext τ
      simp [crossTwistReal]
    rw [e]
    exact HasDerivAt.prodMk (hX _).hasDerivAt
      (HasDerivAt.prodMk (hY _).hasDerivAt (CrossingSanity.hasDerivAt_stdCrossHeight true _))
  have es : HasDerivAt (fun v : ℝ => crossTwistReal true 1 true (1 / 2, v))
      (CrossingSanity.dirSign true / 2 * 1 *
          Real.cos (2 * stdCrossAngle (stdCrossHeight true (1 / 2))),
        CrossingSanity.dirSign true / 2 * 1 *
          Real.sin (2 * stdCrossAngle (stdCrossHeight true (1 / 2))), 0) (1 / 2) := by
    have h1 := ((((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)).const_mul
      (CrossingSanity.dirSign true / 2)).mul_const
      (Real.cos (2 * stdCrossAngle (stdCrossHeight true (1 / 2))))).const_add
      (CrossingSanity.coreX 1 true (1 / 2))
    have h2 := ((((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)).const_mul
      (CrossingSanity.dirSign true / 2)).mul_const
      (Real.sin (2 * stdCrossAngle (stdCrossHeight true (1 / 2))))).const_add
      (CrossingSanity.coreY true 1 true (1 / 2))
    exact HasDerivAt.prodMk h1 (HasDerivAt.prodMk h2 (hasDerivAt_const _ _))
  have ft := ct.unique et
  have fs := cs.unique es
  rw [ft, fs] at H
  simp only [CrossingSanity.dirSign, if_true, mul_zero, sub_zero,
    CrossingSanity.stdCrossHeight_half] at H
  rw [CrossingSanity.stdCrossAngle_half, show 2 * (Real.pi / 2) = Real.pi by ring,
    Real.cos_pi] at H
  norm_num at H

/-! ## Cups and caps -/

/-- Captured by `RibbonTangle.CupCap.exists_isStdCup`.
W11, the smooth cup with height `1 - 2t` near `t = 0` (`CupCap.wrongCupPoint`). -/
theorem w11_cupSteep {Lab : Type*} (a : Lab) :
    ¬ ∃ T : RibbonTangle Lab, T.source = [] ∧ T.target = [(a, false), (a, true)] ∧
      (T.bands = 1 ∧ T.annuli = 0 ∧
        ∀ (b : Fin T.bands) (p : I × I), T.toFun (.inl (b, p)) = CupCap.wrongCupPoint p) :=
  fun ⟨T, _, _, _, _, h⟩ => CupCap.not_wrongCup T _ (h ⟨0, by omega⟩)

/-- W12 (blind list 9): the cup with its ends on exchanged slots: the standard cup mirrored in
the plane `x = 1/2`, with the transverse parameter reversed so that it is still a ribbon band;
its end `t = 0` is at slot `1`, its end `t = 1` at slot `0`. -/
def cupSwapPoint (p : I × I) : ℝ × ℝ × ℝ :=
  (1 - (stdCupPoint (p.1, σ p.2)).1, 0, (stdCupPoint (p.1, σ p.2)).2.2)

/-- The test with the cup on exchanged slots. -/
def IsCupSwap {Lab : Type*} (T : RibbonTangle Lab) : Prop :=
  T.bands = 1 ∧ T.annuli = 0 ∧
    ∀ (b : Fin T.bands) (p : I × I), T.toFun (.inl (b, p)) = cupSwapPoint p

/-- Captured by `RibbonTangle.CupCap.exists_isStdCup`.
W12, ends on exchanged slots: the end `t = 0` enters downwards at slot `1`, so the target would
have `(a, false)` at slot `1`; with the target `[(a, false), (a, true)]` of `map_cup` no ribbon
tangle passes it. -/
theorem w12_cupSwap {Lab : Type*} (a : Lab) :
    ¬ ∃ T : RibbonTangle Lab, T.source = [] ∧ T.target = [(a, false), (a, true)] ∧
      IsCupSwap T := by
  rintro ⟨T, hs, ht, hb, -, hT⟩
  let b : Fin T.bands := ⟨0, by omega⟩
  have key := T.slot_spec b false
  have hv : T.toFun (.inl (b, 0, 0)) = (5 / 4, 0, 1) := by
    rw [hT, cupSwapPoint, CupCap.stdCupPoint_eq]
    simp only [unitInterval.coe_symm_eq, Set.Icc.coe_zero]
    rw [CupCap.cupExt_left _ (by norm_num)]
    simp [stdOffset]; norm_num
  rcases hk : T.slot (b, false) with k | k <;> rw [hk] at key
  · exact absurd k.2 (by simp [hs])
  · obtain ⟨h1, h2⟩ := key
    have h3 := h2 0
    simp only [Bool.false_eq_true, if_false] at h3
    rw [hv] at h3
    have hx := congrArg Prod.fst h3
    simp [ribbonEnd] at hx
    have hk1 : (k : ℕ) = 1 := by
      have : ((k : ℕ) : ℝ) = 1 := by linarith
      exact_mod_cast this
    have h5 : T.target[(k : ℕ)]? = some (T.label (.inl b), false) := by
      rw [List.getElem?_eq_getElem k.2]
      simpa using h1
    rw [hk1, ht] at h5
    simp at h5

/-- W13: the cap equal to the cup. -/
def IsCapAsCup {Lab : Type*} (T : RibbonTangle Lab) : Prop :=
  T.bands = 1 ∧ T.annuli = 0 ∧
    ∀ (b : Fin T.bands) (p : I × I), T.toFun (.inl (b, p)) = stdCupPoint p

/-- Captured by `RibbonTangle.CupCap.not_isStdCup_and_isStdCap`.
W13, cap equal to cup: the standard cup passes both the cup test and this cap test. -/
theorem w13_capAsCup {Lab : Type*} (a : Lab) :
    ¬ ∀ T : RibbonTangle Lab, ¬ (T.IsStdCup ∧ IsCapAsCup T) :=
  fun h => h (CupCap.stdCupTangle a) ⟨(CupCap.stdCupTangle_spec a).2.2,
    (CupCap.stdCupTangle_spec a).2.2⟩

/-- W20 (blind list 11): the cup driven by a flat step in `t`: `cupExt (r t, s)` with
`r t = 1/2 + 4 (t - 1/2)^3`, a smooth map whose `t`-derivative vanishes at `t = 1/2`. -/
def cupFlatExt (q : ℝ × ℝ) : ℝ × ℝ × ℝ := CupCap.cupExt (1 / 2 + 4 * (q.1 - 1 / 2) ^ 3, q.2)

/-- Captured by `RibbonTangle.CupCap.fderiv_cupExt_injective`.
W20, flat step: at `(t, s) = (1/2, 0)` the derivative sends `(1, 0)` to `0`. -/
theorem w20_cupFlat :
    ¬ ∀ {t s : ℝ}, 0 ≤ s → Function.Injective (fderiv ℝ cupFlatExt (t, s)) := by
  intro h
  have hr : HasDerivAt (fun τ : ℝ => 1 / 2 + 4 * (τ - 1 / 2) ^ 3) 0 (1 / 2) := by
    have := (((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).pow 3).const_mul 4
      |>.const_add (1 / 2)
    simpa using this
  have hline : HasDerivAt (fun τ : ℝ => cupFlatExt (τ, 0)) 0 (1 / 2) := by
    have h1 := CupCap.hasDerivAt_cupExt_t (1 / 2 + 4 * (1 / 2 - 1 / 2) ^ 3) 0
    have := h1.scomp (1 / 2 : ℝ) hr
    simpa [cupFlatExt, Function.comp_def] using this
  have hdiff : DifferentiableAt ℝ cupFlatExt (1 / 2, 0) := by
    have : ContDiff ℝ 1 cupFlatExt :=
      (CupCap.contDiff_cupExt.of_le (by simp)).comp (by fun_prop)
    exact (this.differentiable one_ne_zero) _
  have hl : HasDerivAt (fun τ : ℝ => (τ, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) (1 / 2) :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have h2 := hdiff.hasFDerivAt.comp_hasDerivAt (1 / 2 : ℝ) hl
  have h3 : fderiv ℝ cupFlatExt (1 / 2, 0) (1, 0) = 0 := h2.unique hline
  have := @h (1 / 2) 0 le_rfl ((1, 0) : ℝ × ℝ) 0 (by rw [h3, map_zero])
  simp at this

/-- W21 (blind list 12): a cup that leaves the plane `y = 0`, with `y = sin (π u(t)) · w(s)`. -/
def cupBentPoint (p : I × I) : ℝ × ℝ × ℝ :=
  ((stdCupPoint p).1, Real.sin (Real.pi * CupCap.cu p.1) * stdOffset p.2, (stdCupPoint p).2.2)

/-- Captured by `RibbonTangle.CupCap.stdCupPoint_planar`.
W21, cup out of the plane: at `(t, s) = (1/2, 1)` it has `y = 1/4`. -/
theorem w21_cupBent : ¬ ∀ p : I × I, (cupBentPoint p).2.1 = 0 := by
  intro h
  have := h (⟨1 / 2, by norm_num, by norm_num⟩, 1)
  simp only [cupBentPoint, Set.Icc.coe_one] at this
  rw [CupCap.cu_half, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two] at this
  norm_num [stdOffset] at this

/-- W31: the other cap: the standard cup reflected in the height and in the plane `x = 1/2`, with
the two reversals of the parameters dropped: `(1 - x, 0, 1 - z)` of the cup at `(t, s)`. It is
the band of a ribbon tangle with source `[(a, false), (a, true)]`. -/
def otherCapPoint (p : I × I) : ℝ × ℝ × ℝ :=
  (1 - (stdCupPoint p).1, 0, 1 - (stdCupPoint p).2.2)

/-- The cap test with the formula of W31. -/
def IsOtherCap {Lab : Type*} (T : RibbonTangle Lab) : Prop :=
  T.bands = 1 ∧ T.annuli = 0 ∧
    ∀ (b : Fin T.bands) (p : I × I), T.toFun (.inl (b, p)) = otherCapPoint p

/-- Captured by `RibbonTangle.CupCap.exists_isStdCap` (blind `SanityBlind.cap_shape`,
`SanityBlind.cap_ends`). W31, the other cap: its end `t = 0` leaves slot `1` of the bottom level
upwards, so the source would have `(a, true)` at slot `1`; with the source
`[(a, true), (a, false)]` of `map_cap` no ribbon tangle passes it. -/
theorem w31_otherCap {Lab : Type*} (a : Lab) :
    ¬ ∃ T : RibbonTangle Lab, T.source = [(a, true), (a, false)] ∧ T.target = [] ∧
      IsOtherCap T := by
  rintro ⟨T, hs, -, hb, -, hT⟩
  let b : Fin T.bands := ⟨0, by omega⟩
  obtain ⟨k, -, hk, hsrc⟩ := SanityBlind.end_bot_aux T b false 0 rfl 1 (fun s => by
    rw [hT, otherCapPoint, CupCap.stdCupPoint_eq, CupCap.cupExt_left _ (by simp)]
    simp only [ribbonEnd, stdOffset, Bool.not_false, if_true, Nat.cast_one, Prod.mk.injEq]
    refine ⟨by ring, trivial, by simp⟩)
  have h5 : T.source[(k : ℕ)]? = some (T.label (.inl b), !false) := by
    rw [List.getElem?_eq_getElem k.2]
    simpa using hsrc
  rw [hk, hs] at h5
  simp at h5

/-- W32: the cup with the transverse parameter alone reversed. -/
def cupRevSPoint (p : I × I) : ℝ × ℝ × ℝ := stdCupPoint (p.1, σ p.2)

/-- The cup test with the formula of W32. -/
def IsCupRevS {Lab : Type*} (T : RibbonTangle Lab) : Prop :=
  T.bands = 1 ∧ T.annuli = 0 ∧
    ∀ (b : Fin T.bands) (p : I × I), T.toFun (.inl (b, p)) = cupRevSPoint p

/-- Captured by `RibbonTangle.CupCap.exists_isStdCup` (also `CupCap.cupExt_normal_y_pos`). W32,
transverse parameter reversed: its end `t = 0` is `s ↦ (w(s), 0, 1)`, traversed towards
increasing `x` at the top level, which no standard end entering the slab downwards
(`ribbonEnd k false 1`) is; so no ribbon tangle at all passes it. -/
theorem w32_cupRevS {Lab : Type*} (a : Lab) :
    ¬ ∃ T : RibbonTangle Lab, T.source = [] ∧ T.target = [(a, false), (a, true)] ∧
      IsCupRevS T := by
  rintro ⟨T, -, -, hb, -, hT⟩
  let b : Fin T.bands := ⟨0, by omega⟩
  have hv : ∀ s : I, T.toFun (.inl (b, 0, s)) = (((s : ℝ) - 1 / 2) / 2, 0, 1) := by
    intro s
    rw [hT, cupRevSPoint, CupCap.stdCupPoint_eq, CupCap.cupExt_left _ (by simp)]
    simp only [unitInterval.coe_symm_eq, Set.Icc.coe_zero, stdOffset, sub_zero]
    exact Prod.ext (by ring) (by norm_num)
  have key := T.slot_spec b false
  rcases hk : T.slot (b, false) with k | k <;> rw [hk] at key
  · obtain ⟨-, h2⟩ := key
    have h20 : T.toFun (.inl (b, 0, 0)) = ribbonEnd k (!false) 0 0 := h2 0
    have e := congrArg (fun q => q.2.2) (h20.symm.trans (hv 0))
    simp [ribbonEnd] at e
  · obtain ⟨-, h2⟩ := key
    have h20 : T.toFun (.inl (b, 0, 0)) = ribbonEnd k false 1 0 := h2 0
    have h21 : T.toFun (.inl (b, 0, 1)) = ribbonEnd k false 1 1 := h2 1
    have e0 := congrArg Prod.fst (h20.symm.trans (hv 0))
    have e1 := congrArg Prod.fst (h21.symm.trans (hv 1))
    simp [ribbonEnd] at e0 e1
    linarith

/-- W33: the cap with the transverse parameter alone reversed. -/
def capRevSPoint (p : I × I) : ℝ × ℝ × ℝ := stdCapPoint (p.1, σ p.2)

/-- The cap test with the formula of W33. -/
def IsCapRevS {Lab : Type*} (T : RibbonTangle Lab) : Prop :=
  T.bands = 1 ∧ T.annuli = 0 ∧
    ∀ (b : Fin T.bands) (p : I × I), T.toFun (.inl (b, p)) = capRevSPoint p

/-- Captured by `RibbonTangle.CupCap.exists_isStdCap` (also `CupCap.capExt_normal_y_pos`). W33,
transverse parameter reversed: its end `t = 0` is `s ↦ (-w(s), 0, 0)`, traversed towards
decreasing `x` at the bottom level, which no standard end entering the slab upwards
(`ribbonEnd k true 0`) is; so no ribbon tangle at all passes it. -/
theorem w33_capRevS {Lab : Type*} (a : Lab) :
    ¬ ∃ T : RibbonTangle Lab, T.source = [(a, true), (a, false)] ∧ T.target = [] ∧
      IsCapRevS T := by
  rintro ⟨T, -, -, hb, -, hT⟩
  let b : Fin T.bands := ⟨0, by omega⟩
  have hv : ∀ s : I, T.toFun (.inl (b, 0, s)) = (-(((s : ℝ) - 1 / 2) / 2), 0, 0) := by
    intro s
    rw [hT, capRevSPoint, CupCap.stdCapPoint_eq, CupCap.capExt_left _ (by simp)]
    simp only [unitInterval.coe_symm_eq, Set.Icc.coe_zero, stdOffset]
    exact Prod.ext (by ring) (by norm_num)
  have key := T.slot_spec b false
  rcases hk : T.slot (b, false) with k | k <;> rw [hk] at key
  · obtain ⟨-, h2⟩ := key
    have h20 : T.toFun (.inl (b, 0, 0)) = ribbonEnd k (!false) 0 0 := h2 0
    have h21 : T.toFun (.inl (b, 0, 1)) = ribbonEnd k (!false) 0 1 := h2 1
    have e0 := congrArg Prod.fst (h20.symm.trans (hv 0))
    have e1 := congrArg Prod.fst (h21.symm.trans (hv 1))
    simp [ribbonEnd] at e0 e1
    linarith
  · obtain ⟨-, h2⟩ := key
    have h20 : T.toFun (.inl (b, 0, 0)) = ribbonEnd k false 1 0 := h2 0
    have e := congrArg (fun q => q.2.2) (h20.symm.trans (hv 0))
    simp [ribbonEnd] at e

/-! ## Tests weakened -/

/-- Captured by `RibbonTangle.TwistSanity.straightStrand_not_isStdTwist`.
W22, the twist test weakened to `True`: the straight strand passes it. -/
theorem w22_twistTrue {Lab : Type*} (a : Lab) :
    ¬ ¬ (fun _ : RibbonTangle Lab => True) (TwistSanity.straightStrand a) :=
  fun h => h trivial

/-- Captured by `RibbonTangle.CrossingSanity.not_isStdCrossing_not`.
W23, the crossing test weakened to `True`: a crossing of sign `ε` then also passes the test of
sign `!ε`. -/
theorem w23_crossingTrue {Lab : Type*} (a b : Lab) :
    ¬ ∀ (T : RibbonTangle Lab) (ε d₀ d₁ : Bool),
      (fun (_ : RibbonTangle Lab) (_ _ _ : Bool) => True) T ε d₀ d₁ →
        ¬ (fun (_ : RibbonTangle Lab) (_ _ _ : Bool) => True) T (!ε) d₀ d₁ :=
  fun h => h (CrossingSanity.crossingTangle a b true true true) true true true trivial trivial

/-- Captured by `RibbonTangle.CupCap.not_isStdCup_and_isStdCap`.
W24, the cup and cap tests weakened to `True`: the standard cup passes both. -/
theorem w24_cupCapTrue {Lab : Type*} (a : Lab) :
    ¬ ∀ T : RibbonTangle Lab,
      ¬ ((fun _ : RibbonTangle Lab => True) T ∧ (fun _ : RibbonTangle Lab => True) T) :=
  fun h => h (CupCap.stdCupTangle a) ⟨trivial, trivial⟩

/-- W35: the cup test with the formula clause dropped: one band and no annulus. -/
def IsCupNoFormula {Lab : Type*} (T : RibbonTangle Lab) : Prop :=
  T.bands = 1 ∧ T.annuli = 0

/-- Captured by the blind `RibbonTangle.SanityBlind.cup_ends` (also `SanityBlind.cup_unique`).
W35, formula clause dropped: the straight strand (one band, no annulus) passes the weakened test,
and its end `t = 0` is on the bottom level, not the end `ribbonEnd 0 false 1` of the cup. -/
theorem w35_cupNoFormula {Lab : Type*} (a : Lab) :
    ¬ ∀ (T : RibbonTangle Lab) (_ : IsCupNoFormula T) (b : Fin T.bands) (s : I),
      T.toFun (.inl (b, 0, s)) = ribbonEnd 0 false 1 s ∧
        T.toFun (.inl (b, 1, s)) = ribbonEnd 1 true 1 s := by
  intro H
  have h := (H (TwistSanity.straightStrand a) ⟨rfl, rfl⟩ ⟨0, Nat.one_pos⟩ 0).1
  rw [TwistSanity.straightStrand_apply] at h
  have e := congrArg (fun q => q.2.2) h
  simp [ribbonEnd] at e

end RibbonTangle.Mutants
