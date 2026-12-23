/-
Tests for Morse tangles.
-/
import Canon.Tangle.Morse
import Canon.Tangle.StringLink
import Canon.Knot.Morse
import Canon.Manifold.Morse
import Canon.Lemmas.Analysis.NondegenerateCritical
import Canon.Lemmas.Analysis.SecondDerivative
import Canon.Lemmas.Kontsevich.HumpStrand
import Canon.Lemmas.Manifold.Morse
import Canon.Lemmas.Tangle.Examples
import Canon.Lemmas.Tangle.Morse
import Canon.Lemmas.Tangle.MorseStrands
import Canon.Lemmas.Tangle.StrandExamples

/-!
# Tests for `TangleB.IsMorse`

Examples are given with their coordinates.

* The height: it is the third coordinate, a smooth function of the parameter, of period `1` on
  the circles; its values on the examples.
* Examples: vertical strands and two strands twisted around each other (no critical point), the
  S-shaped strand (two critical points), a vertical round circle, a strand tangent to the top of
  the box at its initial point (a non-degenerate critical point at an end of an arc), two circles
  side by side with equal critical values.
* Non-examples: a string link with a horizontal inflection point; a strand with a degenerate
  critical point at its end; a tangle with a horizontal circle; every tangle with a horizontal
  piece of an arc.
* Properties: on a Morse tangle the height has finitely many critical points on each arc and on
  each circle, and its local maxima inside an arc are the critical points with negative second
  derivative; the condition only depends on the heights; a tangle whose components run along
  components of a Morse link in `ℝ³` is a Morse tangle, and a link that lies in the box is a Morse
  tangle exactly when it is a Morse link; the critical points of the height are then
  non-degenerate in the sense of `Manifold.IsNondegenerateCriticalPointB`.
-/

namespace TangleB

namespace MorseSanity

open Set
open scoped Manifold ContDiff Topology

variable {a c : ℕ}

/-! ### The height -/

/-- The height along an arc is a smooth function of the parameter. -/
theorem contDiff_arcHeight (T : TangleB a c) (i : Fin a) : ContDiff ℝ ∞ (T.arcHeight i) :=
  _root_.TangleB.contDiff_arcHeight T i

/-- The height along a circle is a smooth function of the parameter, of period `1`. -/
theorem contDiff_circleHeight (T : TangleB a c) (j : Fin c) :
    ContDiff ℝ ∞ (T.circleHeight j) ∧ Function.Periodic (T.circleHeight j) 1 :=
  ⟨_root_.TangleB.contDiff_circleHeight T j, circleHeight_periodic T j⟩

/-- An arc starts and ends on the top or on the bottom of the box, and runs strictly between
them in between. -/
theorem arcHeight_mem (T : TangleB a c) (i : Fin a) :
    (T.arcHeight i 0 = 0 ∨ T.arcHeight i 0 = T.height) ∧
      (T.arcHeight i 1 = 0 ∨ T.arcHeight i 1 = T.height) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, T.arcHeight i s ∈ Ioo 0 T.height :=
  ⟨(T.arc_zero_mem i).2.2.2, (T.arc_one_mem i).2.2.2, fun s hs =>
    ⟨(T.arc_mem_openBox i s hs).2.2.2.2.1, (T.arc_mem_openBox i s hs).2.2.2.2.2⟩⟩

/-- Value. The height along a vertical strand of a box of height `h`, from the top to the
bottom, is `h (1 - s)`. -/
theorem arcHeight_verticalStrands (w h : ℝ) (hw : 0 < w) (hh : 0 < h) {n : ℕ} (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) (i : Fin n) :
    (verticalStrands w h hw hh p hp hpw).arcHeight i = fun s => h * (1 - s) :=
  _root_.TangleB.arcHeight_verticalStrands w h hw hh p hp hpw i

/-- Value. The height along the round circle of radius `r` about the point `(x, 0, z)` in the
plane `y = 0` is `z + r sin (2πs)`. -/
theorem circleHeight_roundCircle (w h x z r : ℝ) (hr : 0 < r) (hx : r < x) (hxw : x + r < w)
    (hz : r < z) (hzh : z + r < h) :
    (roundCircle w h x z r hr hx hxw hz hzh).circleHeight 0 =
      fun s => z + r * Real.sin (2 * Real.pi * s) := rfl

/-! ### Examples -/

/-- A tangle without circles on whose arcs the height has no critical point is a Morse tangle. -/
theorem isMorse_of_forall_deriv_ne_zero (T : TangleB a 0)
    (h : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, deriv (T.arcHeight i) s ≠ 0) : T.IsMorse :=
  _root_.TangleB.isMorse_of_forall_deriv_ne_zero T h

/-- Example. The vertical strands `s ↦ (p i, 0, h (1 - s))` form a Morse tangle: the height
`h (1 - s)` has no critical point. -/
theorem isMorse_verticalStrands (w h : ℝ) (hw : 0 < w) (hh : 0 < h) {n : ℕ} (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) :
    (∀ i s, (verticalStrands w h hw hh p hp hpw).arc i s = (p i, 0, h * (1 - s))) ∧
      (verticalStrands w h hw hh p hp hpw).IsMorse :=
  ⟨fun i s => verticalStrands_arc w h hw hh p hp hpw i s,
    _root_.TangleB.isMorse_verticalStrands w h hw hh p hp hpw⟩

/-- Example. Two strands twisted around each other through the angle `a`, along the helices
`(1/2 ∓ cos (a s) / 4, ∓ sin (a s) / 4, h (1 - s))`, form a Morse tangle: the height has no
critical point. -/
theorem isMorse_twoHelix (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0) :
    (∀ s, (twoHelix h hh a ha).arc 0 s =
      (1 / 2 - 1 / 4 * Real.cos (a * s), -(1 / 4 * Real.sin (a * s)), h * (1 - s))) ∧
    (∀ s, (twoHelix h hh a ha).arc 1 s =
      (1 / 2 + 1 / 4 * Real.cos (a * s), 1 / 4 * Real.sin (a * s), h * (1 - s))) ∧
      (twoHelix h hh a ha).IsMorse := by
  refine ⟨fun s => ?_, fun s => ?_, _root_.TangleB.isMorse_twoHelix h hh a ha⟩
  · rw [twoHelix_arc]
    simp only [twoHelixRadius, if_true, Prod.mk.injEq]
    exact ⟨by ring, by ring, trivial⟩
  · rw [twoHelix_arc]
    simp [twoHelixRadius]

/-- Example. The S-shaped strand `s ↦ (1/2 + sin (2πs) / 4, 0, h (1 - s) - (h/2) sin (2πs))` is
a Morse tangle, and a string link over the point `1/2`, on which the height has two critical
points. -/
theorem isMorse_humpKnot (h : ℝ) (hh : 0 < h) :
    (∀ s, (humpKnot h hh).arc 0 s = (1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * s), 0,
      h * (1 - s) - h / 2 * Real.sin (2 * Real.pi * s))) ∧
    (humpKnot h hh).IsStringLink ![1 / 2] ∧ (humpKnot h hh).IsMorse ∧
      {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ deriv ((humpKnot h hh).arcHeight 0) s = 0}.ncard = 2 := by
  refine ⟨fun _ => rfl, ⟨rfl, fun i => ⟨?_, ?_⟩⟩, _root_.TangleB.isMorse_humpKnot h hh, ?_⟩
  · fin_cases i
    simp [humpKnot_arc, humpStrand_zero]
  · fin_cases i
    simp [humpKnot_arc, humpStrand_one]
  · exact ncard_critical_humpStrand (1 / 2) (1 / 4) hh.ne'

/-- Example. The round circle `s ↦ (x + r cos (2πs), 0, z + r sin (2πs))` in the vertical plane
`y = 0` is a Morse tangle: at the critical points of its height `z + r sin (2πs)`, the top and
the bottom of the circle, the second derivative `-4π² r sin (2πs)` is not zero. -/
theorem isMorse_roundCircle (w h x z r : ℝ) (hr : 0 < r) (hx : r < x) (hxw : x + r < w)
    (hz : r < z) (hzh : z + r < h) :
    (∀ s, (roundCircle w h x z r hr hx hxw hz hzh).circle 0 s =
      (x + r * Real.cos (2 * Real.pi * s), 0, z + r * Real.sin (2 * Real.pi * s))) ∧
      (roundCircle w h x z r hr hx hxw hz hzh).IsMorse := by
  refine ⟨fun _ => rfl, fun i => i.elim0, fun j s h0 => ?_⟩
  obtain rfl : j = 0 := Subsingleton.elim j 0
  rw [circleHeight_roundCircle] at h0 ⊢
  have hpi := Real.pi_pos
  have hlin : ∀ s : ℝ, HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) s := fun s => by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have h1 : ∀ s : ℝ, HasDerivAt (fun t : ℝ => z + r * Real.sin (2 * Real.pi * t))
      (r * (Real.cos (2 * Real.pi * s) * (2 * Real.pi))) s := fun s =>
    (((hlin s).sin).const_mul r).const_add z
  have e : (deriv fun t : ℝ => z + r * Real.sin (2 * Real.pi * t)) =
      fun s => r * (Real.cos (2 * Real.pi * s) * (2 * Real.pi)) := funext fun s => (h1 s).deriv
  have h2 : HasDerivAt (fun s : ℝ => r * (Real.cos (2 * Real.pi * s) * (2 * Real.pi)))
      (r * (-Real.sin (2 * Real.pi * s) * (2 * Real.pi) * (2 * Real.pi))) s :=
    (((hlin s).cos).mul_const (2 * Real.pi)).const_mul r
  rw [e] at h0 ⊢
  rw [h2.deriv]
  have hc : Real.cos (2 * Real.pi * s) = 0 := by
    rcases mul_eq_zero.mp h0 with h3 | h3
    · exact absurd h3 hr.ne'
    · rcases mul_eq_zero.mp h3 with h4 | h4
      · exact h4
      · exact absurd h4 (by positivity)
  have hs : Real.sin (2 * Real.pi * s) ≠ 0 := by
    intro h5
    have h6 := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    rw [h5, hc] at h6
    norm_num at h6
  have : r * (-Real.sin (2 * Real.pi * s) * (2 * Real.pi) * (2 * Real.pi)) =
      -(4 * Real.pi ^ 2 * r) * Real.sin (2 * Real.pi * s) := by ring
  rw [this]
  exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) hs

/-- Example. Two round circles of radius `1/4` side by side in the plane `y = 0`, with centres at
the same height, form a Morse tangle in which two critical points on different circles have the
same value: critical values are allowed to coincide. -/
theorem exists_isMorse_equal_criticalValues :
    ∃ T : TangleB 0 2, T.IsMorse ∧ deriv (T.circleHeight 0) (1 / 4) = 0 ∧
      deriv (T.circleHeight 1) (1 / 4) = 0 ∧
      T.circleHeight 0 (1 / 4) = T.circleHeight 1 (1 / 4) := by
  let T : TangleB 0 2 :=
    { width := 2
      height := 1
      width_pos := two_pos
      height_pos := one_pos
      arc := fun i => i.elim0
      circle := fun j => Curve.circle (1 / 2 + (j : ℕ)) (1 / 2) (1 / 4)
      arc_contDiff := fun i => i.elim0
      circle_contDiff := fun _ => Curve.contDiff_circle _ _ _
      circle_periodic := fun _ => Curve.circle_periodic _ _ _
      arc_deriv_ne_zero := fun i => i.elim0
      circle_deriv_ne_zero := fun _ t => Curve.deriv_circle_ne_zero _ _ (by norm_num) t
      arc_injective := fun i => i.elim0
      circle_injective := fun j j' t ht t' ht' e => by
        fin_cases j <;> fin_cases j'
        · exact ⟨rfl, Curve.circle_injOn _ _ (by norm_num) ht ht' e⟩
        · exact absurd e (Curve.circle_ne_circle _ _ (by norm_num) t t')
        · exact absurd e (Curve.circle_ne_circle _ _ (by norm_num) t t')
        · exact ⟨rfl, Curve.circle_injOn _ _ (by norm_num) ht ht' e⟩
      arc_ne_circle := fun i => i.elim0
      arc_mem_openBox := fun i => i.elim0
      circle_mem_openBox := fun j t => by
        obtain ⟨h1, h2⟩ := Curve.circle_fst_mem_Icc (1 / 2 + ((j : ℕ) : ℝ)) (1 / 2) (1 / 4) t
        obtain ⟨h3, h4⟩ := Curve.circle_snd_snd_mem_Icc (1 / 2 + ((j : ℕ) : ℝ)) (1 / 2) (1 / 4) t
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h1 h2 h3 h4
        have hj : ((j : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
        have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
        exact ⟨by linarith, by linarith, by simp, by simp, by linarith, by linarith⟩
      arc_zero_mem := fun i => i.elim0
      arc_one_mem := fun i => i.elim0 }
  have hC := (isMorse_roundCircle 1 1 (1 / 2) (1 / 2) (1 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2
  have e : ∀ j, T.circleHeight j = fun s => 1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * s) :=
    fun _ => rfl
  have h0 : deriv (fun s => (1 : ℝ) / 2 + 1 / 4 * Real.sin (2 * Real.pi * s)) (1 / 4) = 0 := by
    have hd := ((((hasDerivAt_id (1 / 4 : ℝ)).const_mul (2 * Real.pi)).sin).const_mul
      (1 / 4 : ℝ)).const_add (1 / 2 : ℝ)
    simp only [id] at hd
    rw [hd.deriv, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    simp
  refine ⟨T, ⟨fun i => i.elim0, fun j s => ?_⟩, ?_, ?_, ?_⟩
  · rw [e]
    exact hC.2 0 s
  · rw [e]; exact h0
  · rw [e]; exact h0
  · rw [e, e]

/-- Values. The strand `s ↦ (1/4 + s/2, 0, h (1 - s ^ (n + 1)))`, whose height has the derivative
`-(n + 1) h sⁿ`, is a Morse tangle exactly for `n ≤ 1`. For `n = 0` the height has no critical
point. For `n = 1` its only critical point is the initial point `s = 0` of the strand, on the top
of the box, and it is non-degenerate: a critical point at an end of an arc is allowed. For
`n ≥ 2` this critical point is degenerate: the end points of the arcs are taken into account. -/
theorem isMorse_powerStrand_iff (h : ℝ) (hh : 0 < h) (n : ℕ) :
    (∀ s, (powerStrand h hh n).arc 0 s = (1 / 4 + s / 2, 0, h * (1 - s ^ (n + 1)))) ∧
      ((powerStrand h hh n).IsMorse ↔ n ≤ 1) := by
  refine ⟨fun _ => rfl, ?_⟩
  have e : ∀ i, (powerStrand h hh n).arcHeight i = fun t => (powerCurve h n t).2.2 :=
    fun _ => rfl
  have e1 : ∀ s, deriv (fun t => (powerCurve h n t).2.2) s = -(h * ((n + 1) * s ^ n)) :=
    fun s => (hasDerivAt_powerCurve_height h n s).deriv
  constructor
  · intro hT
    by_contra hn
    rw [not_le] at hn
    have h0 := hT.1 0 0 (left_mem_Icc.2 zero_le_one)
    rw [e, e1, deriv_deriv_powerCurve_height, zero_pow (by omega), zero_pow (by omega)] at h0
    simp at h0
  · intro hn
    refine ⟨fun i s _ h0 => ?_, fun j => j.elim0⟩
    rw [e] at h0 ⊢
    rw [e1] at h0
    rw [deriv_deriv_powerCurve_height]
    interval_cases n
    · simp at h0
      exact absurd h0 hh.ne'
    · simp
      exact hh.ne'

/-! ### Non-examples -/

/-- Non-example. The strand `s ↦ (1/2 + s (1 - s) (s - 1/2), 0, h (1/2 - 4 (s - 1/2)³))`, a
string link over the point `1/2` on which the height decreases, is not a Morse tangle: the
height has a horizontal inflection point at `s = 1/2`, a degenerate critical point. -/
theorem not_isMorse_inflectionStrand (h : ℝ) (hh : 0 < h) :
    (∀ s, (inflectionStrand h hh).arc 0 s =
      (1 / 2 + s * (1 - s) * (s - 1 / 2), 0, h * (1 / 2 - 4 * (s - 1 / 2) ^ 3))) ∧
      (inflectionStrand h hh).IsStringLink ![1 / 2] ∧ ¬ (inflectionStrand h hh).IsMorse := by
  refine ⟨fun _ => rfl, ⟨rfl, fun i => ⟨?_, ?_⟩⟩, fun hT => ?_⟩
  · fin_cases i
    exact inflectionCurve_zero h
  · fin_cases i
    exact inflectionCurve_one h
  · have h0 := hT.1 0 (1 / 2) ⟨by norm_num, by norm_num⟩
    have e : (inflectionStrand h hh).arcHeight 0 = fun t => (inflectionCurve h t).2.2 := rfl
    rw [e, (hasDerivAt_inflectionCurve_height h (1 / 2)).deriv,
      deriv_deriv_inflectionCurve_height] at h0
    simp at h0

/-- Non-example. The vertical strand beside a horizontal round circle is not a Morse tangle: the
height is constant on the circle.  The condition bears on the circles as well as on the arcs. -/
theorem not_isMorse_strandAndCircle (h : ℝ) (hh : 0 < h) :
    (∀ s, (strandAndCircle h hh).arc 0 s = (1 / 4, 0, h * (1 - s))) ∧
      (∀ s, (strandAndCircle h hh).circle 0 s = (3 / 4 + 1 / 8 * Real.cos (2 * Real.pi * s),
        1 / 8 * Real.sin (2 * Real.pi * s), h / 2)) ∧ ¬ (strandAndCircle h hh).IsMorse := by
  refine ⟨fun s => strandAndCircle_arc h hh 0 s, fun _ => rfl, fun hT => ?_⟩
  have h0 := hT.2 0 0
  have e : (strandAndCircle h hh).circleHeight 0 = fun _ => h / 2 := rfl
  rw [e] at h0
  simp at h0

/-- Non-example. A tangle with a horizontal piece of an arc, along which the height is constant,
is not a Morse tangle. -/
theorem not_isMorse_of_eventually_const (T : TangleB a c) (i : Fin a) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (z : ℝ) (h : ∀ᶠ t in 𝓝 s, T.arcHeight i t = z) : ¬ T.IsMorse := by
  intro hT
  have h1 : T.arcHeight i =ᶠ[𝓝 s] fun _ => z := h
  have h2 : deriv (T.arcHeight i) =ᶠ[𝓝 s] deriv fun _ => z := h1.deriv
  refine hT.1 i s hs ?_ ?_
  · rw [h1.deriv_eq]
    simp
  · rw [h2.deriv_eq]
    simp

/-! ### Properties -/

/-- On a Morse tangle the height has finitely many critical points on each arc. -/
theorem finite_critical_arc {T : TangleB a c} (hT : T.IsMorse) (i : Fin a) :
    {s ∈ Icc (0 : ℝ) 1 | deriv (T.arcHeight i) s = 0}.Finite :=
  hT.finite_critical_arc i

/-- On a Morse tangle the height has finitely many critical points on each circle: finitely many
critical parameters in a period. -/
theorem finite_critical_circle {T : TangleB a c} (hT : T.IsMorse) (j : Fin c) :
    {s ∈ Icc (0 : ℝ) 1 | deriv (T.circleHeight j) s = 0}.Finite :=
  NondegenerateCritical.finite_critical
    ((_root_.TangleB.contDiff_circleHeight T j).of_le (by norm_cast)) (hT.2 j) 0 1

/-- On a Morse tangle the local maxima of the height along an arc are the critical points with
negative second derivative. -/
theorem isLocalMax_iff {T : TangleB a c} (hT : T.IsMorse) (i : Fin a) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    IsLocalMax (T.arcHeight i) s ↔
      deriv (T.arcHeight i) s = 0 ∧ deriv (deriv (T.arcHeight i)) s < 0 :=
  hT.isLocalMax_iff i hs

/-- The Morse condition only depends on the heights: two tangles whose arcs and circles have the
same third coordinates are Morse tangles together. -/
theorem isMorse_congr_height {T T' : TangleB a c}
    (h : ∀ i s, (T.arc i s).2.2 = (T'.arc i s).2.2)
    (h' : ∀ j s, (T.circle j s).2.2 = (T'.circle j s).2.2) : T.IsMorse ↔ T'.IsMorse := by
  have e : T.arcHeight = T'.arcHeight := funext fun i => funext fun s => h i s
  have e' : T.circleHeight = T'.circleHeight := funext fun j => funext fun s => h' j s
  unfold IsMorse
  rw [e, e']

/-! ### Morse links and critical points on manifolds -/

/-- The link with Morse links in `ℝ³`: a tangle is a Morse tangle when each of its arcs runs along
a component of a Morse link at a constant non-zero speed of the parameter, and each of its
circles is a component of the link, run once by the parameter of period `1` in place of `2π`;
here a curve runs along another one when their heights agree near every parameter. -/
theorem isMorse_of_eventuallyEq_link_height (T : TangleB a c) {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (hL : L.IsMorse)
    (f : Fin a → Fin n) (v p : Fin a → ℝ) (hv : ∀ i, v i ≠ 0) (g : Fin c → Fin n)
    (q : Fin c → ℝ)
    (hf : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      T.arcHeight i =ᶠ[𝓝 s] fun t => L.height (f i) (v i * t + p i))
    (hg : ∀ j s, T.circleHeight j =ᶠ[𝓝 s] fun t => L.height (g j) (2 * Real.pi * t + q j)) :
    T.IsMorse := by
  have h1 : ∀ (ψ : ℝ → ℝ) (v p s : ℝ),
      deriv (fun t => ψ (v * t + p)) s = v * deriv ψ (v * s + p) := by
    intro ψ v p s
    have h := deriv_comp_mul_left (f := fun u => ψ (u + p)) (c := v) (x := s)
    rw [deriv_comp_add_const] at h
    simpa using h
  have h2 : ∀ (ψ : ℝ → ℝ) (v p s : ℝ),
      deriv (deriv fun t => ψ (v * t + p)) s = v * (v * deriv (deriv ψ) (v * s + p)) := by
    intro ψ v p s
    have e : (deriv fun t => ψ (v * t + p)) = fun s => v * deriv ψ (v * s + p) :=
      funext fun s => h1 ψ v p s
    rw [e, deriv_const_mul_field, h1]
  have key : ∀ (φ ψ : ℝ → ℝ) (v p s : ℝ), v ≠ 0 → (φ =ᶠ[𝓝 s] fun t => ψ (v * t + p)) →
      (∀ u, deriv ψ u = 0 → deriv (deriv ψ) u ≠ 0) →
      deriv φ s = 0 → deriv (deriv φ) s ≠ 0 := by
    intro φ ψ v p s hv hφ hψ h0
    rw [hφ.deriv_eq, h1] at h0
    rw [hφ.deriv.deriv_eq, h2]
    have h3 : deriv ψ (v * s + p) = 0 := (mul_eq_zero.mp h0).resolve_left hv
    exact mul_ne_zero hv (mul_ne_zero hv (hψ _ h3))
  exact ⟨fun i s hs => key _ _ _ _ s (hv i) (hf i s hs) (hL (f i)),
    fun j s => key _ _ _ _ s (by positivity) (hg j s) (hL (g j))⟩

/-- A tangle without arcs whose circles are the components of a link in `ℝ³`, each run once by the
parameter of period `1` in place of `2π`, is a Morse tangle exactly when the link is a Morse
link. -/
theorem isMorse_iff_link_isMorse (T : TangleB 0 c)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) c)
    (h : ∀ j s, T.circle j s =
      (L j (2 * Real.pi * s) 0, L j (2 * Real.pi * s) 1, L j (2 * Real.pi * s) 2)) :
    T.IsMorse ↔ L.IsMorse := by
  have hc : ∀ j, T.circleHeight j = fun s => L.height j (2 * Real.pi * s) := fun j =>
    funext fun s => congrArg (fun x => x.2.2) (h j s)
  have h1 : ∀ j s, deriv (T.circleHeight j) s =
      2 * Real.pi * deriv (L.height j) (2 * Real.pi * s) := fun j s => by
    rw [hc, deriv_comp_mul_left, smul_eq_mul]
  have h2 : ∀ j s, deriv (deriv (T.circleHeight j)) s =
      2 * Real.pi * (2 * Real.pi * deriv (deriv (L.height j)) (2 * Real.pi * s)) := fun j s => by
    rw [funext (h1 j), deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
  simp only [IsMorse, Knot.Link.IsMorse, IsEmpty.forall_iff, true_and, h1, h2, mul_eq_zero,
    ne_eq, Real.two_pi_pos.ne', false_or]
  refine forall_congr' fun j => ⟨fun hj t => ?_, fun hj s => hj _⟩
  simpa only [mul_div_cancel₀ t Real.two_pi_pos.ne'] using hj (t / (2 * Real.pi))

/-- The link with critical points of functions on manifolds: a tangle is a Morse tangle exactly
when every critical point of the height along each arc, at a parameter of `[0, 1]`, and along
each circle, a real function on the parameter line, is a non-degenerate critical point in the
sense of `Manifold.IsNondegenerateCriticalPointB`. -/
theorem isMorse_iff_forall_isNondegenerateCriticalPoint (T : TangleB a c) :
    T.IsMorse ↔
      (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, Manifold.IsCriticalPoint 𝓘(ℝ, ℝ) (T.arcHeight i) s →
        Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ) (T.arcHeight i) s) ∧
      ∀ j s, Manifold.IsCriticalPoint 𝓘(ℝ, ℝ) (T.circleHeight j) s →
        Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ) (T.circleHeight j) s := by
  have key : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → ∀ s : ℝ,
      (Manifold.IsCriticalPoint 𝓘(ℝ, ℝ) φ s → Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ) φ s)
        ↔ (deriv φ s = 0 → deriv (deriv φ) s ≠ 0) := by
    intro φ hφ s
    have hd : DifferentiableAt ℝ φ s := hφ.differentiable (by simp) s
    have h1 : fderiv ℝ φ s = 0 ↔ deriv φ s = 0 := by
      constructor
      · intro h; simp [← fderiv_apply_one_eq_deriv, h]
      · intro h; ext; simp [fderiv_eq_smul_deriv, h]
    have h2 : (∀ u : ℝ, u ≠ 0 → ∃ v : ℝ, fderiv ℝ (fderiv ℝ φ) s u v ≠ 0) ↔
        deriv (deriv φ) s ≠ 0 := by
      constructor
      · intro h
        obtain ⟨v, hv⟩ := h 1 one_ne_zero
        rw [SecondDerivative.fderiv_fderiv_real] at hv
        exact fun h0 => hv (by rw [h0, mul_zero])
      · intro h u hu
        exact ⟨1, by rw [SecondDerivative.fderiv_fderiv_real]; simp [hu, h]⟩
    simp only [Manifold.isCriticalPoint_iff_fderiv,
      Manifold.isNondegenerateCriticalPoint_iff_fderiv, h1, h2, hd, true_and]
    exact ⟨fun h ht => (h ht).2, fun h ht => ⟨ht, h ht⟩⟩
  unfold IsMorse
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i s hs => (key _ (_root_.TangleB.contDiff_arcHeight T i) s).2 (h1 i s hs),
      fun j s => (key _ (_root_.TangleB.contDiff_circleHeight T j) s).2 (h2 j s)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i s hs => (key _ (_root_.TangleB.contDiff_arcHeight T i) s).1 (h1 i s hs),
      fun j s => (key _ (_root_.TangleB.contDiff_circleHeight T j) s).1 (h2 j s)⟩

end MorseSanity

end TangleB
