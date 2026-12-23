/-
Bing and Whitehead doubles in the solid torus and mixed Bing–Whitehead defining sequences.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Bing doubles, Whitehead doubles and mixed Bing–Whitehead sequences

In the solid torus `S¹ × D²` take a flat ellipse that spans an arc of length four of the circle
factor.  Two such ellipses, centred at opposite points and lying in perpendicular planes, clasp
each other at both ends: their closed tubes form the standard Bing double.  A single ellipse
spanning an arc of length eight, whose plane turns by a right angle in each full turn of the
circle, clasps itself: its closed tube is the standard Whitehead double.

Doubles are ramified: the solid torus holds some number `n ≥ 1` of parallel thinner copies of
itself, and each copy holds a double, the clasp of a Whitehead double of either sign in each.  A
mixed Bing–Whitehead defining sequence starts with a solid torus, and in each component of a stage
the next stage is a ramified Bing or Whitehead double, as a given word prescribes.

## Main definitions

* `TopologicalFour.IsBingDouble`, `TopologicalFour.IsWhiteheadDouble`: ramified doubles of a
  solid torus lying in any space.
* `TopologicalFour.IsMixedBingWhitehead`: mixed Bing–Whitehead defining sequences.
* `TopologicalFour.mixedElement`: the elements of the decomposition that a sequence defines.
-/

open Set Metric Topology

namespace TopologicalFour

/-- The solid torus `S¹ × D²`. -/
abbrev SolidTorus : Type := Circle × closedBall (0 : ℂ) 1

/-- The height over the middle plane and the position across it, of the point with tube
coordinates `q` on an ellipse with small half axis `1/2` and tube of radius `1/16`. -/
noncomputable def tubeOffset (q : SolidTorus) : ℂ :=
  ((1 / 2 + (q.2 : ℂ).re / 16) * (q.1 : ℂ).im : ℝ) + ((q.2 : ℂ).im / 16 : ℝ) * Complex.I

theorem norm_tubeOffset_le (q : SolidTorus) : ‖tubeOffset q‖ ≤ 5 / 8 := by
  have hw : ‖(q.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 q.2.2
  have h1 := (Complex.abs_re_le_norm (q.2 : ℂ)).trans hw
  have h2 := (Complex.abs_im_le_norm (q.2 : ℂ)).trans hw
  have h3 := (Complex.abs_im_le_norm (q.1 : ℂ)).trans q.1.norm_coe.le
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul]
  have h4 : |1 / 2 + (q.2 : ℂ).re / 16| ≤ 9 / 16 :=
    abs_le.2 ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩
  have h5 : |(q.2 : ℂ).im / 16| ≤ 1 / 16 :=
    abs_le.2 ⟨by linarith [(abs_le.1 h2).1], by linarith [(abs_le.1 h2).2]⟩
  nlinarith [abs_nonneg (1 / 2 + (q.2 : ℂ).re / 16), abs_nonneg (q.1 : ℂ).im]

theorem continuous_tubeOffset : Continuous tubeOffset := by
  unfold tubeOffset; fun_prop

/-- The transverse coordinate of a tube turned by the unit complex number `c`. -/
noncomputable def turnedOffset (c : ℂ) (hc : ‖c‖ = 1) (q : SolidTorus) : closedBall (0 : ℂ) 1 :=
  ⟨c * tubeOffset q, mem_closedBall_zero_iff.2 (by
    rw [norm_mul, hc, one_mul]; linarith [norm_tubeOffset_le q])⟩

/-- The angle swept along a tube of long half axis `a`. -/
noncomputable def tubeAngle (a : ℝ) (q : SolidTorus) : ℝ :=
  (a + (q.2 : ℂ).re / 16) * (q.1 : ℂ).re

theorem continuous_tubeAngle (a : ℝ) : Continuous (tubeAngle a) := by
  unfold tubeAngle; fun_prop

/-- The two closed tubes of the standard Bing double: the ellipse of half axes `2`, `1/2` in the
plane of real transverse coordinate about the angle `0`, and its like in the perpendicular plane
about the angle `π`. -/
noncomputable def bingTube : Fin 2 → C(SolidTorus, SolidTorus) :=
  ![⟨fun q => (Circle.exp (tubeAngle 2 q), turnedOffset 1 norm_one q), by
      have := continuous_tubeAngle 2; have := continuous_tubeOffset
      unfold turnedOffset; fun_prop⟩,
    ⟨fun q => (Circle.exp (Real.pi + tubeAngle 2 q), turnedOffset Complex.I Complex.norm_I q), by
      have := continuous_tubeAngle 2; have := continuous_tubeOffset
      unfold turnedOffset; fun_prop⟩]

/-- The closed tube of the standard Whitehead double: the ellipse of half axes `4`, `1/2` in the
cover of the circle factor, its plane turned by a quarter of the angle. -/
noncomputable def whiteheadTube : C(SolidTorus, SolidTorus) :=
  ⟨fun q => (Circle.exp (tubeAngle 4 q),
      turnedOffset (Circle.exp (tubeAngle 4 q / 4) : ℂ) (Circle.norm_coe _) q), by
    have := continuous_tubeAngle 4; have := continuous_tubeOffset
    unfold turnedOffset; fun_prop⟩

/-- The parallel copy number `i` of `n`: the solid torus scaled by `1/n` across the circle and
moved to the centre `(2i + 1 - n)/n` on the real axis. -/
noncomputable def parallelCopy (n : ℕ) (i : Fin n) : C(SolidTorus, SolidTorus) :=
  ⟨fun q => (q.1, ⟨((2 * (i : ℝ) + 1 - n) / n : ℝ) + (q.2 : ℂ) / n,
      mem_closedBall_zero_iff.2 (by
        have hw : ‖(q.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 q.2.2
        have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
        have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        have hn : (0 : ℝ) < n := by linarith
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_real, norm_div, norm_div, Complex.norm_natCast, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos hn, ← add_div, div_le_one hn]
        have : |2 * (i : ℝ) + 1 - n| ≤ n - 1 := abs_le.2 ⟨by linarith, by linarith⟩
        linarith)⟩), by fun_prop⟩

/-- The reflection of the cross section when `b` is true, and the identity otherwise. -/
noncomputable def reflection (b : Bool) : C(SolidTorus, SolidTorus) :=
  if b then ⟨fun q => (q.1, ⟨Complex.conjCLE (q.2 : ℂ), mem_closedBall_zero_iff.2 (by
    simpa using mem_closedBall_zero_iff.1 q.2.2)⟩), by fun_prop⟩
  else ContinuousMap.id _

variable {X : Type*} [TopologicalSpace X]

/-- The set `S` is a ramified Bing double in the solid torus `T`: some homeomorphism of `S¹ × D²`
onto `T` carries onto `S` the standard Bing doubles, each two solid tori that clasp each other
twice, in `n ≥ 1` parallel copies of the solid torus.

Original citation: Behrens, Kalmár, Kim, Powell, Ray, The Disc Embedding Theorem.
See more: Kasprowski, Powell, Shrinking of toroidal decomposition spaces, arXiv:1307.0154, §1
Convention: a double is a pair of sets up to homeomorphism, as decomposition theory takes it: no framing of T is recorded, so mirror images and a twist of all of T give the same pair; ramified, n = 1 being the plain double; the copies lie side by side with radius 1/n. -/
def IsBingDouble (T S : Set X) : Prop :=
  ∃ (n : ℕ) (f : SolidTorus → X), 0 < n ∧ IsEmbedding f ∧ range f = T ∧
    S = f '' ⋃ i : Fin n, ⋃ b, range ((parallelCopy n i).comp (bingTube b))

/-- The set `S` is a ramified Whitehead double in the solid torus `T`: some homeomorphism of
`S¹ × D²` onto `T` carries onto `S` standard Whitehead doubles, each one solid torus that clasps
itself, in `n ≥ 1` parallel copies of the solid torus, reflected in those of the copies chosen.

Original citation: Behrens, Kalmár, Kim, Powell, Ray, The Disc Embedding Theorem.
See more: Kasprowski, Powell, Shrinking of toroidal decomposition spaces, arXiv:1307.0154, §1
Convention: a double is a pair of sets up to homeomorphism, as decomposition theory takes it: no framing of T is recorded, so twisted and untwisted doubles of T are one pair; ramified, n = 1 being the plain double; each copy has a clasp of either sign, by a reflection of its cross section. -/
def IsWhiteheadDouble (T S : Set X) : Prop :=
  ∃ (n : ℕ) (f : SolidTorus → X) (s : Fin n → Bool), 0 < n ∧ IsEmbedding f ∧ range f = T ∧
    S = f '' ⋃ i : Fin n, range ((parallelCopy n i).comp ((reflection (s i)).comp whiteheadTube))

/-- A mixed Bing–Whitehead defining sequence with word `w`: the sets `T k` decrease from a solid
torus `T 0`, and inside each component of `T k` the next stage is a Bing double of that component
when `w k` is false and a Whitehead double of it when `w k` is true.

Original citation: Behrens, Kalmár, Kim, Powell, Ray, The Disc Embedding Theorem.
See more: Kasprowski, Powell, Shrinking of toroidal decomposition spaces, arXiv:1307.0154, §1
Convention: the word lists the stages one by one, Bing is false and Whitehead true; any word is allowed, the conditions on the lengths of the runs belong to the theorems. -/
structure IsMixedBingWhitehead (w : ℕ → Bool) (T : ℕ → Set X) : Prop where
  /-- The first stage is a solid torus. -/
  zero : ∃ f : SolidTorus → X, IsEmbedding f ∧ range f = T 0
  /-- Each stage lies in the one before. -/
  antitone : Antitone T
  /-- Within a component of a stage the next one is the double prescribed by the word. -/
  step : ∀ k, ∀ x ∈ T k,
    if w k then IsWhiteheadDouble (connectedComponentIn (T k) x)
      (connectedComponentIn (T k) x ∩ T (k + 1))
    else IsBingDouble (connectedComponentIn (T k) x) (connectedComponentIn (T k) x ∩ T (k + 1))

/-- The element through `x` of the decomposition defined by a sequence `T`: the component of `x`
in the intersection of all stages, and the point `x` alone outside it.

Original citation: Behrens, Kalmár, Kim, Powell, Ray, The Disc Embedding Theorem.
See more: Kasprowski, Powell, Shrinking of toroidal decomposition spaces, arXiv:1307.0154, §1
Convention: for any sequence of sets; points outside the intersection are elements by themselves. -/
def mixedElement (T : ℕ → Set X) (x : X) : Set X :=
  insert x (connectedComponentIn (⋂ k, T k) x)

end TopologicalFour
