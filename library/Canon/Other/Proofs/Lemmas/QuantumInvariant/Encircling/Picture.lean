import Canon.Other.Proofs.Lemmas.Knot.Tangle.Braiding
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Encircling.Diagram
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Straight
import Canon.Other.Proofs.Lemmas.Skein.RibbonExamples
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.ArcsPicture
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The picture of a circle round a bundle

Vertical lines over the places of a row in the middle of the cube, with a tilted circle round them
whose framing is parallel to the plane of the drawing, are a drawing of the diagram of a circle
round the bundle. The lowest point of the circle is left of all lines and its highest one right of
them; one arm passes in front of the lines and the other behind.

## Main definitions

* `Canon.Skein.Encircled.circlePoint`: the tilted circle.

## Main results

* `Canon.Skein.Encircled.isDrawing`: the picture is a drawing of `encircling`.
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.Skein.Encircled

open SlicedTangle RibbonExamples

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-! ### The circle and its arms -/

/-- The sign of a side: `1` for the front. -/
def side (o : Bool) : ℝ := bif o then 1 else -1

/-- The tilted circle round the middle of the cube; it runs upwards on the left, where it is in
front exactly if `o` holds. -/
def circlePoint (o : Bool) (u : ℝ) : Space :=
  !₂[3 / 4 * cos (2 * π * u), (4 * cos (2 * π * u) - 3 * sin (2 * π * u)) / 20,
    -(side o * (3 / 4) * sin (2 * π * u))]

/-- Half the width of the circle at the relative height `w`. -/
def halfWidth (w : ℝ) : ℝ := √(1 - w ^ 2)

/-- The arm of the circle on the right, with the downward direction, if `b` holds, and the one on
the left otherwise, as functions of the height. -/
def arm (o b : Bool) (y : ℝ) : Space :=
  !₂[3 / 4 * (4 / 5 * (4 * y) + side b * (3 / 5) * halfWidth (4 * y)), y,
    side o * (3 / 4) * (3 / 5 * (4 * y) - side b * (4 / 5) * halfWidth (4 * y))]

lemma side_mul_self (b : Bool) : side b * side b = 1 := by cases b <;> simp [side]

lemma abs_four_mul_le {y : ℝ} (hy : |y| ≤ 1 / 4) : |4 * y| ≤ 1 := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith

lemma halfWidth_sq {w : ℝ} (hw : |w| ≤ 1) : halfWidth w ^ 2 = 1 - w ^ 2 :=
  sq_sqrt (by nlinarith [abs_le.1 hw])

lemma halfWidth_nonneg (w : ℝ) : 0 ≤ halfWidth w := sqrt_nonneg _

lemma halfWidth_pos {w : ℝ} (hw : |w| < 1) : 0 < halfWidth w :=
  sqrt_pos.2 (by nlinarith [abs_lt.1 hw])

lemma continuous_arm (o b : Bool) : Continuous (arm o b) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by fin_cases i <;> simp [halfWidth] <;> fun_prop)

lemma arm_quarter (o : Bool) {y : ℝ} (hy : |y| = 1 / 4) : arm o true y = arm o false y := by
  have : halfWidth (4 * y) = 0 := by
    rcases (abs_eq (by norm_num)).1 hy with rfl | rfl <;> norm_num [halfWidth]
  simp [arm, this]

/-- A point of the circle lies on the arm of its half. -/
lemma circlePoint_eq_arm (o : Bool) (u : ℝ) :
    |circlePoint o u 1| ≤ 1 / 4 ∧ circlePoint o u =
      arm o (decide (0 ≤ 3 * cos (2 * π * u) + 4 * sin (2 * π * u))) (circlePoint o u 1) := by
  set x := cos (2 * π * u)
  set z := sin (2 * π * u)
  have hxz : x ^ 2 + z ^ 2 = 1 := cos_sq_add_sin_sq _
  have hy : circlePoint o u 1 = (4 * x - 3 * z) / 20 := by simp [circlePoint, x, z]
  have hw : halfWidth (4 * ((4 * x - 3 * z) / 20)) = |3 * x + 4 * z| / 5 := by
    rw [halfWidth, show 1 - (4 * ((4 * x - 3 * z) / 20)) ^ 2 = ((3 * x + 4 * z) / 5) ^ 2 by
      linear_combination -hxz, sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  refine ⟨?_, ?_⟩
  · rw [hy, abs_le]
    constructor <;> nlinarith [sq_nonneg (4 * x + 3 * z + 5), sq_nonneg (4 * x - 3 * z - 5),
      sq_nonneg (4 * x - 3 * z + 5), sq_nonneg (3 * x + 4 * z)]
  · ext i
    simp only [hy, arm, hw]
    by_cases h : 0 ≤ 3 * x + 4 * z
    · rw [decide_eq_true h, abs_of_nonneg h]
      fin_cases i <;> simp [circlePoint, side, x, z] <;> ring
    · rw [decide_eq_false h, abs_of_neg (not_le.1 h)]
      fin_cases i <;> simp [circlePoint, side, x, z] <;> ring

/-- The arms lie on the circle. -/
lemma exists_circlePoint_eq_arm (o b : Bool) {y : ℝ} (hy : |y| ≤ 1 / 4) :
    ∃ u ∈ Icc (0 : ℝ) 1, circlePoint o u = arm o b y := by
  set h := halfWidth (4 * y)
  set p : ℝ := 4 / 5 * (4 * y) + side b * (3 / 5) * h
  set q : ℝ := -(3 / 5 * (4 * y) - side b * (4 / 5) * h)
  have hh : h ^ 2 = 1 - (4 * y) ^ 2 := halfWidth_sq (abs_four_mul_le hy)
  have hpq : p ^ 2 + q ^ 2 = 1 := by
    linear_combination hh + h ^ 2 * side_mul_self b
  set z : ℂ := ⟨p, q⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, show p * p + q * q = 1 by linear_combination hpq,
      sqrt_one]
  have hz0 : z ≠ 0 := fun e => by simp [e] at hz
  set θ := toIcoMod two_pi_pos 0 z.arg
  have hθ : θ ∈ Ico 0 (2 * π) := by simpa using toIcoMod_mem_Ico two_pi_pos 0 z.arg
  have hc : cos θ = p ∧ sin θ = q := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, θ = z.arg + k * (2 * π) :=
      ⟨-toIcoDiv two_pi_pos 0 z.arg, by
        simp only [θ, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]; push_cast; ring⟩
    rw [hk, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, Complex.cos_arg hz0, Complex.sin_arg,
      hz]
    simp [z]
  refine ⟨θ / (2 * π), ⟨div_nonneg hθ.1 two_pi_pos.le, (div_le_one two_pi_pos).2 hθ.2.le⟩, ?_⟩
  ext i
  simp only [circlePoint, arm, mul_div_cancel₀ θ two_pi_pos.ne', hc.1, hc.2]
  fin_cases i <;> simp [p, q, h] <;> ring

/-- The heights of the circle change with the direction of the arm. -/
lemma hasDerivAt_circlePoint_one (o : Bool) (u : ℝ) :
    HasDerivAt (fun t => circlePoint o t 1)
      (-(π / 10) * (3 * cos (2 * π * u) + 4 * sin (2 * π * u))) u := by
  have h : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * π)
  simp only [circlePoint, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  exact ((((h.cos).const_mul 4).sub ((h.sin).const_mul 3)).div_const 20).congr_deriv (by ring)

/-! ### The lines -/

variable {n : ℕ}

/-- The places of the lines. -/
def lane (n : ℕ) (j : Fin n) : ℝ := 3 / 4 * lanePlace n j

/-- The places between the lines. -/
def gap (n k : ℕ) : ℝ := 3 / 4 * (-(1 / 2) + (k + 1 / 2) / (n + 1))

/-- A quarter of the distance of two lines. -/
def quarter (n : ℕ) : ℝ := 3 / 16 / (n + 1)

lemma quarter_pos (n : ℕ) : 0 < quarter n := by unfold quarter; positivity

lemma lane_eq (j : Fin n) : lane n j = gap n j + 2 * quarter n := by
  simp only [lane, gap, quarter, lanePlace]; ring

lemma gap_succ (n k : ℕ) : gap n (k + 1) = gap n k + 4 * quarter n := by
  simp only [gap, quarter]; push_cast; ring

lemma gap_le_gap {j k : ℕ} (h : j ≤ k) : gap n j ≤ gap n k := by
  simp only [gap]
  gcongr

lemma abs_gap_lt {k : ℕ} (hk : k ≤ n) : |gap n k| < 3 / 8 := by
  have hk' : (k : ℝ) ≤ n := Nat.cast_le.2 hk
  have h1 : (0 : ℝ) < (k + 1 / 2) / (n + 1) := by positivity
  have h2 : ((k : ℝ) + 1 / 2) / (n + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  rw [gap, abs_lt]
  constructor <;> linarith

lemma abs_lane_lt (j : Fin n) : |lane n j| < 3 / 8 := by
  have := abs_lanePlace_lt n j
  rw [lane, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
  linarith

lemma lane_mem (j : Fin n) : gap n j + quarter n < lane n j ∧
    lane n j < gap n (j + 1) - quarter n := by
  have := quarter_pos n
  constructor <;> linarith [lane_eq j, gap_succ n j]

lemma gap_lt_gap {j k : ℕ} (h : j < k) : gap n j < gap n k := by
  simp only [gap]
  gcongr

lemma lane_injective (n : ℕ) : Function.Injective (lane n) := fun i j e => by
  rw [lane_eq, lane_eq] at e
  rcases lt_trichotomy (i : ℕ) j with h | h | h
  · exact absurd e (by linarith [gap_lt_gap (n := n) h])
  · exact Fin.ext h
  · exact absurd e (by linarith [gap_lt_gap (n := n) h])

/-- The lines and the two arms, by their points over a height. -/
def strand (o : Bool) : Fin n ⊕ Bool → ℝ → Space
  | .inl j, y => !₂[lane n j, y, 0]
  | .inr b, y => arm o b y

lemma strand_one (o : Bool) (i : Fin n ⊕ Bool) (y : ℝ) : strand o i y 1 = y := by
  rcases i with j | b <;> simp [strand, arm]

lemma continuous_strand (o : Bool) (i : Fin n ⊕ Bool) : Continuous (strand o i) := by
  rcases i with j | b
  · exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun k => by fin_cases k <;> simp <;> fun_prop)
  · exact continuous_arm o b

/-- The circle does not meet the lines. -/
lemma arm_ne_lane (o b : Bool) {y : ℝ} (hy : |y| ≤ 1 / 4) (j : Fin n) :
    arm o b y ≠ !₂[lane n j, y, 0] := by
  intro e
  have e0 := congrArg (fun p : Space => p 0) e
  have e2 := congrArg (fun p : Space => p 2) e
  simp [arm] at e0 e2
  have hh := halfWidth_sq (abs_four_mul_le hy)
  have hl := abs_lt.1 (abs_lane_lt j)
  rcases e2 with h | h
  · cases o <;> simp [side] at h
  · have hp : (4 / 5 * (4 * y) + side b * (3 / 5) * halfWidth (4 * y)) ^ 2 = 1 := by
      linear_combination hh + halfWidth (4 * y) ^ 2 * side_mul_self b +
        (side b * (4 / 5) * halfWidth (4 * y) - 3 / 5 * (4 * y)) * h
    nlinarith

/-- Different strands meet only at the extrema. -/
lemma strand_injective (o : Bool) {i j : Fin n ⊕ Bool} {y : ℝ}
    (hi : ∀ b, i = .inr b → |y| < 1 / 4) (hj : ∀ b, j = .inr b → |y| ≤ 1 / 4)
    (e : strand o i y = strand o j y) : i = j := by
  rcases i with i | b <;> rcases j with j | c
  · have e0 := congrArg (fun p : Space => p 0) e
    exact congrArg _ (lane_injective n (by simpa [strand] using e0))
  · exact absurd e.symm (arm_ne_lane o c (hj c rfl) i)
  · exact absurd e (arm_ne_lane o b (hi b rfl).le j)
  · have hw : 0 < halfWidth (4 * y) := halfWidth_pos (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [hi b rfl])
    have e0 := congrArg (fun p : Space => p 0) e
    cases b <;> cases c <;> first | rfl | (simp [strand, arm, side] at e0; nlinarith)

/-! ### The picture -/

/-- The velocity of the circle. -/
def circleVel (o : Bool) (u : ℝ) : Space :=
  !₂[-(3 / 2 * π * sin (2 * π * u)),
    -(π / 10) * (3 * cos (2 * π * u) + 4 * sin (2 * π * u)),
    -(side o * (3 / 2) * π * cos (2 * π * u))]

/-- A curve given by its coordinates. -/
lemma hasDerivAt_coords {x y z : ℝ → ℝ} {x' y' z' t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun u => (!₂[x u, y u, z u] : Space)) !₂[x', y', z'] t :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_pi (φ := fun u => ![x u, y u, z u]) (φ' := ![x', y', z'])).2 fun i => by
      fin_cases i <;> simpa using ‹_›) :)

lemma hasDerivAt_circlePoint (o : Bool) (u : ℝ) :
    HasDerivAt (circlePoint o) (circleVel o u) u := by
  have h : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * π)
  exact hasDerivAt_coords (((h.cos).const_mul (3 / 4 : ℝ)).congr_deriv (by ring))
    (by simpa [circlePoint] using hasDerivAt_circlePoint_one o u)
    (((h.sin).const_mul (side o * (3 / 4))).fun_neg.congr_deriv (by ring))

/-- The band of the line over the place `j`, framed by a vector of length `f`. -/
def laneBand (s : List (TangleEnd κ)) (f : Fin s.length → ℝ) (j : Fin s.length) (t : ℝ) :
    TangentBundle (𝓡 3) Space :=
  framedPoint !₂[lane s.length j, side (s.get j).2 * (2 * t - 1), 0]
    !₂[-(side (s.get j).2 * f j), 0, 0]

/-- The band of the circle with the framing `A`. -/
def circleBand (o : Bool) (A : ℝ → Space) (u : ℝ) : TangentBundle (𝓡 3) Space :=
  framedPoint (circlePoint o u) (A u)

/-- The picture of the lines and the circle. -/
def picture (o : Bool) (s : List (TangleEnd κ)) (f : Fin s.length → ℝ) (A : ℝ → Space) (δ : κ) :
    SpacePicture κ Coupon :=
  ((⋃ j, RibbonPicture.strandRibbon (laneBand s f j) (Icc 0 1) (s.get j).1) ∪
    RibbonPicture.strandRibbon (circleBand o A) (Icc 0 1) δ, ∅)

/-- A framing of the circle as in a drawing. -/
structure IsPlanarFraming (o : Bool) (A : ℝ → Space) : Prop where
  smooth : ContDiff ℝ ∞ A
  periodic : Function.Periodic A 1
  planar : ∀ u, A u 2 = 0
  left : ∀ u, 0 < circleVel o u 0 * A u 1 - circleVel o u 1 * A u 0

/-- The end of a strand: the circle rises on its left arm and falls on its right one. -/
def strandEnd (s : List (TangleEnd κ)) (δ : κ) : Fin s.length ⊕ Bool → TangleEnd κ
  | .inl j => s.get j
  | .inr b => (δ, !b)

/-- The heights of a strand. -/
def height {n : ℕ} : Fin n ⊕ Bool → ℝ
  | .inl _ => 1
  | .inr _ => 1 / 4

variable {o : Bool} {s : List (TangleEnd κ)} {f : Fin s.length → ℝ} {A : ℝ → Space} {δ : κ}

lemma contDiff_circlePoint (o : Bool) : ContDiff ℝ ∞ (circlePoint o) :=
  contDiff_euclidean.2 fun i => by fin_cases i <;> simp [circlePoint] <;> fun_prop

/-- What a ribbon point of the picture is. -/
lemma exists_strand_of_mem (hf : ∀ j, 0 < f j) (hA : IsPlanarFraming o A)
    {d : RibbonPoint κ (𝓡 3) Space}
    (hd : d ∈ (picture o s f A δ : SpacePicture κ Coupon).ribbons) :
    ∃ (i : Fin s.length ⊕ Bool) (y : ℝ), |y| ≤ height i ∧ d.framed.proj = strand o i y ∧
      IsFramedLeft d ∧ d.colour = (strandEnd s δ i).1 ∧ ((∀ b, i = .inr b → |y| < 1 / 4) →
        bif (strandEnd s δ i).2 then 0 < coord 1 d.direction else coord 1 d.direction < 0) := by
  rcases hd with hd | ⟨u, hu, r, hr, rfl⟩
  · obtain ⟨j, t, ht, r, hr, rfl⟩ := mem_iUnion.1 hd
    set σ := side (s.get j).2
    have hσ : σ * σ = 1 := side_mul_self _
    have hv : (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (laneBand s f j u).proj) (Icc 0 1) t (1 : ℝ) :
        Space) = !₂[0, σ * 2, 0] := by
      refine velocityWithin_eq _ (hasDerivAt_coords (hasDerivAt_const _ _) ?_
        (hasDerivAt_const _ _)) ht
      simpa [σ] using (((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1).const_mul σ
    refine ⟨.inl j, σ * (2 * t - 1), ?_, rfl, ⟨?_, ?_⟩, rfl, fun _ => ?_⟩
    · show |σ * (2 * t - 1)| ≤ 1
      rw [abs_le]
      rcases (by simp only [σ]; cases (s.get j).2 <;> simp [side] : σ = 1 ∨ σ = -1) with
        e | e <;> rw [e] <;>
        constructor <;> linarith [ht.1, ht.2]
    · simp [coord, laneBand, framedPoint]
    · show 0 < EuclideanSpace.proj 0 (r • _ : Space) * _ - EuclideanSpace.proj 1 (r • _ : Space) * _
      dsimp only [tangentMapWithin]
      erw [hv]
      have := mul_pos hr (hf j)
      simp [coord, laneBand, framedPoint, σ]
      cases s[(j : ℕ)].2 <;> simp [side] <;> nlinarith
    · show bif (s.get j).2 then 0 < EuclideanSpace.proj 1 (r • _ : Space)
        else EuclideanSpace.proj 1 (r • _ : Space) < 0
      dsimp only [tangentMapWithin]
      erw [hv]
      simp only [σ]
      cases (s.get j).2 <;> simp [side] <;> linarith
  · obtain ⟨hy, he⟩ := circlePoint_eq_arm o u
    set b := decide (0 ≤ 3 * cos (2 * π * u) + 4 * sin (2 * π * u)) with hb
    have hv : (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun t => (circleBand o A t).proj) (Icc 0 1) u (1 : ℝ) :
        Space) = circleVel o u := velocityWithin_eq _ (hasDerivAt_circlePoint o u) hu
    refine ⟨.inr b, circlePoint o u 1, hy, he, ⟨?_, ?_⟩, rfl, fun h => ?_⟩
    · simpa [coord, circleBand, framedPoint] using hA.planar u
    · show 0 < EuclideanSpace.proj 0 (r • _ : Space) * _ - EuclideanSpace.proj 1 (r • _ : Space) * _
      dsimp only [tangentMapWithin]
      erw [hv]
      have := mul_pos hr (hA.left u)
      simp [coord, circleBand, framedPoint]
      nlinarith
    · have hlt := abs_lt.1 (h b rfl)
      have hne : 3 * cos (2 * π * u) + 4 * sin (2 * π * u) ≠ 0 := fun h0 => by
        have h1 : (4 * circlePoint o u 1) ^ 2 = 1 := by
          simp only [circlePoint, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
          linear_combination cos_sq_add_sin_sq (2 * π * u) -
            (3 * cos (2 * π * u) + 4 * sin (2 * π * u)) / 25 * h0
        nlinarith
      show bif !b then 0 < EuclideanSpace.proj 1 (r • _ : Space)
        else EuclideanSpace.proj 1 (r • _ : Space) < 0
      dsimp only [tangentMapWithin]
      erw [hv]
      have hpos := mul_pos hr (div_pos pi_pos (by norm_num : (0 : ℝ) < 10))
      by_cases h0 : 0 ≤ 3 * cos (2 * π * u) + 4 * sin (2 * π * u)
      · simp [hb, decide_eq_true h0, circleVel]
        nlinarith [h0.lt_of_ne' hne]
      · simp [hb, decide_eq_false h0, circleVel]
        nlinarith [not_le.1 h0]

/-- The picture covers the strands. -/
lemma strand_mem_ribbonSet (i : Fin s.length ⊕ Bool) {y : ℝ} (hy : |y| ≤ height i) :
    strand o i y ∈ (picture o s f A δ : SpacePicture κ Coupon).ribbonSet := by
  rcases i with j | b
  · set σ := side (s.get j).2
    have ht : (σ * y + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
      change |y| ≤ 1 at hy
      have := abs_le.1 hy
      rcases (by simp only [σ]; cases (s.get j).2 <;> simp [side] : σ = 1 ∨ σ = -1) with
        e | e <;> rw [e] <;>
        constructor <;> linarith
    refine ⟨_, .inl (mem_iUnion.2 ⟨j, _, ht, 1, one_pos, rfl⟩), ?_⟩
    show (!₂[lane s.length j, σ * (2 * ((σ * y + 1) / 2) - 1), 0] : Space) = _
    rw [show σ * (2 * ((σ * y + 1) / 2) - 1) = y by
      linear_combination y * side_mul_self (s.get j).2]
    rfl
  · obtain ⟨u, hu, he⟩ := exists_circlePoint_eq_arm o b (y := y) hy
    exact ⟨_, .inr ⟨u, hu, 1, one_pos, rfl⟩, he⟩

variable (hf : ∀ j, 0 < f j) (hA : IsPlanarFraming o A)
include hf hA

/-- The strands that show in a region are the strands of its part of the picture. -/
lemma isStrands_restrict {U : Set Space} {m : ℕ} {e : Fin m → TangleEnd κ} {lo hi : Fin m → ℝ}
    {γ : Fin m → ℝ → Space} (g : Fin m → Fin s.length ⊕ Bool)
    (hγ : ∀ k, γ k = strand o (g k)) (he : ∀ k, e k = strandEnd s δ (g k))
    (hmem : ∀ k, ∀ y ∈ Icc (lo k) (hi k), |y| ≤ height (g k) ∧ strand o (g k) y ∈ U)
    (hint : ∀ k b, g k = .inr b → ∀ y ∈ Ioo (lo k) (hi k), |y| < 1 / 4)
    (hall : ∀ (i : Fin s.length ⊕ Bool) (y : ℝ), |y| ≤ height i → strand o i y ∈ U →
      ∃ k, y ∈ Icc (lo k) (hi k) ∧ strand o i y = strand o (g k) y) :
    IsStrands ((picture o s f A δ : SpacePicture κ Coupon).restrict U) e lo hi γ := by
  simp only [IsStrands, hγ, he]
  refine ⟨fun k => (continuous_strand o _).continuousOn, fun k y _ => strand_one o _ y, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨d, ⟨hd, hdU⟩, rfl⟩
      obtain ⟨i, y, hy, hp, -⟩ := exists_strand_of_mem hf hA hd
      obtain ⟨k, hk, e⟩ := hall i y hy (hp ▸ hdU)
      exact mem_iUnion.2 ⟨k, y, hk, e.symm.trans hp.symm⟩
    · intro hz
      obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨d, hd, hp⟩ := strand_mem_ribbonSet (o := o) (f := f) (A := A) (δ := δ)
        (Coupon := Coupon) (g k) (hmem k y hy).1
      change d.framed.proj = _ at hp
      exact ⟨d, ⟨hd, by rw [hp]; exact (hmem k y hy).2⟩, hp⟩
  · rintro d ⟨hd, -⟩
    obtain ⟨i, y', hy', hp, hl, hc, hdir⟩ := exists_strand_of_mem hf hA hd
    refine ⟨hl, fun k y hy e => ?_⟩
    obtain rfl : y' = y := by
      have := congrArg (fun p : Space => p 1) (hp.symm.trans e)
      simpa [strand_one] using this
    obtain rfl : g k = i := strand_injective o (fun b hb => hint k b hb _ hy)
      (fun b hb => by subst hb; exact hy') (e.symm.trans hp)
    exact ⟨hc, hdir fun b hb => hint k b hb _ hy⟩

/-- Strands in their order from left to right are vertical. -/
lemma isVertical_restrict {U : Set Space} {a b : ℝ} (L : List (Fin s.length ⊕ Bool))
    {l : List (TangleEnd κ)} (hl : L.map (strandEnd s δ) = l)
    (hord : ∀ y ∈ Icc a b, L.Pairwise fun i j => strand o i y 0 < strand o j y 0)
    (hmem : ∀ i ∈ L, ∀ y ∈ Icc a b, |y| ≤ height i ∧ strand o i y ∈ U)
    (hint : ∀ c, .inr c ∈ L → ∀ y ∈ Ioo a b, |y| < 1 / 4)
    (hall : ∀ (i : Fin s.length ⊕ Bool) (y : ℝ), |y| ≤ height i → strand o i y ∈ U →
      i ∈ L ∧ y ∈ Icc a b) :
    IsVertical ((picture o s f A δ : SpacePicture κ Coupon).restrict U) l a b := by
  subst hl
  refine ⟨by simp [RibbonPicture.restrict, RibbonPicture.coupons, picture],
    fun k => strand o (L.get (k.cast (by simp))), ?_, fun i j hij y hy => ?_⟩
  · refine isStrands_restrict hf hA (fun k => L.get (k.cast (by simp))) (fun _ => rfl)
      (fun k => by simp) (fun k y hy => hmem _ (List.get_mem _ _) y hy)
      (fun k c hc y hy => hint c (hc ▸ List.get_mem _ _) y hy) fun i y hy hU => ?_
    obtain ⟨hi, hab⟩ := hall i y hy hU
    obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hi
    exact ⟨k.cast (by simp), hab, rfl⟩
  · exact List.pairwise_iff_get.1 (hord y hy) _ _ hij

end Canon.Skein.Encircled

end
