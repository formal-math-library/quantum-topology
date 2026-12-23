/-
Tests for the elements `x₁`, `x₂`, `y` of the skein algebra of the twice-punctured disc.
-/
import Canon.Skein.TwicePuncturedDisc.Generators
import Canon.Skein.TwicePuncturedDisc.Loops.Sanity
import Canon.Lemmas.Skein.AlgebraAugmentation
import Canon.Lemmas.Skein.TwicePuncturedDisc.LoopInvariants
import Canon.Lemmas.Skein.TwicePuncturedDisc.PolarLoop

/-!
# Tests for the elements `x₁`, `x₂`, `y`

The tests show that each generator is the class of the framed knot which is the image of the
strip `ℝ × [-1, 1]` under the band of its loop, and is the polynomial `X` threaded along the loop; that threading a polynomial along a loop is
evaluating it at the generator; and that the generators are the classes of three round circles
of the disc.  The three generators commute, and the half-turn of the disc exchanges `x₁` and
`x₂` and fixes `y`.  Each generator is the class of every loop parallel to the corresponding
boundary circle: a circle of any admissible radius, at any heights, with a band of any width.

For `A + A⁻¹ = 1` the two winding characters of the skein algebra, which count modulo `2` the
turns around each hole, take on `x₁`, `x₂`, `y` the values `(-1, 1)`, `(1, -1)`, `(-1, -1)`; so
the generators are pairwise different and none of them is a scalar when `2 ≠ 0`.  For
`A ^ 12 = 1` the linking functional of `ℝ³` sees three unknots with framing `0`, and it tells
the figure-eight knot `γ` from the three generators.
-/

namespace Skein.TwicePuncturedDisc.GeneratorsSanity

open Real Set TopologicalSpace Polynomial
open scoped Manifold ContDiff

variable {R : Type*} [CommRing R] (A : Rˣ)

/-! ### The generators are classes of framed knots -/

/-- Each of the three bands is a family of bands, so that it sweeps out a framed knot. -/
theorem isBandFamily_loop (i : Fin 3) :
    IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => ![firstLoop, secondLoop, outerLoop] i :=
  IsBandFamily.fin_three isBandFamily_firstLoop isBandFamily_secondLoop isBandFamily_outerLoop i

/-- The generator `generator R A i` is the class of every framed link whose underlying set is
swept out by the band of the `i`-th loop: the image of the strip `ℝ × [-1, 1]` under the band. -/
theorem generator_eq_mk (i : Fin 3)
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Opens.interior twicePuncturedDisc × ℝ))
    (hL : (L : Set (Opens.interior twicePuncturedDisc × ℝ)) =
      ![firstLoop, secondLoop, outerLoop] i '' univ ×ˢ Icc (-1) 1) :
    generator R A i = SkeinModule.mk (thickenedOrientation orientation) R A L := by
  unfold generator
  congr 1
  refine FramedLink.ext ?_
  rw [hL]
  ext x
  simp only [bandSet, mem_image, mem_prod, mem_univ, true_and, mem_Icc, Prod.exists, abs_le,
    exists_const]
  rfl

/-- The generator `generator R A i` is the polynomial `X` threaded along the `i`-th loop. -/
theorem generator_eq_thread_X (i : Fin 3) :
    generator R A i = threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
      fun _ => ![firstLoop, secondLoop, outerLoop] i :=
  (thread_X (thickenedOrientation orientation) A (isBandFamily_loop i) _ rfl).symm

/-! ### Curves of the surface and polynomials -/

/-- The generators are the classes, in the skein algebra, of three round circles of the disc: the
circles of radius `5 / 4` about the centres `(-2, 0)` and `(2, 0)` of the holes, and the circle
of radius `15 / 4` about the centre of the disc. -/
theorem generator_eq_curveClass :
    generator R A 0 = curveClass orientation R A
        (Subtype.val ⁻¹' Metric.sphere (!₂[-2, 0] : EuclideanSpace ℝ (Fin 2)) (5 / 4)) ∧
      generator R A 1 = curveClass orientation R A
        (Subtype.val ⁻¹' Metric.sphere (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) (5 / 4)) ∧
      generator R A 2 = curveClass orientation R A
        (Subtype.val ⁻¹' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (15 / 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [generator_eq_thread_X A 0]
    exact (LoopsSanity.thread_firstLoop A X).trans (aeval_X _)
  · rw [generator_eq_thread_X A 1]
    exact (LoopsSanity.thread_secondLoop A X).trans (aeval_X _)
  · rw [generator_eq_thread_X A 2]
    exact (LoopsSanity.thread_outerLoop A X).trans (aeval_X _)

/-- Threading a polynomial along one of the three loops is evaluating the polynomial at the
corresponding generator: `T_N(x₁)`, `T_N(x₂)` and `T_N(y)` in the product-to-sum formula are the
polynomial `T_N` of `x₁`, `x₂` and `y`. -/
theorem thread_eq_aeval_generator (p : R[X]) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p) (fun _ => firstLoop) =
        aeval (generator R A 0) p ∧
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p) (fun _ => secondLoop) =
        aeval (generator R A 1) p ∧
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p) (fun _ => outerLoop) =
        aeval (generator R A 2) p := by
  obtain ⟨h0, h1, h2⟩ := generator_eq_curveClass (R := R) A
  rw [h0, h1, h2]
  exact ⟨LoopsSanity.thread_firstLoop A p, LoopsSanity.thread_secondLoop A p,
    LoopsSanity.thread_outerLoop A p⟩

/-! ### Commutation and the half-turn -/

/-- The three generators commute with each other. -/
theorem commute_generator (i j : Fin 3) : Commute (generator R A i) (generator R A j) := by
  have h01 : Commute (generator R A 0) (generator R A 1) := by
    rw [generator_eq_thread_X A 0, generator_eq_thread_X A 1]
    exact LoopsSanity.commute_thread_firstLoop_secondLoop A X X
  have h02 : Commute (generator R A 0) (generator R A 2) := by
    rw [generator_eq_thread_X A 0, generator_eq_thread_X A 2]
    exact LoopsSanity.commute_thread_firstLoop_outerLoop A X X
  have h12 : Commute (generator R A 1) (generator R A 2) := by
    rw [generator_eq_thread_X A 1, generator_eq_thread_X A 2]
    exact LoopsSanity.commute_thread_secondLoop_outerLoop A X X
  fin_cases i <;> fin_cases j
  · exact Commute.refl _
  · exact h01
  · exact h02
  · exact h01.symm
  · exact Commute.refl _
  · exact h12
  · exact h02.symm
  · exact h12.symm
  · exact Commute.refl _

/-- The homomorphism induced by the rotation of the disc by `180°` about its centre exchanges
`x₁` and `x₂` and fixes `y`. -/
theorem map_halfTurn_generator :
    SkeinModule.map (thickenedOrientation orientation) (thickenedOrientation orientation) R A
        (Prod.map halfTurn id) (generator R A 0) = generator R A 1 ∧
      SkeinModule.map (thickenedOrientation orientation) (thickenedOrientation orientation) R A
        (Prod.map halfTurn id) (generator R A 1) = generator R A 0 ∧
      SkeinModule.map (thickenedOrientation orientation) (thickenedOrientation orientation) R A
        (Prod.map halfTurn id) (generator R A 2) = generator R A 2 := by
  rw [generator_eq_thread_X A 0, generator_eq_thread_X A 1, generator_eq_thread_X A 2]
  exact ⟨LoopsSanity.map_halfTurn_thread_firstLoop A X,
    LoopsSanity.map_halfTurn_thread_secondLoop A X, LoopsSanity.map_halfTurn_thread_outerLoop A X⟩

/-! ### Independence of the circle, of the height and of the width of the band -/

/-- The circle of centre `(a, 0)` and radius `ρ` lies in the interior of the twice-punctured disc
as soon as it stays in the disc of radius `4`, encloses or avoids each hole. -/
theorem circle_mem_interior {a ρ : ℝ} (h : |a| + ρ < 4) (h₁ : 1 < (ρ - |a + 2|) ^ 2)
    (h₂ : 1 < (ρ - |a - 2|) ^ 2) (hρ : 0 ≤ ρ) (θ : ℝ) :
    (!₂[a + ρ * cos θ, ρ * sin θ] : EuclideanSpace ℝ (Fin 2)) ∈
      Opens.interior twicePuncturedDisc := by
  have hcs := sin_sq_add_cos_sq θ
  have expand : ∀ e : ℝ, (e + ρ * cos θ) ^ 2 + (ρ * sin θ) ^ 2 =
      e ^ 2 + 2 * (e * ρ * cos θ) + ρ ^ 2 := by
    intro e
    calc (e + ρ * cos θ) ^ 2 + (ρ * sin θ) ^ 2
        = e ^ 2 + 2 * (e * ρ * cos θ) + ρ ^ 2 * (sin θ ^ 2 + cos θ ^ 2) := by ring
      _ = e ^ 2 + 2 * (e * ρ * cos θ) + ρ ^ 2 := by rw [hcs, mul_one]
  have bound : ∀ e : ℝ, |e * ρ * cos θ| ≤ |e| * ρ := by
    intro e
    rw [abs_mul, abs_mul, abs_of_nonneg hρ]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one θ)
  have key : ∀ e : ℝ, (ρ - |e|) ^ 2 ≤ (e + ρ * cos θ) ^ 2 + (ρ * sin θ) ^ 2 := by
    intro e
    have h1 : (ρ - |e|) ^ 2 = e ^ 2 - 2 * (|e| * ρ) + ρ ^ 2 := by
      rw [← sq_abs e]
      ring
    rw [expand, h1]
    linarith [neg_abs_le (e * ρ * cos θ), bound e]
  refine mk_mem_interior_twicePuncturedDisc ?_ ?_ ?_
  · rw [expand]
    have h1 : (|a| + ρ) ^ 2 = a ^ 2 + 2 * (|a| * ρ) + ρ ^ 2 := by
      rw [← sq_abs a]
      ring
    have h2 : (|a| + ρ) ^ 2 < 16 := by nlinarith [abs_nonneg a]
    linarith [le_abs_self (a * ρ * cos θ), bound a]
  · have := key (a + 2)
    have e : a + ρ * cos θ + 2 = a + 2 + ρ * cos θ := by ring
    rw [e]
    linarith
  · have := key (a - 2)
    have e : a + ρ * cos θ - 2 = a - 2 + ρ * cos θ := by ring
    rw [e]
    linarith

/-- The derivative of the angle `2πt`. -/
theorem hasDerivAt_angle (t : ℝ) : HasDerivAt angle (2 * π) t := by
  have h := (hasDerivAt_id t).const_mul (2 * π)
  rw [mul_one] at h
  exact h

/-- The loop `x₁` is any loop parallel to the boundary of the first hole: the class `x₁` is the
class of the vertical band, of any width `r` and at any smooth heights `h` of period `1`, over the
circle about the centre `(-2, 0)` of the first hole of any radius `ρ` with `1 < ρ < 2`. -/
theorem generator_zero_eq_thread_circle {ρ r : ℝ} (h1 : 1 < ρ) (h2 : ρ < 2) (hr : 0 < r)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hhp : Function.Periodic h 1) :
    generator R A 0 = threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
      fun _ => verticalBand (fun t => toDisc !₂[-2 + ρ * cos (angle t), ρ * sin (angle t)])
        h r := by
  rw [generator_eq_thread_X A 0]
  refine (thread_verticalBand_eq_of_radial A (a := -2) (b := 5 / 4) (ρ := fun _ => ρ)
    (φ := angle) (φ' := fun _ => 2 * π) contDiff_const (by unfold angle; fun_prop) hh
    (fun _ => rfl) (fun t => by unfold angle; ring) hhp hasDerivAt_angle
    (fun _ => by positivity) (fun _ => by linarith) (by norm_num) hr (fun u hu t => ?_) X).symm
  have hu0 := hu.1
  have hu1 := hu.2
  have hσ1 : 1 < (1 - u) * ρ + u * (5 / 4) := by nlinarith
  have hσ2 : (1 - u) * ρ + u * (5 / 4) < 2 := by nlinarith
  refine circle_mem_interior ?_ ?_ ?_ (by linarith) _
  · rw [abs_of_neg (by norm_num : (-2 : ℝ) < 0)]
    linarith
  · rw [show (-2 : ℝ) + 2 = 0 by norm_num, abs_zero, sub_zero]
    nlinarith
  · rw [show (-2 : ℝ) - 2 = -4 by norm_num, abs_of_neg (by norm_num : (-4 : ℝ) < 0)]
    nlinarith

/-- The loop `x₂` is any loop parallel to the boundary of the second hole: the class `x₂` is the
class of the vertical band, of any width `r` and at any smooth heights `h` of period `1`, over the
circle about the centre `(2, 0)` of the second hole of any radius `ρ` with `1 < ρ < 2`. -/
theorem generator_one_eq_thread_circle {ρ r : ℝ} (h1 : 1 < ρ) (h2 : ρ < 2) (hr : 0 < r)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hhp : Function.Periodic h 1) :
    generator R A 1 = threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
      fun _ => verticalBand (fun t => toDisc !₂[2 + ρ * cos (angle t), ρ * sin (angle t)])
        h r := by
  rw [generator_eq_thread_X A 1]
  refine (thread_verticalBand_eq_of_radial A (a := 2) (b := 5 / 4) (ρ := fun _ => ρ)
    (φ := angle) (φ' := fun _ => 2 * π) contDiff_const (by unfold angle; fun_prop) hh
    (fun _ => rfl) (fun t => by unfold angle; ring) hhp hasDerivAt_angle
    (fun _ => by positivity) (fun _ => by linarith) (by norm_num) hr (fun u hu t => ?_) X).symm
  have hu0 := hu.1
  have hu1 := hu.2
  have hσ1 : 1 < (1 - u) * ρ + u * (5 / 4) := by nlinarith
  have hσ2 : (1 - u) * ρ + u * (5 / 4) < 2 := by nlinarith
  refine circle_mem_interior ?_ ?_ ?_ (by linarith) _
  · rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · rw [show (2 : ℝ) + 2 = 4 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  · rw [show (2 : ℝ) - 2 = 0 by norm_num, abs_zero, sub_zero]
    nlinarith

/-- The loop `y` is any loop parallel to the outer boundary circle: the class `y` is the class of
the vertical band, of any width `r` and at any smooth heights `h` of period `1`, over the circle
about the centre of the disc of any radius `ρ` with `3 < ρ < 4`. -/
theorem generator_two_eq_thread_circle {ρ r : ℝ} (h1 : 3 < ρ) (h2 : ρ < 4) (hr : 0 < r)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hhp : Function.Periodic h 1) :
    generator R A 2 = threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
      fun _ => verticalBand (fun t => toDisc !₂[ρ * cos (angle t), ρ * sin (angle t)]) h r := by
  rw [generator_eq_thread_X A 2]
  have key := thread_verticalBand_eq_of_radial A (a := 0) (b := 15 / 4) (ρ := fun _ => ρ)
    (φ := angle) (φ' := fun _ => 2 * π) (h := h) (r := r) contDiff_const
    (by unfold angle; fun_prop) hh
    (fun _ => rfl) (fun t => by unfold angle; ring) hhp hasDerivAt_angle
    (fun _ => by positivity) (fun _ => by linarith) (by norm_num) hr (fun u hu t => ?_) (X : R[X])
  · simp only [zero_add] at key
    exact key.symm
  have hu0 := hu.1
  have hu1 := hu.2
  have hσ1 : 3 < (1 - u) * ρ + u * (15 / 4) := by nlinarith
  have hσ2 : (1 - u) * ρ + u * (15 / 4) < 4 := by nlinarith
  refine circle_mem_interior ?_ ?_ ?_ (by linarith) _
  · rw [abs_zero, zero_add]
    exact hσ2
  · rw [show (0 : ℝ) + 2 = 2 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  · rw [show (0 : ℝ) - 2 = -2 by norm_num, abs_of_neg (by norm_num : (-2 : ℝ) < 0)]
    nlinarith

/-! ### The winding characters: the generators are different and are not scalars -/

/-- **The winding characters on the generators.**  When `A + A⁻¹ = 1`, the character that counts
modulo `2` the turns around the first hole, of centre `(-2, 0)`, takes the values `-1`, `1`,
`-1` on `x₁`, `x₂`, `y`, and the character of the second hole, of centre `(2, 0)`, the values
`1`, `-1`, `-1`: the loop `x₁` goes around the first hole only, the loop `x₂` around the second
hole only, and the loop `y` around both. -/
theorem windingChar_generator (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    (windingChar R A (a := -2) (Or.inr rfl) hA (generator R A 0) = -1 ∧
      windingChar R A (a := -2) (Or.inr rfl) hA (generator R A 1) = 1 ∧
      windingChar R A (a := -2) (Or.inr rfl) hA (generator R A 2) = -1) ∧
    (windingChar R A (a := 2) (Or.inl rfl) hA (generator R A 0) = 1 ∧
      windingChar R A (a := 2) (Or.inl rfl) hA (generator R A 1) = -1 ∧
      windingChar R A (a := 2) (Or.inl rfl) hA (generator R A 2) = -1) := by
  exact ⟨⟨(windingChar_firstLoop R A hA rfl).1, (windingChar_secondLoop R A hA rfl).1,
    (windingChar_outerLoop R A hA rfl).1⟩, (windingChar_firstLoop R A hA rfl).2,
    (windingChar_secondLoop R A hA rfl).2, (windingChar_outerLoop R A hA rfl).2⟩

/-- **The three generators are different.**  When `A + A⁻¹ = 1` and `2 ≠ 0` in the ring of
coefficients, as for the complex number `A = 1/2 + (√3/2) i`, the elements `x₁`, `x₂`, `y` are
pairwise different: the two winding characters tell them apart. -/
theorem generator_injective (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    Function.Injective (generator R A) := by
  obtain ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩ := windingChar_generator A hA
  have hne : (1 : R) ≠ -1 := fun h => h2 (by linear_combination h)
  intro i j hij
  have ea := congrArg (windingChar R A (a := -2) (Or.inr rfl) hA) hij
  have eb := congrArg (windingChar R A (a := 2) (Or.inl rfl) hA) hij
  fin_cases i <;> fin_cases j <;> first | rfl | skip
  · exact absurd (a0.symm.trans (ea.trans a1)).symm hne
  · exact absurd (b0.symm.trans (eb.trans b2)) hne
  · exact absurd (a1.symm.trans (ea.trans a0)) hne
  · exact absurd (a1.symm.trans (ea.trans a2)) hne
  · exact absurd (b2.symm.trans (eb.trans b0)).symm hne
  · exact absurd (a2.symm.trans (ea.trans a1)).symm hne

/-- **No generator is a scalar.**  When `A + A⁻¹ = 1` and `2 ≠ 0` in the ring of coefficients,
none of `x₁`, `x₂`, `y` is a multiple of the unit of the skein algebra, the class of the empty
link: the augmentation, which is `1` on every link, and a winding character with the value `-1`
on the generator would both give the scalar. -/
theorem generator_notMem_span_one (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0)
    (i : Fin 3) :
    generator R A i ∉ Submodule.span R {(1 : SkeinAlgebra orientation R A)} := by
  obtain ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩ := windingChar_generator A hA
  have hne : (1 : R) ≠ -1 := fun h => h2 (by linear_combination h)
  intro hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  have haug : SkeinAlgebra.augmentation orientation R A hA (generator R A i) = 1 :=
    SkeinAlgebra.augmentation_mk orientation R A hA _
  have hc1 : c = 1 := by
    rw [← hc, map_smul, map_one, smul_eq_mul, mul_one] at haug
    exact haug
  have key : ∀ χ : SkeinAlgebra orientation R A →ₐ[R] R, χ (generator R A i) = 1 := fun χ => by
    rw [← hc, map_smul, map_one, smul_eq_mul, mul_one, hc1]
  fin_cases i
  · exact hne ((key _).symm.trans a0)
  · exact hne ((key _).symm.trans b1)
  · exact hne ((key _).symm.trans a2)

/-! ### The framing -/

/-- **The generators carry the framing of the surface.**  In Euclidean 3-space, which contains
the thickened disc, the three loops are unknots with framing `0`: for `A ^ 12 = 1` the linking
functional of `ℝ³`, which is `(-A² - A⁻²) ^ c (-A³) ^ σ` on a framed link with `c` components
and total self-linking number `σ`, takes the value `-A² - A⁻²` on each of `x₁`, `x₂`, `y`. -/
theorem linking_generator (hA : A ^ 12 = 1) (i : Fin 3) :
    linkingFunctional R A hA
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          R A toSpace (generator R A i)) = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
  rw [generator_eq_thread_X A i]
  fin_cases i
  · exact LoopsSanity.linking_firstLoop A hA
  · exact LoopsSanity.linking_secondLoop A hA
  · exact LoopsSanity.linking_outerLoop A hA

/-- **The figure-eight knot is not a generator.**  For `A² = -1` in a ring in which `4 ≠ 0`, as
for `A = i` in `ℂ`, the class of the knot `γ`, whose band has framing `1` in `ℝ³`, is none of
`x₁`, `x₂`, `y`: the linking functional of `ℝ³` takes the value `2 A` on it and `2` on them. -/
theorem thread_eightLoop_ne_generator {A : Rˣ} (hA : (A : R) ^ 2 = -1) (h4 : (4 : R) ≠ 0)
    (i : Fin 3) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
      (fun _ => eightLoop) ≠ generator R A i := by
  intro h
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have hB : ((A⁻¹ : Rˣ) : R) = -(A : R) := by
    linear_combination ((A⁻¹ : Rˣ) : R) * hA - (A : R) * hab
  have hA12 : A ^ 12 = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    linear_combination
      ((A : R) ^ 10 - (A : R) ^ 8 + (A : R) ^ 6 - (A : R) ^ 4 + (A : R) ^ 2 - 1) * hA)
  have e : linkingFunctional R A hA12
      (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
        R A toSpace (threadFamily (thickenedOrientation orientation) A
          (fun _ : Fin 1 => (X : R[X])) fun _ => eightLoop)) =
      linkingFunctional R A hA12
        (SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3)
          R A toSpace (generator R A i)) := by rw [h]
  rw [linking_generator A hA12 i] at e
  have e' := LoopsSanity.linking_eightLoop A hA12
  unfold LoopsSanity.spaceLinking at e'
  rw [LinearMap.comp_apply, e, hB] at e'
  have h2A : 2 * ((A : R) - 1) = 0 := by
    linear_combination (-1 : R) * e' + (-2 * (A : R) ^ 3 + 2 * (A : R) - 2) * hA
  exact h4 (by linear_combination -((A : R) + 1) * h2A + 2 * hA)

end Skein.TwicePuncturedDisc.GeneratorsSanity
