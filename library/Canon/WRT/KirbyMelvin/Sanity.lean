/-
Tests for the quantum invariant in the normalisation of Kirby and Melvin.
-/
import Canon.WRT.KirbyMelvin
import Canon.Diagram.FramedDiagram.Sanity
import Canon.Kirby.Surgery.Sanity
import Canon.Lemmas.Braid.ClosureSurgeryMirror
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Diagram.Orientable
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Kirby.SurgeryOriented
import Canon.Lemmas.Kirby.SurgeryUnknot
import Canon.Lemmas.WRT.HopfLevelThree
import Canon.Lemmas.WRT.WittenValue

/-!
# Tests for the quantum invariant in the normalisation of Kirby and Melvin

The tests compute the surgery formula in the normalisation of Kirby and Melvin on the simplest
surgery diagrams: the empty diagram, a diagram of the 3-sphere, gives `1`; the circle with framing
`0`, a diagram of `S¹ × S²`, gives `1 / (√(2/r) sin(π/r)) = √(r/2) / sin(π/r)`, which is `√2` for
`r = 3` and `2` for `r = 4`; the circles with framing `1` and `-1`, diagrams of the 3-sphere
again, give `1`; at the level `r = 3` the circle with framing `3`, a diagram of a lens space,
gives `-i`, the circle with framing `2`, a diagram of real projective space, gives `0`, and the
circles with framing `5` and `-5`, diagrams of the lens space `L(5, 1)`, give `1`, the number
stated for `τ_3(L(5, 1))`; at the level `r = 7` the circle with framing `5` gives the number that
the source's formula gives for `τ_7(L(5, 1))`, `-ζ⁵ (ζ⁵ - ζ²) / (ζ⁴ - ζ³)` with `ζ = exp(2πi/7)`.
On a knot diagram with positive framing the formula is the quotient of the sum over the colours by
the sum of the unknot with framing `1`, and at the level `r = 3` that is the formula
`b * c * ∑_k [k] J_{L,k}` of Kirby and Melvin, with `b = 1/√2` and `c = exp(-πi/4)`. At the level
`r = 4` the circles with framing `2`, `3` and `4`, diagrams of real projective space and of the
lens spaces `L(3, 1)` and `L(4, 1)`, give `exp(-3πi/8) + exp(-3πi · 15/8)`, `exp(-3πi · 14/8)` and
`exp(-3πi/8) + exp(-3πi · 13/8)`: the sums of `exp(-3πi μ/8)` over the Rokhlin invariants `μ` of
the spin structures of these manifolds, as in the formula of Kirby and Melvin for `τ_4`.

For manifolds: the 3-sphere has the value `1` for every `r ≥ 3`; a manifold with the circle of
framing `0` as a surgery diagram has the value `1 / (√(2/r) sin(π/r))`; there is no value for
`r < 3`, and none for a manifold that is not compact; the values are the values of the invariant
`τ` of `WRT.IsValue`, multiplied by a power of `√(2/r) sin(π/r)`.  That a manifold has at most
one value is the theorem of Reshetikhin and Turaev, which the tests do not use.

The orientation of the manifold enters: on the lens space `L(4, 1)`, which has no homeomorphism
onto itself that reverses the orientation, the values for the orientation that comes from the
3-sphere are the values of the diagrams of framed links on which surgery gives the lens space
with this orientation and not with the opposite one, and conversely.  The circle with framing
`-4` is a surgery diagram of the lens space with the orientation that comes from the 3-sphere,
the circle with framing `4` of the lens space with the opposite orientation, and at the level
`r = 4` the two have the different values `exp(3πi/8) + exp(3πi · 13/8)` and
`exp(-3πi/8) + exp(-3πi · 13/8)`, complex conjugates of each other.
-/

namespace WRT

open scoped Manifold ContDiff Real
open Metric Complex

/-! ### The constant `b` -/

/-- The number `√(2/r) sin(π/r)` is not zero for `r ≥ 2`. -/
theorem sqrt_mul_sin_ne_zero {r : ℕ} (hr : 2 ≤ r) : √(2 / (r : ℝ)) * Real.sin (π / r) ≠ 0 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : 0 < √(2 / (r : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < Real.sin (π / r) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hr0]
    nlinarith [Real.pi_pos]
  exact (mul_pos h1 h2).ne'

/-- The number `√(2/r) sin(π/r)` is `1/2` for `r = 4`. -/
theorem sqrt_mul_sin_four : √(2 / ((4 : ℕ) : ℝ)) * Real.sin (π / ((4 : ℕ) : ℝ)) = 2⁻¹ := by
  have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
  rw [h4, Real.sin_pi_div_four, show (2 : ℝ) / 4 = 1 / 2 by norm_num, Real.sqrt_div (by norm_num),
    Real.sqrt_one]
  have hs2 : √2 ≠ 0 := by positivity
  field_simp

/-! ### Values of the surgery formula on diagrams -/

/-- The empty diagram, a surgery diagram of the 3-sphere, gives `1`. -/
theorem IsKirbyMelvinValue.diagramValue_empty :
    ∀ (r : ℕ) (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ),
      D.numCrossings = 0 → D.loops = 0 → IsKirbyMelvinValue.diagramValue r D o f = 1 := by
  intro r D o f h hl
  have hc := card_component_of_numCrossings_eq_zero D h
  rw [hl] at hc
  unfold IsKirbyMelvinValue.diagramValue
  rw [diagramInvariant_of_loops_eq_zero _ r D o f h hl, hc]
  simp

/-- The circle with framing `0`, a surgery diagram of `S¹ × S²`, gives `1 / (√(2/r) sin(π/r))`
for every `r ≥ 2`. -/
theorem IsKirbyMelvinValue.diagramValue_circle_zero :
    ∀ (r : ℕ) (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ),
      2 ≤ r → D.numCrossings = 0 → D.loops = 1 → (∀ c, f c = 0) →
        IsKirbyMelvinValue.diagramValue r D o f =
          (((√(2 / r) * Real.sin (π / r))⁻¹ : ℝ) : ℂ) := by
  intro r D o f hr h hl hf
  have hc := card_component_of_numCrossings_eq_zero D h
  rw [hl] at hc
  unfold IsKirbyMelvinValue.diagramValue
  rw [diagramInvariant_circle_zero _ r D o f h hl hf (by omega),
    rank_framedLinkingMatrix_of_loops_eq_one D o f h hl 0 hf, hc]
  have key := sq_sqrt_mul_sin_mul_colouredStabilizer_zero (wittenRoot r) hr
    (isPrimitiveRoot_neg_exp (by omega)) (neg_exp_sq r)
  have hb : ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast sqrt_mul_sin_ne_zero hr
  rw [Complex.ofReal_inv]
  apply eq_inv_of_mul_eq_one_left
  rw [← key]
  simp only [if_true, Nat.sub_zero, pow_one]
  ring

/-- At the level `r = 3` the circle with framing `0` gives `√2`. -/
theorem IsKirbyMelvinValue.diagramValue_three_circle_zero :
    ∀ (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ),
      D.numCrossings = 0 → D.loops = 1 → (∀ c, f c = 0) →
        IsKirbyMelvinValue.diagramValue 3 D o f = ((√2 : ℝ) : ℂ) := by
  intro D o f h hl hf
  rw [IsKirbyMelvinValue.diagramValue_circle_zero 3 D o f (by norm_num) h hl hf,
    sqrt_mul_sin_three, inv_inv]

/-- At the level `r = 4` the circle with framing `0` gives `2`. -/
theorem IsKirbyMelvinValue.diagramValue_four_circle_zero :
    ∀ (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ),
      D.numCrossings = 0 → D.loops = 1 → (∀ c, f c = 0) →
        IsKirbyMelvinValue.diagramValue 4 D o f = 2 := by
  intro D o f h hl hf
  rw [IsKirbyMelvinValue.diagramValue_circle_zero 4 D o f (by norm_num) h hl hf,
    sqrt_mul_sin_four, inv_inv]
  norm_num

/-- The circle with framing `1`, a surgery diagram of the 3-sphere, gives `1` for every `r ≥ 2`,
as the empty diagram does. -/
theorem IsKirbyMelvinValue.diagramValue_circle_one :
    ∀ (r : ℕ) (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ),
      2 ≤ r → D.numCrossings = 0 → D.loops = 1 → (∀ c, f c = 1) →
        IsKirbyMelvinValue.diagramValue r D o f = 1 := by
  intro r D o f hr h hl hf
  have hc := card_component_of_numCrossings_eq_zero D h
  rw [hl] at hc
  unfold IsKirbyMelvinValue.diagramValue
  rw [diagramInvariant_circle_one _ hr (isPrimitiveRoot_neg_exp (by omega)) D o f h hl hf,
    rank_framedLinkingMatrix_of_loops_eq_one D o f h hl 1 hf, hc]
  simp

/-- The circle with framing `-1`, a surgery diagram of the 3-sphere, gives `1` for every
`r ≥ 2`, as the empty diagram does. -/
theorem IsKirbyMelvinValue.diagramValue_circle_neg_one (r : ℕ) (hr : 2 ≤ r) (D : Diagram.PD)
    (o : D.Orientation) (f : D.Component → ℤ) (h : D.numCrossings = 0) (hl : D.loops = 1)
    (hf : ∀ c, f c = -1) : IsKirbyMelvinValue.diagramValue r D o f = 1 := by
  have hc := card_component_of_numCrossings_eq_zero D h
  rw [hl] at hc
  unfold IsKirbyMelvinValue.diagramValue
  rw [diagramInvariant_circle_neg_one _ hr (isPrimitiveRoot_neg_exp (by omega)) D o f h hl hf,
    rank_framedLinkingMatrix_of_loops_eq_one D o f h hl (-1) hf, hc]
  simp

/-- At the level `r = 3` the circle with framing `3`, a surgery diagram of the lens space
`L(3, 1)`, gives `-i`.  With the Kauffman bracket variable `exp(πi/6)` in place of `-exp(πi/6)`
the formula would give `i`. -/
theorem IsKirbyMelvinValue.diagramValue_three_circle_three :
    ∀ (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ),
      D.numCrossings = 0 → D.loops = 1 → (∀ c, f c = 3) →
        IsKirbyMelvinValue.diagramValue 3 D o f = -I := by
  intro D o f h hl hf
  have hc := card_component_of_numCrossings_eq_zero D h
  rw [hl] at hc
  unfold IsKirbyMelvinValue.diagramValue
  rw [diagramInvariant_three_circle_three _ (isPrimitiveRoot_neg_exp (r := 3) (by norm_num)) D o f
      h hl hf,
    rank_framedLinkingMatrix_of_loops_eq_one D o f h hl 3 hf, hc]
  have h3 : (wittenRoot 3 : ℂ) ^ 3 = -I := neg_exp_pi_div_six_pow_three
  rw [h3]
  simp

/-- At the level `r = 3` the circle with framing `2`, a surgery diagram of real projective
3-space, gives `0`. -/
theorem IsKirbyMelvinValue.diagramValue_three_circle_two (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) (h : D.numCrossings = 0) (hl : D.loops = 1) (hf : ∀ c, f c = 2) :
    IsKirbyMelvinValue.diagramValue 3 D o f = 0 := by
  unfold IsKirbyMelvinValue.diagramValue
  rw [diagramInvariant_three_circle_two _ (isPrimitiveRoot_neg_exp (r := 3) (by norm_num)) D o f
    h hl hf, mul_zero]

/-- At the level `r = 3` the circles with framing `5` and `-5`, surgery diagrams of the lens
space `L(5, 1)` with its two orientations, give `1`. -/
theorem IsKirbyMelvinValue.diagramValue_three_circle_five (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) (h : D.numCrossings = 0) (hl : D.loops = 1) (n : ℤ)
    (hn : n = 5 ∨ n = -5) (hf : ∀ c, f c = n) :
    IsKirbyMelvinValue.diagramValue 3 D o f = 1 := by
  have hc := card_component_of_numCrossings_eq_zero D h
  rw [hl] at hc
  have hA : IsPrimitiveRoot ((wittenRoot 3 : ℂˣ) : ℂ) 12 :=
    isPrimitiveRoot_neg_exp (r := 3) (by norm_num)
  have h3 : (wittenRoot 3 : ℂ) ^ 3 = -I := neg_exp_pi_div_six_pow_three
  have hI : (1 + I) ≠ 0 := fun h' => by simpa using congrArg Complex.re h'
  have hI' : (1 + -I) ≠ 0 := fun h' => by simpa using congrArg Complex.re h'
  unfold IsKirbyMelvinValue.diagramValue
  rw [diagramInvariant_of_loops_eq_one _ 3 D o f h hl n hf (by norm_num),
    rank_framedLinkingMatrix_of_loops_eq_one D o f h hl n hf, hc, colouredStabilizer_three _ hA,
    colouredStabilizer_three _ hA, colouredStabilizer_three _ hA, h3, neg_neg]
  rcases hn with rfl | rfl
  · simp [hI]
  · simp [hI']

/-- A diagram with two linked components.  The two-crossing diagram of the Hopf link with the
framings `0` and `n`, a surgery diagram of the 3-sphere for every integer `n`, gives `1` at the
level `r = 3`.  Its linking matrix has the framings `0` and `n` on the diagonal and the linking
number `-1` of the two components off it, so it has rank `2` and one eigenvalue of each sign,
whatever `n` is: no power of `b` enters, and the sum over the colours, which is `2`, is divided
by the product `2` of the sums of the unknots with framing `1` and `-1`. -/
theorem IsKirbyMelvinValue.diagramValue_three_hopfCode :
    ∀ f : Diagram.Example.hopfCode.Component → ℤ,
      f (Diagram.Example.hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4))) = 0 →
        IsKirbyMelvinValue.diagramValue 3 Diagram.Example.hopfCode
          Diagram.Example.hopfCodeOrientation f = 1 := by
  intro f hf
  unfold IsKirbyMelvinValue.diagramValue
  rw [diagramInvariant_three_hopfCode _ (isPrimitiveRoot_neg_exp (r := 3) (by norm_num)) f
      (by rw [hf, zero_mul]; norm_num),
    rank_framedLinkingMatrix_hopfCode f (by rw [hf, zero_mul]; norm_num), card_component_hopfCode,
    hf]
  simp

/-- Two linked components with a singular linking matrix.  The two-crossing diagram of the Hopf
link with both framings `1`, a surgery diagram of `S¹ × S²`, gives `√2` at the level `r = 3`, as
the circle with framing `0` does: its linking matrix has determinant `0` and rank `1`, so the
number `b = 1/√2` enters once, and the quotient of the sums over the colours is `2`. -/
theorem IsKirbyMelvinValue.diagramValue_three_hopfCode_one :
    IsKirbyMelvinValue.diagramValue 3 Diagram.Example.hopfCode
      Diagram.Example.hopfCodeOrientation (fun _ => 1) = ((√2 : ℝ) : ℂ) := by
  obtain ⟨hXY, hall⟩ := component_hopfCode
  set X := Diagram.Example.hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4)) with hX
  set B := (framedLinkingMatrix Diagram.Example.hopfCode Diagram.Example.hopfCodeOrientation
    fun _ => 1).map (Int.cast : ℤ → ℝ) with hBdef
  have hB : ∀ a b, B a b = if a = b then 1 else -1 := by
    intro a b
    by_cases hab : a = b <;>
      simp [B, framedLinkingMatrix, linking_hopfCode, hab]
  have hdet : B.det = 0 := by
    rw [Matrix.det_of_two _ hXY hall]
    simp [hB, hXY, hXY.symm]
  have htr : B.trace = 2 := by
    simp [Matrix.trace, hB, card_component_hopfCode]
  have hroots : B.charpoly.roots = {0, 2} := by
    rw [B.charpoly_of_card_eq_two card_component_hopfCode, hdet, htr, map_zero, add_zero,
      show (Polynomial.X : Polynomial ℝ) ^ 2 - Polynomial.C 2 * Polynomial.X =
        Polynomial.X * (Polynomial.X - Polynomial.C 2) by ring,
      Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero 2)),
      Polynomial.roots_X, Polynomial.roots_X_sub_C]
    rfl
  have hp : B.posInertia = 1 := by
    unfold Matrix.posInertia
    rw [hroots]
    simp [Multiset.filter_singleton]
  have hn : B.negInertia = 0 := by
    unfold Matrix.negInertia
    rw [hroots]
    simp [Multiset.filter_singleton]
  have hrank : B.rank = 1 := by
    have hv : B = Matrix.vecMulVec (fun c => if c = X then 1 else -1)
        (fun c => if c = X then 1 else -1) := by
      ext a b
      rw [hB, Matrix.vecMulVec_apply]
      rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl <;> simp [hXY, hXY.symm]
    refine le_antisymm (hv ▸ Matrix.rank_vecMulVec_le _ _) (Nat.one_le_iff_ne_zero.2 fun h => ?_)
    rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
    have h1 := congrFun (LinearMap.congr_fun h (Pi.single X 1)) X
    simp [hB] at h1
  have hA : IsPrimitiveRoot ((wittenRoot 3 : ℂˣ) : ℂ) 12 :=
    isPrimitiveRoot_neg_exp (r := 3) (by norm_num)
  have hδ := loopValue_of_isPrimitiveRoot_twelve (wittenRoot 3) hA
  have hAB : (wittenRoot 3 : ℂ) * (((wittenRoot 3)⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv _
  have h3 : (wittenRoot 3 : ℂ) ^ 3 = -I := neg_exp_pi_div_six_pow_three
  have h4 : (wittenRoot 3 : ℂ) ^ 4 + (((wittenRoot 3)⁻¹ : ℂˣ) : ℂ) ^ 4 = -1 := by
    linear_combination (-(wittenRoot 3 : ℂ) ^ 2 - (((wittenRoot 3)⁻¹ : ℂˣ) : ℂ) ^ 2 - 1) * hδ -
      (2 * ((wittenRoot 3 : ℂ) * (((wittenRoot 3)⁻¹ : ℂˣ) : ℂ)) + 2) * hAB
  have hI : (1 + I) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have hinv : diagramInvariant (wittenRoot 3) 3 Diagram.Example.hopfCode
      Diagram.Example.hopfCodeOrientation (fun _ => 1) = 2 := by
    unfold diagramInvariant
    rw [if_neg (by norm_num), ← hBdef, hp, hn, pow_one, pow_zero, mul_one,
      colouredStabilizer_three _ hA, show (3 - 1 : ℕ) = 2 from rfl, colouredSum_three_hopfCode,
      hδ, h4, div_eq_iff (by rw [h3]; simpa using hI)]
    simp only [zpow_one, Units.val_neg, Units.val_pow_eq_pow_val, zpow_add, Units.val_mul, h3]
    linear_combination -I_sq
  unfold IsKirbyMelvinValue.diagramValue
  rw [hinv, ← hBdef, hrank, card_component_hopfCode, sqrt_mul_sin_three]
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h2' : ((√2 : ℝ) : ℂ) ≠ 0 := fun h => by simp [h] at h2
  rw [Complex.ofReal_inv, show 2 - 1 = 1 from rfl, pow_one, inv_mul_eq_iff_eq_mul₀ h2', h2]

/-- On a framed knot diagram with positive framing the value at a level `r ≠ 1` is the quotient
of the sum over the colours of the coloured brackets of the diagram by the same sum for the unknot
with framing `1`. -/
theorem IsKirbyMelvinValue.diagramValue_knot_of_pos (r : ℕ) (D : Diagram.PD)
    (o : D.Orientation) (f : D.Component → ℤ) (hc : Fintype.card D.Component = 1)
    (hf : ∀ c, 0 < f c) (hr : r ≠ 1) :
    IsKirbyMelvinValue.diagramValue r D o f =
      colouredSum (wittenRoot r) (Finset.range (r - 1)) D o f /
        colouredStabilizer (wittenRoot r) (Finset.range (r - 1)) 1 := by
  unfold IsKirbyMelvinValue.diagramValue
  rw [diagramInvariant_knot_of_pos _ r D o f hc hf hr,
    rank_framedLinkingMatrix_knot D o f hc (fun c => (hf c).ne'), hc]
  simp

/-- The formula `τ_r(M) = b ^ n * c ^ σ * ∑_k [k] J_{L,k}` of Kirby and Melvin at the level
`r = 3`, where `b = 1/√2` and `c = exp(-3πi(r-2)/(4r)) = exp(-πi/4)`, for a knot with positive
framing, where `n = 1` and `σ = 1`: the value is `b * c` times the sum over the colours of the
coloured brackets of the diagram. -/
theorem IsKirbyMelvinValue.diagramValue_three_knot_of_pos (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) (hc : Fintype.card D.Component = 1) (hf : ∀ c, 0 < f c) :
    IsKirbyMelvinValue.diagramValue 3 D o f =
      (((√2)⁻¹ : ℝ) : ℂ) * cexp (-(π * I) / 4) *
        colouredSum (wittenRoot 3) (Finset.range (3 - 1)) D o f := by
  rw [IsKirbyMelvinValue.diagramValue_knot_of_pos 3 D o f hc hf (by norm_num),
    colouredStabilizer_three _ (isPrimitiveRoot_neg_exp (r := 3) (by norm_num))]
  have h3 : (wittenRoot 3 : ℂ) ^ 3 = -I := neg_exp_pi_div_six_pow_three
  rw [h3, neg_neg, zpow_one]
  have hexp : cexp (-(π * I) / 4) = (((√2)⁻¹ : ℝ) : ℂ) * (1 - I) := by
    rw [show -(π * I) / 4 = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hs2 : (√2 : ℝ) ≠ 0 := by positivity
    have h2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h2' : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by exact_mod_cast h2
    have hs2' : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs2
    push_cast
    field_simp
    linear_combination (1 - I) * h2'
  have h2 : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hI : (1 + I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  rw [hexp, div_eq_iff hI]
  linear_combination (-(colouredSum (wittenRoot 3) (Finset.range (3 - 1)) D o f) * (1 - I) *
    (1 + I)) * h2 + (colouredSum (wittenRoot 3) (Finset.range (3 - 1)) D o f / 2) * Complex.I_sq

/-! ### The level four

At the level `r = 4` the values on the circles with framing `0`, `1`, `2`, `3`, `4` are the sums
`∑_σ exp(-3πi μ(σ)/8)` of the formula of Kirby and Melvin, for the Rokhlin invariants of the spin
structures of `S¹ × S²` (`0` and `0`), of the 3-sphere (`0`), of real projective space (`1` and
`-1`), of `L(3, 1)` (`-2`) and of `L(4, 1)` (`1` and `-3`). -/

section Root

variable {K : Type*} [Field K]

/-- At a primitive sixteenth root of unity `A`, the level `r = 4`, the value of the Kirby colour
on the unknot with framing `n` is `1 + 2 (-A³)ⁿ + (-1)ⁿ`. -/
theorem colouredStabilizer_four (A : Kˣ) (hA : IsPrimitiveRoot (A : K) 16) (n : ℤ) :
    colouredStabilizer A (Finset.range (4 - 1)) n = 1 + 2 * (-(A : K) ^ 3) ^ n + (-1) ^ n := by
  have hA' : IsPrimitiveRoot (A : K) (4 * 4) := hA
  have h8 : (A : K) ^ 8 = -1 := pow_two_mul_eq_neg_one hA' (by norm_num)
  have hAB : (A : K) * ((A⁻¹ : Kˣ) : K) = 1 := Units.mul_inv A
  have hab2 : (A : K) ^ 2 * ((A⁻¹ : Kˣ) : K) ^ 2 = 1 := by
    linear_combination ((A : K) * ((A⁻¹ : Kˣ) : K) + 1) * hAB
  have hab4 : (A : K) ^ 4 * ((A⁻¹ : Kˣ) : K) ^ 4 = 1 := by
    linear_combination ((A : K) ^ 2 * ((A⁻¹ : Kˣ) : K) ^ 2 + 1) * hab2
  have h44 : (A : K) ^ 4 + ((A⁻¹ : Kˣ) : K) ^ 4 = 0 := by
    linear_combination ((A⁻¹ : Kˣ) : K) ^ 4 * h8 - (A : K) ^ 4 * hab4
  have hd : (-((A ^ 2 : Kˣ) : K) - (((A ^ 2)⁻¹ : Kˣ) : K)) ^ 2 = 2 := by
    rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, ← inv_pow, ← Units.val_inv_eq_inv_val]
    linear_combination h44 + 2 * hab2
  rw [colouredStabilizer_eq_sum, show (4 - 1 : ℕ) = 3 from rfl, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : twistFactor A 0 = 1 := by simp [twistFactor]
  have h1 : ((twistFactor A 1 ^ n : Kˣ) : K) = (-(A : K) ^ 3) ^ n := by
    rw [Units.val_zpow_eq_zpow_val]
    simp [twistFactor]
  have h2 : ((twistFactor A 2 ^ n : Kˣ) : K) = (-1) ^ n := by
    rw [Units.val_zpow_eq_zpow_val]
    simp [twistFactor, h8]
  rw [h0, h1, h2]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Polynomial.Chebyshev.S_zero,
    Polynomial.Chebyshev.S_one, Polynomial.Chebyshev.S_two, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_pow, one_zpow, Units.val_one,
    one_pow, mul_one]
  rw [hd]
  ring

/-- At a primitive twenty-eighth root of unity `A`, the level `r = 7`, the value of the Kirby
colour on the unknot with framing `n` is a sum over the six colours in which the colours `i` and
`5 - i` have the same square `1`, `d ^ 2` or `(d ^ 2 - 1) ^ 2` of their loop values, where
`d = -A² - A⁻²`. -/
theorem colouredStabilizer_seven (A : Kˣ) (hA : IsPrimitiveRoot (A : K) 28) (n : ℤ) :
    colouredStabilizer A (Finset.range (7 - 1)) n =
      1 + (-(A : K) ^ 7) ^ n +
        ((A : K) ^ 4 + 2 - (A : K) ^ 10) * ((-(A : K) ^ 3) ^ n + (-(A : K) ^ 10) ^ n) +
        ((A : K) ^ 4 + 1 - (A : K) ^ 10) ^ 2 * (((A : K) ^ 8) ^ n + (A : K) ^ n) := by
  set a : K := (A : K) with ha
  have ha0 : a ≠ 0 := A.ne_zero
  have h14 : a ^ 14 = -1 :=
    pow_two_mul_eq_neg_one (r := 7) (show IsPrimitiveRoot a (4 * 7) from hA) (by norm_num)
  have h28 : a ^ 28 = 1 := hA.pow_eq_one
  have hphi : a ^ 12 - a ^ 10 + a ^ 8 - a ^ 6 + a ^ 4 - a ^ 2 + 1 = 0 := by
    have h4 : a ^ 4 ≠ 1 := hA.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have h2 : a ^ 2 + 1 ≠ 0 := fun h => h4 (by linear_combination (a ^ 2 - 1) * h)
    refine (mul_eq_zero.1 ?_).resolve_left h2
    linear_combination h14
  have hinv : (((A ^ 2)⁻¹ : Kˣ) : K) = -a ^ 12 := by
    rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, ← ha]
    exact inv_eq_of_mul_eq_one_right (by linear_combination -h14)
  set d : K := -((A ^ 2 : Kˣ) : K) - (((A ^ 2)⁻¹ : Kˣ) : K) with hdd
  have hd : d = -a ^ 2 + a ^ 12 := by
    rw [hdd, hinv, Units.val_pow_eq_pow_val, ← ha]
    ring
  have hd3 : d ^ 3 + d ^ 2 - 2 * d - 1 = 0 := by
    rw [hd]
    linear_combination (0 - 1 * a ^ 0 + 1 * a ^ 2 + 3 * a ^ 4 - 1 * a ^ 8 - 2 * a ^ 12 - 3 * a ^ 14
      + 1 * a ^ 22 + 1 * a ^ 24) * hphi
  have hd2 : d ^ 2 = a ^ 4 + 2 - a ^ 10 := by
    rw [hd]
    linear_combination (a ^ 10 - 2) * h14
  have s0 : (Polynomial.Chebyshev.S K 0).eval d = 1 := by simp
  have s1 : (Polynomial.Chebyshev.S K 1).eval d = d := by simp
  have rec' : ∀ m : ℤ, (Polynomial.Chebyshev.S K (m + 2)).eval d =
      d * (Polynomial.Chebyshev.S K (m + 1)).eval d - (Polynomial.Chebyshev.S K m).eval d :=
    fun m => by simp [Polynomial.Chebyshev.S_add_two]
  have s2 : (Polynomial.Chebyshev.S K 2).eval d = d ^ 2 - 1 := by
    rw [show (2 : ℤ) = 0 + 2 from rfl, rec', zero_add, s1, s0]
    ring
  have s3 : (Polynomial.Chebyshev.S K 3).eval d = -(d ^ 2 - 1) := by
    rw [show (3 : ℤ) = 1 + 2 from rfl, rec', show (1 : ℤ) + 1 = 2 from rfl, s2, s1]
    linear_combination hd3
  have s4 : (Polynomial.Chebyshev.S K 4).eval d = -d := by
    rw [show (4 : ℤ) = 2 + 2 from rfl, rec', show (2 : ℤ) + 1 = 3 from rfl, s3, s2]
    linear_combination -hd3
  have s5 : (Polynomial.Chebyshev.S K 5).eval d = -1 := by
    rw [show (5 : ℤ) = 3 + 2 from rfl, rec', show (3 : ℤ) + 1 = 4 from rfl, s4, s3]
    ring
  have ht : ∀ (i : ℕ) (c : K), (-1) ^ i * a ^ (i * (i + 2)) = c →
      ((twistFactor A i ^ n : Kˣ) : K) = c ^ n := fun i c hc => by
    rw [Units.val_zpow_eq_zpow_val, ← hc]
    simp [twistFactor, ha]
  rw [colouredStabilizer_eq_sum, show (7 - 1 : ℕ) = 6 from rfl, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, ← hdd, ht 0 1 (by norm_num), ht 1 (-a ^ 3) (by norm_num),
    ht 2 (a ^ 8) (by norm_num), ht 3 a (by linear_combination (-a) * h14),
    ht 4 (-a ^ 10) (by linear_combination a ^ 10 * h14),
    ht 5 (-a ^ 7) (by linear_combination (-a ^ 7) * h28), one_zpow]
  push_cast
  rw [s0, s1, s2, s3, s4, s5]
  rw [← hd2, show a ^ 4 + 1 - a ^ 10 = d ^ 2 - 1 by rw [hd2]; ring]
  ring

end Root

/-- The cube of the Kauffman bracket variable of level `4` is `-exp(3πi/8)`. -/
theorem coe_wittenRoot_four_pow_three : (wittenRoot 4 : ℂ) ^ 3 = -cexp (3 * π * I / 8) := by
  have h : (wittenRoot 4 : ℂ) = -cexp (π * I / (2 * (4 : ℕ))) := rfl
  rw [h, Odd.neg_pow (by decide), ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- At the level `r = 4` the circle with a positive framing `n` gives
`(1 + 2 Eⁿ + (-1)ⁿ) / (2 E)`, where `E = exp(3πi/8)`. -/
theorem IsKirbyMelvinValue.diagramValue_four_circle_of_pos (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) (h : D.numCrossings = 0) (hl : D.loops = 1) (n : ℤ) (hn : 0 < n)
    (hf : ∀ c, f c = n) :
    IsKirbyMelvinValue.diagramValue 4 D o f =
      (1 + 2 * cexp (3 * π * I / 8) ^ n + (-1) ^ n) / (2 * cexp (3 * π * I / 8)) := by
  have hc := card_component_of_numCrossings_eq_zero D h
  rw [hl] at hc
  have hA : IsPrimitiveRoot ((wittenRoot 4 : ℂˣ) : ℂ) 16 :=
    isPrimitiveRoot_neg_exp (r := 4) (by norm_num)
  unfold IsKirbyMelvinValue.diagramValue
  rw [diagramInvariant_of_loops_eq_one _ 4 D o f h hl n hf (by norm_num),
    rank_framedLinkingMatrix_of_loops_eq_one D o f h hl n hf, hc, if_neg hn.ne', if_pos hn,
    if_neg (by omega), colouredStabilizer_four _ hA, colouredStabilizer_four _ hA,
    coe_wittenRoot_four_pow_three]
  simp

/-- At the level `r = 4` the circle with a negative framing `n` gives
`(1 + 2 Eⁿ + (-1)ⁿ) / (2 E⁻¹)`, where `E = exp(3πi/8)`. -/
theorem IsKirbyMelvinValue.diagramValue_four_circle_of_neg (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) (h : D.numCrossings = 0) (hl : D.loops = 1) (n : ℤ) (hn : n < 0)
    (hf : ∀ c, f c = n) :
    IsKirbyMelvinValue.diagramValue 4 D o f =
      (1 + 2 * cexp (3 * π * I / 8) ^ n + (-1) ^ n) / (2 * (cexp (3 * π * I / 8))⁻¹) := by
  have hc := card_component_of_numCrossings_eq_zero D h
  rw [hl] at hc
  have hA : IsPrimitiveRoot ((wittenRoot 4 : ℂˣ) : ℂ) 16 :=
    isPrimitiveRoot_neg_exp (r := 4) (by norm_num)
  unfold IsKirbyMelvinValue.diagramValue
  rw [diagramInvariant_of_loops_eq_one _ 4 D o f h hl n hf (by norm_num),
    rank_framedLinkingMatrix_of_loops_eq_one D o f h hl n hf, hc, if_neg hn.ne, if_pos hn,
    if_neg (by omega), colouredStabilizer_four _ hA n, colouredStabilizer_four _ hA (-1),
    coe_wittenRoot_four_pow_three]
  have hden : (1 : ℂ) + 2 * (- -cexp (3 * π * I / 8)) ^ (-1 : ℤ) + (-1) ^ (-1 : ℤ) =
      2 * (cexp (3 * π * I / 8))⁻¹ := by
    rw [neg_neg, zpow_neg_one, zpow_neg_one]
    norm_num
  simp only [pow_zero, pow_one, one_mul, neg_neg, Nat.sub_self] at hden ⊢
  rw [hden]

/-- The number `exp(-3πi (16 - m)/8)` is the `m`-th power of `exp(3πi/8)`. -/
theorem exp_neg_three_pi_mul_sixteen_sub (m : ℕ) :
    cexp (-(3 * π * I * (16 - m)) / 8) = cexp (3 * π * I / 8) ^ m := by
  rw [show -(3 * π * I * (16 - (m : ℂ))) / 8 = (m : ℂ) * (3 * π * I / 8) - (3 : ℤ) * (2 * π * I) by
    push_cast; ring, (Complex.exp_periodic.int_mul 3).sub_eq, Complex.exp_nat_mul]

/-- The number `exp(-3πi/8)` is the inverse of `exp(3πi/8)`. -/
theorem exp_neg_three_pi_mul_one :
    cexp (-(3 * π * I * 1) / 8) = (cexp (3 * π * I / 8))⁻¹ := by
  rw [← Complex.exp_neg]
  congr 1
  ring

/-- At the level `r = 4` the circle with framing `2`, a surgery diagram of real projective
3-space, gives `exp(-3πi/8) + exp(-3πi · 15/8) = 2 cos(3π/8)`: the sum in the formula of Kirby and
Melvin for two spin structures with the Rokhlin invariants `1` and `-1 = 15` modulo `16`. -/
theorem IsKirbyMelvinValue.diagramValue_four_circle_two :
    ∀ (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ),
      D.numCrossings = 0 → D.loops = 1 → (∀ c, f c = 2) →
        IsKirbyMelvinValue.diagramValue 4 D o f =
          cexp (-(3 * π * I * 1) / 8) + cexp (-(3 * π * I * 15) / 8) := by
  intro D o f h hl hf
  have h15 := exp_neg_three_pi_mul_sixteen_sub 1
  rw [show (16 : ℂ) - ((1 : ℕ) : ℂ) = 15 by norm_num, pow_one] at h15
  rw [IsKirbyMelvinValue.diagramValue_four_circle_of_pos D o f h hl 2 (by norm_num) hf, h15,
    exp_neg_three_pi_mul_one]
  have hE : cexp (3 * π * I / 8) ≠ 0 := Complex.exp_ne_zero _
  field_simp
  ring

/-- At the level `r = 4` the circle with framing `-2`, a surgery diagram of real projective
3-space with the other orientation, gives the same number `exp(-3πi/8) + exp(-3πi · 15/8)`. -/
theorem IsKirbyMelvinValue.diagramValue_four_circle_neg_two (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) (h : D.numCrossings = 0) (hl : D.loops = 1) (hf : ∀ c, f c = -2) :
    IsKirbyMelvinValue.diagramValue 4 D o f =
      cexp (-(3 * π * I * 1) / 8) + cexp (-(3 * π * I * 15) / 8) := by
  have h15 := exp_neg_three_pi_mul_sixteen_sub 1
  rw [show (16 : ℂ) - ((1 : ℕ) : ℂ) = 15 by norm_num, pow_one] at h15
  rw [IsKirbyMelvinValue.diagramValue_four_circle_of_neg D o f h hl (-2) (by norm_num) hf, h15,
    exp_neg_three_pi_mul_one]
  have hE : cexp (3 * π * I / 8) ≠ 0 := Complex.exp_ne_zero _
  rw [show ((-2 : ℤ)) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
  field_simp
  ring

/-- At the level `r = 4` the circle with framing `3`, a surgery diagram of the lens space
`L(3, 1)`, gives `exp(-3πi · 14/8) = exp(3πi/4)`: the formula of Kirby and Melvin for one spin
structure with the Rokhlin invariant `-2 = 14` modulo `16`. -/
theorem IsKirbyMelvinValue.diagramValue_four_circle_three (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) (h : D.numCrossings = 0) (hl : D.loops = 1) (hf : ∀ c, f c = 3) :
    IsKirbyMelvinValue.diagramValue 4 D o f = cexp (-(3 * π * I * 14) / 8) := by
  have h14 := exp_neg_three_pi_mul_sixteen_sub 2
  rw [show (16 : ℂ) - ((2 : ℕ) : ℂ) = 14 by norm_num] at h14
  rw [IsKirbyMelvinValue.diagramValue_four_circle_of_pos D o f h hl 3 (by norm_num) hf, h14]
  have hE : cexp (3 * π * I / 8) ≠ 0 := Complex.exp_ne_zero _
  rw [show ((3 : ℤ)) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast]
  field_simp
  ring

/-- At the level `r = 4` the circle with framing `4`, a surgery diagram of the lens space
`L(4, 1)`, gives `exp(-3πi/8) + exp(-3πi · 13/8)`: the sum in the formula of Kirby and Melvin for
two spin structures with the Rokhlin invariants `1` and `-3 = 13` modulo `16`. -/
theorem IsKirbyMelvinValue.diagramValue_four_circle_four (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) (h : D.numCrossings = 0) (hl : D.loops = 1) (hf : ∀ c, f c = 4) :
    IsKirbyMelvinValue.diagramValue 4 D o f =
      cexp (-(3 * π * I * 1) / 8) + cexp (-(3 * π * I * 13) / 8) := by
  have h13 := exp_neg_three_pi_mul_sixteen_sub 3
  rw [show (16 : ℂ) - ((3 : ℕ) : ℂ) = 13 by norm_num] at h13
  rw [IsKirbyMelvinValue.diagramValue_four_circle_of_pos D o f h hl 4 (by norm_num) hf, h13,
    exp_neg_three_pi_mul_one]
  have hE : cexp (3 * π * I / 8) ≠ 0 := Complex.exp_ne_zero _
  rw [show ((4 : ℤ)) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast]
  field_simp
  ring

/-- The example of the lens space `L(5, 1)` at the level `r = 7`: with `ζ = exp(2πi/7)` the
circle with framing `5` gives `-ζ⁵ (ζ⁵ - ζ²) / (ζ⁴ - ζ³)`.  This is the formula
`(5/r) ζ^(-3·5⋆) (ζ^(10⋆) - ζ^(-10⋆)) / (ζ^(2⋆) - ζ^(-2⋆))` of the source for `τ_r(L(5, 1))`,
where `(5/7) = -1`, `5⋆ = 3`, `10⋆ = 5` and `2⋆ = 4` modulo `7`.  It fixes the sign and the
choice of the root of unity, which the value `1` at `r = 3` does not. -/
theorem IsKirbyMelvinValue.diagramValue_seven_circle_five :
    ∀ (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ),
      D.numCrossings = 0 → D.loops = 1 → (∀ c, f c = 5) →
        IsKirbyMelvinValue.diagramValue 7 D o f =
          -cexp (2 * π * I / 7) ^ 5 * (cexp (2 * π * I / 7) ^ 5 - cexp (2 * π * I / 7) ^ 2) /
            (cexp (2 * π * I / 7) ^ 4 - cexp (2 * π * I / 7) ^ 3) := by
  intro D o f h hl hf
  have hc := card_component_of_numCrossings_eq_zero D h
  rw [hl] at hc
  have hA : IsPrimitiveRoot ((wittenRoot 7 : ℂˣ) : ℂ) 28 :=
    isPrimitiveRoot_neg_exp (r := 7) (by norm_num)
  have hden := colouredStabilizer_one_ne_zero (wittenRoot 7) (r := 7) (by norm_num)
    (isPrimitiveRoot_neg_exp (r := 7) (by norm_num))
  have hz : cexp (2 * π * I / 7) = (wittenRoot 7 : ℂ) ^ 4 := by
    rw [show (wittenRoot 7 : ℂ) = -cexp (π * I / (2 * (7 : ℕ))) from rfl, Even.neg_pow (by decide),
      ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  unfold IsKirbyMelvinValue.diagramValue
  rw [diagramInvariant_of_loops_eq_one _ 7 D o f h hl 5 hf (by norm_num),
    rank_framedLinkingMatrix_of_loops_eq_one D o f h hl 5 hf, hc, if_neg (by norm_num),
    if_pos (by norm_num), if_neg (by norm_num), hz]
  simp only [Nat.sub_self, pow_zero, pow_one, one_mul, mul_one]
  rw [colouredStabilizer_seven _ hA] at hden
  rw [colouredStabilizer_seven _ hA, colouredStabilizer_seven _ hA]
  set a : ℂ := ((wittenRoot 7 : ℂˣ) : ℂ) with ha
  rw [show ((5 : ℤ)) = ((5 : ℕ) : ℤ) from rfl]
  simp only [zpow_natCast, zpow_one] at hden ⊢
  have h14 : a ^ 14 = -1 :=
    pow_two_mul_eq_neg_one (r := 7) (show IsPrimitiveRoot a (4 * 7) from hA) (by norm_num)
  have hphi : a ^ 12 - a ^ 10 + a ^ 8 - a ^ 6 + a ^ 4 - a ^ 2 + 1 = 0 := by
    have h4 : a ^ 4 ≠ 1 := hA.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have h2 : a ^ 2 + 1 ≠ 0 := fun h => h4 (by linear_combination (a ^ 2 - 1) * h)
    refine (mul_eq_zero.1 ?_).resolve_left h2
    linear_combination h14
  have hz' : (a ^ 4) ^ 4 - (a ^ 4) ^ 3 ≠ 0 := by
    intro h
    refine hA.pow_ne_one_of_pos_of_lt (l := 4) (by norm_num) (by norm_num) ?_
    refine mul_left_cancel₀ (pow_ne_zero 12 (wittenRoot 7).ne_zero) ?_
    linear_combination h
  rw [div_eq_div_iff hden hz']
  linear_combination
    (0 - 1 * a ^ 12 - 1 * a ^ 14 + 1 * a ^ 16 - 1 * a ^ 17 + 1 * a ^ 18 - 1 * a ^ 19
      - 1 * a ^ 21 - 1 * a ^ 23 + 1 * a ^ 25 + 1 * a ^ 26 + 5 * a ^ 27 + 4 * a ^ 29
      - 2 * a ^ 30 + 2 * a ^ 31 - 1 * a ^ 32 - 2 * a ^ 35 - 1 * a ^ 36 - 3 * a ^ 37
      + 1 * a ^ 38 - 2 * a ^ 39 - 1 * a ^ 41 - 2 * a ^ 43 + 2 * a ^ 44 + 2 * a ^ 46
      + 1 * a ^ 47 + 2 * a ^ 48 + 1 * a ^ 49 + 1 * a ^ 50 - 2 * a ^ 56 - 5 * a ^ 58
      - 2 * a ^ 60 + 2 * a ^ 62 + 2 * a ^ 64) * hphi

/-- An oriented manifold with the circle of framing `5` as a surgery diagram has the value
`-ζ⁵ (ζ⁵ - ζ²) / (ζ⁴ - ζ³)` of the example `L(5, 1)` at the level `r = 7`. -/
theorem isKirbyMelvinValue_seven_of_circle_five {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold J 1 M] {oM : Manifold.Orientation J M}
    (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ) (h : D.numCrossings = 0)
    (hl : D.loops = 1) (hf : ∀ c, f c = 5) (hD : IsSurgeryDiagram D o f M oM) :
    IsKirbyMelvinValue 7 M oM
      (-cexp (2 * π * Complex.I / 7) ^ 5 *
          (cexp (2 * π * Complex.I / 7) ^ 5 - cexp (2 * π * Complex.I / 7) ^ 2) /
        (cexp (2 * π * Complex.I / 7) ^ 4 - cexp (2 * π * Complex.I / 7) ^ 3)) :=
  ⟨by norm_num, D, o, f, hD,
    (IsKirbyMelvinValue.diagramValue_seven_circle_five D o f h hl hf).symm⟩

/-! ### Values on manifolds -/

/-- The 3-sphere with its standard orientation has the value `1` for every `r ≥ 3`. -/
theorem isKirbyMelvinValue_sphere (r : ℕ) (hr : 3 ≤ r) :
    IsKirbyMelvinValue r (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
      1 := by
  obtain ⟨o⟩ := (Diagram.FramedDiagramSanity.circles 0).nonempty_orientation
  obtain ⟨e, he⟩ := Diagram.FramedDiagramSanity.isFramedDiagramOfSphere_unlink 0
    (fun i => i.elim0) o
  exact ⟨hr, Diagram.FramedDiagramSanity.circles 0, o, _,
    ⟨0, _, he, Kirby.isSurgery_sphere_of_fin_zero _⟩,
    (IsKirbyMelvinValue.diagramValue_empty r _ o _ rfl rfl).symm⟩

/-- At the lowest level `r = 3` the 3-sphere has the value `1`. -/
theorem isKirbyMelvinValue_three_sphere :
    IsKirbyMelvinValue 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
      1 :=
  isKirbyMelvinValue_sphere 3 le_rfl

/-- At the level `r = 4` the 3-sphere has the value `1`. -/
theorem isKirbyMelvinValue_four_sphere :
    IsKirbyMelvinValue 4 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
      1 :=
  isKirbyMelvinValue_sphere 4 (by norm_num)

/-- The manifold `S¹ × S²`, with any orientation, is obtained by surgery on the unknot with
framing `0`, of which the round circle with the integer `0` is a diagram; it has the value
`1 / (√(2/r) sin(π/r))` for every `r ≥ 3`. -/
theorem isKirbyMelvinValue_circle_prod_sphere (r : ℕ) (hr : 3 ≤ r)
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsKirbyMelvinValue r (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o
      (((√(2 / r) * Real.sin (π / r))⁻¹ : ℝ) : ℂ) := by
  obtain ⟨o'⟩ := (Diagram.FramedDiagramSanity.circles 1).nonempty_orientation
  exact ⟨hr, Diagram.FramedDiagramSanity.circles 1, o', fun _ => 0,
    ⟨1, _, Diagram.FramedDiagramSanity.isFramedDiagramOfSphere_unknot 0 o',
      Kirby.isSurgery_unlink_one_toSphere_zero o⟩,
    (IsKirbyMelvinValue.diagramValue_circle_zero r _ o' _ (Nat.le_of_succ_le hr) rfl rfl
      fun _ => rfl).symm⟩

/-- At the level `r = 3` the manifold `S¹ × S²` has the value `√2`, and the 3-sphere has the
value `1`. -/
theorem isKirbyMelvinValue_three_circle_prod_sphere
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsKirbyMelvinValue 3 (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o ((√2 : ℝ) : ℂ) ∧
      IsKirbyMelvinValue 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) 1 := by
  obtain ⟨o'⟩ := (Diagram.FramedDiagramSanity.circles 1).nonempty_orientation
  exact ⟨⟨by norm_num, Diagram.FramedDiagramSanity.circles 1, o', fun _ => 0,
    ⟨1, _, Diagram.FramedDiagramSanity.isFramedDiagramOfSphere_unknot 0 o',
      Kirby.isSurgery_unlink_one_toSphere_zero o⟩,
    (IsKirbyMelvinValue.diagramValue_three_circle_zero _ o' _ rfl rfl fun _ => rfl).symm⟩,
    isKirbyMelvinValue_sphere 3 (by norm_num)⟩

/-- The 3-sphere is also obtained by surgery on the unknot with framing `1` and on the unknot
with framing `-1`: the round circle with the integer `1` or `-1` is a surgery diagram of the
3-sphere, and it gives the value `1` of the empty diagram for every `r ≥ 2`. -/
theorem isSurgeryDiagram_circle_sphere (r : ℕ) (hr : 2 ≤ r) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (o' : (Diagram.FramedDiagramSanity.circles 1).Orientation) :
    IsSurgeryDiagram (Diagram.FramedDiagramSanity.circles 1) o' (fun _ => ε)
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) ∧
      IsKirbyMelvinValue.diagramValue r (Diagram.FramedDiagramSanity.circles 1) o'
        (fun _ => ε) = 1 := by
  refine ⟨⟨1, _, Diagram.FramedDiagramSanity.isFramedDiagramOfSphere_unknot ε o',
    Kirby.isSurgery_unlink_one_toSphere hε⟩, ?_⟩
  rcases hε with rfl | rfl
  · exact IsKirbyMelvinValue.diagramValue_circle_one r _ o' _ hr rfl rfl fun _ => rfl
  · exact IsKirbyMelvinValue.diagramValue_circle_neg_one r hr _ o' _ rfl rfl fun _ => rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- An oriented manifold with the circle of framing `0` as a surgery diagram, as `S¹ × S²`, has
the value `1 / (√(2/r) sin(π/r))` for every `r ≥ 3`. -/
theorem isKirbyMelvinValue_of_circle_zero (r : ℕ) (hr : 3 ≤ r) (D : Diagram.PD)
    (o' : D.Orientation) (f : D.Component → ℤ) (h : D.numCrossings = 0) (hl : D.loops = 1)
    (hf : ∀ c, f c = 0) (hD : IsSurgeryDiagram D o' f M o) :
    IsKirbyMelvinValue r M o (((√(2 / r) * Real.sin (π / r))⁻¹ : ℝ) : ℂ) :=
  ⟨hr, D, o', f, hD,
    (IsKirbyMelvinValue.diagramValue_circle_zero r D o' f (Nat.le_of_succ_le hr) h hl hf).symm⟩

/-- An oriented manifold with the circle of framing `1` as a surgery diagram has the value `1`
of the 3-sphere for every `r ≥ 3`. -/
theorem isKirbyMelvinValue_of_circle_one (r : ℕ) (hr : 3 ≤ r) (D : Diagram.PD)
    (o' : D.Orientation) (f : D.Component → ℤ) (h : D.numCrossings = 0) (hl : D.loops = 1)
    (hf : ∀ c, f c = 1) (hD : IsSurgeryDiagram D o' f M o) : IsKirbyMelvinValue r M o 1 :=
  ⟨hr, D, o', f, hD,
    (IsKirbyMelvinValue.diagramValue_circle_one r D o' f (Nat.le_of_succ_le hr) h hl hf).symm⟩

/-- An oriented manifold with the Hopf link with the framings `0` and `n` as a surgery diagram
has the value `1` of the 3-sphere at the level `r = 3`. -/
theorem isKirbyMelvinValue_three_of_hopfCode (f : Diagram.Example.hopfCode.Component → ℤ)
    (hf : f (Diagram.Example.hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4))) = 0)
    (hD : IsSurgeryDiagram Diagram.Example.hopfCode Diagram.Example.hopfCodeOrientation f M o) :
    IsKirbyMelvinValue 3 M o 1 :=
  ⟨by norm_num, _, _, f, hD, (IsKirbyMelvinValue.diagramValue_three_hopfCode f hf).symm⟩

/-- An oriented manifold with the circle of framing `2` as a surgery diagram, as real projective
3-space, has at the level `4` the value `exp(-3πi/8) + exp(-3πi · 15/8) = 2 cos(3π/8)`. -/
theorem isKirbyMelvinValue_four_of_circle_two (D : Diagram.PD) (o' : D.Orientation)
    (f : D.Component → ℤ) (h : D.numCrossings = 0) (hl : D.loops = 1) (hf : ∀ c, f c = 2)
    (hD : IsSurgeryDiagram D o' f M o) :
    IsKirbyMelvinValue 4 M o
      (cexp (-(3 * π * Complex.I * 1) / 8) + cexp (-(3 * π * Complex.I * 15) / 8)) :=
  ⟨by norm_num, D, o', f, hD,
    (IsKirbyMelvinValue.diagramValue_four_circle_two D o' f h hl hf).symm⟩

/-- There is a value only for `r ≥ 3`. -/
theorem IsKirbyMelvinValue.three_le {r : ℕ} {t : ℂ} (h : IsKirbyMelvinValue r M o t) : 3 ≤ r :=
  h.1

/-- There is no value for `r = 1`. -/
theorem not_isKirbyMelvinValue_one (t : ℂ) : ¬ IsKirbyMelvinValue 1 M o t := fun h => by
  have := h.three_le
  omega

/-- The source gives the invariant for `r ≥ 3` only: there is no value for `r = 2`, although
the surgery formula gives numbers there. -/
theorem not_isKirbyMelvinValue_two (t : ℂ) : ¬ IsKirbyMelvinValue 2 M o t := fun h => by
  have := h.three_le
  omega

/-- The surgery formula for a knot with positive framing: if surgery on the knot drawn by a
framed diagram gives `(M, o)`, then the quotient of the sum over the colours of the diagram by
that of the unknot with framing `1` is a value of `τ_r(M)`, for every `r ≥ 3`. -/
theorem isKirbyMelvinValue_of_knot_of_pos (r : ℕ) (hr : 3 ≤ r) (D : Diagram.PD)
    (o' : D.Orientation) (f : D.Component → ℤ) (hc : Fintype.card D.Component = 1)
    (hf : ∀ c, 0 < f c) (hD : IsSurgeryDiagram D o' f M o) :
    IsKirbyMelvinValue r M o (colouredSum (wittenRoot r) (Finset.range (r - 1)) D o' f /
      colouredStabilizer (wittenRoot r) (Finset.range (r - 1)) 1) :=
  ⟨hr, D, o', f, hD,
    (IsKirbyMelvinValue.diagramValue_knot_of_pos r D o' f hc hf (by omega)).symm⟩

/-- An oriented manifold with the circle of framing `5` or `-5` as a surgery diagram, as the lens
space `L(5, 1)` with either orientation, has the value `1` at the level `r = 3`. -/
theorem isKirbyMelvinValue_three_of_circle_five (D : Diagram.PD) (o' : D.Orientation)
    (f : D.Component → ℤ) (h : D.numCrossings = 0) (hl : D.loops = 1) (n : ℤ)
    (hn : n = 5 ∨ n = -5) (hf : ∀ c, f c = n) (hD : IsSurgeryDiagram D o' f M o) :
    IsKirbyMelvinValue 3 M o 1 :=
  ⟨le_rfl, D, o', f, hD,
    (IsKirbyMelvinValue.diagramValue_three_circle_five D o' f h hl n hn hf).symm⟩

/-- A manifold with a value is compact: it is the result of surgery on a framed link. -/
theorem IsKirbyMelvinValue.compactSpace {r : ℕ} {t : ℂ} (h : IsKirbyMelvinValue r M o t) :
    CompactSpace M := by
  obtain ⟨-, D, o', f, ⟨n, L, -, hL⟩, -⟩ := h
  exact hL.compactSpace

/-- A manifold with a value is connected. -/
theorem IsKirbyMelvinValue.connectedSpace {r : ℕ} {t : ℂ} (h : IsKirbyMelvinValue r M o t) :
    ConnectedSpace M := by
  obtain ⟨-, D, o', f, ⟨n, L, -, hL⟩, -⟩ := h
  exact hL.connectedSpace

/-- A manifold that is not compact has no value. -/
theorem not_isKirbyMelvinValue_of_noncompactSpace [NoncompactSpace M] (r : ℕ) (t : ℂ) :
    ¬ IsKirbyMelvinValue r M o t := fun h =>
  not_compactSpace_iff.2 ‹NoncompactSpace M› h.compactSpace

/-- Euclidean 3-space has no value, whatever its orientation. -/
theorem not_isKirbyMelvinValue_euclideanSpace (r : ℕ) (t : ℂ)
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsKirbyMelvinValue r (EuclideanSpace ℝ (Fin 3)) o t :=
  not_isKirbyMelvinValue_of_noncompactSpace r t

/-- Every value is a value of the invariant `τ` of Reshetikhin and Turaev at the Kauffman bracket
variable `-exp(πi/(2r))`, multiplied by a power of `√(2/r) sin(π/r)`. -/
theorem IsKirbyMelvinValue.exists_isValue {r : ℕ} {t : ℂ} (h : IsKirbyMelvinValue r M o t) :
    ∃ (k : ℕ) (t₀ : ℂ), IsValue r (Units.mk0 (-cexp (π * Complex.I / (2 * r)))
        (neg_ne_zero.mpr (Complex.exp_ne_zero _))) M o t₀ ∧
      t = ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) ^ k * t₀ := by
  obtain ⟨hr, D, o', f, ⟨n, L, hD, hL⟩, rfl⟩ := h
  exact ⟨_, _, ⟨n, L, hL, Or.inr ⟨Nat.le_of_succ_le hr, D, o', f, hD, rfl⟩⟩, rfl⟩

/-- A manifold has a value exactly when `r ≥ 3` and it has a value of the invariant `τ` of
Reshetikhin and Turaev. -/
theorem exists_isKirbyMelvinValue_iff (r : ℕ) :
    (∃ t, IsKirbyMelvinValue r M o t) ↔ 3 ≤ r ∧ ∃ t₀, IsValue r (Units.mk0
      (-cexp (π * Complex.I / (2 * r))) (neg_ne_zero.mpr (Complex.exp_ne_zero _))) M o t₀ := by
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨k, t₀, ht, -⟩ := h.exists_isValue
    exact ⟨h.three_le, t₀, ht⟩
  · rintro ⟨hr, t₀, n, L, hL, hv⟩
    rcases hv with ⟨h1, -⟩ | ⟨-, D, o', f, hD, -⟩
    · omega
    · exact ⟨_, hr, D, o', f, ⟨n, L, hD, hL⟩, rfl⟩

/-! ### The orientation: the lens space `L(4, 1)` -/

section Lens

open Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- Surgery on one framed link does not give the lens space `L(4, 1)` with both of its
orientations: the two results of surgery on a framed link are related by a homeomorphism that
keeps the orientation where it is smooth, and the lens space has no homeomorphism onto itself
that reverses the orientation there. -/
theorem not_isSurgery_lens_neg_of_isSurgery {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : Kirby.IsSurgery L (SphereQuotient Quaternion.quarterSubgroup)
      (SphereQuotient.orientation Quaternion.quarterSubgroup)) :
    ¬ Kirby.IsSurgery L (SphereQuotient Quaternion.quarterSubgroup)
      (-SphereQuotient.orientation Quaternion.quarterSubgroup) := fun h' => by
  obtain ⟨e, U, hU, ⟨x, hx⟩, hsm, hor⟩ := h.exists_homeomorph_contMDiffOn_preservesAt h'
  exact Kirby.SurgerySanity.not_preservesAt_neg_lens e x
    ((hsm.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) (hor x hx)

/-- The round circle with the integer `-4` is a surgery diagram of the lens space `L(4, 1)` with
the orientation that comes from the 3-sphere. -/
theorem isSurgeryDiagram_circle_neg_four_lens
    (o' : (Diagram.FramedDiagramSanity.circles 1).Orientation) :
    IsSurgeryDiagram (Diagram.FramedDiagramSanity.circles 1) o' (fun _ => -4)
      (SphereQuotient Quaternion.quarterSubgroup)
      (SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  refine ⟨1, _, Diagram.FramedDiagramSanity.isFramedDiagramOfSphere_unknot (-4) o', ?_⟩
  rw [← Kirby.greatCircle_eq_unlink_one_toSphere]
  exact Kirby.SurgerySanity.isSurgery_greatCircle_neg_four_lens

/-- The round circle with the integer `4` is a surgery diagram of the lens space `L(4, 1)` with
the orientation opposite to the one that comes from the 3-sphere: the unknot with framing `4` is
the mirror image of the unknot with framing `-4`. -/
theorem isSurgeryDiagram_circle_four_lens_neg
    (o' : (Diagram.FramedDiagramSanity.circles 1).Orientation) :
    IsSurgeryDiagram (Diagram.FramedDiagramSanity.circles 1) o' (fun _ => 4)
      (SphereQuotient Quaternion.quarterSubgroup)
      (-SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  have h := Kirby.SurgerySanity.isSurgery_greatCircle_neg_four_lens
  rw [Kirby.greatCircle_eq_unlink_one_toSphere] at h
  have h' := h.mapDiffeo_of_reverses _ Braid.reflectDiffeomorph_reverses
  refine ⟨1, _, Diagram.FramedDiagramSanity.isFramedDiagramOfSphere_unknot 4 o', ?_⟩
  have hm : (Knot.unlink 1).toSphere.mapDiffeo Braid.reflectDiffeomorph =
      (Knot.unlink 1).toSphere := by
    rw [← Braid.mirror_toSphere_eq_mapDiffeo, Diagram.mirror_unlink_eq]
  have hf : (fun _ : Fin 1 => -(-4 : ℤ)) = fun _ => 4 := funext fun _ => neg_neg 4
  change Kirby.IsSurgery ⟨(Knot.unlink 1).toSphere.mapDiffeo Braid.reflectDiffeomorph,
    fun _ : Fin 1 => -(-4 : ℤ)⟩ _ _ at h'
  rwa [hm, hf] at h'

/-- The imaginary part of `exp(3πi/8) + exp(3πi · 13/8)` is positive. -/
theorem im_exp_three_pi_add_pos :
    0 < (cexp (3 * π * Complex.I * 1 / 8) + cexp (3 * π * Complex.I * 13 / 8)).im := by
  have e1 : (3 * π * Complex.I * 1 / 8 : ℂ) = ((3 * π / 8 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have e2 : (3 * π * Complex.I * 13 / 8 : ℂ) =
      ((7 * π / 8 : ℝ) : ℂ) * Complex.I + ((2 : ℕ) : ℂ) * (2 * π * Complex.I) := by
    push_cast
    ring
  rw [e1, e2, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one, Complex.add_im,
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]
  have hp := Real.pi_pos
  exact add_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith))
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith))

/-- The imaginary part of `exp(-3πi/8) + exp(-3πi · 13/8)` is negative. -/
theorem im_exp_neg_three_pi_add_neg :
    (cexp (-(3 * π * Complex.I * 1) / 8) + cexp (-(3 * π * Complex.I * 13) / 8)).im < 0 := by
  have e1 : (-(3 * π * Complex.I * 1) / 8 : ℂ) = ((-(3 * π / 8) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have e2 : (-(3 * π * Complex.I * 13) / 8 : ℂ) =
      ((-(7 * π / 8) : ℝ) : ℂ) * Complex.I + ((-2 : ℤ) : ℂ) * (2 * π * Complex.I) := by
    push_cast
    ring
  rw [e1, e2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.add_im,
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_neg]
  have hp := Real.pi_pos
  have h3 := Real.sin_pos_of_pos_of_lt_pi (x := 3 * π / 8) (by positivity) (by linarith)
  have h7 := Real.sin_pos_of_pos_of_lt_pi (x := 7 * π / 8) (by positivity) (by linarith)
  linarith

/-- At the level `r = 4` the circle with framing `-4`, a surgery diagram of the lens space
`L(4, 1)` with the orientation that comes from the 3-sphere, gives
`exp(3πi/8) + exp(3πi · 13/8)`, the complex conjugate of the value of the circle with framing
`4`. -/
theorem IsKirbyMelvinValue.diagramValue_four_circle_neg_four (D : Diagram.PD)
    (o : D.Orientation) (f : D.Component → ℤ) (h : D.numCrossings = 0) (hl : D.loops = 1)
    (hf : ∀ c, f c = -4) :
    IsKirbyMelvinValue.diagramValue 4 D o f =
      cexp (3 * π * Complex.I * 1 / 8) + cexp (3 * π * Complex.I * 13 / 8) := by
  have hE : cexp (3 * π * Complex.I / 8) ≠ 0 := Complex.exp_ne_zero _
  have h1 : cexp (3 * π * Complex.I * 1 / 8) = cexp (3 * π * Complex.I / 8) := by
    congr 1
    ring
  have h13 : cexp (3 * π * Complex.I * 13 / 8) = cexp (3 * π * Complex.I / 8) ^ 13 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h16 : cexp (3 * π * Complex.I / 8) ^ 16 = 1 := by
    rw [← Complex.exp_nat_mul, show (((16 : ℕ) : ℂ) * (3 * π * Complex.I / 8)) =
      ((3 : ℕ) : ℂ) * (2 * π * Complex.I) by
      push_cast
      ring, Complex.exp_nat_mul_two_pi_mul_I]
  rw [IsKirbyMelvinValue.diagramValue_four_circle_of_neg D o f h hl (-4) (by norm_num) hf, h1,
    h13, show ((-4 : ℤ)) = -((4 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, zpow_neg,
    zpow_natCast]
  field_simp
  linear_combination (-2 : ℂ) * h16

/-- Orientation on a chiral manifold. The values of the lens space `L(4, 1)` with the
orientation that comes from the 3-sphere are the values of the diagrams of framed links on which
surgery gives the lens space with this orientation and does not give it with the opposite
orientation. -/
theorem isKirbyMelvinValue_lens_iff (r : ℕ) (t : ℂ) :
    IsKirbyMelvinValue r (SphereQuotient Quaternion.quarterSubgroup)
        (SphereQuotient.orientation Quaternion.quarterSubgroup) t ↔
      3 ≤ r ∧ ∃ (D : Diagram.PD) (o' : D.Orientation) (f : D.Component → ℤ),
        (∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
          D.IsFramedDiagramOfSphere o' f L ∧
          Kirby.IsSurgery L (SphereQuotient Quaternion.quarterSubgroup)
            (SphereQuotient.orientation Quaternion.quarterSubgroup) ∧
          ¬ Kirby.IsSurgery L (SphereQuotient Quaternion.quarterSubgroup)
            (-SphereQuotient.orientation Quaternion.quarterSubgroup)) ∧
        t = IsKirbyMelvinValue.diagramValue r D o' f := by
  constructor
  · rintro ⟨hr, D, o', f, ⟨n, L, hD, hL⟩, ht⟩
    exact ⟨hr, D, o', f, ⟨n, L, hD, hL, not_isSurgery_lens_neg_of_isSurgery hL⟩, ht⟩
  · rintro ⟨hr, D, o', f, ⟨n, L, hD, hL, -⟩, ht⟩
    exact ⟨hr, D, o', f, ⟨n, L, hD, hL⟩, ht⟩

/-- Orientation on a chiral manifold, reversed. The values of the lens space `L(4, 1)` with the
orientation opposite to the one that comes from the 3-sphere are the values of the diagrams of
framed links on which surgery gives the lens space with the opposite orientation and does not
give it with the orientation that comes from the 3-sphere. -/
theorem isKirbyMelvinValue_lens_neg_iff (r : ℕ) (t : ℂ) :
    IsKirbyMelvinValue r (SphereQuotient Quaternion.quarterSubgroup)
        (-SphereQuotient.orientation Quaternion.quarterSubgroup) t ↔
      3 ≤ r ∧ ∃ (D : Diagram.PD) (o' : D.Orientation) (f : D.Component → ℤ),
        (∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
          D.IsFramedDiagramOfSphere o' f L ∧
          Kirby.IsSurgery L (SphereQuotient Quaternion.quarterSubgroup)
            (-SphereQuotient.orientation Quaternion.quarterSubgroup) ∧
          ¬ Kirby.IsSurgery L (SphereQuotient Quaternion.quarterSubgroup)
            (SphereQuotient.orientation Quaternion.quarterSubgroup)) ∧
        t = IsKirbyMelvinValue.diagramValue r D o' f := by
  constructor
  · rintro ⟨hr, D, o', f, ⟨n, L, hD, hL⟩, ht⟩
    exact ⟨hr, D, o', f,
      ⟨n, L, hD, hL, fun hL' => not_isSurgery_lens_neg_of_isSurgery hL' hL⟩, ht⟩
  · rintro ⟨hr, D, o', f, ⟨n, L, hD, hL, -⟩, ht⟩
    exact ⟨hr, D, o', f, ⟨n, L, hD, hL⟩, ht⟩

/-- The value of the circle with framing `-4` is a value of the lens space `L(4, 1)` with the
orientation that comes from the 3-sphere, for every `r ≥ 3`. -/
theorem isKirbyMelvinValue_lens_of_circle_neg_four (r : ℕ) (hr : 3 ≤ r)
    (o' : (Diagram.FramedDiagramSanity.circles 1).Orientation) :
    IsKirbyMelvinValue r (SphereQuotient Quaternion.quarterSubgroup)
      (SphereQuotient.orientation Quaternion.quarterSubgroup)
      (IsKirbyMelvinValue.diagramValue r (Diagram.FramedDiagramSanity.circles 1) o'
        fun _ => -4) :=
  ⟨hr, _, o', _, isSurgeryDiagram_circle_neg_four_lens o', rfl⟩

/-- The value of the circle with framing `4` is a value of the lens space `L(4, 1)` with the
orientation opposite to the one that comes from the 3-sphere, for every `r ≥ 3`. -/
theorem isKirbyMelvinValue_lens_neg_of_circle_four (r : ℕ) (hr : 3 ≤ r)
    (o' : (Diagram.FramedDiagramSanity.circles 1).Orientation) :
    IsKirbyMelvinValue r (SphereQuotient Quaternion.quarterSubgroup)
      (-SphereQuotient.orientation Quaternion.quarterSubgroup)
      (IsKirbyMelvinValue.diagramValue r (Diagram.FramedDiagramSanity.circles 1) o'
        fun _ => 4) :=
  ⟨hr, _, o', _, isSurgeryDiagram_circle_four_lens_neg o', rfl⟩

/-- Values on a chiral manifold. At the level `r = 4` the lens space `L(4, 1)` with the
orientation that comes from the 3-sphere has the value `exp(3πi/8) + exp(3πi · 13/8)` of the
circle with framing `-4`, with the opposite orientation it has the complex conjugate value
`exp(-3πi/8) + exp(-3πi · 13/8)` of the circle with framing `4`, and the two numbers are
different. -/
theorem isKirbyMelvinValue_four_lens_and_neg :
    IsKirbyMelvinValue 4 (SphereQuotient Quaternion.quarterSubgroup)
        (SphereQuotient.orientation Quaternion.quarterSubgroup)
        (cexp (3 * π * Complex.I * 1 / 8) + cexp (3 * π * Complex.I * 13 / 8)) ∧
      IsKirbyMelvinValue 4 (SphereQuotient Quaternion.quarterSubgroup)
        (-SphereQuotient.orientation Quaternion.quarterSubgroup)
        (cexp (-(3 * π * Complex.I * 1) / 8) + cexp (-(3 * π * Complex.I * 13) / 8)) ∧
      cexp (3 * π * Complex.I * 1 / 8) + cexp (3 * π * Complex.I * 13 / 8) ≠
        cexp (-(3 * π * Complex.I * 1) / 8) + cexp (-(3 * π * Complex.I * 13) / 8) := by
  obtain ⟨o'⟩ := (Diagram.FramedDiagramSanity.circles 1).nonempty_orientation
  refine ⟨⟨by norm_num, _, o', _, isSurgeryDiagram_circle_neg_four_lens o',
      (IsKirbyMelvinValue.diagramValue_four_circle_neg_four _ o' _ rfl rfl fun _ => rfl).symm⟩,
    ⟨by norm_num, _, o', _, isSurgeryDiagram_circle_four_lens_neg o',
      (IsKirbyMelvinValue.diagramValue_four_circle_four _ o' _ rfl rfl fun _ => rfl).symm⟩,
    fun h => ?_⟩
  have h1 := im_exp_three_pi_add_pos
  rw [h] at h1
  exact lt_asymm h1 im_exp_neg_three_pi_add_neg

end Lens

end WRT
