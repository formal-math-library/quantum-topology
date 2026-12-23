/-
Tests for the surgery formula on a framed link diagram.
-/
import Canon.WRT.Bracket
import Canon.WRT.KirbyColor
import Canon.Lemmas.WRT.BracketTools
import Canon.Lemmas.WRT.OrientationChange
import Canon.Lemmas.WRT.TwistedSum

namespace WRT.BracketSanity

open Polynomial Diagram

/-- The crossingless code with `k` circles. -/
def circles (k : ℕ) : PD :=
  ⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
    PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, k⟩

/-- The class of `2` as a unit of the integers modulo `13`; its inverse is the class of `7`. -/
def two13 : (ZMod 13)ˣ := ⟨2, 7, by decide, by decide⟩

section Ring

variable {R : Type*} [CommRing R]

/-- Value. Modulo `13`, at `A = 2`, the twist factors of the colours `e_1` and `e_2` are
`-A³ = 5` and `A⁸ = 9`. -/
theorem twistFactor_two13 :
    ((WRT.twistFactor two13 1 : (ZMod 13)ˣ) : ZMod 13) = 5 ∧
      ((WRT.twistFactor two13 2 : (ZMod 13)ˣ) : ZMod 13) = 9 := by decide

/-- Value. The twist factor of the colour `e_0` is `1`, that of `e_1` is `-A³`, the factor of a
positive curl, and that of `e_2` is `A⁸`. -/
theorem twistFactor_values :
    ∀ (R : Type) [CommRing R] (A : Rˣ),
      WRT.twistFactor A 0 = 1 ∧ WRT.twistFactor A 1 = -A ^ 3 ∧ WRT.twistFactor A 2 = A ^ 8 := by
  intro R _ A
  simp [WRT.twistFactor]

/-- Value. The bracket `⟨e_i⟩` of the unknot coloured by `e_i`, the value of the `i`-th Chebyshev
polynomial at `-A² - A⁻²`, is `(-1)^i [i+1]` with the quantum integer
`[n] = (A^(2n) - A^(-2n)) / (A² - A⁻²)`: the coefficient `⟨e_i⟩` of `e_i` in the Kirby colour is
the coefficient `[i+1]` of `V_i = (-1)^i e_i`. -/
theorem eval_chebyshevS_loop :
    ∀ (R : Type) [CommRing R] (A : Rˣ) (i : ℕ),
      (Chebyshev.S R i).eval (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) *
          ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) =
        (-1) ^ i * ((A : R) ^ (2 * (i + 1)) - ((A⁻¹ : Rˣ) : R) ^ (2 * (i + 1))) := by
  intro R _ A i
  have hAB : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have hxy : (-(A : R) ^ 2) * (-((A⁻¹ : Rˣ) : R) ^ 2) = 1 := by
    linear_combination ((A : R) * ((A⁻¹ : Rˣ) : R) + 1) * hAB
  have h := WRT.eval_S_mul_sub hxy i
  have e : -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 = -(A : R) ^ 2 + -((A⁻¹ : Rˣ) : R) ^ 2 := by ring
  rw [e]
  have hx : (-(A : R) ^ 2) ^ (i + 1) = (-1) ^ (i + 1) * (A : R) ^ (2 * (i + 1)) := by
    rw [neg_pow, pow_mul]
  have hy : (-((A⁻¹ : Rˣ) : R) ^ 2) ^ (i + 1) =
      (-1) ^ (i + 1) * ((A⁻¹ : Rˣ) : R) ^ (2 * (i + 1)) := by
    rw [neg_pow, pow_mul]
  rw [hx, hy] at h
  linear_combination (-1 : R) * h

/-- Property. The bracket of the unknot with framing `ε` coloured by `∑_{i ∈ s} ⟨e_i⟩ e_i` is
`∑_{i ∈ s} ⟨e_i⟩² μ_i^ε`. -/
theorem colouredStabilizer_eq_sum :
    ∀ (R : Type) [CommRing R] (A : Rˣ) (s : Finset ℕ) (ε : ℤ),
      WRT.colouredStabilizer A s ε = ∑ i ∈ s,
        (Chebyshev.S R i).eval (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 *
          ((WRT.twistFactor A i ^ ε : Rˣ) : R) := by
  intro R _ A s ε
  unfold WRT.colouredStabilizer WRT.twistedColor
  rw [eval_finsetSum, WRT.neg_sq_sub_inv_sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C]
  ring

/-- Property. Without twists, and on the colours `0, …, r - 2`, the twisted colour is the Kirby
colour `ω_r`. -/
theorem twistedColor_zero_eq_kirbyColor :
    ∀ (R : Type) [CommRing R] (A : Rˣ) (r : ℕ),
      WRT.twistedColor A (Finset.range (r - 1)) 0 = WRT.kirbyColor A r := by
  intro R _ A r
  unfold WRT.twistedColor WRT.kirbyColor
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- Property. On a diagram without crossings the coloured bracket is the product of the brackets
of the framed unknots, one for each circle. -/
theorem colouredSum_of_numCrossings_eq_zero :
    ∀ (R : Type) [CommRing R] (A : Rˣ) (s : Finset ℕ) (D : PD) (o : D.Orientation)
      (f : D.Component → ℤ), D.numCrossings = 0 →
      WRT.colouredSum A s D o f = ∏ c, WRT.colouredStabilizer A s (f c) := by
  intro R _ A s D o f h
  unfold WRT.colouredSum WRT.colouredStabilizer LinkPoly.multiBracketAt
  rw [LinkPoly.sum_piFinset_prod_coeff_mul_bracketAt_cable_of_numCrossings_eq_zero A D h]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [D.linking_of_numCrossings_eq_zero o h, sub_zero, WRT.neg_sq_sub_inv_sq]

/-- Property. The linking matrix of a framed diagram has the framings on the diagonal and the
linking numbers of the diagram elsewhere. -/
theorem framedLinkingMatrix_apply :
    ∀ (D : PD) (o : D.Orientation) (f : D.Component → ℤ) (a b : D.Component),
      WRT.framedLinkingMatrix D o f a a = f a ∧
        (a ≠ b → WRT.framedLinkingMatrix D o f a b = D.linking o a b) := by
  intro D o f a b
  refine ⟨by simp [WRT.framedLinkingMatrix], fun hab => by simp [WRT.framedLinkingMatrix, hab]⟩

/-- Property. One positive twist multiplies the colour `e_i` by `(-1)^i A^(i(i+2))`, one negative
twist by `(-1)^i A^(-i(i+2))`, and no twist by `1`. -/
theorem twistFactor_zpow :
    ∀ (R : Type) [CommRing R] (A : Rˣ) (i : ℕ),
      ((WRT.twistFactor A i ^ (1 : ℤ) : Rˣ) : R) = (-1) ^ i * (A : R) ^ (i * (i + 2)) ∧
        ((WRT.twistFactor A i ^ (-1 : ℤ) : Rˣ) : R) =
          (-1) ^ i * ((A⁻¹ : Rˣ) : R) ^ (i * (i + 2)) ∧
        ((WRT.twistFactor A i ^ (0 : ℤ) : Rˣ) : R) = 1 := by
  intro R _ A i
  have h : (WRT.twistFactor A i)⁻¹ = (-1) ^ i * A⁻¹ ^ (i * (i + 2)) := by
    unfold WRT.twistFactor
    rw [mul_inv, ← inv_pow, inv_neg_one, inv_pow]
  refine ⟨by simp [WRT.twistFactor], ?_, by simp⟩
  rw [zpow_neg, zpow_one, h]
  simp

end Ring

section Field

variable {K : Type*} [Field K]

/-- Value. At level `1`, the case `ζ = 1` of the source, every framed diagram has the
invariant `1`. -/
theorem diagramInvariant_level_one :
    ∀ (K : Type) [Field K] (A : Kˣ) (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      WRT.diagramInvariant A 1 D o f = 1 := by
  intro K _ A D o f
  exact if_pos rfl

/-- Value. On a diagram without crossings, which draws an unlink, the invariant of a level
`r ≠ 1` is the product over the circles of the brackets of the framed unknots, divided by `I(U₊)`
for each positive framing and by `I(U₋)` for each negative framing. -/
theorem diagramInvariant_of_numCrossings_eq_zero :
    ∀ (K : Type) [Field K] (A : Kˣ) (r : ℕ) (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      r ≠ 1 → D.numCrossings = 0 →
      WRT.diagramInvariant A r D o f =
        (∏ c, WRT.colouredStabilizer A (Finset.range (r - 1)) (f c)) /
          (WRT.colouredStabilizer A (Finset.range (r - 1)) 1 ^ Fintype.card {c // 0 < f c} *
            WRT.colouredStabilizer A (Finset.range (r - 1)) (-1) ^
              Fintype.card {c // f c < 0}) := by
  intro K _ A r D o f hr h
  have hM : WRT.framedLinkingMatrix D o f = Matrix.of fun a b => if a = b then f a else 0 := by
    ext a b
    simp [WRT.framedLinkingMatrix, D.linking_of_numCrossings_eq_zero o h]
  unfold WRT.diagramInvariant
  rw [if_neg hr, colouredSum_of_numCrossings_eq_zero K A _ D o f h, hM,
    Matrix.posInertia_map_intCast_of_diag, Matrix.negInertia_map_intCast_of_diag]

/-- Value. The empty diagram has the invariant `1`, at every level. -/
theorem diagramInvariant_empty :
    ∀ (K : Type) [Field K] (A : Kˣ) (r : ℕ) (o : (circles 0).Orientation)
      (f : (circles 0).Component → ℤ), WRT.diagramInvariant A r (circles 0) o f = 1 := by
  intro K _ A r o f
  have hE : IsEmpty (circles 0).Component := by
    rw [← Fintype.card_eq_zero_iff, PD.card_component_of_numCrossings_eq_zero _ rfl]
    rfl
  by_cases hr : r = 1
  · rw [hr]
    exact diagramInvariant_level_one K A _ o f
  rw [diagramInvariant_of_numCrossings_eq_zero K A r _ o f hr rfl]
  simp

/-- Value. The diagram of `k` circles, each with framing `n`, has at a level `r ≠ 1` the invariant
`I(U_n)^k / I(U₊)^k` for `n > 0`, `I(U_n)^k / I(U₋)^k` for `n < 0`, and `I(U_0)^k` for `n = 0`,
where `I(U_n)` is the bracket of the unknot with framing `n`. -/
theorem diagramInvariant_circles_const :
    ∀ (K : Type) [Field K] (A : Kˣ) (r k : ℕ) (o : (circles k).Orientation) (n : ℤ), r ≠ 1 →
      WRT.diagramInvariant A r (circles k) o (fun _ => n) =
        WRT.colouredStabilizer A (Finset.range (r - 1)) n ^ k /
          (WRT.colouredStabilizer A (Finset.range (r - 1)) 1 ^ (if 0 < n then k else 0) *
            WRT.colouredStabilizer A (Finset.range (r - 1)) (-1) ^ (if n < 0 then k else 0)) := by
  intro K _ A r k o n hr
  have hcard : Fintype.card (circles k).Component = k :=
    PD.card_component_of_numCrossings_eq_zero _ rfl
  have hpos : Fintype.card {c : (circles k).Component // 0 < n} = if 0 < n then k else 0 := by
    split_ifs with h
    · rw [Fintype.card_subtype, Finset.filter_true_of_mem fun _ _ => h, Finset.card_univ, hcard]
    · rw [Fintype.card_subtype, Finset.filter_false_of_mem fun _ _ => h, Finset.card_empty]
  have hneg : Fintype.card {c : (circles k).Component // n < 0} = if n < 0 then k else 0 := by
    split_ifs with h
    · rw [Fintype.card_subtype, Finset.filter_true_of_mem fun _ _ => h, Finset.card_univ, hcard]
    · rw [Fintype.card_subtype, Finset.filter_false_of_mem fun _ _ => h, Finset.card_empty]
  rw [diagramInvariant_of_numCrossings_eq_zero K A r _ o _ hr rfl, hpos, hneg, Finset.prod_const,
    Finset.card_univ, hcard]

/-- Value. The diagram of `k` circles with framing `0`, a surgery diagram of the connected sum of
`k` copies of `S¹ × S²`, has at a level `r ≠ 1` the invariant `(∑_{i=0}^{r-2} ⟨e_i⟩²)^k`. -/
theorem diagramInvariant_circles_zero :
    ∀ (K : Type) [Field K] (A : Kˣ) (r k : ℕ) (o : (circles k).Orientation), r ≠ 1 →
      WRT.diagramInvariant A r (circles k) o (fun _ => 0) =
        (∑ i ∈ Finset.range (r - 1),
          (Chebyshev.S K i).eval (-(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) ^ 2) ^ k := by
  intro K _ A r k o hr
  rw [diagramInvariant_circles_const K A r k o 0 hr, colouredStabilizer_eq_sum]
  simp

/-- Property. At a primitive `4r`-th root of unity `A`, `r ≥ 2`, the brackets of the unknots with
framing `1` and `-1` coloured by the Kirby colour multiply to the bracket of the unknot with
framing `0`, which is not zero: `(A² - A⁻²)² * I(U_0) = -2r`.  So `I(U₊)` and `I(U₋)` are not
zero. -/
theorem colouredStabilizer_mul :
    ∀ (K : Type) [Field K] (A : Kˣ) (r : ℕ), 2 ≤ r → IsPrimitiveRoot (A : K) (4 * r) →
      WRT.colouredStabilizer A (Finset.range (r - 1)) 1 *
          WRT.colouredStabilizer A (Finset.range (r - 1)) (-1) =
        WRT.colouredStabilizer A (Finset.range (r - 1)) 0 ∧
      ((A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) ^ 2 *
          WRT.colouredStabilizer A (Finset.range (r - 1)) 0 = -2 * (r : K) ∧
      WRT.colouredStabilizer A (Finset.range (r - 1)) 1 ≠ 0 ∧
      WRT.colouredStabilizer A (Finset.range (r - 1)) (-1) ≠ 0 := by
  intro K _ A r hr hA
  have h1 := WRT.twistedSum_mul_twistedSum_units A r hr hA
  have h2 := WRT.sq_mul_sum_eval_S_sq (B := ((A⁻¹ : Kˣ) : K)) hA (by simp) hr
  have hmul : WRT.colouredStabilizer A (Finset.range (r - 1)) 1 *
      WRT.colouredStabilizer A (Finset.range (r - 1)) (-1) =
        WRT.colouredStabilizer A (Finset.range (r - 1)) 0 := by
    simp only [colouredStabilizer_eq_sum, (twistFactor_zpow K A _).1,
      (twistFactor_zpow K A _).2.1, (twistFactor_zpow K A _).2.2, mul_one]
    exact h1
  have hsq : ((A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) ^ 2 *
      WRT.colouredStabilizer A (Finset.range (r - 1)) 0 = -2 * (r : K) := by
    simp only [colouredStabilizer_eq_sum, (twistFactor_zpow K A _).2.2, mul_one]
    exact h2
  have hne : WRT.colouredStabilizer A (Finset.range (r - 1)) 0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hsq
    have : NeZero (4 * r) := ⟨by omega⟩
    have h4 : ((4 * r : ℕ) : K) ≠ 0 := (hA.neZero').out
    apply h4
    push_cast
    linear_combination (2 : K) * hsq
  refine ⟨hmul, hsq, fun h => hne ?_, fun h => hne ?_⟩
  · rw [← hmul, h, zero_mul]
  · rw [← hmul, h, mul_zero]

/-- Value. At a primitive `4r`-th root of unity, `r ≥ 2`, the circle with framing `1` and the
circle with framing `-1`, surgery diagrams of the 3-sphere, have the invariant `1`. -/
theorem diagramInvariant_circle_one :
    ∀ (K : Type) [Field K] (A : Kˣ) (r : ℕ), 2 ≤ r → IsPrimitiveRoot (A : K) (4 * r) →
      ∀ o : (circles 1).Orientation,
        WRT.diagramInvariant A r (circles 1) o (fun _ => 1) = 1 ∧
          WRT.diagramInvariant A r (circles 1) o (fun _ => -1) = 1 := by
  intro K _ A r hr hA o
  obtain ⟨-, -, hp, hn⟩ := colouredStabilizer_mul K A r hr hA
  constructor
  · rw [diagramInvariant_circles_const K A r 1 o 1 (by omega)]
    simp [hp]
  · rw [diagramInvariant_circles_const K A r 1 o (-1) (by omega)]
    simp [hn]

/-- Value. At a primitive `4r`-th root of unity, `r ≥ 2`, the diagram of `k` circles all with
framing `1`, and the diagram of `k` circles all with framing `-1`, have the invariant `1`: they are
obtained from the empty diagram by `k` stabilizations, and are surgery diagrams of the
3-sphere. -/
theorem diagramInvariant_circles_one :
    ∀ (K : Type) [Field K] (A : Kˣ) (r k : ℕ), 2 ≤ r → IsPrimitiveRoot (A : K) (4 * r) →
      ∀ o : (circles k).Orientation,
        WRT.diagramInvariant A r (circles k) o (fun _ => 1) = 1 ∧
          WRT.diagramInvariant A r (circles k) o (fun _ => -1) = 1 := by
  intro K _ A r k hr hA o
  obtain ⟨-, -, hp, hn⟩ := colouredStabilizer_mul K A r hr hA
  constructor
  · rw [diagramInvariant_circles_const K A r k o 1 (by omega)]
    simp [hp]
  · rw [diagramInvariant_circles_const K A r k o (-1) (by omega)]
    simp [hn]

/-- Property. At a primitive `4r`-th root of unity, `r ≥ 2`, the brackets `I(U₊)` and `I(U₋)` of
the unknots with framing `1` and `-1` are not zero, so that the invariant times
`I(U₊) ^ σ₊ * I(U₋) ^ σ₋` is the coloured bracket of the framed diagram. -/
theorem diagramInvariant_mul_stabilizers :
    ∀ (K : Type) [Field K] (A : Kˣ) (r : ℕ), 2 ≤ r → IsPrimitiveRoot (A : K) (4 * r) →
      ∀ (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
        WRT.colouredStabilizer A (Finset.range (r - 1)) 1 ≠ 0 ∧
          WRT.colouredStabilizer A (Finset.range (r - 1)) (-1) ≠ 0 ∧
          WRT.diagramInvariant A r D o f *
              (WRT.colouredStabilizer A (Finset.range (r - 1)) 1 ^
                  ((WRT.framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).posInertia *
                WRT.colouredStabilizer A (Finset.range (r - 1)) (-1) ^
                  ((WRT.framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).negInertia) =
            WRT.colouredSum A (Finset.range (r - 1)) D o f := by
  intro K _ A r hr hA D o f
  obtain ⟨-, -, hp, hn⟩ := colouredStabilizer_mul K A r hr hA
  refine ⟨hp, hn, ?_⟩
  unfold WRT.diagramInvariant
  rw [if_neg (by omega)]
  exact div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hn))

/-- Value. At a primitive `4r`-th root of unity, `r ≥ 2`, the circle with framing `0`, a surgery
diagram of `S¹ × S²`, has the invariant `-2r / (A² - A⁻²)²`. -/
theorem sq_mul_diagramInvariant_circle_zero :
    ∀ (K : Type) [Field K] (A : Kˣ) (r : ℕ), 2 ≤ r → IsPrimitiveRoot (A : K) (4 * r) →
      ∀ o : (circles 1).Orientation,
        ((A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) ^ 2 *
          WRT.diagramInvariant A r (circles 1) o (fun _ => 0) = -2 * (r : K) := by
  intro K _ A r hr hA o
  obtain ⟨-, hsq, -, -⟩ := colouredStabilizer_mul K A r hr hA
  rw [diagramInvariant_circles_const K A r 1 o 0 (by omega)]
  simpa using hsq

/-- Property. At level `3` and a primitive twelfth root of unity `A`, the bracket of the unknot
with framing `n` coloured by the Kirby colour is `1 + (-A³)^n`. -/
theorem colouredStabilizer_three :
    ∀ (K : Type) [Field K] (A : Kˣ), IsPrimitiveRoot (A : K) 12 → ∀ n : ℤ,
      WRT.colouredStabilizer A (Finset.range (3 - 1)) n = 1 + (((-A ^ 3) ^ n : Kˣ) : K) := by
  intro K _ A hA n
  have h4 := WRT.pow_four_add_one hA
  have hA0 : (A : K) ≠ 0 := A.ne_zero
  have hδ : -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2 = -1 := by
    rw [Units.val_inv_eq_inv_val]
    field_simp
    linear_combination (-1 : K) * h4
  rw [colouredStabilizer_eq_sum]
  have e : (3 - 1 : ℕ) = 2 := rfl
  rw [e, Finset.sum_range_succ, Finset.sum_range_one, hδ, (twistFactor_values K A).1,
    (twistFactor_values K A).2.1]
  simp



/-- Value. At level `3` and a primitive twelfth root of unity `A`, the circle with framing `2`, a
surgery diagram of real projective space, has the invariant `0`; the circles with framing `3` and
`-3`, surgery diagrams of a lens space and of its mirror image, have the invariants `A³` and
`-A³`; and the circle with framing `4` has the invariant `1 + A³`. -/
theorem diagramInvariant_three_circle :
    ∀ (K : Type) [Field K] (A : Kˣ), IsPrimitiveRoot (A : K) 12 → ∀ o : (circles 1).Orientation,
      WRT.diagramInvariant A 3 (circles 1) o (fun _ => 2) = 0 ∧
        WRT.diagramInvariant A 3 (circles 1) o (fun _ => 3) = (A : K) ^ 3 ∧
        WRT.diagramInvariant A 3 (circles 1) o (fun _ => -3) = -(A : K) ^ 3 ∧
        WRT.diagramInvariant A 3 (circles 1) o (fun _ => 4) = 1 + (A : K) ^ 3 := by
  intro K _ A hA o
  have h6 : (A : K) ^ 6 = -1 := WRT.pow_six_eq_neg_one hA
  have hA0 : (A : K) ≠ 0 := A.ne_zero
  have h3 : (A : K) ^ 3 ≠ 1 := hA.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h3' : (A : K) ^ 3 ≠ -1 := by
    intro h
    have h6' : (A : K) ^ 6 = 1 := by rw [show 6 = 3 * 2 by norm_num, pow_mul, h]; norm_num
    exact hA.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num) h6'
  have hp : (1 : K) - (A : K) ^ 3 ≠ 0 := sub_ne_zero.2 (Ne.symm h3)
  have hn : (1 : K) + (A : K) ^ 3 ≠ 0 := by
    intro h
    exact h3' (by linear_combination h)
  have hp' : (1 : K) + -(A : K) ^ 3 ≠ 0 := by rwa [← sub_eq_add_neg]
  have hinv : ((A : K) ^ 3)⁻¹ = -(A : K) ^ 3 :=
    inv_eq_of_mul_eq_one_right (by linear_combination (-1 : K) * h6)
  have e1 : (-(A : K) ^ 3) ^ 3 = (A : K) ^ 3 := by linear_combination (-(A : K) ^ 3) * h6
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [diagramInvariant_circles_const K A 3 1 o 2 (by norm_num)]
    simp only [colouredStabilizer_three K A hA]
    simp
    left
    linear_combination h6
  · rw [diagramInvariant_circles_const K A 3 1 o 3 (by norm_num)]
    simp only [colouredStabilizer_three K A hA]
    simp
    rw [div_eq_iff hp']
    linear_combination (1 - (A : K) ^ 3) * h6
  · rw [diagramInvariant_circles_const K A 3 1 o (-3) (by norm_num)]
    simp only [colouredStabilizer_three K A hA]
    simp
    rw [e1, hinv, neg_neg, div_eq_iff hn]
    linear_combination h6
  · rw [diagramInvariant_circles_const K A 3 1 o 4 (by norm_num)]
    simp only [colouredStabilizer_three K A hA]
    simp
    rw [div_eq_iff hp']
    linear_combination (A : K) ^ 6 * h6

/-- Value. At level `2` every framed diagram has the invariant `1`. -/
theorem diagramInvariant_two :
    ∀ (K : Type) [Field K] (A : Kˣ) (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      WRT.diagramInvariant A 2 D o f = 1 := by
  intro K _ A D o f
  have hc : ∀ k : ℤ, WRT.twistedColor A (Finset.range (2 - 1)) k = 1 := by
    intro k
    have e : (2 - 1 : ℕ) = 1 := rfl
    rw [e]
    simp [WRT.twistedColor, (twistFactor_values K A).1]
  have hs : ∀ k : ℤ, WRT.colouredStabilizer A (Finset.range (2 - 1)) k = 1 := by
    intro k
    unfold WRT.colouredStabilizer
    rw [hc, eval_one]
  have hsum : WRT.colouredSum A (Finset.range (2 - 1)) D o f = 1 := by
    unfold WRT.colouredSum LinkPoly.multiBracketAt
    simp only [hc]
    exact LinkPoly.sum_piFinset_prod_coeff_mul_bracketAt_cable_one A D
  unfold WRT.diagramInvariant
  rw [if_neg (by norm_num), hsum, hs, hs]
  simp

/-- Property. For the blackboard framing, in which the framing of each component is its writhe,
the invariant of a level `r ≠ 1` is the multi-bracket of the diagram with the Kirby colour on
every component, divided by the powers of `I(U₊)` and `I(U₋)` given by the linking matrix of the
diagram. -/
theorem diagramInvariant_blackboard :
    ∀ (K : Type) [Field K] (A : Kˣ) (r : ℕ) (D : PD) (o : D.Orientation), r ≠ 1 →
      WRT.diagramInvariant A r D o (fun c => D.linking o c c) =
        LinkPoly.multiBracketAt A D (fun _ => WRT.kirbyColor A r) /
          (WRT.colouredStabilizer A (Finset.range (r - 1)) 1 ^
              ((D.linkingMatrix o).map (Int.cast : ℤ → ℝ)).posInertia *
            WRT.colouredStabilizer A (Finset.range (r - 1)) (-1) ^
              ((D.linkingMatrix o).map (Int.cast : ℤ → ℝ)).negInertia) := by
  intro K _ A r D o hr
  have hM : WRT.framedLinkingMatrix D o (fun c => D.linking o c c) =
      (D.linkingMatrix o).transpose := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [WRT.framedLinkingMatrix, PD.linkingMatrix]
    · simp [WRT.framedLinkingMatrix, PD.linkingMatrix, hab]
  -- the numbers of positive and of negative roots are those of the transposed matrix
  have hpos : (((D.linkingMatrix o).transpose).map (Int.cast : ℤ → ℝ)).posInertia =
      ((D.linkingMatrix o).map (Int.cast : ℤ → ℝ)).posInertia := by
    unfold Matrix.posInertia
    rw [Matrix.transpose_map, Matrix.charpoly_transpose]
  have hneg : (((D.linkingMatrix o).transpose).map (Int.cast : ℤ → ℝ)).negInertia =
      ((D.linkingMatrix o).map (Int.cast : ℤ → ℝ)).negInertia := by
    unfold Matrix.negInertia
    rw [Matrix.transpose_map, Matrix.charpoly_transpose]
  unfold WRT.diagramInvariant WRT.colouredSum
  rw [if_neg hr, hM, hpos, hneg]
  simp only [sub_self, twistedColor_zero_eq_kirbyColor]

/-- Value. For a diagram with one component, a framed knot, and a level `r ≠ 1`: with positive
framing the invariant is the coloured bracket of the framed knot divided by that of the unknot
with framing `1`; with negative framing it is divided by that of the unknot with framing `-1`;
with framing `0` it is the coloured bracket itself. -/
theorem diagramInvariant_knot :
    ∀ (K : Type) [Field K] (A : Kˣ) (r : ℕ) (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      r ≠ 1 → Fintype.card D.Component = 1 → ∀ c : D.Component,
        (0 < f c → WRT.diagramInvariant A r D o f =
          WRT.colouredSum A (Finset.range (r - 1)) D o f /
            WRT.colouredStabilizer A (Finset.range (r - 1)) 1) ∧
        (f c < 0 → WRT.diagramInvariant A r D o f =
          WRT.colouredSum A (Finset.range (r - 1)) D o f /
            WRT.colouredStabilizer A (Finset.range (r - 1)) (-1)) ∧
        (f c = 0 → WRT.diagramInvariant A r D o f =
          WRT.colouredSum A (Finset.range (r - 1)) D o f) := by
  intro K _ A r D o f hr hcard c
  have hsub : ∀ a b : D.Component, a = b := fun a b =>
    (Fintype.card_le_one_iff.1 hcard.le) a b
  have hM : WRT.framedLinkingMatrix D o f = Matrix.of fun a b => if a = b then f a else 0 := by
    ext a b
    simp [WRT.framedLinkingMatrix, hsub a b]
  have hpos : ∀ P : ℤ → Prop, [DecidablePred P] →
      Fintype.card {a : D.Component // P (f a)} = if P (f c) then 1 else 0 := by
    intro P _
    split_ifs with h
    · rw [Fintype.card_subtype, Finset.filter_true_of_mem fun a _ => hsub c a ▸ h,
        Finset.card_univ, hcard]
    · rw [Fintype.card_subtype, Finset.filter_false_of_mem fun a _ => hsub c a ▸ h,
        Finset.card_empty]
  unfold WRT.diagramInvariant
  rw [if_neg hr, hM, Matrix.posInertia_map_intCast_of_diag, Matrix.negInertia_map_intCast_of_diag,
    hpos (fun x => 0 < x), hpos (fun x => x < 0)]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp [h, not_lt.2 h.le]
  · simp [h, not_lt.2 h.le]
  · simp [h]

/-- Property. For a diagram in which different components have linking number `0` and every
framing is `1` or `-1`, the invariant of a level `r ≠ 1` is the multi-bracket of the diagram in
which each component `c` carries the Kirby colour with `f c` minus its writhe twists, divided by
the bracket of the unknot with framing `f c`: no signature is needed. -/
theorem diagramInvariant_of_linking_eq_zero :
    ∀ (K : Type) [Field K] (A : Kˣ) (r : ℕ) (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      r ≠ 1 → (∀ a b, a ≠ b → D.linking o a b = 0) → (∀ c, f c = 1 ∨ f c = -1) →
        WRT.diagramInvariant A r D o f =
          LinkPoly.multiBracketAt A D fun c =>
            C (WRT.colouredStabilizer A (Finset.range (r - 1)) (f c))⁻¹ *
              WRT.twistedColor A (Finset.range (r - 1)) (f c - D.linking o c c) := by
  intro K _ A r D o f hr hlk hf
  have hM : WRT.framedLinkingMatrix D o f = Matrix.of fun a b => if a = b then f a else 0 := by
    ext a b
    by_cases hab : a = b
    · simp [WRT.framedLinkingMatrix, hab]
    · simp [WRT.framedLinkingMatrix, hab, hlk a b hab]
  have hprod : ∏ c, (WRT.colouredStabilizer A (Finset.range (r - 1)) (f c))⁻¹ =
      (WRT.colouredStabilizer A (Finset.range (r - 1)) 1 ^ Fintype.card {c // 0 < f c} *
        WRT.colouredStabilizer A (Finset.range (r - 1)) (-1) ^
          Fintype.card {c // f c < 0})⁻¹ := by
    have e : ∀ c, (WRT.colouredStabilizer A (Finset.range (r - 1)) (f c))⁻¹ =
        if 0 < f c then (WRT.colouredStabilizer A (Finset.range (r - 1)) 1)⁻¹
        else (WRT.colouredStabilizer A (Finset.range (r - 1)) (-1))⁻¹ := by
      intro c
      rcases hf c with h | h <;> simp [h]
    have hneg : (Finset.univ.filter fun c => ¬ 0 < f c) = Finset.univ.filter fun c => f c < 0 := by
      ext c
      rcases hf c with h | h <;> simp [h]
    simp only [e]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hneg, Fintype.card_subtype,
      Fintype.card_subtype, mul_inv, inv_pow, inv_pow]
  unfold WRT.diagramInvariant WRT.colouredSum
  rw [if_neg hr, hM, Matrix.posInertia_map_intCast_of_diag, Matrix.negInertia_map_intCast_of_diag,
    LinkPoly.multiBracketAt_C_mul, hprod, div_eq_inv_mul]

/-- Non-example. At level `3` the circles with framing `3` and `-3`, surgery diagrams of a lens
space and of its mirror image, have different invariants. -/
theorem diagramInvariant_three_circle_ne :
    ∀ (K : Type) [Field K] (A : Kˣ), IsPrimitiveRoot (A : K) 12 → ∀ o : (circles 1).Orientation,
      WRT.diagramInvariant A 3 (circles 1) o (fun _ => 3) ≠
        WRT.diagramInvariant A 3 (circles 1) o (fun _ => -3) := by
  intro K _ A hA o h
  have h6 : (A : K) ^ 6 = -1 := WRT.pow_six_eq_neg_one hA
  rw [(diagramInvariant_three_circle K A hA o).2.1,
    (diagramInvariant_three_circle K A hA o).2.2.1] at h
  have h12 : (A : K) ^ 12 = 1 := by
    rw [show 12 = 6 * 2 by norm_num, pow_mul, h6]; norm_num
  have h2 : (2 : K) = 0 := by
    have : (2 : K) * (A : K) ^ 3 = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · exact h'
    · exact absurd h' (pow_ne_zero _ A.ne_zero)
  have : (A : K) ^ 6 = 1 := by rw [h6]; linear_combination (-1 : K) * h2
  exact hA.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num) this

/-- The arcs of the diagrams of the unknot with one crossing: one arc joins the darts `0` and `1`
of the crossing, the other the darts `2` and `3`. -/
def curlArcs : Fin 1 × ZMod 4 → Fin 1 × ZMod 4
  | (0, 0) => (0, 1)
  | (0, 1) => (0, 0)
  | (0, 2) => (0, 3)
  | (0, 3) => (0, 2)

/-- Euler's formula for the arcs of the curl, which is drawn in the plane: three faces. -/
instance : Fact (IsPlanarPairing curlArcs) := ⟨by decide⟩

/-- The diagram of the unknot with one crossing, a curl; the strand through the darts `1` and `3`
passes over if `b` is true, and under otherwise. -/
def curl (b : Bool) : PD :=
  ⟨1, curlArcs, by decide, by decide, PD.overOfOdd (fun _ => b), PD.overOfOdd_rot _, 0⟩

/-- Each arc of the curl has exactly one end among the darts `1` and `2`. -/
theorem curlArcs_out : ∀ d : Fin 1 × ZMod 4,
    ((curlArcs d).2 == 1 || (curlArcs d).2 == 2) = !(d.2 == 1 || d.2 == 2) := by
  decide

/-- Each strand through the crossing of the curl has exactly one end among the darts `1` and
`2`. -/
theorem curlOpp_out : ∀ d : Fin 1 × ZMod 4,
    (d.2 + 2 == 1 || d.2 + 2 == 2) = !(d.2 == 1 || d.2 == 2) := by
  decide

/-- The orientation of the curl in which the curve leaves the crossing along the darts `1` and
`2`, and arrives along the darts `0` and `3`. -/
def curlOrientation (b : Bool) : (curl b).Orientation :=
  ⟨fun d => d.2 == 1 || d.2 == 2, curlArcs_out, curlOpp_out, fun i => i.elim0⟩

set_option maxRecDepth 100000 in
/-- The curl has one component. -/
theorem card_component_curl : ∀ b, Fintype.card (curl b).Component = 1 := by
  decide

set_option maxRecDepth 100000 in
/-- The writhe of the curl is `1` if the strand through the darts `1`, `3` passes over, and `-1`
otherwise. -/
theorem linking_curl :
    ∀ b c, (curl b).linking (curlOrientation b) c c = if b then 1 else -1 := by
  decide

set_option maxRecDepth 100000 in
/-- The states of the curls: one state has two circles, the other has one. -/
theorem stateProfile_curl :
    LinkPoly.stateProfile (curl true) = {(0, 2), (1, 1)} ∧
      LinkPoly.stateProfile (curl false) = {(0, 1), (1, 2)} := by
  decide

/-- The Kauffman state sum of the curl: `-A³ δ` if the strand through the darts `1`, `3` passes
over, and `-A⁻³ δ` otherwise. -/
theorem bracketAt_curl :
    ∀ (R : Type) [CommRing R] (A : Rˣ),
      LinkPoly.bracketAt A (curl true) =
          -(A : R) ^ 3 * (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ∧
        LinkPoly.bracketAt A (curl false) =
          -((A⁻¹ : Rˣ) : R) ^ 3 * (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) := by
  intro R _ A
  have h : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  constructor
  · rw [LinkPoly.bracketAt_eq_sum_stateProfile, stateProfile_curl.1]
    simp [curl]
    linear_combination ((A : R) ^ 2 * ((A⁻¹ : Rˣ) : R) + ((A⁻¹ : Rˣ) : R) ^ 3) * h
  · rw [LinkPoly.bracketAt_eq_sum_stateProfile, stateProfile_curl.2]
    simp [curl]
    linear_combination ((A : R) ^ 3 + (A : R) * ((A⁻¹ : Rˣ) : R) ^ 2) * h

/-- Property. At level `3` a curl does not change the invariant of a framed diagram.  The curl has
writhe `1` or `-1`, depending on its crossing; with the framing `n` it has the invariant of the
round circle with the framing `n`. -/
theorem diagramInvariant_three_curl :
    ∀ (K : Type) [Field K] (A : Kˣ) (b : Bool) (n : ℤ) (o : (circles 1).Orientation),
      (∀ c, (curl b).linking (curlOrientation b) c c = if b then 1 else -1) ∧
        WRT.diagramInvariant A 3 (curl b) (curlOrientation b) (fun _ => n) =
          WRT.diagramInvariant A 3 (circles 1) o (fun _ => n) := by
  intro K _ A b n o
  refine ⟨linking_curl b, ?_⟩
  have hcard := card_component_curl b
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hcard
  -- the linking matrix
  have hM : WRT.framedLinkingMatrix (curl b) (curlOrientation b) (fun _ => n) =
      Matrix.of fun a b => if a = b then n else 0 := by
    ext a c
    simp [WRT.framedLinkingMatrix, Subsingleton.elim a c]
  have hpos : Fintype.card {c : (curl b).Component // 0 < n} = if 0 < n then 1 else 0 := by
    split_ifs with h
    · rw [Fintype.card_subtype, Finset.filter_true_of_mem fun _ _ => h, Finset.card_univ, hcard]
    · rw [Fintype.card_subtype, Finset.filter_false_of_mem fun _ _ => h, Finset.card_empty]
  have hneg : Fintype.card {c : (curl b).Component // n < 0} = if n < 0 then 1 else 0 := by
    split_ifs with h
    · rw [Fintype.card_subtype, Finset.filter_true_of_mem fun _ _ => h, Finset.card_univ, hcard]
    · rw [Fintype.card_subtype, Finset.filter_false_of_mem fun _ _ => h, Finset.card_empty]
  -- the coloured bracket
  have hsum : WRT.colouredSum A (Finset.range (3 - 1)) (curl b) (curlOrientation b)
      (fun _ => n) = WRT.colouredStabilizer A (Finset.range (3 - 1)) n := by
    unfold WRT.colouredSum
    simp only [linking_curl]
    unfold WRT.twistedColor
    have e : (3 - 1 : ℕ) = 2 := rfl
    have hA3 : -(A : K) ^ 3 ≠ 0 := neg_ne_zero.2 (pow_ne_zero _ A.ne_zero)
    rw [e, LinkPoly.multiBracketAt_linear_of_unique, colouredStabilizer_eq_sum,
      Finset.sum_range_succ, Finset.sum_range_one, (twistFactor_values K A).1,
      (twistFactor_values K A).2.1, WRT.neg_sq_sub_inv_sq]
    cases b
    · rw [(bracketAt_curl K A).2]
      simp
      rw [zpow_add₀ hA3, zpow_one]
      field_simp
    · rw [(bracketAt_curl K A).1]
      simp
      rw [zpow_sub₀ hA3, zpow_one]
      field_simp
  have := diagramInvariant_circles_const K A 3 1 o n (by norm_num)
  rw [pow_one] at this
  rw [this]
  unfold WRT.diagramInvariant
  rw [if_neg (by norm_num), hsum, hM, Matrix.posInertia_map_intCast_of_diag,
    Matrix.negInertia_map_intCast_of_diag, hpos, hneg]

set_option maxRecDepth 1000000 in
/-- The states of the cable with two parallel strands of the curl whose strand through the darts
`1`, `3` passes over; the cable has four crossings. -/
theorem stateProfile_cable_two_curl_true :
    ((curl true).cable fun _ => 2).numCrossings = 4 ∧
      LinkPoly.stateProfile ((curl true).cable fun _ => 2) =
        {(4, 2), (3, 1), (3, 3), (2, 2), (3, 3), (2, 2), (2, 4), (1, 3), (3, 1), (2, 2), (2, 2),
          (1, 3), (2, 2), (1, 3), (1, 3), (0, 4)} := by
  decide +kernel

set_option maxRecDepth 1000000 in
/-- The states of the cable with two parallel strands of the curl whose strand through the darts
`1`, `3` passes under; the cable has four crossings. -/
theorem stateProfile_cable_two_curl_false :
    ((curl false).cable fun _ => 2).numCrossings = 4 ∧
      LinkPoly.stateProfile ((curl false).cable fun _ => 2) =
        {(4, 4), (3, 3), (3, 3), (2, 2), (3, 3), (2, 2), (2, 2), (1, 1), (3, 3), (2, 4), (2, 2),
          (1, 3), (2, 2), (1, 3), (1, 1), (0, 2)} := by
  decide +kernel

/-- The Kauffman state sum of the cable of the curl with two parallel strands is
`1 + A⁴ + A⁸ + A¹²` if the strand through the darts `1`, `3` passes over, and the same with
`A⁻¹` for `A` otherwise. -/
theorem bracketAt_cable_two_curl :
    ∀ (K : Type) [Field K] (A : Kˣ),
      LinkPoly.bracketAt A ((curl true).cable fun _ => 2) =
          1 + (A : K) ^ 4 + (A : K) ^ 8 + (A : K) ^ 12 ∧
        LinkPoly.bracketAt A ((curl false).cable fun _ => 2) =
          1 + ((A : K) ^ 4)⁻¹ + ((A : K) ^ 8)⁻¹ + ((A : K) ^ 12)⁻¹ := by
  intro K _ A
  obtain ⟨hc1, hp1⟩ := stateProfile_cable_two_curl_true
  obtain ⟨hc2, hp2⟩ := stateProfile_cable_two_curl_false
  have hA : (A : K) ≠ 0 := A.ne_zero
  constructor
  · rw [LinkPoly.bracketAt_eq_sum_stateProfile, hp1, hc1, Units.val_inv_eq_inv_val]
    simp
    field_simp
    ring
  · rw [LinkPoly.bracketAt_eq_sum_stateProfile, hp2, hc2, Units.val_inv_eq_inv_val]
    simp
    field_simp
    ring

/-- Property. At level `4`, where the colours `e_0`, `e_1` and `e_2` occur, a curl does not change
the invariant of a framed diagram: with the framing `n` the curl has the invariant of the round
circle with the framing `n`.  The colour `e_2 = z² - 1` is drawn on the cable of the curl with two
parallel strands, which has four crossings. -/
theorem diagramInvariant_four_curl :
    ∀ (K : Type) [Field K] (A : Kˣ) (b : Bool) (n : ℤ) (o : (circles 1).Orientation),
      WRT.diagramInvariant A 4 (curl b) (curlOrientation b) (fun _ => n) =
        WRT.diagramInvariant A 4 (circles 1) o (fun _ => n) := by
  intro K _ A b n o
  have hcard := card_component_curl b
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hcard
  have hM : WRT.framedLinkingMatrix (curl b) (curlOrientation b) (fun _ => n) =
      Matrix.of fun a b => if a = b then n else 0 := by
    ext a c
    simp [WRT.framedLinkingMatrix, Subsingleton.elim a c]
  have hpos : Fintype.card {c : (curl b).Component // 0 < n} = if 0 < n then 1 else 0 := by
    split_ifs with h
    · rw [Fintype.card_subtype, Finset.filter_true_of_mem fun _ _ => h, Finset.card_univ, hcard]
    · rw [Fintype.card_subtype, Finset.filter_false_of_mem fun _ _ => h, Finset.card_empty]
  have hneg : Fintype.card {c : (curl b).Component // n < 0} = if n < 0 then 1 else 0 := by
    split_ifs with h
    · rw [Fintype.card_subtype, Finset.filter_true_of_mem fun _ _ => h, Finset.card_univ, hcard]
    · rw [Fintype.card_subtype, Finset.filter_false_of_mem fun _ _ => h, Finset.card_empty]
  have hsum : WRT.colouredSum A (Finset.range (4 - 1)) (curl b) (curlOrientation b)
      (fun _ => n) = WRT.colouredStabilizer A (Finset.range (4 - 1)) n := by
    unfold WRT.colouredSum
    simp only [linking_curl]
    unfold WRT.twistedColor
    have e : (4 - 1 : ℕ) = 3 := rfl
    have hA0 : (A : K) ≠ 0 := A.ne_zero
    have hA3 : -(A : K) ^ 3 ≠ 0 := neg_ne_zero.2 (pow_ne_zero _ A.ne_zero)
    have hA8 : (A : K) ^ 8 ≠ 0 := pow_ne_zero _ A.ne_zero
    have hS2 : (Chebyshev.S K 2).eval (-(A : K) ^ 2 - ((A : K) ^ 2)⁻¹) =
        (-(A : K) ^ 2 - ((A : K) ^ 2)⁻¹) ^ 2 - 1 := by
      simp [Chebyshev.S_two]
    rw [e, LinkPoly.multiBracketAt_quadratic_of_unique, colouredStabilizer_eq_sum,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      (twistFactor_values K A).1, (twistFactor_values K A).2.1, (twistFactor_values K A).2.2,
      WRT.neg_sq_sub_inv_sq]
    cases b
    · rw [(bracketAt_curl K A).2, (bracketAt_cable_two_curl K A).2]
      simp
      rw [zpow_add₀ hA3, zpow_add₀ hA8, zpow_one, zpow_one, hS2]
      generalize (-(A : K) ^ 3) ^ n = x
      generalize ((A : K) ^ 8) ^ n = y
      field_simp
      ring
    · rw [(bracketAt_curl K A).1, (bracketAt_cable_two_curl K A).1]
      simp
      rw [zpow_sub₀ hA3, zpow_sub₀ hA8, zpow_one, zpow_one, hS2]
      generalize (-(A : K) ^ 3) ^ n = x
      generalize ((A : K) ^ 8) ^ n = y
      field_simp
      ring
  have := diagramInvariant_circles_const K A 4 1 o n (by norm_num)
  rw [pow_one] at this
  rw [this]
  unfold WRT.diagramInvariant
  rw [if_neg (by norm_num), hsum, hM, Matrix.posInertia_map_intCast_of_diag,
    Matrix.negInertia_map_intCast_of_diag, hpos, hneg]

/-- The arcs of the standard diagram of the Hopf link with two crossings: the dart `i` of the
first crossing is joined to the dart `3 - i` of the second. -/
def hopfArcs : Fin 2 × ZMod 4 → Fin 2 × ZMod 4
  | (0, 0) => (1, 3)
  | (0, 1) => (1, 2)
  | (0, 2) => (1, 1)
  | (0, 3) => (1, 0)
  | (1, 0) => (0, 3)
  | (1, 1) => (0, 2)
  | (1, 2) => (0, 1)
  | (1, 3) => (0, 0)

/-- Euler's formula for the arcs of the Hopf diagram, which is drawn in the plane: four
faces. -/
instance : Fact (IsPlanarPairing hopfArcs) := ⟨by decide⟩

/-- The standard diagram of the Hopf link: two crossings, at both of which the strand through
the darts `1` and `3` passes over. -/
def hopf : PD :=
  ⟨2, hopfArcs, by decide, by decide, PD.overOfOdd (fun _ => true), PD.overOfOdd_rot _, 0⟩

/-- The directions of the darts of the Hopf diagram: both components leave each crossing along
the darts `2` and `3`. -/
def hopfOut : Fin 2 × ZMod 4 → Bool
  | (0, 0) => false
  | (0, 1) => false
  | (0, 2) => true
  | (0, 3) => true
  | (1, 0) => false
  | (1, 1) => false
  | (1, 2) => true
  | (1, 3) => true

/-- Each arc of the Hopf diagram leaves exactly one of its ends. -/
theorem hopfOut_arcs : ∀ d, hopfOut (hopfArcs d) = !hopfOut d := by decide

/-- Each strand of the Hopf diagram leaves a crossing opposite to where it arrives. -/
theorem hopfOut_opp : ∀ d : Fin 2 × ZMod 4, hopfOut (d.1, d.2 + 2) = !hopfOut d := by decide

/-- An orientation of the Hopf diagram. -/
def hopfOrientation : hopf.Orientation :=
  ⟨hopfOut, hopfOut_arcs, hopfOut_opp, fun i => i.elim0⟩

set_option maxRecDepth 100000 in
/-- The Hopf diagram has two components, the one through the dart `0` of the first crossing and
the one through its dart `1`. -/
theorem component_hopf :
    hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) ≠ hopf.componentOf ((0 : Fin 2), (1 : ZMod 4)) ∧
      ∀ c : hopf.Component, c = hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) ∨
        c = hopf.componentOf ((0 : Fin 2), (1 : ZMod 4)) := by
  decide

set_option maxRecDepth 100000 in
/-- In the Hopf diagram the two components have linking number `-1`, and writhe `0`. -/
theorem linking_hopf :
    ∀ a b, hopf.linking hopfOrientation a b = if a = b then 0 else -1 := by
  decide

set_option maxRecDepth 100000 in
/-- The states of the Hopf diagram, and of its two cables with one component removed, which are
circles without crossings. -/
theorem stateProfile_hopf :
    LinkPoly.stateProfile hopf = {(0, 2), (1, 1), (1, 1), (2, 2)} ∧
      (hopf.cable fun c =>
        if c = hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) then 1 else 0).numCrossings = 0 ∧
      LinkPoly.stateProfile (hopf.cable fun c =>
        if c = hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) then 1 else 0) = {(0, 1)} ∧
      (hopf.cable fun c =>
        if c = hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) then 0 else 1).numCrossings = 0 ∧
      LinkPoly.stateProfile (hopf.cable fun c =>
        if c = hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) then 0 else 1) = {(0, 1)} := by
  decide

/-- Value. At level `3` and a primitive twelfth root of unity, the standard diagram of the Hopf
link, whose components have linking number `-1` and writhe `0`, with the framing `n` on one
component and `0` on the other, has the invariant `1` for every integer `n`: it is a surgery
diagram of the 3-sphere. -/
theorem diagramInvariant_three_hopf :
    ∀ (K : Type) [Field K] (A : Kˣ), IsPrimitiveRoot (A : K) 12 → ∀ n : ℤ,
      (∀ a b, hopf.linking hopfOrientation a b = if a = b then 0 else -1) ∧
        WRT.diagramInvariant A 3 hopf hopfOrientation
          (fun c => if c = hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) then n else 0) = 1 := by
  intro K _ A hA n
  refine ⟨linking_hopf, ?_⟩
  obtain ⟨hXY, hall⟩ := component_hopf
  obtain ⟨hP, hc1, hP1, hc2, hP2⟩ := stateProfile_hopf
  have h4 := WRT.pow_four_add_one hA
  have hA0 : (A : K) ≠ 0 := A.ne_zero
  have hδ : -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2 = -1 := by
    rw [Units.val_inv_eq_inv_val]
    field_simp
    linear_combination (-1 : K) * h4
  -- the brackets of the cables
  have b1 : LinkPoly.bracketAt A (hopf.cable fun c =>
      if c = hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) then 1 else 0) = -1 := by
    rw [LinkPoly.bracketAt_eq_sum_stateProfile, hP1, hc1, hδ]
    simp
  have b2 : LinkPoly.bracketAt A (hopf.cable fun c =>
      if c = hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) then 0 else 1) = -1 := by
    rw [LinkPoly.bracketAt_eq_sum_stateProfile, hP2, hc2, hδ]
    simp
  have b3 : LinkPoly.bracketAt A hopf = -1 := by
    rw [LinkPoly.bracketAt_eq_sum_stateProfile, hP, hδ]
    have hn2 : hopf.numCrossings = 2 := rfl
    rw [hn2]
    simp
    field_simp
    linear_combination (1 : K) * h4
  -- the linking matrix
  have hM : ((WRT.framedLinkingMatrix hopf hopfOrientation
      (fun c => if c = hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) then n else 0)).map
        (Int.cast : ℤ → ℝ)).posInertia = 1 ∧
      ((WRT.framedLinkingMatrix hopf hopfOrientation
      (fun c => if c = hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) then n else 0)).map
        (Int.cast : ℤ → ℝ)).negInertia = 1 := by
    refine Matrix.posInertia_negInertia_of_card_two_of_det_neg ?_ ?_ ?_
    · refine Matrix.IsHermitian.ext fun a b => ?_
      by_cases hab : a = b
      · subst hab
        simp
      · simp [WRT.framedLinkingMatrix, linking_hopf, hab, Ne.symm hab]
    · rw [← Finset.card_univ]
      refine Finset.card_eq_two.2 ⟨_, _, hXY, ?_⟩
      ext c
      simpa using hall c
    · rw [Matrix.det_of_two _ hXY hall]
      simp [WRT.framedLinkingMatrix, linking_hopf, hXY, Ne.symm hXY]
  -- the colours
  have hcol : ∀ k : ℤ, WRT.twistedColor A (Finset.range (3 - 1)) k =
      C (1 : K) + C (-(((-A ^ 3) ^ k : Kˣ) : K)) * X := by
    intro k
    have e : (3 - 1 : ℕ) = 2 := rfl
    unfold WRT.twistedColor
    rw [e, Finset.sum_range_succ, Finset.sum_range_one, WRT.neg_sq_sub_inv_sq, hδ,
      (twistFactor_values K A).1, (twistFactor_values K A).2.1]
    simp
  have hsum : WRT.colouredSum A (Finset.range (3 - 1)) hopf hopfOrientation
      (fun c => if c = hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) then n else 0) = 2 := by
    unfold WRT.colouredSum
    simp only [linking_hopf, if_true, sub_zero, hcol]
    rw [LinkPoly.multiBracketAt_linear_of_two A hopf hXY hall (fun _ => 1)
      (fun c => -(((-A ^ 3) ^ (if c = hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) then n else 0) :
        Kˣ) : K)), b1, b2, b3]
    simp [Ne.symm hXY]
    ring
  obtain ⟨hmul, -, hp, hn'⟩ := colouredStabilizer_mul K A 3 (by norm_num) hA
  have h0 : WRT.colouredStabilizer A (Finset.range (3 - 1)) 0 = 2 := by
    rw [colouredStabilizer_three K A hA 0]
    simp
    norm_num
  unfold WRT.diagramInvariant
  rw [if_neg (by norm_num), hsum, hM.1, hM.2, pow_one, pow_one, hmul, h0]
  exact div_self (by rw [← h0, ← hmul]; exact mul_ne_zero hp hn')

/-- Value. At level `3` and a primitive twelfth root of unity, the Hopf diagram with both framings
`2`, a surgery diagram of a lens space with first homology `ℤ/3`, has the invariant `-A³`, which is
also the invariant of the round circle with framing `-3`, another surgery diagram of that lens
space.  Its linking matrix is positive definite. -/
theorem diagramInvariant_three_hopf_two_two :
    ∀ (K : Type) [Field K] (A : Kˣ), IsPrimitiveRoot (A : K) 12 →
      WRT.diagramInvariant A 3 hopf hopfOrientation (fun _ => 2) = -(A : K) ^ 3 ∧
        ∀ o : (circles 1).Orientation,
          WRT.diagramInvariant A 3 hopf hopfOrientation (fun _ => 2) =
            WRT.diagramInvariant A 3 (circles 1) o (fun _ => -3) := by
  intro K _ A hA
  obtain ⟨hXY, hall⟩ := component_hopf
  obtain ⟨hP, hc1, hP1, hc2, hP2⟩ := stateProfile_hopf
  have h4 := WRT.pow_four_add_one hA
  have h6 : (A : K) ^ 6 = -1 := WRT.pow_six_eq_neg_one hA
  have hA0 : (A : K) ≠ 0 := A.ne_zero
  have hδ : -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2 = -1 := by
    rw [Units.val_inv_eq_inv_val]
    field_simp
    linear_combination (-1 : K) * h4
  have b1 : LinkPoly.bracketAt A (hopf.cable fun c =>
      if c = hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) then 1 else 0) = -1 := by
    rw [LinkPoly.bracketAt_eq_sum_stateProfile, hP1, hc1, hδ]
    simp
  have b2 : LinkPoly.bracketAt A (hopf.cable fun c =>
      if c = hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)) then 0 else 1) = -1 := by
    rw [LinkPoly.bracketAt_eq_sum_stateProfile, hP2, hc2, hδ]
    simp
  have b3 : LinkPoly.bracketAt A hopf = -1 := by
    rw [LinkPoly.bracketAt_eq_sum_stateProfile, hP, hδ]
    have hn2 : hopf.numCrossings = 2 := rfl
    rw [hn2]
    simp
    field_simp
    linear_combination (1 : K) * h4
  have hcol : ∀ k : ℤ, WRT.twistedColor A (Finset.range (3 - 1)) k =
      C (1 : K) + C (-(((-A ^ 3) ^ k : Kˣ) : K)) * X := by
    intro k
    have e : (3 - 1 : ℕ) = 2 := rfl
    unfold WRT.twistedColor
    rw [e, Finset.sum_range_succ, Finset.sum_range_one, WRT.neg_sq_sub_inv_sq, hδ,
      (twistFactor_values K A).1, (twistFactor_values K A).2.1]
    simp
  have hsum : WRT.colouredSum A (Finset.range (3 - 1)) hopf hopfOrientation (fun _ => 2) = -2 := by
    unfold WRT.colouredSum
    simp only [linking_hopf, if_true, sub_zero, hcol]
    rw [LinkPoly.multiBracketAt_linear_of_two A hopf hXY hall (fun _ => 1)
      (fun _ => -(((-A ^ 3) ^ (2 : ℤ) : Kˣ) : K)), b1, b2, b3]
    simp
    linear_combination ((3 : K) - (A : K) ^ 6) * h6
  -- the linking matrix is positive definite
  set B := (WRT.framedLinkingMatrix hopf hopfOrientation (fun _ => 2)).map (Int.cast : ℤ → ℝ)
    with hB
  have happ : ∀ a b, B a b = if a = b then 2 else -1 := by
    intro a b
    by_cases hab : a = b
    · simp [hB, WRT.framedLinkingMatrix, hab]
    · simp [hB, WRT.framedLinkingMatrix, linking_hopf, hab]
  have hherm : B.IsHermitian := Matrix.IsHermitian.ext fun a b => by
    simp only [happ, star_trivial, eq_comm (a := a) (b := b)]
  have hu : (Finset.univ : Finset hopf.Component) =
      {hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)),
        hopf.componentOf ((0 : Fin 2), (1 : ZMod 4))} := by
    ext c
    simpa using hall c
  have hcard : Fintype.card hopf.Component = 2 := by
    rw [← Finset.card_univ, hu, Finset.card_pair hXY]
  have hpos : B.posInertia = 2 ∧ B.negInertia = 0 := by
    have hle := Matrix.posInertia_add_negInertia_le B
    have hge := hherm.finrank_le_posInertia ⊤ fun v _ hv => by
      have hq : v ⬝ᵥ B.mulVec v =
          2 * v (hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) ^ 2 -
            2 * v (hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) *
              v (hopf.componentOf ((0 : Fin 2), (1 : ZMod 4))) +
            2 * v (hopf.componentOf ((0 : Fin 2), (1 : ZMod 4))) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, hu, Finset.sum_pair hXY, happ, hXY, Ne.symm hXY,
          if_true, if_false]
        ring
      rw [hq]
      rcases eq_or_ne (v (hopf.componentOf ((0 : Fin 2), (0 : ZMod 4)))) 0 with h0 | h0
      · have h1 : v (hopf.componentOf ((0 : Fin 2), (1 : ZMod 4))) ≠ 0 := fun h1 => hv <| funext
          fun c => by rcases hall c with rfl | rfl <;> assumption
        rw [h0]
        nlinarith [mul_self_pos.2 h1]
      · nlinarith [mul_self_pos.2 h0,
          sq_nonneg (v (hopf.componentOf ((0 : Fin 2), (0 : ZMod 4))) -
            2 * v (hopf.componentOf ((0 : Fin 2), (1 : ZMod 4))))]
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, hcard] at hge
    omega
  obtain ⟨-, -, hp, -⟩ := colouredStabilizer_mul K A 3 (by norm_num) hA
  have hval : WRT.diagramInvariant A 3 hopf hopfOrientation (fun _ => 2) = -(A : K) ^ 3 := by
    unfold WRT.diagramInvariant
    rw [if_neg (by norm_num), hsum, ← hB, hpos.1, hpos.2, pow_zero, mul_one,
      div_eq_iff (pow_ne_zero _ hp), colouredStabilizer_three K A hA 1]
    simp
    linear_combination (2 - (A : K) ^ 3) * h6
  exact ⟨hval, fun o => by rw [hval, (diagramInvariant_three_circle K A hA o).2.2.1]⟩

/-- The directions of the darts of the Hopf diagram with the component through the dart `0` of
the first crossing reversed. -/
def hopfOutRev : Fin 2 × ZMod 4 → Bool
  | (0, 0) => true
  | (0, 1) => false
  | (0, 2) => false
  | (0, 3) => true
  | (1, 0) => false
  | (1, 1) => true
  | (1, 2) => true
  | (1, 3) => false

/-- The orientation of the Hopf diagram with one component reversed. -/
def hopfOrientationRev : hopf.Orientation :=
  ⟨hopfOutRev, by decide, by decide, fun i => i.elim0⟩

set_option maxRecDepth 100000 in
/-- Value. With one component of the Hopf diagram reversed, the two components have linking
number `1` instead of `-1`, and each still has writhe `0`. -/
theorem linking_hopf_reversed :
    ∀ a b, hopf.linking hopfOrientationRev a b = if a = b then 0 else 1 := by
  decide

/-- Property. The number does not depend on the orientation of the diagram, which the framed
links of the source do not have.  Two orientations differ by reversing components; this keeps the
writhe of every component, hence the coloured bracket, and it multiplies the linking number of
two components by a sign for each of them, which conjugates the linking matrix by a diagonal
matrix of signs and keeps its eigenvalues. -/
theorem diagramInvariant_orientation :
    ∀ (K : Type) [Field K] (A : Kˣ) (r : ℕ) (D : PD) (o o' : D.Orientation)
      (f : D.Component → ℤ),
      (∀ c, D.linking o' c c = D.linking o c c) ∧
        WRT.colouredSum A (Finset.range (r - 1)) D o' f =
          WRT.colouredSum A (Finset.range (r - 1)) D o f ∧
        ((WRT.framedLinkingMatrix D o' f).map (Int.cast : ℤ → ℝ)).charpoly =
          ((WRT.framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).charpoly ∧
        WRT.diagramInvariant A r D o' f = WRT.diagramInvariant A r D o f := by
  intro K _ A r D o o' f
  exact ⟨D.linking_self_eq o o', (WRT.colouredSum_orientation A _ D o o' f).symm,
    WRT.charpoly_framedLinkingMatrix_orientation D o o' f,
    (WRT.diagramInvariant_orientation A r D o o' f).symm⟩

/-- Value. On the Hopf diagram the two orientations with linking number `-1` and `1` of the two
components give the same number, at every level, unit `A` and framing. -/
theorem diagramInvariant_hopf_reversed :
    ∀ (K : Type) [Field K] (A : Kˣ) (r : ℕ) (f : hopf.Component → ℤ),
      WRT.diagramInvariant A r hopf hopfOrientationRev f =
        WRT.diagramInvariant A r hopf hopfOrientation f := by
  intro K _ A r f
  exact (diagramInvariant_orientation K A r hopf hopfOrientation hopfOrientationRev f).2.2.2

end Field

end WRT.BracketSanity
