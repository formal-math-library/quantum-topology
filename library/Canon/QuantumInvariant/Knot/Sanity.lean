/-
Tests for the quantum invariant of a knot.
-/
import Canon.QuantumInvariant.Knot
import Canon.QuantumInvariant.WeightForm.Sanity
import Canon.QuantumInvariant.LinkValue.Sanity
import Canon.RootSystem.ReducedWord.Sanity
import Canon.Lemmas.QuantumInvariant.UnknotValue
import Canon.Lemmas.QuantumInvariant.Sl2Braiding
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.Lemmas.QuantumInvariant.HighestWeightLattice
import Canon.Lemmas.QuantumInvariant.HighestWeightDominant
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.LaurentSubalgebra
import Canon.Lemmas.QuantumInvariant.KnotValueUnique
import Canon.Lemmas.QuantumInvariant.RightTrefoilValue
import Canon.ColoredJones.KnotFunction.Sanity

/-!
# Tests for `Canon.QuantumInvariant.Knot`

The integer `D c` of `QuantumInvariant.IsKnotValue.scaledCasimir` is computed for `sl_2` and
`sl_3`: for the standard representations the quadratic Casimir numbers are `3 / 2` and `8 / 3`,
the values `(N ^ 2 - 1) / N` of the source.  The deframing `QuantumInvariant.IsKnotValue.deframe`
is computed on the numbers of the source: for `sl_2` and its standard representation it divides
by `q ^ (3 / 4)` for each positive kink, and it sends the framed invariant
`q ^ (-7 / 4) + q ^ (-3 / 4) + q ^ (1 / 4) - q ^ (9 / 4)` of the left trefoil, of writhe `-3`, to
`q ^ (1 / 2) + q ^ (3 / 2) + q ^ (5 / 2) - q ^ (9 / 2)`.

The values of the quantum invariant of a knot are the values of its presentations with the
framing `0`, and more generally the deframed values of its framed presentations; they depend on
the knot up to isotopy only.  The round unknot has the value
`v + v⁻¹ = q ^ (1 / 2) + q ^ (-1 / 2)` for `sl_2` and its standard representation, as in the
source, also through its presentations with one kink of either sign, and the value `1` for the
trivial module of every Cartan datum with a longest word.  The left trefoil has the value of the
source, the value of the unknot times `q + q ^ 3 - q ^ 4`.  For the affine datum `A₁⁽¹⁾`, whose
Weyl group is infinite, no knot has a value.

Over the field `ℚ(X)`, with `s = X`, every value is a Laurent polynomial in `X` with integer
coefficients; and for `sl_2` and its standard representation every knot of `ℝ³` has such a
value, since every knot is isotopic to a closed braid.

The quantum invariant is well defined: a knot has at most one value, whatever the closed braid,
the module and the reduced word of the longest element it is computed from
(`QuantumInvariant.IsKnotValue.Sanity.eq_of_isKnotValue`); isotopic knots have the same value;
as soon as one knot has a value every knot has exactly one; and for `sl_2` and its standard
representation there is exactly one function from knots to Laurent polynomials with integer
coefficients that gives the values.  So the values of the source are the only ones: a scalar is
a value of the unknot if and only if it is `v + v⁻¹`, and of the left trefoil if and only if it
is `(v + v⁻¹) (q + q ^ 3 - q ^ 4)`.  Over `ℚ` at `s = 2` the framed value `34` of the unknot with
one kink is not a value of the unknot, nor is the value `-261052` of the left trefoil; and the
left trefoil is not isotopic to the unknot, because the two values differ.

The right trefoil, the mirror image of the left trefoil, has the value of the left trefoil with
`q` replaced by `q⁻¹`, and no other; so the left trefoil is not isotopic to its mirror image.
On the unknot and the two trefoils the quantum invariant is the value at `t = s` of the coloured
Jones function `ColoredJones.IsJonesFunction` of the knot at the colour `2`: the substitution
`q = t⁻¹` of the source, which gives the Jones polynomial.
-/

namespace QuantumInvariant

namespace IsKnotValue

namespace Sanity

open QuantumGroup QuantumGroup.CartanDatum

open scoped Manifold

/-- For `sl_2` and the module of highest weight `n` the quadratic Casimir number is
`c = n (n + 2) / 2`: the integer `D c` is `n (n + 2)`, with `D = 2`. -/
theorem scaledCasimir_typeA_one (n : ℤ) :
    IsKnotValue.scaledCasimir (typeA 1) (fun _ => n) = n * (n + 2) := by
  unfold IsKnotValue.scaledCasimir
  rw [WeightFormSanity.scaledWeightForm_typeA1]
  simp [CartanDatum.rho]

/-- For `sl_2` and its standard representation of dimension two the quadratic Casimir number is
`c = 3 / 2`: the integer `D c` is `3`, with `D = 2`. -/
theorem scaledCasimir_typeA_one_standard :
    IsKnotValue.scaledCasimir (typeA 1) (fun _ => 1) = 3 := by
  rw [scaledCasimir_typeA_one]
  norm_num

/-- For `sl_3` and its standard representation of dimension three, of highest weight the first
fundamental weight, the quadratic Casimir number is `c = 8 / 3`: the integer `D c` is `8`, with
`D = 3`. -/
theorem scaledCasimir_typeA_two_standard :
    IsKnotValue.scaledCasimir (typeA 2) ![1, 0] = 8 := by
  unfold IsKnotValue.scaledCasimir
  rw [WeightFormSanity.scaledWeightForm_typeA2]
  simp [CartanDatum.rho]

/-- For `sl_3` and its adjoint representation, of highest weight the sum of the two fundamental
weights, the quadratic Casimir number is `c = 6`: the integer `D c` is `18`, with `D = 3`. -/
theorem scaledCasimir_typeA_two_adjoint :
    IsKnotValue.scaledCasimir (typeA 2) ![1, 1] = 18 := by
  unfold IsKnotValue.scaledCasimir
  rw [WeightFormSanity.scaledWeightForm_typeA2]
  simp [CartanDatum.rho]

/-- The quadratic Casimir number of the trivial module, of highest weight `0`, is `0`. -/
theorem scaledCasimir_zero {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) :
    IsKnotValue.scaledCasimir C 0 = 0 := by
  simp [IsKnotValue.scaledCasimir, CartanDatum.scaledWeightForm]

/-- A value computed on a diagram of writhe `0` is not changed by the deframing. -/
theorem deframe_zero {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (C : CartanDatum I) (s : Kˣ) (wt : I → ℤ) (y : K) : IsKnotValue.deframe C s wt 0 y = y := by
  simp [IsKnotValue.deframe]

/-- Deframing is additive in the writhe: dividing out `w + w'` kinks is dividing out `w'` kinks
and then `w` kinks. -/
theorem deframe_add {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (C : CartanDatum I) (s : Kˣ) (wt : I → ℤ) (w w' : ℤ) (y : K) :
    IsKnotValue.deframe C s wt (w + w') y =
      IsKnotValue.deframe C s wt w (IsKnotValue.deframe C s wt w' y) := by
  simp only [IsKnotValue.deframe]
  rw [← mul_assoc, ← Units.val_mul, ← zpow_add]
  congr 3
  ring

/-- For `sl_2` and its standard representation the deframing multiplies by `s ^ (-3 w)`, that is
by `q ^ (-3 w / 4) = q ^ (-c w / 2)` with `c = 3 / 2`. -/
theorem deframe_typeA_one_standard {K : Type*} [Field K] (s : Kˣ) (w : ℤ) (y : K) :
    IsKnotValue.deframe (typeA 1) s (fun _ => 1) w y = ((s ^ (-(3 * w)) : Kˣ) : K) * y := by
  rw [IsKnotValue.deframe, scaledCasimir_typeA_one_standard, mul_comm w]

/-- Over the rational numbers with `s = 2`, for `sl_2` and its standard representation: one
positive kink multiplies the framed invariant by `s ^ 3 = 8`, and the deframing of `8` on a
diagram of writhe `1` is `1`. -/
theorem deframe_two_one_eight :
    IsKnotValue.deframe (typeA 1) (Units.mk0 (2 : ℚ) two_ne_zero) (fun _ => 1) 1 8 = 1 := by
  rw [deframe_typeA_one_standard]
  norm_num [zpow_neg]

/-- For `sl_2` and its standard representation the deframing of `s ^ 3 (v + v⁻¹)`, the framed
invariant of the unknot with one positive kink, is `v + v⁻¹`, the invariant of the unknot; here
`v = s ^ 2`. -/
theorem deframe_pos_kink {K : Type*} [Field K] (s : Kˣ) :
    IsKnotValue.deframe (typeA 1) s (fun _ => 1) 1
        (((s ^ (3 : ℤ) : Kˣ) : K) * (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K))) =
      ((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K) := by
  rw [deframe_typeA_one_standard, ← mul_assoc, ← Units.val_mul, ← zpow_add]
  norm_num

/-- For `sl_2` and its standard representation the deframing of `s ^ (-3) (v + v⁻¹)`, the framed
invariant of the unknot with one negative kink, is `v + v⁻¹`. -/
theorem deframe_neg_kink {K : Type*} [Field K] (s : Kˣ) :
    IsKnotValue.deframe (typeA 1) s (fun _ => 1) (-1)
        (((s ^ (-3 : ℤ) : Kˣ) : K) * (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K))) =
      ((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K) := by
  rw [deframe_typeA_one_standard, ← mul_assoc, ← Units.val_mul, ← zpow_add]
  norm_num

/-- The deframing of the source's example.  For `sl_2` and its standard representation the
framed invariant of the left trefoil, on a diagram of writhe `-3`, is
`q ^ (-7 / 4) + q ^ (-3 / 4) + q ^ (1 / 4) - q ^ (9 / 4)`, and its deframing is
`q ^ (1 / 2) + q ^ (3 / 2) + q ^ (5 / 2) - q ^ (9 / 2)`; here `q = s ^ 4`. -/
theorem deframe_leftTrefoil {K : Type*} [Field K] (s : Kˣ) :
    IsKnotValue.deframe (typeA 1) s (fun _ => 1) (-3)
        (((s ^ (-7 : ℤ) : Kˣ) : K) + ((s ^ (-3 : ℤ) : Kˣ) : K) + (s : K) -
          ((s ^ (9 : ℤ) : Kˣ) : K)) =
      (s : K) ^ 2 + (s : K) ^ 6 + (s : K) ^ 10 - (s : K) ^ 18 := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  rw [deframe_typeA_one_standard]
  norm_num [zpow_neg]
  field_simp

/-- A value of the quantum invariant of a framed knot with the framing `0` is a value of the
quantum invariant of every knot of `ℝ³` whose image in the 3-sphere is isotopic to it: for the
framing `0` nothing is divided out. -/
theorem of_isLinkValue_of_framing_eq_zero {I : Type*} [Fintype I] [DecidableEq I] {K : Type*}
    [Field K] (C : CartanDatum I) (s : Kˣ) (wt : I → ℤ)
    (κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : L.toLink.IsotopicB κ.toSphere) (h0 : L.framing 0 = 0) {x : K}
    (hx : IsLinkValue C s L (fun _ => wt) x) : IsKnotValue C s wt κ x :=
  ⟨L, x, hL, hx, by rw [h0, deframe_zero]⟩

/-- For `sl_2` and its standard representation, a value `y` of the quantum invariant of a framed
knot with the framing `w` gives the value `s ^ (-3 w) y`, that is `q ^ (-3 w / 4) y`, of the
quantum invariant of the knot. -/
theorem of_isLinkValue_typeA_one_standard {K : Type*} [Field K] (s : Kˣ)
    (κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hL : L.toLink.IsotopicB κ.toSphere) {y : K}
    (hy : IsLinkValue (typeA 1) s L (fun _ _ => 1) y) :
    IsKnotValue (typeA 1) s (fun _ => 1) κ (((s ^ (-(3 * L.framing 0)) : Kˣ) : K) * y) :=
  ⟨L, y, hL, hy, (deframe_typeA_one_standard s _ y).symm⟩

/-- The values of the quantum invariant of a knot depend on the knot up to isotopy only. -/
theorem of_isotopic {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (C : CartanDatum I) (s : Kˣ) (wt : I → ℤ)
    {κ κ' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : κ.IsotopicB κ') {x : K}
    (hx : IsKnotValue C s wt κ x) : IsKnotValue C s wt κ' x := by
  obtain ⟨L, y, hL, hy, rfl⟩ := hx
  exact ⟨L, y, hL.trans (Knot.Link.IsotopicB.toSphere h), hy, rfl⟩

/-- A knot with a value of the quantum invariant has a framed presentation in the 3-sphere with
a value of the quantum invariant of framed links. -/
theorem exists_isLinkValue {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (C : CartanDatum I) (s : Kˣ) (wt : I → ℤ)
    {κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {x : K}
    (hx : IsKnotValue C s wt κ x) :
    ∃ (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (y : K),
      L.toLink.IsotopicB κ.toSphere ∧ IsLinkValue C s L (fun _ => wt) y := by
  obtain ⟨L, y, hL, hy, -⟩ := hx
  exact ⟨L, y, hL, hy⟩

/-- A unit none of whose positive powers is `1` is not a root of unity: it is not of finite
order. -/
theorem not_isOfFinOrder_of_pow_ne_one {K : Type*} [Field K] (s : Kˣ)
    (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) : ¬ IsOfFinOrder s := fun h => by
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact hs n hn.ne' h1

/-- The quantum invariant of the unknot for `sl_2` and its standard representation.  The Cartan
datum `typeA 1` has the Cartan matrix `(2)` and the symmetrizer `1`, and the unknot is the round
circle; for a unit `s` that is not a root of unity the quantum invariant of the unknot, for the
module of highest weight `1`, has the value `v + v⁻¹` with `v = s ^ 2`: with `q = v ^ 2` this is
`q ^ (1 / 2) + q ^ (-1 / 2)`. -/
theorem isKnotValue_unknot_typeA_one_standard {K : Type*} [Field K] (s : Kˣ)
    (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) :
    (typeA 1).cartan = !![2] ∧ (∀ i, (typeA 1).d i = 1) ∧
      (∀ t, Knot.unknot 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧
      IsKnotValue (typeA 1) s (fun _ => 1) Knot.unknot
        (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) := by
  refine ⟨by decide, fun _ => rfl, fun t => rfl, ?_⟩
  have hs4 : (s : K) ^ 4 ≠ 1 := fun h => hs 4 (by norm_num) (Units.ext (by simpa using h))
  obtain ⟨σ, -, -, hK, hσ⟩ := exists_isHighestWeightSum_sl2 s hs4
  refine ⟨⟨Knot.unknot.toSphere, fun _ => 0⟩, _, Knot.Link.IsotopicB.refl _,
    ⟨not_isOfFinOrder_of_pow_ne_one s hs, 1, [], fun _ => ReshetikhinTuraev.Component.mk [] 0,
      Braid.isFramedClosure_nil_unknot, 2, σ, fun _ _ => 1, hσ, fun c => ⟨0, rfl⟩, [0],
      ReducedWordSanity.typeA1_isLongestWord, rfl⟩, ?_⟩
  rw [deframe_zero, braidValue_nil_one, hK]
  simp [twoRho_typeA_one, Fin.sum_univ_two, add_comm]

/-- The quantum invariant of the unknot for the trivial module, of highest weight `0`, of a
Cartan datum with a longest word has the value `1`, for a unit `s` that is not a root of
unity. -/
theorem isKnotValue_unknot_zero {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (C : CartanDatum I) (s : Kˣ) (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1)
    (hC : ∃ w₀ : List I, C.IsLongestWord w₀) :
    IsKnotValue C s 0 Knot.unknot 1 := by
  obtain ⟨w₀, hw₀⟩ := hC
  obtain ⟨ρ, -, -, hK, hρ⟩ := exists_isHighestWeightSum_trivial C s
  refine ⟨⟨Knot.unknot.toSphere, fun _ => 0⟩, _, Knot.Link.IsotopicB.refl _,
    ⟨not_isOfFinOrder_of_pow_ne_one s hs, 1, [], fun _ => ReshetikhinTuraev.Component.mk [] 0,
      Braid.isFramedClosure_nil_unknot, 1, ρ, fun _ => 0, hρ, fun c => ⟨0, rfl⟩, w₀, hw₀, rfl⟩,
    ?_⟩
  rw [deframe_zero, braidValue_nil_one, hK]
  simp

/-- The round unknot has presentations with one kink of either sign, of framing `1` or `-1`,
whose values of the quantum invariant of framed links for `sl_2` and its standard representation
are `s ^ 3 (v + v⁻¹)` and `s ^ (-3) (v + v⁻¹)`; the deframing turns both into `v + v⁻¹`, the
value of the presentation without kinks.  Here `s` is not a root of unity and `v = s ^ 2`. -/
theorem exists_isLinkValue_unknot_kink {K : Type*} [Field K] (s : Kˣ)
    (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) (b : Bool) :
    ∃ (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (y : K),
      L.toLink.IsotopicB Knot.unknot.toSphere ∧ L.framing 0 = (if b then 1 else -1) ∧
        IsLinkValue (typeA 1) s L (fun _ _ => 1) y ∧
          y = ((s ^ (if b then 3 else -3 : ℤ) : Kˣ) : K) *
            (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) ∧
            IsKnotValue.deframe (typeA 1) s (fun _ => 1) (L.framing 0) y =
              ((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K) := by
  have hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1 := fun n hn => by
    rw [index_typeA_one, ← zpow_natCast, ← zpow_mul]
    exact_mod_cast hs (2 * n) (by omega)
  have hs4 : (s : K) ^ 4 ≠ 1 := fun h => hs 4 (by norm_num) (Units.ext (by simpa using h))
  obtain ⟨σ, hE, hF, hK, hσ⟩ := exists_isHighestWeightSum_sl2 s hs4
  cases b
  · refine ⟨⟨Knot.unknot.toSphere, fun _ => -1⟩, _, Knot.Link.IsotopicB.refl _, rfl,
      ⟨not_isOfFinOrder_of_pow_ne_one s hs, 2, [(0, false)],
        fun _ => ReshetikhinTuraev.Component.mk _ 0,
        Braid.isFramedClosure_singleton_unknot false, 2, σ, fun _ _ => 1, hσ, fun c => ⟨0, rfl⟩,
        [0], ReducedWordSanity.typeA1_isLongestWord, rfl⟩, ?_, ?_⟩
    · exact braidValue_typeA_one_neg_kink hE hF hK hq _ (if_pos ⟨0, rfl, rfl⟩)
    · rw [braidValue_typeA_one_neg_kink hE hF hK hq _ (if_pos ⟨0, rfl, rfl⟩)]
      exact deframe_neg_kink s
  · refine ⟨⟨Knot.unknot.toSphere, fun _ => 1⟩, _, Knot.Link.IsotopicB.refl _, rfl,
      ⟨not_isOfFinOrder_of_pow_ne_one s hs, 2, [(0, true)],
        fun _ => ReshetikhinTuraev.Component.mk _ 0,
        Braid.isFramedClosure_singleton_unknot true, 2, σ, fun _ _ => 1, hσ, fun c => ⟨0, rfl⟩,
        [0], ReducedWordSanity.typeA1_isLongestWord, rfl⟩, ?_, ?_⟩
    · exact braidValue_typeA_one_pos_kink hE hF hK hq _ (if_pos ⟨0, rfl, rfl⟩)
    · rw [braidValue_typeA_one_pos_kink hE hF hK hq _ (if_pos ⟨0, rfl, rfl⟩)]
      exact deframe_pos_kink s

/-- The quantum invariant of the left trefoil for `sl_2` and its standard representation, the
example of the source.  The left trefoil is the curve
`t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)`; for a unit `s` that is not a root of
unity its quantum invariant, for the module of highest weight `1`, has the value
`(v + v⁻¹) (q + q ^ 3 - q ^ 4)` with `v = s ^ 2` and `q = s ^ 4`: the value `v + v⁻¹` of the
unknot times `q + q ^ 3 - q ^ 4`, which is the Jones polynomial `t⁻¹ + t⁻³ - t⁻⁴` of the left
trefoil at `t = q⁻¹`.  It is the deframing of the framed value
`q ^ (-7 / 4) + q ^ (-3 / 4) + q ^ (1 / 4) - q ^ (9 / 4)` of a diagram of writhe `-3`. -/
theorem isKnotValue_leftTrefoil {K : Type*} [Field K] (s : Kˣ)
    (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) :
    (∀ t, Knot.leftTrefoil 0 t = !₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t),
      (2 + Real.cos (3 * t)) * Real.sin (2 * t), Real.sin (3 * t)]) ∧
      IsKnotValue (typeA 1) s (fun _ => 1) Knot.leftTrefoil
        ((((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) *
          ((s : K) ^ 4 + ((s : K) ^ 4) ^ 3 - ((s : K) ^ 4) ^ 4)) := by
  refine ⟨fun t => rfl, ?_⟩
  have hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1 := fun n hn => by
    rw [index_typeA_one, ← zpow_natCast, ← zpow_mul]
    exact_mod_cast hs (2 * n) (by omega)
  have hs4 : (s : K) ^ 4 ≠ 1 := fun h => hs 4 (by norm_num) (Units.ext (by simpa using h))
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  obtain ⟨σ, hE, hF, hK, hσ⟩ := exists_isHighestWeightSum_sl2 s hs4
  refine ⟨⟨Knot.leftTrefoil.toSphere, fun _ => -3⟩, _, Knot.Link.IsotopicB.refl _,
    ⟨not_isOfFinOrder_of_pow_ne_one s hs, 2, [(0, false), (0, false), (0, false)],
      fun _ => ReshetikhinTuraev.Component.mk _ 0,
      Braid.isFramedClosure_leftTrefoil, 2, σ, fun _ _ => 1, hσ, fun c => ⟨0, rfl⟩, [0],
      ReducedWordSanity.typeA1_isLongestWord, rfl⟩, ?_⟩
  rw [braidValue_typeA_one_neg_cube hE hF hK hq _ (if_pos ⟨0, rfl, rfl⟩), deframe_leftTrefoil]
  norm_num [zpow_neg]
  field_simp
  ring

/-- The values of the quantum invariant of a knot are Laurent polynomials.  For every Cartan
datum and every weight, every value of the quantum invariant of a knot of `ℝ³`, computed over the
field `ℚ(X)` of rational functions with `s = X`, is the value at `X` of a Laurent polynomial
with integer coefficients: the state sum of a closed braid lies in the ring generated by `X` and
`X⁻¹`, which is integrally closed, and the deframing multiplies by a power of `X`. -/
theorem exists_laurentPolynomial_of_isKnotValue {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (wt : I → ℤ)
    (κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (x : RatFunc ℚ)
    (hx : IsKnotValue C (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) wt κ x) :
    ∃ p : LaurentPolynomial ℤ, x = LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) p := by
  obtain ⟨L, y, -, ⟨-, n, w, e, -, N, ρ, col, ⟨hblock, hsum⟩, -, w₀, hw₀, rfl⟩, rfl⟩ := hx
  have hfin : C.IsFiniteType := hw₀.isFiniteType
  have hint : IsIntegrallyClosed ↥(Subring.closure
      ((fun n : ℤ => (RatFunc.X : RatFunc ℚ) ^ n) '' Set.univ)) := by
    have hX : @Transcendental ℤ (RatFunc ℚ) _ _ (Ring.toIntAlgebra (RatFunc ℚ)) RatFunc.X := by
      convert transcendental_int_ratFunc_X
      exact Subsingleton.elim _ _
    exact isIntegrallyClosed_closure_zpow (RatFunc.X : RatFunc ℚ) hX Set.univ fun _ _ => trivial
  have hq : ∀ n : ℕ, n ≠ 0 →
      ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.index) ^ n ≠ 1 := by
    intro n hn h1
    rw [← zpow_natCast, ← zpow_mul] at h1
    rcases mul_eq_zero.1 (ratFuncX_zpow_eq_one _ h1) with h | h
    · exact C.index_ne_zero hfin h
    · exact hn (by exact_mod_cast h)
  have hA : ∀ μ ν : I → ℤ,
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.scaledWeightForm μ ν :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈
      (algebraMap ↥(Subring.closure ((fun n : ℤ => (RatFunc.X : RatFunc ℚ) ^ n) '' Set.univ))
        (RatFunc ℚ)).range := by
    intro μ ν
    refine ⟨⟨_, Subring.subset_closure ⟨C.scaledWeightForm μ ν, trivial, rfl⟩⟩, ?_⟩
    rw [Units.val_zpow_eq_zpow_val]
    rfl
  obtain ⟨a, ha⟩ := braidValue_mem_range Subtype.val_injective hfin hq hA hblock
    (fun a => (hsum a).1) (fun a => (hsum a).2) hw₀ w
    (fun k μ => if ∃ c, e c = k ∧ (fun _ : Fin 1 => wt) c = μ then 1 else 0) fun k μ => by
      split_ifs
      · exact Subring.one_mem _
      · exact Subring.zero_mem _
  have hle : Subring.closure ((fun n : ℤ => (RatFunc.X : RatFunc ℚ) ^ n) '' Set.univ) ≤
      (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)).range := by
    rw [Subring.closure_le]
    rintro _ ⟨m, -, rfl⟩
    exact ⟨LaurentPolynomial.T m, by rw [LaurentPolynomial.eval₂_T]; simp⟩
  obtain ⟨p, hp⟩ := hle a.2
  refine ⟨LaurentPolynomial.T (-(L.framing 0 * scaledCasimir C wt)) * p, ?_⟩
  rw [map_mul, LaurentPolynomial.eval₂_T, hp, ← ha]
  rfl

/-- Every knot has a quantum invariant for `sl_2` and its standard representation, and it is a
Laurent polynomial.  There is a function `θ` that assigns to every knot of `ℝ³` a Laurent
polynomial with integer coefficients whose value at `X` is a value of the quantum invariant of
the knot, for the module of highest weight `1`, over the field `ℚ(X)` with `s = X`: by
Alexander's theorem every knot is isotopic to a closed braid, whose diagram gives a value, and
the values are Laurent polynomials. -/
theorem exists_laurentPolynomial_isKnotValue :
    ∃ θ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → LaurentPolynomial ℤ,
      ∀ κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        IsKnotValue (typeA 1) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (fun _ => 1)
          κ (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
            (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (θ κ)) := by
  have hs4 : ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) :
      RatFunc ℚ) ^ 4 ≠ 1 := fun h => by
    have h4 := QuantumGroup.ratFuncX_zpow_eq_one (F := ℚ) 4 (Units.ext (by simpa using h))
    omega
  have hX : ¬ IsOfFinOrder (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) :=
    not_isOfFinOrder_of_pow_ne_one _ fun n hn h => by
      rw [← zpow_natCast] at h
      exact hn (by exact_mod_cast QuantumGroup.ratFuncX_zpow_eq_one (F := ℚ) n h)
  obtain ⟨σ, -, -, -, hσ⟩ := exists_isHighestWeightSum_sl2
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) hs4
  have key : ∀ κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, ∃ p : LaurentPolynomial ℤ,
      IsKnotValue (typeA 1) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (fun _ => 1)
        κ (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
          (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) p) := by
    intro κ
    obtain ⟨κ₁, h01, hbr⟩ := κ.exists_isotopic_braided
    obtain ⟨n, β, w, L₀, -, ⟨f, hf⟩, hiso⟩ := Braid.IsBraided.exists_isClosure hbr
    have hval : IsKnotValue (typeA 1) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (fun _ => 1) κ _ :=
      ⟨⟨κ.toSphere, fun c => ReshetikhinTuraev.linkingMatrix w
          (ReshetikhinTuraev.Component.mk w (f c)) (ReshetikhinTuraev.Component.mk w (f c))⟩, _,
        Knot.Link.IsotopicB.refl _,
        ⟨hX, n, w, fun c => ReshetikhinTuraev.Component.mk w (f c),
          ⟨f, L₀, hf, ((hiso.trans h01.symm).toSphere).symm, fun _ => rfl, fun _ => rfl⟩, 2, σ,
          fun _ _ => 1, hσ, fun c => ⟨0, rfl⟩, [0], ReducedWordSanity.typeA1_isLongestWord, rfl⟩,
        rfl⟩
    obtain ⟨p, hp⟩ := exists_laurentPolynomial_of_isKnotValue (typeA 1) (fun _ => 1) κ _ hval
    exact ⟨p, hp ▸ hval⟩
  exact ⟨fun κ => (key κ).choose, fun κ => (key κ).choose_spec⟩

/-- For the affine Cartan datum `A₁⁽¹⁾`, with the Cartan matrix of rows `(2, -2)` and `(-2, 2)`,
no scalar is a value of the quantum invariant of any knot: the Weyl group is infinite, there is
no longest word and so no braiding. -/
theorem not_isKnotValue_affineA1 {K : Type*} [Field K] (s : Kˣ) (wt : Fin 2 → ℤ)
    (κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (x : K) :
    affineA1.cartan = !![2, -2; -2, 2] ∧ ¬ IsKnotValue affineA1 s wt κ x := by
  refine ⟨rfl, ?_⟩
  rintro ⟨L, y, -, ⟨-, n, w, e, -, N, ρ, col, -, -, w₀, hw₀, -⟩, -⟩
  exact ReducedWordSanity.affineA1_no_longest ⟨w₀, hw₀⟩

/-- The quantum invariant has values only for a Cartan datum of finite type, the Cartan datum of
a semisimple Lie algebra: for any other Cartan datum no scalar is a value of the quantum
invariant of a knot, whatever the weight, because there is no longest word to build the braiding
along. -/
theorem isFiniteType_of_isKnotValue {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (C : CartanDatum I) (s : Kˣ) (wt : I → ℤ)
    (κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (x : K) (h : IsKnotValue C s wt κ x) :
    C.IsFiniteType := by
  obtain ⟨L, y, -, ⟨-, n, w, e, -, N, ρ, col, -, -, w₀, hw₀, -⟩, -⟩ := h
  exact hw₀.isFiniteType

/-- The quantum invariant has values only for a dominant weight: a weight `wt` for which some
knot has a value has nonnegative coordinates in the fundamental weights, because it is the
highest weight of a module of finite dimension. -/
theorem isDominant_of_isKnotValue {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (C : CartanDatum I) (s : Kˣ) (wt : I → ℤ)
    (κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (x : K) (h : IsKnotValue C s wt κ x) :
    C.IsDominant wt := by
  obtain ⟨L, y, -, ⟨hs, n, w, e, -, N, ρ, col, hρ, hcol, w₀, hw₀, -⟩, -⟩ := h
  have hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1 := by
    intro n hn h1
    rw [← zpow_natCast, ← zpow_mul] at h1
    have hne : C.index * (n : ℤ) ≠ 0 :=
      mul_ne_zero (C.index_ne_zero hw₀.isFiniteType) (by exact_mod_cast hn)
    have hpow : ∀ k : ℕ, k ≠ 0 → s ^ k ≠ 1 := fun k hk h =>
      hs (isOfFinOrder_iff_pow_eq_one.2 ⟨k, Nat.pos_of_ne_zero hk, h⟩)
    rcases Int.natAbs_eq (C.index * (n : ℤ)) with h | h
    · rw [h, zpow_natCast] at h1
      exact hpow _ (Int.natAbs_ne_zero.2 hne) h1
    · rw [h, zpow_neg, inv_eq_one, zpow_natCast] at h1
      exact hpow _ (Int.natAbs_ne_zero.2 hne) h1
  obtain ⟨a, ha⟩ := hcol 0
  intro i
  have h0 := hρ.nonneg hq a i
  rwa [ha] at h0

/-- At a root of unity the quantum invariant has no value: if `s ^ n = 1` for some `n ≠ 0`, no
scalar is a value of the quantum invariant of a knot, whatever the Cartan datum and the
weight. -/
theorem not_isKnotValue_of_pow_eq_one {I : Type*} [Fintype I] [DecidableEq I] {K : Type*}
    [Field K] (C : CartanDatum I) (s : Kˣ) (n : ℕ) (hn : n ≠ 0) (hs : s ^ n = 1) (wt : I → ℤ)
    (κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (x : K) : ¬ IsKnotValue C s wt κ x := by
  rintro ⟨L, y, -, ⟨hfin, -⟩, -⟩
  exact hfin (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, hs⟩)

/-- The quantum invariant of a knot is well defined: a knot has at most one value.  Two values
of one knot agree, whatever the closed braids, the sums of highest weight modules and the reduced
words of the longest element of the Weyl group they are computed from: by Markov's theorem the
closed braids are related by conjugations and stabilisations, under which the deframed state sum
of the braiding is invariant. -/
theorem eq_of_isKnotValue {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (C : CartanDatum I) (s : Kˣ) (wt : I → ℤ)
    (κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (x x' : K)
    (hx : IsKnotValue C s wt κ x) (hx' : IsKnotValue C s wt κ x') : x = x' :=
  IsKnotValue.unique C s wt hx hx'

/-- The quantum invariant is an invariant of knots: isotopic knots have the same value. -/
theorem eq_of_isKnotValue_of_isotopic {I : Type*} [Fintype I] [DecidableEq I] {K : Type*}
    [Field K] (C : CartanDatum I) (s : Kˣ) (wt : I → ℤ)
    (κ κ' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (h : κ.IsotopicB κ') (x x' : K)
    (hx : IsKnotValue C s wt κ x) (hx' : IsKnotValue C s wt κ' x') : x = x' :=
  IsKnotValue.unique C s wt (of_isotopic C s wt h hx) hx'

/-- As soon as one knot has a value of the quantum invariant, for a Cartan datum, a unit and a
weight, every knot of `ℝ³` has exactly one value: the invariant is a function on all knots. -/
theorem existsUnique_isKnotValue_of_isKnotValue {I : Type*} [Fintype I] [DecidableEq I]
    {K : Type*} [Field K] (C : CartanDatum I) (s : Kˣ) (wt : I → ℤ)
    (κ₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (x₀ : K)
    (hx₀ : IsKnotValue C s wt κ₀ x₀) (κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃! x : K, IsKnotValue C s wt κ x := by
  obtain ⟨x, hx⟩ := IsKnotValue.exists_of_exists C s wt hx₀ κ
  exact ⟨x, hx, fun y hy => IsKnotValue.unique C s wt hy hx⟩

/-- For `sl_2` and its standard representation the quantum invariant is one function from the
knots of `ℝ³` to the Laurent polynomials with integer coefficients: there is exactly one
function `θ` such that the value of `θ κ` at `X` is a value of the quantum invariant of `κ`,
over the field `ℚ(X)` with `s = X`, for every knot `κ`; and `θ` takes the same value on isotopic
knots. -/
theorem existsUnique_laurentPolynomial_isKnotValue :
    ∃! θ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → LaurentPolynomial ℤ,
      ∀ κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        IsKnotValue (typeA 1) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (fun _ => 1)
          κ (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
            (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (θ κ)) := by
  obtain ⟨θ, hθ⟩ := exists_laurentPolynomial_isKnotValue
  refine ⟨θ, hθ, fun θ' hθ' => funext fun κ => ?_⟩
  have hinj : Function.Injective (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)) := by
    intro p p' hpp'
    apply laurentAEval_injective (R₀ := ℤ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      transcendental_int_ratFunc_X
    change LaurentPolynomial.eval₂ (algebraMap ℤ (RatFunc ℚ)) _ p =
      LaurentPolynomial.eval₂ (algebraMap ℤ (RatFunc ℚ)) _ p'
    rw [show algebraMap ℤ (RatFunc ℚ) = Int.castRingHom (RatFunc ℚ) from RingHom.ext_int _ _]
    exact hpp'
  exact hinj (IsKnotValue.unique _ _ _ (hθ' κ) (hθ κ))

/-- The Laurent polynomial of a knot for `sl_2` and its standard representation is an invariant
of the knot: two Laurent polynomials with integer coefficients whose values at `X` are values of
the quantum invariant of two isotopic knots are equal. -/
theorem laurentPolynomial_eq_of_isotopic
    (κ κ' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (h : κ.IsotopicB κ')
    (p p' : LaurentPolynomial ℤ)
    (hp : IsKnotValue (typeA 1) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (fun _ => 1) κ (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) p))
    (hp' : IsKnotValue (typeA 1) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (fun _ => 1) κ' (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) p')) : p = p' := by
  have hinj : Function.Injective (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)) := by
    intro q q' hqq'
    apply laurentAEval_injective (R₀ := ℤ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      transcendental_int_ratFunc_X
    change LaurentPolynomial.eval₂ (algebraMap ℤ (RatFunc ℚ)) _ q =
      LaurentPolynomial.eval₂ (algebraMap ℤ (RatFunc ℚ)) _ q'
    rw [show algebraMap ℤ (RatFunc ℚ) = Int.castRingHom (RatFunc ℚ) from RingHom.ext_int _ _]
    exact hqq'
  exact hinj (IsKnotValue.unique _ _ _ (of_isotopic _ _ _ h hp) hp')

/-- The unknot has exactly one value, the one of the source: for `sl_2` and its standard
representation, and a unit `s` that is not a root of unity, a scalar is a value of the quantum
invariant of the round unknot if and only if it is `v + v⁻¹` with `v = s ^ 2`. -/
theorem isKnotValue_unknot_typeA_one_standard_iff {K : Type*} [Field K] (s : Kˣ)
    (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) (x : K) :
    IsKnotValue (typeA 1) s (fun _ => 1) Knot.unknot x ↔
      x = ((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K) :=
  ⟨fun h => IsKnotValue.unique _ _ _ h (isKnotValue_unknot_typeA_one_standard s hs).2.2.2,
    fun h => h ▸ (isKnotValue_unknot_typeA_one_standard s hs).2.2.2⟩

/-- The left trefoil has exactly one value, the one of the source: for `sl_2` and its standard
representation, and a unit `s` that is not a root of unity, a scalar is a value of the quantum
invariant of the left trefoil if and only if it is `(v + v⁻¹) (q + q ^ 3 - q ^ 4)` with
`v = s ^ 2` and `q = s ^ 4`. -/
theorem isKnotValue_leftTrefoil_iff {K : Type*} [Field K] (s : Kˣ)
    (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) (x : K) :
    IsKnotValue (typeA 1) s (fun _ => 1) Knot.leftTrefoil x ↔
      x = (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) *
        ((s : K) ^ 4 + ((s : K) ^ 4) ^ 3 - ((s : K) ^ 4) ^ 4) :=
  ⟨fun h => IsKnotValue.unique _ _ _ h (isKnotValue_leftTrefoil s hs).2,
    fun h => h ▸ (isKnotValue_leftTrefoil s hs).2⟩

/-- No positive power of the rational number `2`, as a unit, is `1`. -/
theorem two_pow_ne_one (n : ℕ) (hn : n ≠ 0) : Units.mk0 (2 : ℚ) two_ne_zero ^ n ≠ 1 := by
  intro h
  have h2 : (2 : ℚ) ^ n = 1 := by
    have := congrArg Units.val h
    simpa using this
  have := (pow_eq_one_iff_of_nonneg (by norm_num : (0 : ℚ) ≤ 2) hn).1 h2
  norm_num at this

/-- Over `ℚ` at `s = 2`, for `sl_2` and its standard representation, the only value of the
unknot is `17 / 4`.  The number `34 = s ^ 3 (v + v⁻¹)`, the value of the framed invariant on the
diagram of the unknot with one positive kink, is not a value of the quantum invariant of the
unknot: the framing is divided out. -/
theorem not_isKnotValue_unknot_kink_value :
    ¬ IsKnotValue (typeA 1) (Units.mk0 (2 : ℚ) two_ne_zero) (fun _ => 1) Knot.unknot 34 := by
  rw [isKnotValue_unknot_typeA_one_standard_iff _ two_pow_ne_one]
  norm_num [zpow_neg]

/-- Over `ℚ` at `s = 2`, for `sl_2` and its standard representation, the value `-261052` of the
left trefoil is not a value of the unknot: the quantum invariant of a knot is computed from
framed knots isotopic to it and from no others. -/
theorem not_isKnotValue_unknot_leftTrefoil_value :
    IsKnotValue (typeA 1) (Units.mk0 (2 : ℚ) two_ne_zero) (fun _ => 1) Knot.leftTrefoil
        (-261052) ∧
      ¬ IsKnotValue (typeA 1) (Units.mk0 (2 : ℚ) two_ne_zero) (fun _ => 1) Knot.unknot
        (-261052) := by
  constructor
  · rw [isKnotValue_leftTrefoil_iff _ two_pow_ne_one]
    norm_num [zpow_neg]
  · rw [isKnotValue_unknot_typeA_one_standard_iff _ two_pow_ne_one]
    norm_num [zpow_neg]

/-- The quantum invariant tells the left trefoil from the unknot: the two knots are not
isotopic, because their values for `sl_2` and its standard representation over `ℚ` at `s = 2`,
which are `-261052` and `17 / 4`, differ. -/
theorem not_isotopic_leftTrefoil_unknot : ¬ Knot.leftTrefoil.IsotopicB Knot.unknot := by
  intro h
  have h1 := (isKnotValue_leftTrefoil (Units.mk0 (2 : ℚ) two_ne_zero) two_pow_ne_one).2
  have h2 :=
    (isKnotValue_unknot_typeA_one_standard (Units.mk0 (2 : ℚ) two_ne_zero) two_pow_ne_one).2.2.2
  have h3 := IsKnotValue.unique _ _ _ (of_isotopic _ _ _ h h1) h2
  norm_num [zpow_neg] at h3

/-- The deframing of the mirror image of the source's example.  For `sl_2` and its standard
representation the framed invariant of the right trefoil, on a diagram of writhe `3`, is
`q ^ (7 / 4) + q ^ (3 / 4) + q ^ (-1 / 4) - q ^ (-9 / 4)`, and its deframing is
`q ^ (-1 / 2) + q ^ (-3 / 2) + q ^ (-5 / 2) - q ^ (-9 / 2)`; here `q = s ^ 4`. -/
theorem deframe_rightTrefoil {K : Type*} [Field K] (s : Kˣ) :
    IsKnotValue.deframe (typeA 1) s (fun _ => 1) 3
        (((s ^ (7 : ℤ) : Kˣ) : K) + ((s ^ (3 : ℤ) : Kˣ) : K) + ((s ^ (-1 : ℤ) : Kˣ) : K) -
          ((s ^ (-9 : ℤ) : Kˣ) : K)) =
      ((s : K)⁻¹) ^ 2 + ((s : K)⁻¹) ^ 6 + ((s : K)⁻¹) ^ 10 - ((s : K)⁻¹) ^ 18 := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  rw [deframe_typeA_one_standard]
  norm_num [zpow_neg]
  field_simp

/-- The quantum invariant of the right trefoil, the mirror image of the left trefoil, for `sl_2`
and its standard representation.  The right trefoil is the curve
`t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, -sin 3t)`; for a unit `s` that is not a root of
unity its quantum invariant, for the module of highest weight `1`, has the value
`(v + v⁻¹) (q⁻¹ + q⁻³ - q⁻⁴)` with `v = s ^ 2` and `q = s ^ 4`: the value of the left trefoil
with `q` replaced by `q⁻¹`. -/
theorem isKnotValue_rightTrefoil {K : Type*} [Field K] (s : Kˣ)
    (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) :
    (∀ t, Knot.rightTrefoil 0 t = !₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t),
      (2 + Real.cos (3 * t)) * Real.sin (2 * t), -Real.sin (3 * t)]) ∧
      IsKnotValue (typeA 1) s (fun _ => 1) Knot.rightTrefoil
        ((((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) *
          (((s : K)⁻¹) ^ 4 + (((s : K)⁻¹) ^ 4) ^ 3 - (((s : K)⁻¹) ^ 4) ^ 4)) := by
  refine ⟨fun t => rfl, ?_⟩
  have hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1 := fun n hn => by
    rw [index_typeA_one, ← zpow_natCast, ← zpow_mul]
    exact_mod_cast hs (2 * n) (by omega)
  have hs4 : (s : K) ^ 4 ≠ 1 := fun h => hs 4 (by norm_num) (Units.ext (by simpa using h))
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  obtain ⟨σ, hE, hF, hK, hσ⟩ := exists_isHighestWeightSum_sl2 s hs4
  refine ⟨⟨Knot.rightTrefoil.toSphere, fun _ => 3⟩, _, Knot.Link.IsotopicB.refl _,
    ⟨not_isOfFinOrder_of_pow_ne_one s hs, 2, [(0, true), (0, true), (0, true)],
      fun _ => ReshetikhinTuraev.Component.mk _ 0,
      Braid.isFramedClosure_rightTrefoil, 2, σ, fun _ _ => 1, hσ, fun c => ⟨0, rfl⟩, [0],
      ReducedWordSanity.typeA1_isLongestWord, rfl⟩, ?_⟩
  rw [braidValue_typeA_one_pos_cube hE hF hK hq _ (if_pos ⟨0, rfl, rfl⟩), deframe_rightTrefoil]
  norm_num [zpow_neg]
  field_simp
  ring

/-- The right trefoil has exactly one value: for `sl_2` and its standard representation, and a
unit `s` that is not a root of unity, a scalar is a value of the quantum invariant of the right
trefoil if and only if it is `(v + v⁻¹) (q⁻¹ + q⁻³ - q⁻⁴)` with `v = s ^ 2` and `q = s ^ 4`. -/
theorem isKnotValue_rightTrefoil_iff {K : Type*} [Field K] (s : Kˣ)
    (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) (x : K) :
    IsKnotValue (typeA 1) s (fun _ => 1) Knot.rightTrefoil x ↔
      x = (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) *
        (((s : K)⁻¹) ^ 4 + (((s : K)⁻¹) ^ 4) ^ 3 - (((s : K)⁻¹) ^ 4) ^ 4) :=
  ⟨fun h => IsKnotValue.unique _ _ _ h (isKnotValue_rightTrefoil s hs).2,
    fun h => h ▸ (isKnotValue_rightTrefoil s hs).2⟩

/-- The quantum invariant tells the left trefoil from its mirror image: the left trefoil and the
right trefoil are not isotopic, because their values for `sl_2` and its standard representation
over `ℚ` at `s = 2` differ; the first is negative and the second positive. -/
theorem not_isotopic_leftTrefoil_rightTrefoil :
    ¬ Knot.leftTrefoil.IsotopicB Knot.rightTrefoil := by
  intro h
  have h1 := (isKnotValue_leftTrefoil (Units.mk0 (2 : ℚ) two_ne_zero) two_pow_ne_one).2
  have h2 := (isKnotValue_rightTrefoil (Units.mk0 (2 : ℚ) two_ne_zero) two_pow_ne_one).2
  have h3 := IsKnotValue.unique _ _ _ (of_isotopic _ _ _ h h1) h2
  norm_num [zpow_neg] at h3

/-- The quantum invariant for `sl_2` and its standard representation is the Jones polynomial, on
the unknot and the two trefoils: the value of the quantum invariant of each of these knots is
the value at `t = s` of its coloured Jones function at the colour `2`, the Jones polynomial in
the variable `t ^ (-4) = q⁻¹` times `t ^ 2 + t ^ (-2)`.  For the left trefoil this is the
source's remark that the substitution `q = t⁻¹` gives the Jones polynomial `t⁻¹ + t⁻³ - t⁻⁴`. -/
theorem isKnotValue_eval₂_isJonesFunction {K : Type*} [Field K] (s : Kˣ)
    (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) (J : ℤ → LaurentPolynomial ℤ) :
    (ColoredJones.IsJonesFunction Knot.unknot.toSphere J →
      IsKnotValue (typeA 1) s (fun _ => 1) Knot.unknot
        (LaurentPolynomial.eval₂ (Int.castRingHom K) s (J 2))) ∧
    (ColoredJones.IsJonesFunction Knot.leftTrefoil.toSphere J →
      IsKnotValue (typeA 1) s (fun _ => 1) Knot.leftTrefoil
        (LaurentPolynomial.eval₂ (Int.castRingHom K) s (J 2))) ∧
    (ColoredJones.IsJonesFunction Knot.rightTrefoil.toSphere J →
      IsKnotValue (typeA 1) s (fun _ => 1) Knot.rightTrefoil
        (LaurentPolynomial.eval₂ (Int.castRingHom K) s (J 2))) := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [(ColoredJones.KnotFunctionSanity.isJonesFunction_unknot_values h).1]
    convert (isKnotValue_unknot_typeA_one_standard s hs).2.2.2 using 1
    simp [LaurentPolynomial.eval₂_T]
  · rw [ColoredJones.KnotFunctionSanity.isJonesFunction_leftTrefoil_two h]
    convert (isKnotValue_leftTrefoil s hs).2 using 1
    simp [LaurentPolynomial.eval₂_T, zpow_neg]
    field_simp
    ring
  · rw [ColoredJones.KnotFunctionSanity.isJonesFunction_rightTrefoil_two h]
    convert (isKnotValue_rightTrefoil s hs).2 using 1
    simp [LaurentPolynomial.eval₂_T, zpow_neg]
    field_simp
    ring

end Sanity

end IsKnotValue

end QuantumInvariant
