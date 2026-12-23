/-
Surgery on the left-handed trefoil with framing `-1`: the surgery formula at the levels 3 and 4.
-/
import Canon.WRT.Bracket.Sanity
import Canon.WRT.Invariant
import Canon.Diagram.Presents.Sanity
import Canon.LinkPoly.ColoredJones.Sanity
import Canon.Lemmas.Diagram.FramedOfPresents
import Canon.Lemmas.WRT.ChebyshevSum
import Canon.Lemmas.WRT.FramedKnotSum

/-!
# Surgery on the left-handed trefoil with framing `-1`

The standard diagram of the left-handed trefoil, with the framing `-1`, is a surgery diagram of
every result of surgery on the left-handed trefoil with framing `-1`.  On this diagram the surgery
formula of Reshetikhin and Turaev is computed at the levels `3` and `4` from the coloured Jones
polynomials of the trefoil with the colours `2` and `3`.

## Main results

* `WRT.TrefoilSurgeryWitness.isSurgeryDiagram_trefoilLeft`: the diagram is a surgery diagram.
* `WRT.TrefoilSurgeryWitness.diagramInvariant_three_trefoilLeft`: at a primitive twelfth root of
  unity the formula of level `3` gives `1`.
* `WRT.TrefoilSurgeryWitness.diagramInvariant_four_trefoilLeft`: at a primitive sixteenth root
  of unity the formula of level `4` gives `-1`.
-/

open scoped Manifold ContDiff
open Metric Polynomial Diagram

namespace WRT.TrefoilSurgeryWitness

/-- The standard diagram of the left-handed trefoil with the framing `-1` is a surgery diagram of
every result of surgery on the left-handed trefoil of the 3-sphere with framing `-1`. -/
theorem isSurgeryDiagram_trefoilLeft {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M}
    (h : Kirby.IsSurgery ⟨Knot.leftTrefoil.toSphere, fun _ => -1⟩ M o) :
    IsSurgeryDiagram Example.trefoilLeft Example.trefoilLeftOrientation (fun _ => -1) M o :=
  ⟨1, _, PD.PresentsSanity.isDiagramOfSphere_leftTrefoil.isFramedDiagramOfSphere_knot (-1), h⟩

/-- Integer powers of a unit `A` of a field with `A ^ n = 1`: the exponent may be reduced
modulo `n`. -/
theorem coe_zpow_eq_pow_emod {K : Type*} [Field K] (A : Kˣ) {n : ℕ} (hn : 0 < n)
    (hA : (A : K) ^ n = 1) (k : ℤ) : ((A ^ k : Kˣ) : K) = (A : K) ^ (k % n).toNat := by
  have hA' : A ^ n = 1 := Units.ext (by simpa using hA)
  have h0 : 0 ≤ k % (n : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hn.ne')
  have hk : A ^ k = A ^ (k % n).toNat := by
    conv_lhs => rw [← Int.emod_add_mul_ediv k n, zpow_add, zpow_mul, zpow_natCast, hA', one_zpow,
      mul_one]
    rw [← zpow_natCast, Int.toNat_of_nonneg h0]
  rw [hk, Units.val_pow_eq_pow_val]

/-- The surgery formula of level `r` on the standard diagram of the left-handed trefoil with the
framing `-1`, at a primitive `4r`-th root of unity `A`: it is the number `t` as soon as the sum
over the colours `e_i`, `i < r - 1`, of `⟨e_i⟩ μ_i⁻¹ (-1)^i` times the coloured Jones polynomial
of colour `i + 1` at `A` is `t` times the sum of the numbers `⟨e_i⟩² μ_i⁻¹`. -/
theorem diagramInvariant_trefoilLeft_of_sum_eq (K : Type) [Field K] (A : Kˣ) (r : ℕ) (hr : 2 ≤ r)
    (hA : IsPrimitiveRoot (A : K) (4 * r)) (o : Example.trefoilLeft.Orientation) (t : K)
    (h : ∑ i ∈ Finset.range (r - 1),
        (Chebyshev.S K i).eval (-(A : K) ^ 2 - (A : K) ^ (4 * r - 2)) *
          ((-1) ^ i * (A : K) ^ ((-((i : ℤ) * (i + 2))) % (4 * r : ℕ)).toNat) *
          ((-1) ^ i * LaurentPolynomial.eval₂ (Int.castRingHom K) A
            (LinkPoly.coloredJones Example.trefoilLeft Example.trefoilLeftOrientation (i + 1))) =
      t * ∑ i ∈ Finset.range (r - 1),
        (Chebyshev.S K i).eval (-(A : K) ^ 2 - (A : K) ^ (4 * r - 2)) ^ 2 *
          ((-1) ^ i * (A : K) ^ ((-((i : ℤ) * (i + 2))) % (4 * r : ℕ)).toNat)) :
    diagramInvariant A r Example.trefoilLeft o (fun _ => -1) = t := by
  have hcard : Fintype.card Example.trefoilLeft.Component = 1 :=
    LinkPoly.CableWitness.card_component_values.2.2.2.1
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hcard
  have hz := coe_zpow_eq_pow_emod A (n := 4 * r) (by omega) hA.pow_eq_one
  have hst := (BracketSanity.colouredStabilizer_mul K A r hr hA).2.2.2
  have hμ : ∀ i : ℕ, ((twistFactor A i ^ (-1 : ℤ) : Kˣ) : K)
      = (-1) ^ i * (A : K) ^ ((-((i : ℤ) * (i + 2))) % (4 * r : ℕ)).toNat := by
    intro i
    rw [← hz]
    unfold twistFactor
    rw [zpow_neg_one, mul_inv, ← inv_pow, inv_neg_one, ← zpow_natCast A, ← zpow_neg, Units.val_mul]
    push_cast
    rfl
  have hJ : ∀ n, LinkPoly.coloredJonesAt A Example.trefoilLeft o n
      = LaurentPolynomial.eval₂ (Int.castRingHom K) A
        (LinkPoly.coloredJones Example.trefoilLeft Example.trefoilLeftOrientation n) := by
    intro n
    rw [← LinkPoly.eval₂_coloredJones,
      LinkPoly.ColoredJonesSanity.coloredJones_eq_of_card_component_eq_one _ o
        Example.trefoilLeftOrientation hcard n]
  have hx : -((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ) = -(A : K) ^ 2 - (A : K) ^ (4 * r - 2) := by
    have h2 := hz (-2)
    rw [zpow_neg, zpow_ofNat] at h2
    have e : ((-2 : ℤ) % ((4 * r : ℕ) : ℤ)).toNat = 4 * r - 2 := by
      have : ((-2 : ℤ) % ((4 * r : ℕ) : ℤ)) = ((4 * r - 2 : ℕ) : ℤ) := by
        rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      rw [this, Int.toNat_natCast]
    rw [h2, e, Units.val_pow_eq_pow_val]
  rw [(BracketSanity.diagramInvariant_knot K A r Example.trefoilLeft o (fun _ => -1)
    (by omega) hcard default).2.1 (by norm_num), div_eq_iff hst,
    colouredSum_eq_sum_coloredJonesAt, colouredStabilizer_eq_sum, hx]
  simp only [hJ, hμ]
  exact h

/-- At a primitive twelfth root of unity the surgery formula of level `3` gives `1` on the
standard diagram of the left-handed trefoil with the framing `-1`. -/
theorem diagramInvariant_three_trefoilLeft (K : Type) [Field K] (A : Kˣ)
    (hA : IsPrimitiveRoot (A : K) 12) (o : Example.trefoilLeft.Orientation) :
    diagramInvariant A 3 Example.trefoilLeft o (fun _ => -1) = 1 := by
  have hz := coe_zpow_eq_pow_emod A (n := 12) (by norm_num) hA.pow_eq_one
  refine diagramInvariant_trefoilLeft_of_sum_eq K A 3 (by norm_num) hA o 1 ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, LinkPoly.ColoredJonesSanity.coloredJones_one,
    LinkPoly.ColoredJonesSanity.coloredJones_trefoilLeft_two, map_mul, map_add, map_sub,
    map_one, LaurentPolynomial.eval₂_T, hz, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    Chebyshev.S_zero, Chebyshev.S_one, eval_one, eval_X]
  norm_num
  simp only [Int.reduceToNat]
  ring

/-- At a primitive sixteenth root of unity the surgery formula of level `4` gives `-1` on the
standard diagram of the left-handed trefoil with the framing `-1`. -/
theorem diagramInvariant_four_trefoilLeft (K : Type) [Field K] (A : Kˣ)
    (hA : IsPrimitiveRoot (A : K) 16) (o : Example.trefoilLeft.Orientation) :
    diagramInvariant A 4 Example.trefoilLeft o (fun _ => -1) = -1 := by
  have hA' : IsPrimitiveRoot (A : K) (4 * 4) := hA
  have h8 : (A : K) ^ 8 = -1 := pow_two_mul_eq_neg_one hA' (by norm_num)
  have hz := coe_zpow_eq_pow_emod A (n := 16) (by norm_num) hA.pow_eq_one
  refine diagramInvariant_trefoilLeft_of_sum_eq K A 4 (by norm_num) hA' o (-1) ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
    Nat.reduceMul, LinkPoly.ColoredJonesSanity.coloredJones_one,
    LinkPoly.ColoredJonesSanity.coloredJones_trefoilLeft_two,
    LinkPoly.ColoredJonesSanity.coloredJones_trefoilLeft_three, map_mul, map_add, map_sub,
    map_one, LaurentPolynomial.eval₂_T, hz, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    Chebyshev.S_zero, Chebyshev.S_one, Chebyshev.S_two, eval_one, eval_X, eval_sub, eval_pow]
  norm_num
  simp only [Int.reduceToNat]
  generalize (A : K) = a at h8 ⊢
  linear_combination
    (a ^ 56 - a ^ 48 - a ^ 45 + 4 * a ^ 44 + 2 * a ^ 40 - 4 * a ^ 36 - 2 * a ^ 33 + 5 * a ^ 32 +
      5 * a ^ 28 - 5 * a ^ 24 - a ^ 21 + a ^ 20 + 4 * a ^ 16 - 2 * a ^ 12 - 2 * a ^ 8 + 2) * h8

end WRT.TrefoilSurgeryWitness
