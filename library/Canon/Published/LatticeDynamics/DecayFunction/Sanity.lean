/-
Tests for the decay function of Lieb–Robinson bounds.
-/
import Canon.FurtherTheorems.AutomorphicEquivalence
import Canon.Published.LatticeDynamics.DecayFunction
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Tests for the decay function

The function is positive and decreasing, and on the lattice `ℤ^ν` it is summable for `p > ν` and
satisfies the convolution condition.
-/

namespace Published.LatticeDynamics.DecayFunctionSanity

/-- The value at distance `0` is `1`. -/
theorem decayFunction_zero (a p : ℝ) : decayFunction a p 0 = 1 := by
  simp [decayFunction]

/-- The value at distance `1` is `e^{-a} / 2^p`. -/
theorem decayFunction_one (a p : ℝ) : decayFunction a p 1 = Real.exp (-a) / 2 ^ p := by
  norm_num [decayFunction]

/-- Without exponential factor it is the power `(1 + r)^{-p}`. -/
theorem decayFunction_zero_rate (p : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    decayFunction 0 p r = (1 + r) ^ (-p) := by
  rw [decayFunction, neg_zero, zero_mul, Real.exp_zero, one_div, Real.rpow_neg (by linarith)]

/-- The function with rate `a` is the power function times `e^{-a r}`. -/
theorem decayFunction_eq_exp_mul (a p r : ℝ) :
    decayFunction a p r = Real.exp (-a * r) * decayFunction 0 p r := by
  simp [decayFunction, div_eq_mul_inv]

/-- The function is positive on distances. -/
theorem decayFunction_pos (a p : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 < decayFunction a p r :=
  div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by linarith) _)

/-- The function is decreasing on distances. -/
theorem decayFunction_antitone {a p : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) {r s : ℝ} (hr : 0 ≤ r)
    (hrs : r ≤ s) : decayFunction a p s ≤ decayFunction a p r :=
  div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by nlinarith))
    (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_le_rpow (by linarith) (by linarith) hp)

/-- The product of two values is controlled by the value at any distance up to the sum. -/
theorem decayFunction_mul_le {a p u v w : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (h : w ≤ u + v) : decayFunction a p u * decayFunction a p v ≤
      2 ^ p * decayFunction a p w * (decayFunction 0 p u + decayFunction 0 p v) := by
  have main : decayFunction 0 p u * decayFunction 0 p v ≤
      2 ^ p * decayFunction 0 p w * (decayFunction 0 p u + decayFunction 0 p v) := by
    wlog huv : v ≤ u generalizing u v
    · rw [mul_comm (decayFunction 0 p u), add_comm (decayFunction 0 p u)]
      exact this hv hu (by linarith) (le_of_not_ge huv)
    have h1 : decayFunction 0 p u ≤ 2 ^ p * decayFunction 0 p w := by
      simp only [decayFunction, neg_zero, zero_mul, Real.exp_zero]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
        ← Real.mul_rpow two_pos.le (by linarith)]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hp
    have h2 := decayFunction_pos 0 p hu
    have h3 := decayFunction_pos 0 p hv
    exact mul_le_mul h1 (by linarith) h3.le (h2.le.trans h1)
  have hexp : Real.exp (-a * u) * Real.exp (-a * v) ≤ Real.exp (-a * w) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  rw [decayFunction_eq_exp_mul a p u, decayFunction_eq_exp_mul a p v,
    decayFunction_eq_exp_mul a p w]
  calc _ = (Real.exp (-a * u) * Real.exp (-a * v)) *
        (decayFunction 0 p u * decayFunction 0 p v) := by ring
    _ ≤ Real.exp (-a * w) *
        (2 ^ p * decayFunction 0 p w * (decayFunction 0 p u + decayFunction 0 p v)) :=
      mul_le_mul hexp main
        (mul_pos (decayFunction_pos 0 p hu) (decayFunction_pos 0 p hv)).le (Real.exp_pos _).le
    _ = _ := by ring

/-- On the lattice `ℤ^ν` the function is summable for `p > ν`, with the same sum around each site. -/
theorem summable_decayFunction {ν : ℕ} {a p : ℝ} (ha : 0 ≤ a) (hp : ν < p) :
    Summable fun z : Fin ν → ℤ => decayFunction a p ‖z‖ := by
  let L : Submodule ℤ (Fin ν → ℝ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin ν)))
  have hL : Module.finrank ℤ L = ν := by
    rw [ZLattice.rank ℝ L]
    simp
  have hs := ZLattice.summable_norm_rpow L (-p) (by rw [hL]; linarith)
  let e : (Fin ν → ℤ) → L := fun z => ⟨fun i => z i,
    ((Pi.basisFun ℝ (Fin ν)).mem_span_iff_repr_mem ℤ _).2 fun i => ⟨z i, by simp⟩⟩
  have he : Function.Injective e := fun z w h => by
    funext i
    exact Int.cast_injective (α := ℝ) (congrFun (congrArg Subtype.val h) i)
  have hn : ∀ z, ‖e z‖ = ‖z‖ := fun z => by
    change ‖fun i => (z i : ℝ)‖ = _
    simp only [Pi.norm_def]
    exact congrArg _ (Finset.sup_congr rfl fun b _ => NNReal.eq (Int.norm_cast_real (z b)))
  have h1 := hs.comp_injective he
  simp only [Function.comp_def, hn] at h1
  refine .of_norm_bounded_eventually h1 ?_
  filter_upwards [(Set.finite_singleton (0 : Fin ν → ℤ)).compl_mem_cofinite] with z hz
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hp' : 0 ≤ p := ν.cast_nonneg.trans hp.le
  rw [Real.norm_of_nonneg (decayFunction_pos a p hz'.le).le, decayFunction, Real.rpow_neg hz'.le,
    ← one_div]
  refine div_le_div₀ zero_le_one (Real.exp_le_one_iff.2 (by nlinarith)) (by positivity)
    (Real.rpow_le_rpow hz'.le (by linarith) hp')

/-- The convolution condition: if the sums of the power function around all sites are at most `N`,
then `∑ F(d(x, z)) F(d(z, y))`, the sum over all sites `z`, is at most `2^(p + 1) N F(d(x, y))`. -/
theorem tsum_decayFunction_mul_le {V : Type*} [PseudoMetricSpace V] {a p N : ℝ} (ha : 0 ≤ a)
    (hp : 0 ≤ p) (hs : ∀ x : V, Summable fun z => decayFunction 0 p (dist x z))
    (hN : ∀ x : V, ∑' z, decayFunction 0 p (dist x z) ≤ N) (x y : V) :
    ∑' z, decayFunction a p (dist x z) * decayFunction a p (dist z y) ≤
      2 ^ (p + 1) * N * decayFunction a p (dist x y) := by
  have key : ∀ z, decayFunction a p (dist x z) * decayFunction a p (dist z y) ≤
      2 ^ p * decayFunction a p (dist x y) *
        (decayFunction 0 p (dist x z) + decayFunction 0 p (dist y z)) := fun z => by
    rw [dist_comm y z]
    exact decayFunction_mul_le ha hp dist_nonneg dist_nonneg dist_nonneg (dist_triangle x z y)
  have hsum := ((hs x).add (hs y)).mul_left (2 ^ p * decayFunction a p (dist x y))
  have hpos := decayFunction_pos a p (dist_nonneg (x := x) (y := y))
  refine (Summable.tsum_le_tsum key (hsum.of_nonneg_of_le (fun z => (mul_pos
    (decayFunction_pos a p dist_nonneg) (decayFunction_pos a p dist_nonneg)).le) key) hsum).trans ?_
  rw [tsum_mul_left, (hs x).tsum_add (hs y), Real.rpow_add two_pos, Real.rpow_one]
  calc _ ≤ 2 ^ p * decayFunction a p (dist x y) * (N + N) :=
        mul_le_mul_of_nonneg_left (add_le_add (hN x) (hN y)) (by positivity)
    _ = _ := by ring

/-- On the lattice `ℤ^ν`, with `p > ν`, the function satisfies both conditions on a function `F` that
measures the decay of interactions: its sums around the sites are bounded, and its convolution with
itself is at most a multiple of it. -/
theorem exists_bound_lattice {ν : ℕ} {a p : ℝ} (ha : 0 ≤ a) (hp : ν < p) :
    ∃ C : ℝ, ∀ x y : Fin ν → ℤ,
      (Summable fun z => decayFunction a p (dist x z)) ∧
      ∑' z, decayFunction a p (dist x z) ≤ C ∧
      ∑' z, decayFunction a p (dist x z) * decayFunction a p (dist z y) ≤
        C * decayFunction a p (dist x y) := by
  have hs : ∀ b : ℝ, 0 ≤ b → ∀ x : Fin ν → ℤ, Summable fun z => decayFunction b p (dist x z) :=
    fun b hb x => by
      simpa only [dist_eq_norm, Function.comp_def, Equiv.subLeft_apply] using
        (Equiv.subLeft x).summable_iff.2 (summable_decayFunction hb hp)
  have ht : ∀ b : ℝ, ∀ x : Fin ν → ℤ, ∑' z, decayFunction b p (dist x z) =
      ∑' z : Fin ν → ℤ, decayFunction b p ‖z‖ := fun b x => by
    simpa only [dist_eq_norm, Equiv.subLeft_apply] using
      (Equiv.subLeft x).tsum_eq fun z => decayFunction b p ‖z‖
  have hp' : 0 ≤ p := ν.cast_nonneg.trans hp.le
  refine ⟨max (∑' z : Fin ν → ℤ, decayFunction a p ‖z‖)
    (2 ^ (p + 1) * ∑' z : Fin ν → ℤ, decayFunction 0 p ‖z‖), fun x y => ⟨hs a ha x, ?_, ?_⟩⟩
  · exact (ht a x).le.trans (le_max_left _ _)
  · exact (tsum_decayFunction_mul_le ha hp' (hs 0 le_rfl) (fun x => (ht 0 x).le) x y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (decayFunction_pos a p dist_nonneg).le)

/-- The function is a decay function on the lattice `ℤ^ν` for `p > ν`, in the sense of the
Lieb–Robinson bounds. -/
theorem exists_isDecayFunction_decayFunction {ν : ℕ} {a p : ℝ} (ha : 0 ≤ a) (hp : ν < p) :
    ∃ C, FurtherTheorems.AutomorphicEquivalence.IsDecayFunction (Fin ν → ℤ) (decayFunction a p) C := by
  obtain ⟨C, hC⟩ := exists_bound_lattice ha hp
  have hnn (x y : Fin ν → ℤ) := (decayFunction_pos a p (dist_nonneg (x := x) (y := y))).le
  have hanti {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :=
    decayFunction_antitone ha (ν.cast_nonneg.trans hp.le) hr hrs
  refine ⟨max C 1, fun r hr => decayFunction_pos a p hr, fun r hr s _ hrs => hanti hr hrs,
    ⟨C, fun x S => ((hC x x).1.sum_le_tsum S fun y _ => hnn x y).trans (hC x x).2.1⟩,
    by positivity, fun x y S => ?_⟩
  refine (Summable.sum_le_tsum S (fun z _ => mul_nonneg (hnn x z) (hnn z y)) ?_).trans
    ((hC x y).2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hnn x y)))
  exact .of_nonneg_of_le (fun z => mul_nonneg (hnn x z) (hnn z y)) (fun z =>
    mul_le_mul_of_nonneg_left (hanti le_rfl dist_nonneg) (hnn x z))
    ((hC x x).1.mul_right (decayFunction a p 0))

end Published.LatticeDynamics.DecayFunctionSanity
