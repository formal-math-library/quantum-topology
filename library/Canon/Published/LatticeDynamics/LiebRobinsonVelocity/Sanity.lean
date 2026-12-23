/-
Tests for Lieb–Robinson velocities.
-/
import Canon.Published.LatticeDynamics.LiebRobinsonVelocity
import Canon.Published.QuantumLattice.HeisenbergEvolution.Sanity
import Canon.Published.QuantumLattice.LocalNet.Sanity
import Canon.Quantum.Pauli.Sanity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Tests for Lieb–Robinson velocities

* A Hamiltonian that is a sum of commuting terms of bounded range has the Lieb–Robinson velocity
  `0`, and every Hamiltonian of a bounded region has a velocity that its norm determines.
* In a finite spin system the bound may be stated with the supports of the observables.
* Two coupled qubits at the distance `n` need a velocity that grows with `n`, when the other
  constants are fixed.
* A number above a Lieb–Robinson velocity is another one.
-/

namespace Published.LatticeDynamics

namespace LiebRobinsonVelocitySanity

open Published.QuantumLattice
open Published.QuantumLattice.HeisenbergEvolutionSanity

variable {V A : Type*} [PseudoMetricSpace V] [CStarAlgebra A]
  {𝔄 : Finset V → StarSubalgebra ℂ A} {H : A}

/-- The evolution under a self-adjoint Hamiltonian preserves norms. -/
theorem norm_heisenbergEvolution (hH : IsSelfAdjoint H) (t : ℝ) (b : A) :
    ‖heisenbergEvolution H t b‖ = ‖b‖ := by
  let := NormedAlgebra.restrictScalars ℚ ℂ A
  have h : (Complex.I * t) • H ∈ skewAdjoint A := by
    simp [skewAdjoint.mem_iff, hH.star_eq]
  rw [heisenbergEvolution_apply,
    CStarRing.norm_mul_mem_unitary _ (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (neg_mem h)),
    CStarRing.norm_mem_unitary_mul _ (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint h)]

/-- What commutes with the Hamiltonian and an observable commutes with the observable at all
times. -/
theorem commute_heisenbergEvolution {b c : A} (hH : Commute H c) (hb : Commute b c) (t : ℝ) :
    Commute (heisenbergEvolution H t b) c := by
  let := NormedAlgebra.restrictScalars ℚ ℂ A
  have h := hH.smul_left (Complex.I * t)
  exact (h.exp_left.mul_left hb).mul_left h.neg_left.exp_left

/-- A commutator is at most twice the product of the norms. -/
theorem norm_lie_le (b c : A) : ‖⁅b, c⁆‖ ≤ 2 * (‖b‖ * ‖c‖) := by
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_mul_le b c, norm_mul_le c b]

/-- A part of the Hamiltonian that commutes with the other part and with the observable has no
effect on the observable. -/
theorem heisenbergEvolution_add_of_commute {H' b : A} (h : Commute H H') (hb : Commute H' b)
    (t : ℝ) : heisenbergEvolution (H + H') t b = heisenbergEvolution H t b := by
  let := NormedAlgebra.restrictScalars ℚ ℂ A
  have h1 : Commute ((Complex.I * t) • H) ((Complex.I * t) • H') :=
    (h.smul_left _).smul_right _
  have h2 := heisenbergEvolution_of_commute hb t
  rw [heisenbergEvolution_apply] at h2 ⊢
  rw [heisenbergEvolution_apply, smul_add, NormedSpace.exp_add_of_commute h1, neg_add_rev,
    NormedSpace.exp_add_of_commute h1.symm.neg_left.neg_right]
  conv_rhs => rw [← h2]
  simp only [mul_assoc]

/-- Example. A Hamiltonian that is a sum of commuting terms of range at most `R` has the
Lieb–Robinson velocity zero. -/
theorem isLiebRobinsonVelocity_zero (h𝔄 : IsLocalNet 𝔄) {ι : Type*} {s : Finset ι}
    {Z : ι → Finset V} {h : ι → A} (hmem : ∀ i ∈ s, h i ∈ 𝔄 (Z i))
    (hself : ∀ i ∈ s, IsSelfAdjoint (h i)) (hcomm : ∀ i ∈ s, ∀ j ∈ s, Commute (h i) (h j))
    {R : ℝ} (hR : 0 ≤ R) (hZ : ∀ i ∈ s, ∀ x ∈ Z i, ∀ y ∈ Z i, dist x y ≤ R) {a : ℝ}
    (ha : 0 < a) :
    IsLiebRobinsonVelocity 𝔄 (fun t => heisenbergEvolution (∑ i ∈ s, h i) t)
      (fun _ _ => 2 * Real.exp (a * R)) a 0 where
  rate_pos := ha
  nonneg := le_rfl
  norm_lie_le {X Y r} hr b c hb hc t := by
    classical
    rcases le_or_gt r R with h1 | h1
    · refine (norm_lie_le _ _).trans ?_
      rw [norm_heisenbergEvolution (isSelfAdjoint_sum _ hself)]
      have h2 : 1 ≤ Real.exp (a * R) * Real.exp (-a * (r - 0 * |t|)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      nlinarith [mul_nonneg (norm_nonneg b) (norm_nonneg c)]
    · have h2 {x y : V} (hx : x ∈ X) (hy : y ∈ Y) : R < dist x y := h1.trans_le (hr x hx y hy)
      have hXY : Commute b c := h𝔄.commute (Finset.disjoint_left.2 fun x hx hy => by
        simpa using hR.trans_lt (h2 hx hy)) hb hc
      have h3 : Commute (∑ i ∈ s with ¬ Disjoint (Z i) X, h i) c := by
        refine Commute.sum_left _ _ _ fun i hi => ?_
        obtain ⟨hi, hiX⟩ := Finset.mem_filter.1 hi
        obtain ⟨x, hx, hxX⟩ := Finset.not_disjoint_iff.1 hiX
        exact h𝔄.commute (Finset.disjoint_left.2 fun y hy hyY =>
          (h2 hxX hyY).not_ge (hZ i hi x hx y hy)) (hmem i hi) hc
      have h4 : Commute (∑ i ∈ s with Disjoint (Z i) X, h i) b := by
        refine Commute.sum_left _ _ _ fun i hi => ?_
        obtain ⟨hi, hiX⟩ := Finset.mem_filter.1 hi
        exact h𝔄.commute hiX (hmem i hi) hb
      have h5 : Commute (∑ i ∈ s with ¬ Disjoint (Z i) X, h i)
          (∑ i ∈ s with Disjoint (Z i) X, h i) :=
        Commute.sum_left _ _ _ fun i hi => Commute.sum_right _ _ _ fun j hj =>
          hcomm i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1
      have h6 : ⁅heisenbergEvolution (∑ i ∈ s, h i) t b, c⁆ = 0 := by
        rw [← Finset.sum_filter_not_add_sum_filter s (fun i => Disjoint (Z i) X) h,
          heisenbergEvolution_add_of_commute h5 h4]
        exact (commute_heisenbergEvolution h3 hXY t).lie_eq
      rw [h6, norm_zero]
      positivity

/-- An observable moves with at most the speed `2 ‖H‖`. -/
theorem norm_heisenbergEvolution_sub_le (hH : IsSelfAdjoint H) (t : ℝ) (b : A) :
    ‖heisenbergEvolution H t b - b‖ ≤ 2 * ‖H‖ * ‖b‖ * |t| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2 * ‖H‖ * ‖b‖)
    (fun s _ => (hasDerivAt_heisenbergEvolution H b s).hasDerivWithinAt) (fun s _ => ?_)
    convex_univ (Set.mem_univ 0) (Set.mem_univ t)
  · simpa [heisenbergEvolution_zero] using h
  · rw [norm_smul, Complex.norm_I, one_mul]
    refine (norm_lie_le H (heisenbergEvolution H s b)).trans_eq ?_
    rw [norm_heisenbergEvolution hH, mul_assoc]

/-- Example. In a bounded region of diameter `D` the Hamiltonian `H` has the Lieb–Robinson velocity
`2 ‖H‖ exp (a D) / a`. -/
theorem isLiebRobinsonVelocity_of_dist_le (h𝔄 : IsLocalNet 𝔄) (hH : IsSelfAdjoint H) {Λ : Finset V}
    (hΛ : H ∈ 𝔄 Λ) {D : ℝ} (hD : ∀ x y : V, dist x y ≤ D) {a : ℝ} (ha : 0 < a) :
    IsLiebRobinsonVelocity 𝔄 (fun t => heisenbergEvolution H t) (fun _ _ => 2) a
      (2 * ‖H‖ * Real.exp (a * D) / a) where
  rate_pos := ha
  nonneg := by positivity
  norm_lie_le {X Y r} hr b c hb hc t := by
    have hbc := mul_nonneg (norm_nonneg b) (norm_nonneg c)
    have hv : a * (2 * ‖H‖ * Real.exp (a * D) / a * |t|) = 2 * ‖H‖ * |t| * Real.exp (a * D) := by
      field_simp
    rw [neg_mul, mul_sub, hv, neg_sub, sub_eq_add_neg, Real.exp_add]
    by_cases hXY : Disjoint X Y
    · have h1 : Commute b c := h𝔄.commute hXY hb hc
      by_cases hr' : r ≤ D
      · have h2 : ⁅heisenbergEvolution H t b, c⁆ = ⁅heisenbergEvolution H t b - b, c⁆ := by
          rw [Ring.lie_def, Ring.lie_def, sub_mul, mul_sub, h1.eq, sub_sub_sub_cancel_right]
        have h3 : 2 * ‖H‖ * |t| ≤
            Real.exp (2 * ‖H‖ * |t| * Real.exp (a * D)) * Real.exp (-(a * r)) := by
          have h4 : Real.exp (-(a * D)) ≤ Real.exp (-(a * r)) :=
            Real.exp_le_exp.2 (by nlinarith)
          have h5 := Real.add_one_le_exp (2 * ‖H‖ * |t| * Real.exp (a * D))
          calc 2 * ‖H‖ * |t| = 2 * ‖H‖ * |t| * Real.exp (a * D) * Real.exp (-(a * D)) := by
                rw [mul_assoc (2 * ‖H‖ * |t|), ← Real.exp_add, add_neg_cancel, Real.exp_zero,
                  mul_one]
            _ ≤ _ := mul_le_mul (by linarith) h4 (Real.exp_nonneg _) (Real.exp_nonneg _)
        rw [h2]
        refine (norm_lie_le _ _).trans ?_
        have h6 := mul_le_mul_of_nonneg_right (norm_heisenbergEvolution_sub_le hH t b)
          (norm_nonneg c)
        nlinarith [mul_le_mul_of_nonneg_left h3 hbc]
      · have h2 : X = ∅ ∨ Y = ∅ := by
          by_contra! h
          obtain ⟨⟨x, hx⟩, y, hy⟩ := h
          exact hr' ((hr x hx y hy).trans (hD x y))
        have h3 : Commute (heisenbergEvolution H t b) c := by
          rcases h2 with rfl | rfl
          · rwa [heisenbergEvolution_of_commute (h𝔄.commute (Finset.disjoint_empty_right _) hΛ hb)]
          · exact commute_heisenbergEvolution
              (h𝔄.commute (Finset.disjoint_empty_right _) hΛ hc) h1 t
        rw [h3.lie_eq, norm_zero]
        positivity
    · obtain ⟨x, hx, hy⟩ := Finset.not_disjoint_iff.1 hXY
      have h0 : r ≤ 0 := by simpa using hr x hx x hy
      refine (norm_lie_le _ _).trans ?_
      rw [norm_heisenbergEvolution hH, ← Real.exp_add]
      have h1 : 1 ≤ Real.exp (2 * ‖H‖ * |t| * Real.exp (a * D) + -(a * r)) :=
        Real.one_le_exp (add_nonneg (by positivity) (by nlinarith))
      nlinarith

/-- The exponential of a multiple of an involution. -/
theorem exp_smul_of_mul_self (hH : H * H = 1) (z : ℂ) :
    NormedSpace.exp (z • H) = Complex.cosh z • 1 + Complex.sinh z • H := by
  have h (k : ℕ) : H ^ (2 * k) = 1 := by rw [pow_mul, sq, hH, one_pow]
  refine (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • H)).unique (HasSum.even_add_odd ?_ ?_)
  · convert (Complex.hasSum_cosh z).smul_const (1 : A) using 2 with k
    rw [smul_pow, h, smul_smul, div_eq_inv_mul]
  · convert (Complex.hasSum_sinh z).smul_const H using 2 with k
    rw [smul_pow, pow_succ H, h, one_mul, smul_smul, div_eq_inv_mul]

/-- An involution, taken as the Hamiltonian, multiplies the observables with which it anticommutes
by `i H` in the time `π / 4`. -/
theorem heisenbergEvolution_of_anticommute (hH : H * H = 1) {b : A} (hb : H * b = -(b * H)) :
    heisenbergEvolution H (Real.pi / 4) b = Complex.I • (H * b) := by
  let := NormedAlgebra.restrictScalars ℚ ℂ A
  have h1 : SemiconjBy b (-((Complex.I * (Real.pi / 4 : ℝ)) • H))
      ((Complex.I * (Real.pi / 4 : ℝ)) • H) := by
    simp [SemiconjBy, hb]
  have h2 : NormedSpace.exp ((Complex.I * (Real.pi / 4 : ℝ)) • H) *
      NormedSpace.exp ((Complex.I * (Real.pi / 4 : ℝ)) • H) = Complex.I • H := by
    have h3 : Complex.I * (Real.pi / 4 : ℝ) + Complex.I * (Real.pi / 4 : ℝ) =
        (Real.pi / 2 : ℝ) * Complex.I := by
      push_cast
      ring
    rw [← NormedSpace.exp_add_of_commute (Commute.refl _), ← add_smul, h3,
      exp_smul_of_mul_self hH, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp
  rw [heisenbergEvolution_apply, mul_assoc, h1.exp_right.eq, ← mul_assoc, h2, smul_mul_assoc]

/-- Under the coupling `p q` of two qubits the observable `z` of the first one fails to commute with
the observable `w` of the second one at the time `π / 4`. -/
theorem lie_heisenbergEvolution_mul {p q z w : A} (hp : p * p = 1) (hq : q * q = 1)
    (hpq : Commute p q) (hqz : Commute q z) (hpw : Commute p w) (hzw : Commute z w)
    (hpz : p * z = -(z * p)) (hqw : q * w = -(w * q)) :
    ⁅heisenbergEvolution (p * q) (Real.pi / 4) z, w⁆ = (2 * Complex.I) • (p * q * z * w) := by
  have h1 : p * q * (p * q) = 1 := by
    rw [hpq.symm.mul_mul_mul_comm, hp, hq, one_mul]
  have h2 : p * q * z = -(z * (p * q)) := by
    rw [mul_assoc, hqz.eq, ← mul_assoc, hpz, neg_mul, mul_assoc]
  have h3 : w * (p * q * z) = -(p * q * z * w) := by
    rw [mul_assoc (p * q), hzw.eq, ← mul_assoc, ← mul_assoc, ← hpw.eq, mul_assoc p w,
      ← neg_eq_iff_eq_neg.2 hqw]
    simp [mul_assoc]
  rw [heisenbergEvolution_of_anticommute h1 h2, Ring.lie_def, smul_mul_assoc, mul_smul_comm, h3,
    smul_neg, sub_neg_eq_add, ← two_smul ℂ, smul_smul]

section Qubits

open Quantum

variable [Fintype V] [DecidableEq V]

/-- Example. In a register of diameter `D` two qubits that are coupled by `σˣ σˣ` have the
Lieb–Robinson velocity `2 exp (a D) / a`. -/
theorem isLiebRobinsonVelocity_pauliX_mul_pauliX (x y : V) {D : ℝ} (hD : ∀ x y : V, dist x y ≤ D)
    {a : ℝ} (ha : 0 < a) : IsLiebRobinsonVelocity
      (fun S : Finset V => localAlgebra (fun _ => ZMod 2) (S : Set V))
      (fun t => heisenbergEvolution (pauliX x * pauliX y) t) (fun _ _ => 2) a
      (2 * Real.exp (a * D) / a) := by
  have h1 : IsSelfAdjoint (pauliX x * pauliX y) := by
    rw [IsSelfAdjoint, star_mul, PauliTest.star_pauliX, PauliTest.star_pauliX]
    exact PauliTest.pauliX_mul_pauliX_comm y x
  have h2 : pauliX x * pauliX y ∈
      localAlgebra (fun _ : V => ZMod 2) ((Finset.univ : Finset V) : Set V) := by
    rw [Finset.coe_univ, LocalAlgebraSanity.localAlgebra_univ]
    trivial
  have h3 := isLiebRobinsonVelocity_of_dist_le
    (LocalNetSanity.isLocalNet_localAlgebra fun _ : V => ZMod 2) h1 h2 hD ha
  rwa [CStarRing.norm_of_mem_unitary (mul_mem (PauliTest.pauliX_mem_unitary x)
    (PauliTest.pauliX_mem_unitary y)), mul_one] at h3

/-- Signals take time. Two qubits at `x` and `y` that are coupled by `σˣ σˣ` can have the
Lieb–Robinson velocity `v` only if the bound allows for a commutator of the norm `2` at the time
`π / 4`. -/
theorem two_le_of_isLiebRobinsonVelocity {x y : V} (hxy : x ≠ y) {C : ℕ → ℕ → ℝ} {a v : ℝ}
    (h : IsLiebRobinsonVelocity (fun S : Finset V => localAlgebra (fun _ => ZMod 2) (S : Set V))
      (fun t => heisenbergEvolution (pauliX x * pauliX y) t) C a v) :
    2 ≤ C 1 1 * Real.exp (-a * (dist x y - v * (Real.pi / 4))) := by
  have hmem (e : V) : pauliZ e ∈ localAlgebra (fun _ : V => ZMod 2) (({e} : Finset V) : Set V) :=
    (LocalAlgebraSanity.mem_localAlgebra_iff {e} _).2 ⟨_, SiteOperatorTest.pauliZ_eq_localOpOn e⟩
  have h1 := h.norm_lie_le (X := {x}) (Y := {y}) (r := dist x y) (by simp) (hmem x) (hmem y)
    (Real.pi / 4)
  have hX := PauliTest.pauliX_mem_unitary (ι := V)
  have hZ := PauliTest.pauliZ_mem_unitary (ι := V)
  rw [lie_heisenbergEvolution_mul (PauliTest.pauliX_mul_self x) (PauliTest.pauliX_mul_self y)
    (PauliTest.pauliX_mul_pauliX_comm x y) (PauliTest.pauliX_mul_pauliZ_comm hxy.symm)
    (PauliTest.pauliX_mul_pauliZ_comm hxy) (PauliTest.pauliZ_mul_pauliZ_comm x y)
    (PauliTest.pauliX_mul_pauliZ x) (PauliTest.pauliX_mul_pauliZ y), norm_smul,
    CStarRing.norm_of_mem_unitary (hZ x), CStarRing.norm_of_mem_unitary (hZ y),
    CStarRing.norm_of_mem_unitary (mul_mem (mul_mem (mul_mem (hX x) (hX y)) (hZ x)) (hZ y)),
    abs_of_pos (by positivity)] at h1
  simpa using h1

/-- The coupling `σˣ σˣ` of the first and the last qubit of a chain of qubits at `0, …, n + 1`. -/
noncomputable def endCoupling (n : ℕ) :
    EuclideanSpace ℂ (Finset.Icc 0 (n + 1) → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (Finset.Icc 0 (n + 1) → ZMod 2) :=
  pauliX ⟨0, by simp⟩ * pauliX ⟨n + 1, by simp⟩

/-- Non-example. When the first and the last qubit of a chain are coupled, no constants give a
Lieb–Robinson velocity for the chains of all lengths. -/
theorem exists_not_isLiebRobinsonVelocity (C : ℕ → ℕ → ℝ) (a v : ℝ) :
    ∃ n : ℕ, ¬ IsLiebRobinsonVelocity
      (fun S : Finset (Finset.Icc 0 (n + 1)) => localAlgebra (fun _ => ZMod 2) (S : Set _))
      (fun t => heisenbergEvolution (endCoupling n) t) C a v := by
  by_contra! h
  have h1 (n : ℕ) := two_le_of_isLiebRobinsonVelocity (by simp) (h n)
  have h2 : Filter.Tendsto (fun n : ℕ => C 1 1 * Real.exp (-a * ((n + 1 : ℝ) - v * (Real.pi / 4))))
      Filter.atTop (nhds (C 1 1 * 0)) := by
    refine (Real.tendsto_exp_atBot.comp ?_).const_mul _
    refine Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos (h 0).rate_pos) ?_
    exact Filter.tendsto_atTop_add_const_right _ _
      (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  rw [mul_zero] at h2
  have hd (n : ℕ) : dist (⟨0, by simp⟩ : Finset.Icc 0 (n + 1)) ⟨n + 1, by simp⟩ = n + 1 := by
    rw [dist_comm, Subtype.dist_eq, Nat.dist_eq]
    simpa using abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)
  have h3 : (2 : ℝ) ≤ 0 := ge_of_tendsto' h2 fun n => by simpa only [hd] using h1 n
  norm_num at h3

end Qubits

/-- A number above a Lieb–Robinson velocity is another one. -/
theorem isLiebRobinsonVelocity_mono {τ : ℝ → A → A} {C : ℕ → ℕ → ℝ} (hC : ∀ m n, 0 ≤ C m n)
    {a v w : ℝ} (h : IsLiebRobinsonVelocity 𝔄 τ C a v) (hvw : v ≤ w) :
    IsLiebRobinsonVelocity 𝔄 τ C a w where
  rate_pos := h.rate_pos
  nonneg := h.nonneg.trans hvw
  norm_lie_le hr b c hb hc t := by
    refine (h.norm_lie_le hr hb hc t).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (mul_nonneg (hC _ _) (by positivity)))
    nlinarith [mul_le_mul_of_nonneg_right hvw (abs_nonneg t), h.rate_pos]

/-- Example. When all observables commute nothing spreads, and `1` is a velocity. -/
theorem isLiebRobinsonVelocity_of_comm : IsLiebRobinsonVelocity
    (fun _ : Finset ℤ => (⊤ : StarSubalgebra ℂ ℂ)) (fun _ b => b) (fun _ _ => 1) 1 1 where
  rate_pos := one_pos
  nonneg := zero_le_one
  norm_lie_le _ b c _ _ t := by
    rw [(Commute.all b c).lie_eq, norm_zero]
    positivity

/-- Non-example. Then the bound also holds for `-1`, which is no velocity. -/
theorem not_isLiebRobinsonVelocity_neg : ¬ IsLiebRobinsonVelocity
    (fun _ : Finset ℤ => (⊤ : StarSubalgebra ℂ ℂ)) (fun _ b => b) (fun _ _ => 1) 1 (-1) := by
  intro h
  linarith [h.nonneg]

/-- Non-example. A bound that does not decay with the distance gives no velocity. -/
theorem not_isLiebRobinsonVelocity_rate : ¬ IsLiebRobinsonVelocity
    (fun _ : Finset ℤ => (⊤ : StarSubalgebra ℂ ℂ)) (fun _ b => b) (fun _ _ => 1) 0 1 :=
  fun h => h.rate_pos.false

section Support

open Quantum

variable [Fintype V] [DecidableEq V] {L : V → Type*} [∀ x, Fintype (L x)] [∀ x, DecidableEq (L x)]

/-- Agreement. In a finite spin system the bound with the constant `K min |X| |Y|` may be stated for
the supports of the observables and for the distance of the supports. -/
theorem isLiebRobinsonVelocity_iff_support
    (H : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) {K a v : ℝ} (hK : 0 ≤ K)
    (ha : 0 < a) (hv : 0 ≤ v) :
    IsLiebRobinsonVelocity (fun S : Finset V => localAlgebra L (S : Set V))
      (fun t => heisenbergEvolution H t) (fun m n => K * min m n) a v ↔
      ∀ (b c : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) (t : ℝ),
        ‖⁅heisenbergEvolution H t b, c⁆‖ ≤
          K * min (support b).ncard (support c).ncard * (‖b‖ * ‖c‖) *
            Real.exp (-a * ((⨅ p : support b × support c, dist (p.1 : V) p.2) - v * |t|)) := by
  have hbdd (b c : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)) :
      BddBelow (Set.range fun p : support b × support c => dist (p.1 : V) p.2) :=
    (Set.finite_range _).bddBelow
  constructor
  · intro h b c t
    have h1 := h.norm_lie_le (X := (Set.toFinite (support b)).toFinset)
      (Y := (Set.toFinite (support c)).toFinset) (b := b) (c := c)
      (fun x hx y hy => ciInf_le (hbdd b c) (⟨x, by simpa using hx⟩, ⟨y, by simpa using hy⟩))
      (show support b ⊆ _ by simp) (show support c ⊆ _ by simp) t
    simpa [← Set.ncard_eq_toFinset_card] using h1
  · intro h
    refine ⟨ha, hv, fun {X Y r} hr {b c} hb hc t => (h b c t).trans ?_⟩
    have hbX : support b ⊆ X := hb
    have hcY : support c ⊆ Y := hc
    have h4 : (support b).ncard ≤ X.card := by
      simpa using Set.ncard_le_ncard hbX X.finite_toSet
    have h5 : (support c).ncard ≤ Y.card := by
      simpa using Set.ncard_le_ncard hcY Y.finite_toSet
    by_cases h1 : Nonempty (support b × support c)
    · have h3 : r ≤ ⨅ p : support b × support c, dist (p.1 : V) p.2 :=
        le_ciInf fun p => hr _ (hbX p.1.2) _ (hcY p.2.2)
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.2 (min_le_min h4 h5)) hK) (by positivity))
        (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_nonneg _) (by positivity)
    · have h3 : min (support b).ncard (support c).ncard = 0 := by
        rw [nonempty_prod, not_and_or] at h1
        rcases h1 with h1 | h1 <;> simp [Set.not_nonempty_iff_eq_empty'.1 h1]
      rw [h3]
      simp only [Nat.cast_zero, mul_zero, zero_mul]
      positivity

end Support

end LiebRobinsonVelocitySanity

end Published.LatticeDynamics
