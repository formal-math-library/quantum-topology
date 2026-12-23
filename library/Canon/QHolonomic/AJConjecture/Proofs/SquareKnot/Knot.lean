import Canon.QHolonomic.AJConjecture.Proofs.SquareKnot.DoubleRoot
import Canon.Lemmas.Braid.BlockSum
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.ClosureComponents
import Canon.Lemmas.ColoredJones.BlockSum
import Canon.Lemmas.ColoredJones.KnotUniqueness
import Canon.Lemmas.ColoredJones.TrefoilSum
import Canon.Lemmas.QHolonomic.MirrorRecurrence
import Canon.Knot.Sphere

/-!
# The coloured Jones function of the square knot

The square knot is the closure of the block sum of the braid words `σ₀³` and `σ₀⁻³`. Its coloured
Jones function is, up to the quantum integer, the product of the trefoil sequence and its mirror
image; the trefoil sequence times `t ^ 2 - t ^ (-2)` and its mirror image form a mirror pair.
-/

open scoped Manifold LaurentPolynomial
open LaurentPolynomial (T)

namespace ConjectureProofs.AJ

/-- The braid word on three strands whose closure is the square knot. -/
def squareWord : List (Fin (1 + 1 + 1 - 1) × Bool) :=
  Braid.blockSum (m := 1) (n := 1) [(0, true), (0, true), (0, true)]
    [(0, false), (0, false), (0, false)]

/-- The square word closes to a knot. -/
theorem exists_squareKnot :
    ∃ (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1), Braid.IsClosedBraid squareWord K₀ :=
  Braid.ClosedBraid.exists_isClosedBraid_of_card squareWord (by decide +kernel)

/-- The variable `t` as a unit. -/
noncomputable def tUnit : Scalˣ := (LaurentPolynomial.isUnit_T 1).unit

/-- The value of `tUnit`. -/
theorem val_tUnit : (tUnit : Scal) = T 1 := IsUnit.unit_spec _

/-- The trefoil sequence times `t ^ 2 - t ^ (-2)`. -/
noncomputable def trefoilF (n : ℕ) : Scal :=
  (T 2 - T (-2)) * QHolonomic.trefoilSeq tUnit n

/-- The mirror image of `trefoilF`. -/
noncomputable def trefoilG (n : ℕ) : Scal := LaurentPolynomial.invert (trefoilF n)

/-- `t ^ 2 - t ^ (-2)` is not zero. -/
theorem T_sub_T_ne_zero : (T 2 - T (-2) : Scal) ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  exact absurd (T_injective h) (by norm_num)

/-- The trefoil sequences form a mirror pair. -/
theorem mirrorPair_trefoil : MirrorPair trefoilF trefoilG where
  mirror _ := rfl
  recF n := by
    have hy : ((tUnit⁻¹ : Scalˣ) : Scal) = T (-1) := by
      rw [← zpow_neg_one]; exact QHolonomic.laurent_val_zpow tUnit val_tUnit (-1)
    have ht2 : ((tUnit ^ 2 : Scalˣ) : Scal) = T 2 := by
      rw [Units.val_pow_eq_pow_val, val_tUnit, LaurentPolynomial.T_pow]; rfl
    have hs : ∀ k : ℕ, QHolonomic.trefoilSeq tUnit (k : ℤ) =
        T (2 - 2 * (k : ℤ)) * QHolonomic.trefoilCore (T (-4) : Scal) k := fun k => by
      rw [QHolonomic.trefoilSeq_natCast, hy, ht2, LaurentPolynomial.T_pow,
        LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
      congr 2
      push_cast
      ring
    have hc := QHolonomic.trefoilCore_succ (T (-4) : Scal) n
    have hg := mul_neg_geom_sum (T (-4) : Scal) (2 * n + 1)
    have hb : ev n beta = T (10 * (n : ℤ) + 2) - T (2 * (n : ℤ) - 2) := by
      simp only [beta, map_sub, map_mul, map_pow, ev_C, ev_X, LaurentPolynomial.T_pow,
        ← LaurentPolynomial.T_add]
      push_cast
      ring_nf
    have e1 : T (12 * (n : ℤ)) * ((T 2 - T (-2)) * T (2 - 2 * ((n + 1 : ℕ) : ℤ))) =
        (T (10 * (n : ℤ) + 2) : Scal) * (1 - T (-4)) := by
      simp only [mul_sub, sub_mul, mul_one, ← LaurentPolynomial.T_add]
      push_cast
      ring_nf
    have e2 : (T (10 * (n : ℤ) + 2) : Scal) * (T (-4)) ^ (3 * n + 1) =
        T (-6) * (T (2 - 2 * (n : ℤ)) * T 2) * T 0 := by
      simp only [LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
      congr 1
      push_cast
      ring
    have e3 : (T (10 * (n : ℤ) + 2) : Scal) * T (-4) ^ (2 * n + 1) = T (2 * (n : ℤ) - 2) := by
      simp only [LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
      congr 1
      push_cast
      ring
    have e4 : (T 2 : Scal) * (1 - T (-4)) = T 2 - T (-2) := by
      rw [mul_sub, mul_one, ← LaurentPolynomial.T_add]; rfl
    rw [trefoilF, trefoilF, hs, hs, hb]
    rw [LaurentPolynomial.T_zero] at e2
    linear_combination QHolonomic.trefoilCore (T (-4) : Scal) (n + 1) * e1
      + T (10 * (n : ℤ) + 2) * (1 - T (-4)) * hc + T (10 * (n : ℤ) + 2) * hg
      - (1 - T (-4)) * QHolonomic.trefoilCore (T (-4) : Scal) n * e2 - e3
      - T (-6) * T (2 - 2 * (n : ℤ)) * QHolonomic.trefoilCore (T (-4) : Scal) n * e4
  noFirstOrder γ₀ γ₁ N h := by
    have key := QHolonomic.eq_zero_of_trefoil_firstOrder tUnit val_tUnit
      ((∏ k ∈ Finset.range N, (Polynomial.X - Polynomial.C (T (2 * (k : ℤ))))) * γ₀)
      ((∏ k ∈ Finset.range N, (Polynomial.X - Polynomial.C (T (2 * (k : ℤ))))) * γ₁) fun n => by
      rw [QHolonomic.laurent_val_zpow tUnit val_tUnit, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_prod]
      by_cases hn : n < N
      · rw [Finset.prod_eq_zero (Finset.mem_range.mpr hn) (by simp)]
        ring
      · have a := h n (by omega)
        simp only [ev, Polynomial.coe_evalRingHom, trefoilF, Nat.cast_succ] at a
        have b : Polynomial.eval (T (2 * (n : ℤ))) γ₀ * QHolonomic.trefoilSeq tUnit n +
            Polynomial.eval (T (2 * (n : ℤ))) γ₁ * QHolonomic.trefoilSeq tUnit (n + 1) = 0 :=
          (mul_eq_zero.mp (show (T 2 - T (-2) : Scal) * _ = 0 by
            linear_combination a)).resolve_left T_sub_T_ne_zero
        linear_combination (∏ k ∈ Finset.range N, Polynomial.eval (T (2 * (n : ℤ)))
          (Polynomial.X - Polynomial.C (T (2 * (k : ℤ))))) * b
    have hp : (∏ k ∈ Finset.range N,
        (Polynomial.X - Polynomial.C (T (2 * (k : ℤ)) : Scal))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => Polynomial.X_sub_C_ne_zero _
    exact ⟨(mul_eq_zero.mp key.1).resolve_left hp, (mul_eq_zero.mp key.2).resolve_left hp⟩

/-- The coloured Jones function of the square word, times the factor that clears the quantum
integer, is minus the product of the pair. -/
theorem wordFunction_squareWord (n : ℕ) :
    ColoredJones.wordFunction ℚ (1 + 1 + 1) squareWord n *
        ((T (2 * (n : ℤ)) ^ 2 - 1) * (T 2 - T (-2))) =
      -(trefoilF n * trefoilG n * T (2 * (n : ℤ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [trefoilF, trefoilG, ColoredJones.wordFunction, QHolonomic.trefoilSeq]
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℤ[T;T⁻¹] →+* Scal,
      Θ = LaurentPolynomial.eval₂ (Int.castRingHom Scal) (LaurentPolynomial.isUnit_T (-1)).unit :=
    ⟨_, rfl⟩
  have hw : ∀ (m : ℕ) (w : List (Fin (m + 1 - 1) × Bool)),
      ColoredJones.wordFunction ℚ (m + 1) w n = Θ (ColoredJones.unnormalized n (m + 1) w) :=
    fun m w => by
      rw [ColoredJones.wordFunction, Int.sign_natCast_of_ne_zero (by omega), one_smul,
        Int.natAbs_natCast, hΘ]
  have hf : Θ (ColoredJones.unnormalized n (1 + 1) [(0, true), (0, true), (0, true)]) =
      QHolonomic.trefoilSeq tUnit n := by
    rw [← hw]
    exact congrFun (ColoredJones.wordFunction_rightTrefoil tUnit val_tUnit) n
  have hg : Θ (ColoredJones.unnormalized n (1 + 1) [(0, false), (0, false), (0, false)]) =
      LaurentPolynomial.invert (QHolonomic.trefoilSeq tUnit n) := by
    rw [← hw, ← hf, ← hw, ← ColoredJones.wordFunction_mirror]
    rfl
  have hq : Θ (QuantumGroup.qInt ColoredJones.v n) * (T 2 - T (-2)) =
      T (2 * (n : ℤ)) - T (-(2 * (n : ℤ))) := by
    have a := congrArg Θ (QuantumGroup.sub_inv_mul_qInt ColoredJones.v (n : ℤ))
    have v1 : ((ColoredJones.v : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 2 := by
      simpa using ColoredJones.val_v_zpow 1
    have v2 : ((ColoredJones.v⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-2) := by
      simpa using ColoredJones.val_v_zpow (-1)
    rw [v1, v2] at a
    simp only [map_mul, map_sub, ColoredJones.val_v_zpow, mul_neg, hΘ,
      LaurentPolynomial.eval₂_T] at a ⊢
    have u : ∀ k : ℤ, (((LaurentPolynomial.isUnit_T (-1)).unit ^ k : Scalˣ) : Scal) = T (-k) :=
      fun k => by
        rw [← LaurentPolynomial.eval₂_T (Int.castRingHom Scal)]
        exact ColoredJones.eval₂_unit_T_neg_one_T ℚ k
    simp only [u, neg_neg] at a
    linear_combination -a
  have hJ : ColoredJones.wordFunction ℚ (1 + 1 + 1) squareWord n *
      Θ (QuantumGroup.qInt ColoredJones.v n) =
        QHolonomic.trefoilSeq tUnit n *
          LaurentPolynomial.invert (QHolonomic.trefoilSeq tUnit n) := by
    rw [hw, squareWord, ColoredJones.unnormalized_succ n (1 + 1), ColoredJones.normalized_blockSum,
      ← hg, ← hf, ColoredJones.unnormalized_succ n 1, ColoredJones.unnormalized_succ n 1, map_mul,
      map_mul, map_mul, map_mul]
    ring
  have e : (T (2 * (n : ℤ)) : Scal) ^ 2 - 1 =
      T (2 * (n : ℤ)) * (T (2 * (n : ℤ)) - T (-(2 * (n : ℤ)))) := by
    rw [mul_sub, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero, sq, ← LaurentPolynomial.T_add]
  rw [trefoilG, trefoilF, map_mul, map_sub, LaurentPolynomial.invert_T,
    LaurentPolynomial.invert_T, neg_neg]
  linear_combination T (2 * (n : ℤ)) * (T 2 - T (-2)) ^ 2 * hJ
    + (ColoredJones.wordFunction ℚ (1 + 1 + 1) squareWord n * (T 2 - T (-2))) * e
    - ColoredJones.wordFunction ℚ (1 + 1 + 1) squareWord n * T (2 * (n : ℤ)) * (T 2 - T (-2)) * hq

end ConjectureProofs.AJ
