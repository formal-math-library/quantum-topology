import Canon.QHolonomic.AJConjecture.Statements
import Canon.QHolonomic.AJConjecture.Proofs.SquareKnot.Knot

/-!
# The square knot shows that the AJ conjecture, as we formalise it, fails in Lean with multiplicities

For the square knot every recurrence of the coloured Jones function has, at `q ^ (1 / 2) = 1`,
the root `L = 1` with multiplicity at least two: the classical roots of the two mirror summands
are inverse to each other, so their product meets the root of the abelian representations. The
A-polynomial `(L - 1) A₀` has no repeated factor, so `A₀` does not vanish at `L = 1`, and the
specialised recurrence polynomial cannot be a multiple of `(L - 1) B` by a polynomial in `M`.
The statement `QHolonomic.aj_conjecture` compares the factors of the two without multiplicities.

* `ConjectureProofs.AJ.not_aj_conjecture`: Lean contradicts our formal reading that for all knots the two sides agree
  with multiplicities.

Xingru Zhang found repeated factors first (arXiv 2603.10235).
-/

open scoped Manifold

namespace ConjectureProofs.AJ

open Polynomial

/-- The substitution of `t ^ 2` for the Laurent variable. -/
noncomputable def squareVar : Scal →+* Scal :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C : ℚ →+* Scal) (tUnit ^ 2)

/-- The substitution doubles the exponents. -/
theorem squareVar_T (k : ℤ) : squareVar (LaurentPolynomial.T k) = LaurentPolynomial.T (2 * k) := by
  rw [squareVar, LaurentPolynomial.eval₂_T, ← zpow_natCast, ← zpow_mul,
    QHolonomic.laurent_val_zpow tUnit val_tUnit]
  rfl

/-- The substitution is invisible at `t = 1`. -/
theorem evalOne_squareVar (x : Scal) :
    LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 (squareVar x) =
      LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 x := by
  induction x using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n a => simp [squareVar_T, show squareVar (LaurentPolynomial.C a) =
      LaurentPolynomial.C a from LaurentPolynomial.eval₂_C _ _ a]

/-- A polynomial in `L` is `∑ e_j L ^ j`; the values of it and of its derivative at `L = 1`. -/
theorem eval_one_eq_sum {E : ℚ[X][X]} {d : ℕ} (hd : E.natDegree ≤ d) :
    E.eval 1 = ∑ j ∈ Finset.range (d + 1), E.coeff j ∧
      E.derivative.eval 1 = ∑ j ∈ Finset.range (d + 1), (j : ℚ[X]) * E.coeff j := by
  constructor
  · rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
    simp
  · conv_lhs => rw [E.as_sum_range' (d + 1) (Nat.lt_succ_of_le hd)]
    rw [map_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [derivative_monomial, mul_comm]

/-- **The specialised recurrence polynomial of the square knot has the double root `L = 1`.** -/
theorem squareKnot_double_root {J : ℤ → Scal}
    (hJ : ∀ n, squareVar (J n) = ColoredJones.wordFunction ℚ (1 + 1 + 1) squareWord n)
    {α : Scal[X][X]} (hα : QHolonomic.IsRecurrencePolynomial tUnit J α) :
    (α.map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℚ) 1))).eval 1 = 0 ∧
      (α.map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℚ) 1))).derivative.eval 1 = 0 := by
  obtain ⟨-, ⟨s, hs, hrec⟩, -⟩ := (QHolonomic.isRecurrencePolynomial_iff_forall_eval _ _ _).mp hα
  -- beyond the roots of `s` the recurrence holds
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n, N ≤ n → ev n s ≠ 0 := by
    have hfin : {n : ℕ | ev n s = 0}.Finite := by
      refine ((Polynomial.finite_setOfPred_isRoot hs).preimage
        (f := fun n : ℕ => (LaurentPolynomial.T (2 * (n : ℤ)) : Scal)) ?_).subset
          fun n hn => by simpa [ev] using hn
      intro a _ b _ hab
      have := T_injective hab
      omega
    obtain ⟨b, hb⟩ := hfin.bddAbove
    exact ⟨b + 1, fun n hn h0 => by have := hb h0; omega⟩
  obtain ⟨d, hd⟩ : ∃ d, d = α.natDegree := ⟨_, rfl⟩
  have hrel : ∀ n, N ≤ n → ∑ j ∈ Finset.range (d + 1),
      ev n (expand Scal 2 ((α.coeff j).map squareVar)) *
        ColoredJones.wordFunction ℚ (1 + 1 + 1) squareWord ((n + j : ℕ) : ℤ) = 0 := by
    intro n hn
    have a := hrec (n : ℤ)
    rw [QHolonomic.laurent_val_zpow tUnit val_tUnit] at a
    have b := (mul_eq_zero.mp a).resolve_left (by simpa [ev] using hN n hn)
    rw [α.sum_over_range (fun _ => by simp), ← hd] at b
    have c := congrArg squareVar b
    rw [map_sum, map_zero] at c
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) c
    rw [map_mul, hJ, Nat.cast_add]
    congr 1
    simp only [ev, coe_evalRingHom, expand_eval, LaurentPolynomial.T_pow]
    rw [← eval₂_at_apply, eval_map, squareVar_T]
    congr 2
  -- pass to the product of the mirror pair
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℕ → Scal[X], ∀ j, γ j =
      expand Scal 2 ((α.coeff j).map squareVar) * C (LaurentPolynomial.T (2 * (j : ℤ))) *
        ∏ i ∈ (Finset.range (d + 1)).erase j,
          (C (LaurentPolynomial.T (4 * (i : ℤ))) * X ^ 2 - 1) :=
    ⟨_, fun _ => rfl⟩
  have hclass : ∀ j ∈ Finset.range (d + 1), atOne (γ j) =
      (X ^ 2 - 1) ^ d *
        expand ℚ 2 ((α.coeff j).map (LaurentPolynomial.eval₂ (RingHom.id ℚ) 1)) := by
    intro j hj
    rw [hγdef, map_mul, map_mul, map_prod, Finset.prod_congr rfl fun (i : ℕ) _ => show
      atOne (C (LaurentPolynomial.T (4 * (i : ℤ))) * X ^ 2 - 1) = (X ^ 2 - 1 : ℚ[X]) by simp,
      Finset.prod_const, Finset.card_erase_of_mem hj, Finset.card_range, Nat.add_sub_cancel,
      atOne_C, evalOne_T, C_1, mul_one, atOne, coe_mapRingHom, map_expand, Polynomial.map_map,
      show (LaurentPolynomial.eval₂ (RingHom.id ℚ) 1).comp squareVar =
        LaurentPolynomial.eval₂ (RingHom.id ℚ) 1 from RingHom.ext evalOne_squareVar, mul_comm]
  obtain ⟨h1, h2⟩ := mirrorPair_trefoil.double_root d N γ fun n hn => by
    have hT : (LaurentPolynomial.T (2 * (n : ℤ)) : Scal) ≠ 0 :=
      (LaurentPolynomial.isUnit_T _).ne_zero
    apply mul_left_cancel₀ hT
    rw [mul_zero, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_)
      (show ∑ j ∈ Finset.range (d + 1), -((∏ i ∈ Finset.range (d + 1),
          ev n (C (LaurentPolynomial.T (4 * (i : ℤ))) * X ^ 2 - 1)) *
        (LaurentPolynomial.T 2 - LaurentPolynomial.T (-2)) *
          (ev n (expand Scal 2 ((α.coeff j).map squareVar)) *
            ColoredJones.wordFunction ℚ (1 + 1 + 1) squareWord ((n + j : ℕ) : ℤ))) = 0 by
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hrel n hn, mul_zero, neg_zero])
    rw [hγdef, map_mul, map_mul, map_prod, ev_C,
      ← Finset.mul_prod_erase (Finset.range (d + 1)) _ hj]
    have w := wordFunction_squareWord (n + j)
    have e1 : (LaurentPolynomial.T (2 * ((n + j : ℕ) : ℤ)) : Scal) =
        LaurentPolynomial.T (2 * (n : ℤ)) * LaurentPolynomial.T (2 * (j : ℤ)) := by
      rw [← LaurentPolynomial.T_add]
      congr 1
      push_cast
      ring
    have e2 : ev n (C (LaurentPolynomial.T (4 * (j : ℤ))) * X ^ 2 - 1) =
        LaurentPolynomial.T (2 * ((n + j : ℕ) : ℤ)) ^ 2 - 1 := by
      simp only [map_sub, map_mul, map_pow, map_one, ev_C, ev_X, LaurentPolynomial.T_pow,
        ← LaurentPolynomial.T_add]
      congr 2
      push_cast
      ring
    rw [e2]
    rw [e1] at w ⊢
    linear_combination (ev n (expand Scal 2 ((α.coeff j).map squareVar)) *
      ∏ i ∈ (Finset.range (d + 1)).erase j,
        ev n (C (LaurentPolynomial.T (4 * (i : ℤ))) * X ^ 2 - 1)) * w
  have hP : ((X : ℚ[X]) ^ 2 - 1) ^ d ≠ 0 := pow_ne_zero _ fun h => by
    have := congrArg (eval (0 : ℚ)) h
    simp at this
  rw [Finset.sum_congr rfl hclass, ← Finset.mul_sum, ← map_sum] at h1
  rw [Finset.sum_congr rfl fun (j : ℕ) hj => show ((j : ℕ) : ℚ[X]) * atOne (γ j) =
      (X ^ 2 - 1) ^ d * expand ℚ 2
        (((j : ℕ) : ℚ[X]) * (α.coeff j).map (LaurentPolynomial.eval₂ (RingHom.id ℚ) 1)) by
      rw [hclass j hj, map_mul, map_natCast]
      ring,
    ← Finset.mul_sum, ← map_sum] at h2
  obtain ⟨e1, e2⟩ := eval_one_eq_sum
    (E := α.map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℚ) 1))) (d := d)
    (natDegree_map_le.trans hd.ge)
  simp only [coeff_map, coe_mapRingHom] at e1 e2
  exact ⟨e1.trans (expand_injective two_pos
      (((mul_eq_zero.mp h1).resolve_left hP).trans (map_zero _).symm)),
    e2.trans (expand_injective two_pos
      (((mul_eq_zero.mp h2).resolve_left hP).trans (map_zero _).symm))⟩

/-- If `A (1, M) = 0`, then `L - 1` divides `A` over `ℂ`. -/
theorem X_sub_one_dvd (A : MvPolynomial (Fin 2) ℤ)
    (h : MvPolynomial.aeval ![(1 : ℚ[X]), X] A = 0) :
    MvPolynomial.X 0 - 1 ∣ MvPolynomial.map (Int.castRingHom ℂ) A := by
  let ψ : MvPolynomial (Fin 2) ℤ →+* MvPolynomial (Fin 2) ℂ :=
    (Polynomial.eval₂RingHom (MvPolynomial.C.comp (algebraMap ℚ ℂ)) (MvPolynomial.X 1)).comp
      (MvPolynomial.aeval ![(1 : ℚ[X]), X]).toRingHom
  have key : ∀ p : MvPolynomial (Fin 2) ℤ,
      MvPolynomial.X 0 - 1 ∣ MvPolynomial.map (Int.castRingHom ℂ) p - ψ p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [ψ]
    | add f g hf hg =>
      rw [map_add, map_add, add_sub_add_comm]
      exact dvd_add hf hg
    | mul_X f i hf =>
      rw [map_mul, map_mul, MvPolynomial.map_X]
      have hi : MvPolynomial.X 0 - 1 ∣
          (MvPolynomial.X i : MvPolynomial (Fin 2) ℂ) - ψ (MvPolynomial.X i) := by
        fin_cases i <;> simp [ψ]
      have := dvd_add (hf.mul_right (MvPolynomial.X i)) (hi.mul_left (ψ f))
      rwa [show (MvPolynomial.map (Int.castRingHom ℂ) f - ψ f) * MvPolynomial.X i +
          ψ f * (MvPolynomial.X i - ψ (MvPolynomial.X i)) =
        MvPolynomial.map (Int.castRingHom ℂ) f * MvPolynomial.X i -
          ψ f * ψ (MvPolynomial.X i) by ring] at this
  have h0 : ψ A = 0 := by simp [ψ, h]
  simpa [h0] using key A

open LaurentPolynomial in
/-- **The AJ conjecture with multiplicities fails as we read it.** Lean contradicts our formal reading that for every knot of the
3-sphere the recurrence polynomial specialised at `q ^ (1 / 2) = 1` is the product of `(L - 1) B`
and a polynomial in `M`: this fails for the square knot, the connected sum of the two trefoils. The
specialised recurrence polynomial has there the root `L = 1` twice, and an A-polynomial has no
repeated factor. -/
theorem not_aj_conjecture :
    ¬ ∀ (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (t : ℚ[T;T⁻¹]ˣ) (_ : (t : ℚ[T;T⁻¹]) = T 1),
    (∃ J : ℤ → ℚ[T;T⁻¹],
      ColoredJones.IsJonesFunction K (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n))) ∧
    (∀ J : ℤ → ℚ[T;T⁻¹],
      ColoredJones.IsJonesFunction K (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
      (∃ P : Skein.QuantumTorus ℚ[T;T⁻¹] t Skein.detForm,
        P ≠ 0 ∧ P ∈ QHolonomic.recurrenceIdeal t J) ∧
      ∃ α : Polynomial (Polynomial ℚ[T;T⁻¹]), QHolonomic.IsRecurrencePolynomial t J α) ∧
    (∃ (x : K.complement) (μ ℓ : FundamentalGroup K.complement x),
      Knot.IsPeripheralPair K μ ℓ) ∧
    (∃ A₀ : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K ((MvPolynomial.X 0 - 1) * A₀)) ∧
    ∀ J : ℤ → ℚ[T;T⁻¹],
      ColoredJones.IsJonesFunction K (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
      ∀ α : Polynomial (Polynomial ℚ[T;T⁻¹]), QHolonomic.IsRecurrencePolynomial t J α →
        ∀ A₀ : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K ((MvPolynomial.X 0 - 1) * A₀) →
          ∃ B : Polynomial (Polynomial ℚ),
            B.map (Polynomial.expand ℚ 2 : Polynomial ℚ →+* Polynomial ℚ) =
                MvPolynomial.aeval
                  ![(Polynomial.X : Polynomial (Polynomial ℚ)), Polynomial.C Polynomial.X] A₀ ∧
              ∃ c : Polynomial ℚ, c ≠ 0 ∧
                α.map (Polynomial.mapRingHom (eval₂ (RingHom.id ℚ) 1)) =
                  Polynomial.C c * ((Polynomial.X - 1) * B) := by
  intro H
  obtain ⟨K₀, hK₀⟩ := exists_squareKnot
  obtain ⟨⟨J, hJ⟩, hrec, -, ⟨A₀, hA⟩, hAJ⟩ := H K₀.toSphere tUnit val_tUnit
  obtain ⟨-, α, hα⟩ := hrec J hJ
  obtain ⟨B, hB, c, hc, hprod⟩ := hAJ J hJ α hα A₀ hA
  have hw := hJ.eq_wordFunction (Knot.Link.IsotopicB.refl _)
    (w := squareWord) ⟨squareWord, K₀, rfl, hK₀, Knot.Link.IsotopicB.refl _⟩
  obtain ⟨-, h'⟩ := squareKnot_double_root (J := J) (fun n => congrFun hw n) hα
  rw [hprod] at h'
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
    sub_self, sub_zero, zero_mul, add_zero, zero_add, one_mul,
    mul_eq_zero, hc, false_or] at h'
  -- hence `A₀ (1, M) = 0`
  have hA1 : MvPolynomial.aeval ![(1 : Polynomial ℚ), Polynomial.X] A₀ = 0 := by
    have e := congrArg (Polynomial.eval 1) hB
    rw [Polynomial.eval_one_map, h', map_zero] at e
    rw [e]
    symm
    have hom : (Polynomial.evalRingHom (1 : Polynomial ℚ)).comp
        (MvPolynomial.aeval (R := ℤ) ![(Polynomial.X : Polynomial (Polynomial ℚ)),
          Polynomial.C Polynomial.X]).toRingHom =
        (MvPolynomial.aeval (R := ℤ) ![(1 : Polynomial ℚ), Polynomial.X]).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp
      · intro i; fin_cases i <;> simp
    exact congrArg (fun φ : MvPolynomial (Fin 2) ℤ →+* Polynomial ℚ => φ A₀) hom
  -- so the A-polynomial would have a repeated factor
  obtain ⟨x, μ, ℓ, -, -, hsq, -⟩ := hA
  have hu := hsq (MvPolynomial.X 0 - 1) (by
    rw [map_mul, map_sub, map_one, MvPolynomial.map_X]
    exact mul_dvd_mul_left _ (X_sub_one_dvd A₀ hA1))
  have := hu.map (MvPolynomial.eval ![(1 : ℂ), 0])
  simp at this

end ConjectureProofs.AJ

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
