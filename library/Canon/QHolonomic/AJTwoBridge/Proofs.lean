import Canon.QHolonomic.AJTwoBridge.Statements
import Canon.Bridge.Proofs.Knot.DoubleTwist
import Canon.Bridge.Proofs.Knot.TwoBridgeRational
import Canon.Bridge.Proofs.QHolonomic.AJTwoBridgeCore
import Canon.Lemmas.APolynomial.Knot
import Canon.Lemmas.Manifold3.LensSpace.Homeomorph

/-!
# The AJ conjecture for two-bridge knots: proof

The theorem of Lê is proved in the other part of the library for knots of period one. A two-bridge knot of
the sphere is the image of such a knot of the same type `p, ±m`, and conversely; the names
`b(p, m)` and `b(p, -m)` are the same, since the lens spaces `L(p, m)` and `L(p, -m)` are
homeomorphic.
-/

open scoped Manifold

namespace QHolonomic

/-- The knot `b(p, m)` is also `b(p, -m)`. -/
theorem isTwoBridge_of_isTwoBridge_neg
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p : ℕ} {m : ℤ}
    (h : Knot.IsTwoBridge p (-m) K) : Knot.IsTwoBridge p m K := by
  obtain ⟨hc, K₀, hK, hb, π, hπ⟩ := h
  obtain ⟨e, -⟩ := Manifold3.ComplexSphere.exists_homeomorph_of_modEq_neg
    (isQuotientMap_quotient_mk' : Topology.IsQuotientMap (Manifold3.LensSpace.mk p (-m)))
    (isQuotientMap_quotient_mk' : Topology.IsQuotientMap (Manifold3.LensSpace.mk p m))
    (Circle.exp_two_pi_div_pow_self p) (fun _ _ => Quotient.eq) (fun _ _ => Quotient.eq)
    (show m ≡ - -m [ZMOD p] by rw [neg_neg])
  exact ⟨by simpa using hc.neg_right, K₀, hK, hb, π ∘ e.symm,
    BranchedCover.isDoubleBranchedCover_comp_homeomorph hπ e.symm⟩

/- With the imports of this file Lean finds other instances than the statement file does for
`IsDomain ℂ`, for unique sums in `ℤ` and for the faithful action of `ℂ[t, t⁻¹]` on itself. The
instances of the statement file get priority, so that the theorem below has the type of the
statement term for term. -/
attribute [local instance 2000] instIsDomain TwoUniqueSums.of_covariant_left
  Module.Free.instFaithfulSMulOfNontrivial Module.Free.self

open LaurentPolynomial in
/-- The theorem of Lê on the AJ conjecture for two-bridge knots and twist knots.

Route: the degree bound, the zero set and the AJ property are
`Canon.KnotPolynomial.aj_twoBridge_proved`, which follows the source: the skein module of a
two-bridge knot exterior is finite over the polynomials in the meridian
(`Canon.Link.IsTwoBridgeOfType.exists_finite_aeval_meridian`), and relations in it give recurrences
of the coloured Jones function. The theorems that the source cites are proved as well: on the skein
module at `t = -1` (Bullock, Przytycki and Sikora) `Canon.Knot.exists_span_twoBridge`, on the
recurrences (Frohman, Gelca and Lofaro, Garoufalidis) `Canon.Knot.exists_annihilator_coloredJones`,
on the root `L = 1` (Melvin and Morton) `Canon.eval_one_reduceAtNegOne`, on the degree by adequate
diagrams `Canon.two_le_natDegree_of_isAdequate`, and on the A-polynomials of twist knots (Hoste and
Shanahan) `Canon.CharacterVariety.TwistKnot.exists_isReducedKnotAPolynomial`. The results are
carried to knots of the sphere by `le_twoBridge_of_isTwoBridgeOfType` and
`le_twistKnot_of_isTwistKnot`. That the recurrence ideal is not zero, the theorem of Garoufalidis
and Lê, is `ColoredJones.recurrenceIdeal_wordFunction_ne_bot`. Schubert's description of two-bridge
knots, which the source takes for granted, is `Knot.IsTwoBridge.exists_isTwoBridgeOfType` and, by
the double branched cover, `Knot.isTwoBridge_toSphere_of_isTwoBridgeOfType`.
Departure: the freeness of the skein module is not used, finiteness and the localisation at
`t = -1` suffice; the twist knots are reached through their double twist diagrams
(`Knot.IsDoubleTwist.exists_knot_isotopicB_toSphere`). -/
theorem aj_twoBridge_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (t : ℂ[T;T⁻¹]ˣ) (ht : (t : ℂ[T;T⁻¹]) = T 1) :
    (∃ J : ℤ → ℂ[T;T⁻¹], ColoredJones.IsJonesFunction K J) ∧
    (∀ J : ℤ → ℂ[T;T⁻¹], ColoredJones.IsJonesFunction K J →
      (∃ P : Skein.QuantumTorus ℂ[T;T⁻¹] t Skein.detForm, P ≠ 0 ∧ P ∈ recurrenceIdeal t J) ∧
      ∃ α : Polynomial (Polynomial ℂ[T;T⁻¹]), IsRecurrencePolynomial t J α) ∧
    (∃ (x : K.complement) (μ ℓ : FundamentalGroup K.complement x),
      Knot.IsPeripheralPair K μ ℓ) ∧
    (∃ A₀ : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K ((MvPolynomial.X 0 - 1) * A₀)) ∧
    ∀ J : ℤ → ℂ[T;T⁻¹], ColoredJones.IsJonesFunction K J →
    ∀ α : Polynomial (Polynomial ℂ[T;T⁻¹]), IsRecurrencePolynomial t J α →
    ∀ A₀ : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K ((MvPolynomial.X 0 - 1) * A₀) →
    (∀ (p : ℕ) (b : ℤ), Odd p → Odd b → 0 < b → b < p → Knot.IsTwoBridge p b K →
      α.natDegree ≤ (p + 1) / 2 ∧
      (∃ I : Ideal (MvPolynomial (Fin 2) ℂ),
        MvPolynomial.zeroLocus ℂ I ⊆ MvPolynomial.zeroLocus ℂ
          (Ideal.span {MvPolynomial.map (Int.castRingHom ℂ) ((MvPolynomial.X 0 - 1) * A₀)}) ∧
        IsMEssentiallyEqualSet
          {v : Fin 2 → ℂ | Polynomial.evalEval (v 1) (v 0)
            (α.map (Polynomial.mapRingHom (eval₂ (RingHom.id ℂ) (-1)))) = 0}
          (MvPolynomial.zeroLocus ℂ I)) ∧
      (Irreducible A₀ → A₀.degreeOf 0 = (p - 1) / 2 →
        IsMEssentiallyEqual
          (α.map (Polynomial.mapRingHom (eval₂ (RingHom.id ℂ) (-1))))
          (MvPolynomial.aeval ![Polynomial.X, Polynomial.C Polynomial.X]
            ((MvPolynomial.X 0 - 1) * A₀)))) ∧
    (∀ k : ℤ, Knot.IsTwistKnot k K ∨ Knot.IsDoubleTwist (-2) (-(2 * k)) K →
      ¬ K.IsotopicB Knot.unknot.toSphere →
      (∃ (p : ℕ) (b : ℤ), Odd p ∧ Odd b ∧ 0 < b ∧ b < p ∧ Knot.IsTwoBridge p b K ∧
        Irreducible A₀ ∧ A₀.degreeOf 0 = (p - 1) / 2) ∧
      IsMEssentiallyEqual
        (α.map (Polynomial.mapRingHom (eval₂ (RingHom.id ℂ) (-1))))
        (MvPolynomial.aeval ![Polynomial.X, Polynomial.C Polynomial.X]
          ((MvPolynomial.X 0 - 1) * A₀))) := by
  refine ⟨ColoredJones.exists_isJonesFunction ℂ K, fun J hJ => hJ.exists_recurrence t ht,
    Knot.exists_basePoint_isPeripheralPair K, Knot.exists_isAPolynomial_X_sub_one_mul K,
    fun J hJ α hα A₀ hA => ⟨?_, ?_⟩⟩
  · intro p b hp _ _ _ h
    obtain ⟨-, K₀, m, hiso, hm, hmp, htype⟩ := h.exists_isTwoBridgeOfType hp
    exact le_twoBridge_of_isTwoBridgeOfType hiso hp hm hmp htype hJ ht hα hA
  · intro k h hu
    obtain ⟨K₀, hiso, h'⟩ : ∃ K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsotopicB K₀.toSphere ∧ K₀.toPeriodOneKnot.IsTwistKnot := by
      rcases h with h | h
      · obtain ⟨K₀, hiso, h'⟩ := Knot.IsDoubleTwist.exists_knot_isotopicB_toSphere
          (show Knot.IsDoubleTwist 2 (2 * k) K from h)
        exact ⟨K₀, hiso, 2 * k, .inl h'⟩
      · obtain ⟨K₀, hiso, h'⟩ := h.exists_knot_isotopicB_toSphere
        exact ⟨K₀, hiso, -(2 * k), .inr h'⟩
    have hu' : ¬ K₀.toPeriodOneKnot.1.IsUnknot := fun hun =>
      hu (hiso.trans (Knot.Link.isotopic_toSphere_iff.2 (Knot.Link.isUnknot_toPeriodOne_iff.1 hun)))
    obtain ⟨⟨p, m, hp, hm, hmp, htype, hirr, hdeg⟩, hAJ⟩ :=
      le_twistKnot_of_isTwistKnot hiso h' hu' hJ ht hα hA
    have h1 : 1 < p := lt_of_le_of_lt hm.pos hmp
    have hK : Knot.IsTwoBridge p m K := by
      obtain ⟨hc, K₁, hK₁, hb, π, hπ⟩ : Knot.IsTwoBridge p m K₀.toSphere := by
        rcases htype with h₁ | h₁
        · exact Knot.isTwoBridge_toSphere_of_isTwoBridgeOfType h1 hp h₁
        · exact isTwoBridge_of_isTwoBridge_neg
            (Knot.isTwoBridge_toSphere_of_isTwoBridgeOfType h1 hp h₁)
      exact ⟨hc, K₁, hiso.trans hK₁, hb, π, hπ⟩
    exact ⟨⟨p, m, hp, by exact_mod_cast hm, by exact_mod_cast hm.pos, by exact_mod_cast hmp, hK,
      hirr, hdeg⟩, hAJ⟩

end QHolonomic
