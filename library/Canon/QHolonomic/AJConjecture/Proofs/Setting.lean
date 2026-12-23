import Canon.Bridge.Proofs.QHolonomic.Common
import Canon.Lemmas.APolynomial.PeripheralLift
import Canon.Lemmas.AlgebraicSet.PlaneVanishing
import Canon.Lemmas.FurtherTheory.LinkAugmentation.TwoVariables
import Canon.Lemmas.HomogeneousBraid.HalfVariable
import Canon.Lemmas.QHolonomic.SquaredVariable

/-!
# The setting of the AJ conjecture

`QHolonomic.aj_conjecture` compares, for a knot in the 3-sphere, the recurrence polynomial of the
coloured Jones function at `q ^ (1 / 2) = 1` with the A-polynomial.  This file proves for every
knot what must be there before the two can be compared: the coloured Jones function in the
variable `q ^ (1 / 2)`, a nonzero recurrence and a recurrence polynomial, a meridian with a
longitude, the A-polynomial with its factor `L - 1`, and that the A-polynomial is a polynomial in
`M ^ 2`.  What it leaves open is the comparison of the irreducible factors.

* `ConjectureProofs.AJ.negSecond_eq_self`: the A-polynomial is even in the eigenvalue of the
  meridian, since representations may be multiplied by a character with values `±1`.
* `ConjectureProofs.AJ.exists_setting`: the setting, for every knot.
-/

open scoped Manifold

namespace ConjectureProofs.AJ

open FurtherTheory.LinkAugmentation

section Sign

open MvPolynomial

variable {G : Type*} [Group G] {ℓ μ : G}

/-- A representation in `SL₂(ℂ)` may be multiplied by a character with values `±1`: the eigenvalue
of the meridian changes its sign, and that of the longitude stays. -/
theorem neg_mem_eigenvalueSet (φ : G →* Multiplicative ℤ)
    (hμ : φ μ = Multiplicative.ofAdd 1) (hℓ : φ ℓ = 1) {x : Fin 2 → ℂ}
    (hx : x ∈ APolynomial.eigenvalueSet G ℓ μ) :
    ![x 0, -x 1] ∈ APolynomial.eigenvalueSet G ℓ μ := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := hx
  let c : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ := (zpowersHom _ (-1)).comp φ
  have hc : ∀ g h, Commute (c g) h := fun g h => by
    simp only [c, MonoidHom.comp_apply, zpowersHom_apply]
    exact (Commute.neg_one_left h).zpow_left _
  refine ⟨MonoidHom.mk' (fun g => c g * ρ g) fun a b => ?_, ?_⟩
  · rw [map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc (c b), (hc b (ρ a)).eq, mul_assoc]
  · simp [c, hμ, hℓ, h1, h2, h3, h4]

/-- The change of sign is an involution. -/
theorem negSecond_negSecond {R : Type*} [CommRing R] (f : MvPolynomial (Fin 2) R) :
    negSecond R (negSecond R f) = f :=
  (negSecond R).symm_apply_apply f

/-- The zeros of the ideal of one polynomial. -/
theorem mem_zeroLocus_singleton {f : MvPolynomial (Fin 2) ℂ} {x : Fin 2 → ℂ} :
    x ∈ zeroLocus ℂ (Ideal.span {f}) ↔ aeval x f = 0 := by
  simp [zeroLocus_span]

/-- An A-polynomial is not divisible by its second variable, which is never zero on the
eigenvalues. -/
theorem not_X_one_dvd {A : MvPolynomial (Fin 2) ℤ} (hA : IsAPolynomial G ℓ μ A) :
    ¬ X 1 ∣ map (Int.castRingHom ℂ) A := by
  rintro ⟨B, hB⟩
  obtain ⟨-, hsq, hz⟩ := hA
  rw [APolynomial.deformationVariety, purePart_zeroLocus_vanishingIdeal] at hz
  have hprime : Prime (X 1 : MvPolynomial (Fin 2) ℂ) := X_prime
  have hline : zeroLocus ℂ (Ideal.span {(X 1 : MvPolynomial (Fin 2) ℂ)}) ⊆
      purePart ℂ 1 (APolynomial.eigenvalueSet G ℓ μ) := by
    rw [← hz, hB]
    exact zeroLocus_anti_mono (Ideal.span_singleton_le_span_singleton.2 (dvd_mul_right _ _))
  obtain ⟨F, hF, hEF⟩ := exists_finite_subset_purePart_one_union
    (V := APolynomial.eigenvalueSet G ℓ μ) ⟨0, hline (by simp [zeroLocus_span])⟩
  obtain ⟨B, rfl⟩ : X 1 ∣ B := by
    refine dvd_of_zeroLocus_span_singleton_subset hprime fun x hx => mem_zeroLocus_singleton.2
      (aeval_eq_zero_of_mem_purePart_one hF (fun y hy hyF => ?_) (hline hx))
    have h1 := (hEF hy).resolve_right hyF
    rw [← hz, hB, mem_zeroLocus_singleton, map_mul, aeval_X] at h1
    refine (mul_eq_zero.1 h1).resolve_left fun h0 => ?_
    obtain ⟨ρ, -, h2, -, h4⟩ := hy
    have := (ρ μ).det_coe
    rw [Matrix.det_fin_two, h2, h4, h0] at this
    simp at this
  exact hprime.not_isUnit (hsq (X 1) ⟨B, by rw [hB, mul_assoc]⟩)

/-- **The A-polynomial is even in the eigenvalue of the meridian.**  Let a homomorphism to the
integers send `μ` to `1` and `ℓ` to `0`, as linking numbers do for a meridian and a longitude of a
knot.  Then the A-polynomial of `(ℓ, μ)` does not change with the sign of its second variable. -/
theorem negSecond_eq_self (φ : G →* Multiplicative ℤ) (hμ : φ μ = Multiplicative.ofAdd 1)
    (hℓ : φ ℓ = 1) {A : MvPolynomial (Fin 2) ℤ} (hA : IsAPolynomial G ℓ μ A) :
    negSecond ℤ A = A := by
  have hE : (fun p : Fin 2 → ℂ => ![p 0, -p 1]) ⁻¹' APolynomial.eigenvalueSet G ℓ μ =
      APolynomial.eigenvalueSet G ℓ μ := by
    refine Set.Subset.antisymm (fun x hx => ?_) fun x hx => neg_mem_eigenvalueSet φ hμ hℓ hx
    have := neg_mem_eigenvalueSet φ hμ hℓ hx
    rwa [show ![![x 0, -x 1] 0, -![x 0, -x 1] 1] = x by funext i; fin_cases i <;> simp] at this
  have hA' : IsAPolynomial G ℓ μ (negSecond ℤ A) := by
    refine ⟨fun d hd => hA.1 d ?_, ?_, ?_⟩
    · have := map_dvd (negSecond ℤ) hd
      rwa [negSecond_negSecond, negSecond_apply, aeval_C] at this
    · rw [map_negSecond]
      intro x hx
      have h := hA.2.1 (negSecond ℂ x) (by
        have := map_dvd (negSecond ℂ) hx
        rwa [negSecond_negSecond, map_mul] at this)
      have := h.map (negSecond ℂ)
      rwa [negSecond_negSecond] at this
    · have h := hA.2.2
      rw [APolynomial.deformationVariety, purePart_zeroLocus_vanishingIdeal] at h ⊢
      rw [← hE, purePart_preimage (negSecond ℂ).toRingEquiv surjective_neg
        (fun x f => aeval_negSecond x f), ← h]
      ext x
      rw [Set.mem_preimage, mem_zeroLocus_singleton, mem_zeroLocus_singleton,
        map_negSecond, aeval_negSecond]
  refine (APolynomial.eq_or_eq_neg_of_isAPolynomial hA hA').resolve_right fun h => ?_
  refine not_X_one_dvd hA (dvd_of_zeroLocus_span_singleton_subset X_prime fun x hx => ?_)
  rw [mem_zeroLocus_singleton, aeval_X] at hx
  rw [mem_zeroLocus_singleton]
  have h1 := aeval_negSecond x (map (Int.castRingHom ℂ) A)
  rw [← map_negSecond, h, map_neg, map_neg, hx, neg_zero, show ![x 0, 0] = x by
    funext i; fin_cases i <;> simp [hx]] at h1
  exact self_eq_neg.1 h1.symm

end Sign

open Polynomial in
/-- A polynomial `A₀ (L, M)` that does not change with the sign of `M` is `B (L, M ^ 2)`. -/
theorem exists_map_expand_eq {A : MvPolynomial (Fin 2) ℤ} (hA : negSecond ℤ A = A) :
    ∃ B : ℚ[X][X], B.map (expand ℚ 2 : ℚ[X] →+* ℚ[X]) =
      MvPolynomial.aeval ![(X : ℚ[X][X]), C X] A := by
  have hψ : ∀ f : MvPolynomial (Fin 2) ℤ, MvPolynomial.aeval ![(X : ℚ[X][X]), C X] (negSecond ℤ f) =
      (MvPolynomial.aeval ![(X : ℚ[X][X]), C X] f).map (compRingHom (-X)) := fun f => by
    induction f using MvPolynomial.induction_on with
    | C r => simp
    | add f g hf hg => simp only [map_add, hf, hg, Polynomial.map_add]
    | mul_X f i hf =>
      rw [map_mul, map_mul, hf, map_mul, Polynomial.map_mul]
      fin_cases i <;> simp [negSecond_apply]
  have h := hψ A
  rw [hA] at h
  refine (lifts_iff_coeff_lifts _).2 fun n =>
    ⟨contract 2 ((MvPolynomial.aeval ![(X : ℚ[X][X]), C X] A).coeff n), ?_⟩
  have hn := congrArg (fun P : ℚ[X][X] => P.coeff n) h
  simp only [coeff_map, coe_compRingHom_apply] at hn
  ext k
  rw [RingHom.coe_coe, coeff_expand two_pos]
  split_ifs with hk
  · rw [coeff_contract two_ne_zero, Nat.div_mul_cancel hk]
  · have := congrArg (fun P : ℚ[X] => P.coeff k) hn
    rw [show (-X : ℚ[X]) = C (-1) * X by simp] at this
    simp only [comp_C_mul_X_coeff,
      (Nat.not_even_iff_odd.1 fun h => hk h.two_dvd).neg_one_pow] at this
    linarith

open LaurentPolynomial in
/-- **The setting of the AJ conjecture, for every knot in the 3-sphere.**  The coloured Jones
function of the knot is a function `J` of `q ^ (1 / 2)`, every such `J` has a nonzero recurrence
and a recurrence polynomial, the knot has a meridian with a longitude and an A-polynomial
`(L - 1) * A₀`, and each such `A₀ (L, M)` is `B (L, M ^ 2)` for a polynomial `B`. -/
theorem exists_setting
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (t : ℚ[T;T⁻¹]ˣ) (ht : (t : ℚ[T;T⁻¹]) = T 1) :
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
    ∀ A₀ : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K ((MvPolynomial.X 0 - 1) * A₀) →
      ∃ B : Polynomial (Polynomial ℚ),
        B.map (Polynomial.expand ℚ 2 : Polynomial ℚ →+* Polynomial ℚ) =
          MvPolynomial.aeval
            ![(Polynomial.X : Polynomial (Polynomial ℚ)), Polynomial.C Polynomial.X] A₀ := by
  obtain ⟨K₀, hK⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk K₀
  refine ⟨?_, fun J hJ => ?_, Knot.exists_basePoint_isPeripheralPair K,
    Knot.exists_isAPolynomial_X_sub_one_mul K, fun A₀ hA => exists_map_expand_eq ?_⟩
  · choose x hx using HomogeneousBraid.exists_eval₂_sq_eq_wordFunction t ht m w
    exact ⟨x, by rw [funext hx]; exact ColoredJones.isJonesFunction_wordFunction hK hw⟩
  · obtain ⟨α, hα⟩ := QHolonomic.exists_isRecurrencePolynomial_of_eval₂_sq t ht w J
      (hJ.eq_wordFunction hK hw)
    obtain ⟨P, hP, hP0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      ((QHolonomic.exists_isRecurrencePolynomial_laurent_iff_ne_bot t J).1 ⟨α, hα⟩)
    exact ⟨⟨P, hP0, hP⟩, α, hα⟩
  · obtain ⟨x, μ, ℓ, hp, hA⟩ := hA
    obtain ⟨φ, hμ, hℓ⟩ := hp.exists_hom_int
    have h := negSecond_eq_self φ hμ hℓ hA
    have h0 : (MvPolynomial.X 0 - 1 : MvPolynomial (Fin 2) ℤ) ≠ 0 := fun h => by
      simpa using congrArg (MvPolynomial.eval 0) h
    refine mul_left_cancel₀ h0 (Eq.trans ?_ h)
    rw [map_mul, map_sub, map_one, show negSecond ℤ (MvPolynomial.X 0) = MvPolynomial.X 0 by
      simp [negSecond_apply]]

end ConjectureProofs.AJ
