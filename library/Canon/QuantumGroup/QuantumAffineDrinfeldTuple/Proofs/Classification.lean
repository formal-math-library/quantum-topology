/-
Chari and Pressley's classification of finite-dimensional simple type 1 modules.
-/
import Canon.QuantumGroup.QuantumAffineDrinfeldTuple.Statements
import Canon.Lemmas.QuantumAffine.DrinfeldTuple
import Canon.Lemmas.QuantumGroup.QuantumAffine.LoweringSimple

/-!
# The classification by Drinfeld tuples

* `QuantumGroup.QuantumAffine.simple_typeOne_classification_proved`: the theorem.
-/

universe u

namespace QuantumGroup.QuantumAffine

open scoped Classical in
/-- **Chari and Pressley's classification.**

Route: Section 5 of the source.  That a finite-dimensional simple module has a singular vector
(Proposition 3.2 (b)) and a tuple, for which the source refers to its reference [8], is
`exists_hasDrinfeldTuple`; the tuple is unique
(`hasDrinfeldTuple_unique`), as the singular vector of a simple module is unique, and determines the
module (`nonempty_linearEquiv_of_hasDrinfeldTuple`).  A monic tuple is passed to the tuple of
constant term `1` by dividing by its constant terms and back by the leading coefficients.  Every
tuple occurs (`exists_simple_typeOne_of_isDrinfeldTuple`).  For one node, where the source cites
Lemma 2.3 of [9] and Proposition 4.2, a high power of a lowering mode kills the highest vector
(`LoweringWord.pow_lower_nil_mem_radical`, by comparison with a module of rank one); so the lowering
modes are locally nilpotent (`LoweringWord.exists_pow_lowerBar_eq_zero`).  Hence the weights are
stable under reflections, for which the source cites Proposition 3.1 (e)
(`LoweringWord.gradedBar_reflect_ne_bot`), and there are finitely many
(`LoweringWord.finite_quotient`), each of finite multiplicity (`LoweringWord.fg_gradedBar`).
Departures: in place of the simple quotient of the universal highest weight module, which rests on
Proposition 2.3 (b), the module is the free lowering words modulo the radical of the pairing with
the raising modes; the module of rank one is given by formulas
(`QuantumAffine.RankOne.exists_rankOneModule`), not as a tensor product of evaluation modules
(Proposition 4.1, Corollary 3.6). -/
theorem simple_typeOne_classification_proved {I : Type} [Fintype I] (C : CartanDatum I)
    (hfin : C.IsFiniteType) (_hind : C.IsIndecomposable) (_hd : Finset.univ.gcd C.d = 1)
    (q : ℂˣ) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) :
    (∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
        [IsScalarTower ℂ (QuantumAffine C q) V] [FiniteDimensional ℂ V]
        [IsSimpleModule (QuantumAffine C q) V],
      IsTypeOne C q V → ∃! P : I → Polynomial ℂ, (∀ i, (P i).Monic ∧ (P i).coeff 0 ≠ 0) ∧
        HasDrinfeldTuple C q V fun i => Polynomial.C ((P i).coeff 0)⁻¹ * P i) ∧
    (∀ (V W : Type u) [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
        [IsScalarTower ℂ (QuantumAffine C q) V] [FiniteDimensional ℂ V]
        [IsSimpleModule (QuantumAffine C q) V]
        [AddCommGroup W] [Module ℂ W] [Module (QuantumAffine C q) W]
        [IsScalarTower ℂ (QuantumAffine C q) W] [FiniteDimensional ℂ W]
        [IsSimpleModule (QuantumAffine C q) W]
        (P Q : I → Polynomial ℂ), IsTypeOne C q V → IsTypeOne C q W →
          (∀ i, (P i).Monic ∧ (P i).coeff 0 ≠ 0) → (∀ i, (Q i).Monic ∧ (Q i).coeff 0 ≠ 0) →
          HasDrinfeldTuple C q V (fun i => Polynomial.C ((P i).coeff 0)⁻¹ * P i) →
          HasDrinfeldTuple C q W (fun i => Polynomial.C ((Q i).coeff 0)⁻¹ * Q i) →
            (P = Q ↔ Nonempty (V ≃ₗ[QuantumAffine C q] W))) ∧
    (∀ P : I → Polynomial ℂ, (∀ i, (P i).Monic ∧ (P i).coeff 0 ≠ 0) →
      ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module (QuantumAffine C q) V)
        (_ : IsScalarTower ℂ (QuantumAffine C q) V),
        FiniteDimensional ℂ V ∧ IsSimpleModule (QuantumAffine C q) V ∧ IsTypeOne C q V ∧
          HasDrinfeldTuple C q V fun i => Polynomial.C ((P i).coeff 0)⁻¹ * P i) := by
  have hqo : ¬ IsOfFinOrder q := fun h => by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    exact hq n hn h1
  have hC : ∀ (a : ℂ) (R : Polynomial ℂ), a ≠ 0 → R.coeff 0 = 1 →
      (Polynomial.C a * R).coeff 0 = a := fun a R _ h => by
    rw [Polynomial.coeff_C_mul, h, mul_one]
  refine ⟨fun V _ _ _ _ _ _ h1 => ?_,
    fun V W _ _ _ _ _ _ _ _ _ _ _ _ P Q h1 h1' hmP hmQ hP hQ => ?_,
    fun P hP => exists_simple_typeOne_of_isDrinfeldTuple hfin
      (fun n hn => hq n (Nat.pos_of_ne_zero hn))
      (P := fun i => Polynomial.C ((P i).coeff 0)⁻¹ * P i)
      fun i => by rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ (hP i).2]⟩
  · obtain ⟨R, hR⟩ := exists_hasDrinfeldTuple hfin hqo h1
    have hlc : ∀ i, (R i).leadingCoeff ≠ 0 := fun i =>
      Polynomial.leadingCoeff_ne_zero.2 fun h => by simpa [h] using hR.1 i
    refine ⟨fun i => Polynomial.C (R i).leadingCoeff⁻¹ * R i,
      ⟨fun i => ⟨?_, ?_⟩, ?_⟩, fun Q ⟨hmQ, hQ⟩ => ?_⟩
    · rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (hlc i)]
    · rw [hC _ _ (inv_ne_zero (hlc i)) (hR.1 i)]
      exact inv_ne_zero (hlc i)
    · convert hR using 1
      funext i
      rw [hC _ _ (inv_ne_zero (hlc i)) (hR.1 i), ← mul_assoc, ← Polynomial.C_mul, inv_inv,
        mul_inv_cancel₀ (hlc i), Polynomial.C_1, one_mul]
    · funext i
      rw [← congrFun (hasDrinfeldTuple_unique hfin hqo h1 hQ hR) i, Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff_C, (hmQ i).1.leadingCoeff, mul_one, inv_inv, ← mul_assoc,
        ← Polynomial.C_mul, mul_inv_cancel₀ (hmQ i).2, Polynomial.C_1, one_mul]
  · refine ⟨fun h => nonempty_linearEquiv_of_hasDrinfeldTuple hfin hqo h1 h1' hP (h ▸ hQ),
      fun ⟨φ⟩ => ?_⟩
    have e := hasDrinfeldTuple_unique hfin hqo h1' (hasDrinfeldTuple_of_linearEquiv φ hP) hQ
    funext i
    have ei := congrFun e i
    have hl := congrArg Polynomial.leadingCoeff ei
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_C, (hmP i).1.leadingCoeff, (hmQ i).1.leadingCoeff, mul_one,
      mul_one] at hl
    rw [hl] at ei
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.2 (inv_ne_zero (hmQ i).2)) ei

end QuantumGroup.QuantumAffine
