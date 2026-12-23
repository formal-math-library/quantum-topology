import Canon.Lemmas.QuantumAffine.FundamentalModule
import Canon.Lemmas.QuantumGroup.QuantumAffine.LoweringSimple
import Canon.QuantumGroup.QuantumAffineQCharacter.Statements

/-!
# Fundamental modules are special

The fundamental module of a node and a point exists as the simple module of its Drinfeld tuple,
and in its q-character the highest monomial is the only dominant one.
-/

namespace QuantumGroup.QuantumAffine

/-- Fundamental modules exist and are special.

Route: existence is `exists_simple_typeOne_of_isDrinfeldTuple` at the tuple `1 - a q_i X` at `i`
and `1` elsewhere; specialness is `qCharacter_fundamental`. That every monomial is the highest one
times factors `A⁻¹` is proved by Frenkel and Mukhin with restrictions to rank one; here
`LoopAction.lowered_le_iSup_lSpace` follows the monomials along words in the lowering operators.
Departure: they exclude other dominant monomials by comparing lengths of Laurent polynomials, with
the inverse of the deformed Cartan matrix. Here `LoopAction.string_special` shows that the first
factor is `A_{i,aq_i}⁻¹`, and a product starting so is right-negative, hence not dominant, by
`IsStrictlyRightNegative.add_cone` and `IsStrictlyRightNegative.exists_neg`. -/
theorem fundamentalModule_special_proved {I : Type} [Fintype I] [instI : DecidableEq I]
    (C : CartanDatum I) (q : ℂˣ) (hfin : C.IsFiniteType) (_hsimple : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (i : I) (a : ℂˣ) :
    (∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 1 a) ∧
    ∀ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 1 a →
      (qCharacter C q V).coeff (Finsupp.single (i, a) 1) = 1 ∧
      ∀ m : I × ℂˣ →₀ ℤ, (qCharacter C q V).coeff m ≠ 0 → m ≠ Finsupp.single (i, a) 1 →
        ¬ IsDominant m := by
  refine ⟨?_, fun V hV => qCharacter_fundamental hfin hq hV⟩
  classical
  obtain rfl : instI = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  set c : ℂˣ := a * qPow C q i with hc
  obtain ⟨V, _, _, _, _, hf, hs, h1, -, -, v, hv, -⟩ := exists_simple_typeOne_of_isDrinfeldTuple.{0}
    (q := q) hfin (fun n hn h => hq (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h⟩))
    (P := fun j => if j = i then 1 - Polynomial.C (c : ℂ) * Polynomial.X else 1) (fun j => by
      by_cases hj : j = i <;> simp [hj])
  refine ⟨@TypeOneModule.mk _ C q V _ _ _ _ hf h1, hf, h1, hs, v, ?_⟩
  suffices hP : (fun j => frPolynomial C q j
      (if j = i then 1 - Polynomial.C (c : ℂ) * Polynomial.X else 1)) =
      fun j => if j = i then krPolynomial C q i 1 a else 1 by
    have hv' := hv
    rw [hP] at hv'
    exact hv'
  funext j
  by_cases hj : j = i
  · rw [hj]
    simp [krPolynomial, frPolynomial, hc, ← mul_assoc, ← map_mul]
  · simp [hj, frPolynomial, Polynomial.one_comp]

end QuantumGroup.QuantumAffine
