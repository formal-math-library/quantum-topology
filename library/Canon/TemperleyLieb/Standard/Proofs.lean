/-
Generic semisimplicity of the Temperley–Lieb algebras: proof.
-/
import Canon.TemperleyLieb.Standard.Statements
import Canon.Lemmas.TemperleyLieb.GenericSemisimple
import Canon.Lemmas.TemperleyLieb.JonesWenzl
import Canon.Lemmas.TemperleyLieb.QuantumInteger

namespace TemperleyLiebB

/-- Route: the published proof (Ridout and Saint-Aubin, Corollary 4.6) cites four results:
Proposition 4.5 (the standard modules are irreducible, from the Gram determinants), Corollary 3.7
(they are pairwise distinct), Equation (2.11) (the squares of their dimensions add up to the
dimension of the algebra) and Proposition B.2 (these facts give semisimplicity and completeness).
Departure: neither Gram determinants nor a count of dimensions are used; all four are obtained
from the Jones–Wenzl idempotents, in `isSemisimpleRing_and_standardModule`. For `q` not a root of
unity the values `S j (q + q⁻¹)` of the Chebyshev polynomials, which are the quantum integers
`[j + 1]`, do not vanish (`QuantumInteger.eval_S_ne_zero`), so Wenzl's recursion
(`jonesWenzl_add_two`) defines the elements `jonesWenzl ℂ (q + q⁻¹) t` for every `t`, with
coefficient one at the identity diagram (`eps_jonesWenzl`) and annihilated by the generators
(`gen_mul_jonesWenzl`, `jonesWenzl_mul_gen`). Modulo the diagrams that are not monic, such an
element acts as the identity on the morphisms from `n - 2 p` to `n` points, and it kills those
diagrams, so the standard modules are the cell modules of a family of pairwise orthogonal
primitive idempotents. In place of Proposition 4.5: `CellCategory.isSimpleModule`. In place of
Corollary 3.7: `CellCategory.isEmpty_linearEquiv`. In place of Equation (2.11) and Proposition
B.2: the recursion resolves the identity of `n` points into morphisms through these idempotents
on `n - 2 p` points (`id_mem_span_through`), which gives semisimplicity
(`CellCategory.isSemisimpleRing`) and that every simple module is a standard module
(`CellCategory.exists_linearEquiv`). -/
theorem isSemisimpleRing_and_standardModule_classification_proved (q : ℂ) (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 0 < m → q ^ m ≠ 1) (n : ℕ) (hn : 0 < n) :
    IsSemisimpleRing (TL ℂ (q + q⁻¹) n) ∧
      (∀ p : ℕ, p ≤ n / 2 →
        IsSimpleModule (TL ℂ (q + q⁻¹) n) (StandardModule ℂ (q + q⁻¹) n p)) ∧
      (∀ p p' : ℕ, p ≤ n / 2 → p' ≤ n / 2 →
        Nonempty (StandardModule ℂ (q + q⁻¹) n p ≃ₗ[TL ℂ (q + q⁻¹) n]
          StandardModule ℂ (q + q⁻¹) n p') → p = p') ∧
      ∀ (S : Type*) [AddCommGroup S] [Module (TL ℂ (q + q⁻¹) n) S],
        IsSimpleModule (TL ℂ (q + q⁻¹) n) S →
          ∃ p : ℕ, p ≤ n / 2 ∧
            Nonempty (S ≃ₗ[TL ℂ (q + q⁻¹) n] StandardModule ℂ (q + q⁻¹) n p) := by
  have _ := hn
  have hS : ∀ j : ℕ, (Polynomial.Chebyshev.S ℂ j).eval (q + q⁻¹) ≠ 0 :=
    QuantumInteger.eval_S_ne_zero (mul_inv_cancel₀ hq0)
      (fun m hm => by rw [← pow_mul]; exact hq (2 * m) (by omega))
  have hΔ : ∀ t j : ℕ, j < t → IsUnit ((Polynomial.Chebyshev.S ℂ j).eval (q + q⁻¹)) :=
    fun _ j _ => (hS j).isUnit
  have hδ : q + q⁻¹ ≠ 0 := by
    have h := hS 1
    rwa [Nat.cast_one, Polynomial.Chebyshev.S_one, Polynomial.eval_X] at h
  exact isSemisimpleRing_and_standardModule hδ (jonesWenzl ℂ (q + q⁻¹))
    (fun t => eps_jonesWenzl _ t)
    (fun t i hi => ⟨gen_mul_jonesWenzl (hΔ t) i hi, jonesWenzl_mul_gen (hΔ t) i hi⟩)
    jonesWenzl_zero jonesWenzl_one
    (fun t => ⟨_, eq_add_of_sub_eq (jonesWenzl_add_two t).symm⟩) n

end TemperleyLiebB
