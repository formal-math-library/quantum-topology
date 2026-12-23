/-
Generic semisimplicity of the Temperley–Lieb algebras: statement.
-/
import Canon.TemperleyLieb.Standard
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.SimpleModule.Basic

namespace TemperleyLiebB

/-- Let `q` be a nonzero complex number that is not a root of unity, `n` a positive integer and
`TL_n` the Temperley–Lieb algebra on `n` strands over `ℂ` with loop value `q + q⁻¹`. Then `TL_n`
is a semisimple ring; the standard modules `V_{n,p}`, `p ≤ ⌊n/2⌋`, are simple; two of them are
isomorphic only if they have the same `p`; and every simple `TL_n`-module is isomorphic to one
of them.

Catalogue: qt-cor-semisimplicity-of-the-temperley-lieb-algebra-at-generic-para
First proved or stated (we believe): Jones (1983), Index for subfactors; Goodman, de la Harpe, Jones (1989), Coxeter graphs and towers of algebras. -/
theorem isSemisimpleRing_and_standardModule_classification (q : ℂ) (hq0 : q ≠ 0)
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
            Nonempty (S ≃ₗ[TL ℂ (q + q⁻¹) n] StandardModule ℂ (q + q⁻¹) n p) :=
  sorry

end TemperleyLiebB
