import Canon.RepresentationTheory.QuantumGroup.HabiroLe.IntegralForm
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing

namespace CyclotomicSqrtExtension

/-- The structure map `ℤ[v^{±1}] → Ã` is injective: choosing a square root of every `φ_n(q)` in
an algebraic closure of the fraction field of `ℤ[v^{±1}]` gives a ring map out of `Ã` through
which the injective map of `ℤ[v^{±1}]` into that closure factors.
Library lemma about the ring of Habiro–Lê §5.1.
Catalogue: qt-def-extension-ring-of-a-by-cyclotomic-square-roots. -/
theorem algebraMap_injective :
    Function.Injective (algebraMap (LaurentPolynomial ℤ) CyclotomicSqrtExtension) := by
  classical
  let K := FractionRing (LaurentPolynomial ℤ)
  let L := AlgebraicClosure K
  have hsq : ∀ n : ℕ+, ∃ z : L,
      z ^ 2 = algebraMap (LaurentPolynomial ℤ) L (LaurentPolynomial.qCyclotomic n) :=
    fun n => IsAlgClosed.exists_pow_nat_eq _ two_pos
  choose r hr using hsq
  let f : MvPolynomial ℕ+ (LaurentPolynomial ℤ) →ₐ[LaurentPolynomial ℤ] L :=
    MvPolynomial.aeval r
  have hf : ∀ a ∈ Ideal.span (Set.range CyclotomicSqrtExtension.rel), f a = 0 := by
    intro a ha
    have hle : Ideal.span (Set.range CyclotomicSqrtExtension.rel) ≤ RingHom.ker f := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨n, rfl⟩
      simp [f, CyclotomicSqrtExtension.rel, hr]
    exact (RingHom.mem_ker).mp (hle ha)
  let g := Ideal.Quotient.liftₐ (Ideal.span (Set.range CyclotomicSqrtExtension.rel)) f hf
  have hinj : Function.Injective (algebraMap (LaurentPolynomial ℤ) L) := by
    rw [IsScalarTower.algebraMap_eq (LaurentPolynomial ℤ) K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective _ K)
  have hcomp : (g ∘ algebraMap (LaurentPolynomial ℤ) CyclotomicSqrtExtension) =
      algebraMap (LaurentPolynomial ℤ) L := funext fun a => g.commutes a
  refine Function.Injective.of_comp (f := g) ?_
  rw [hcomp]
  exact hinj

end CyclotomicSqrtExtension
