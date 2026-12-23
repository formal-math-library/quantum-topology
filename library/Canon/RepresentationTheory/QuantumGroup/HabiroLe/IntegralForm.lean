import Canon.RepresentationTheory.QuantumGroup.HabiroLe.KillingForm
import Canon.QuantumGroup.CyclotomicSqrtExtension
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.TensorProduct.Tower


noncomputable section

open TensorProduct

local notation "𝒜" => LaurentPolynomial ℤ

namespace Module.Basis

variable {I V : Type*} [AddCommGroup V] [Module 𝒜 V] (e : Module.Basis I 𝒜 V) (a : I → Multiset ℕ+)

def dilatation : Submodule 𝒜 V :=
  Submodule.span 𝒜 (Set.range fun i => ((a i).map LaurentPolynomial.qCyclotomic).prod • e i)

def dilatationBasis : Module.Basis I 𝒜 (e.dilatation a) :=
  Module.Basis.span (v := fun i => ((a i).map LaurentPolynomial.qCyclotomic).prod • e i) <| by
    have key : ∀ m : ℕ, 0 < m → ∀ p : Polynomial ℤ, p ≠ 0 →
        Polynomial.aeval (LaurentPolynomial.T (m : ℤ) : 𝒜) p ≠ 0 := by
      intro m hm p hp
      rw [← Polynomial.toLaurent_X_pow, ← Polynomial.coe_toLaurentAlg,
        Polynomial.aeval_algHom_apply, ← Polynomial.expand_aeval, Polynomial.aeval_X_left_apply,
        Polynomial.coe_toLaurentAlg]
      exact (map_ne_zero_iff _ Polynomial.toLaurent_injective).mpr
        ((Polynomial.expand_ne_zero hm).mpr hp)
    have hc : ∀ i, ((a i).map LaurentPolynomial.qCyclotomic).prod ≠ 0 := fun i =>
      Multiset.prod_ne_zero fun h => by
        obtain ⟨n, -, hn⟩ := Multiset.mem_map.mp h
        exact key _ (by decide) _ (Polynomial.cyclotomic_ne_zero _ ℤ) hn
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h := linearIndependent_iff'.mp e.linearIndependent s
      (fun i => g i * ((a i).map LaurentPolynomial.qCyclotomic).prod)
      (by simpa only [mul_smul] using hg) i hi
    exact (mul_eq_zero.mp h).resolve_right (hc i)

def sqrtDilatation : Submodule CyclotomicSqrtExtension (CyclotomicSqrtExtension ⊗[𝒜] V) :=
  Submodule.span _ (Set.range fun i => ((a i).map CyclotomicSqrtExtension.sqrtCyclotomic).prod •
    ((1 : CyclotomicSqrtExtension) ⊗ₜ[𝒜] e i))

end Module.Basis

structure DilatationTriple (I V : Type*) [AddCommGroup V] [Module 𝒜 V] where
  basis : Module.Basis I 𝒜 V
  factors : I → Multiset ℕ+

namespace DilatationTriple

variable {I V : Type*} [AddCommGroup V] [Module 𝒜 V] (D : DilatationTriple I V)

def sqrtDilatation : Submodule CyclotomicSqrtExtension (CyclotomicSqrtExtension ⊗[𝒜] V) :=
  D.basis.sqrtDilatation D.factors

def dilatation : Submodule 𝒜 V := D.basis.dilatation D.factors

def dilatationBasis : Module.Basis I 𝒜 D.dilatation := D.basis.dilatationBasis D.factors

end DilatationTriple
