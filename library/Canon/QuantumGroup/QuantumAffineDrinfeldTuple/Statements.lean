import Canon.QuantumGroup.QuantumAffineDrinfeldTuple
import Canon.RootSystem.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Finite-dimensional simple type 1 modules of quantum affine algebras

The algebra is that of a simple complex Lie algebra, given by an indecomposable Cartan datum of
finite type with coprime symmetrizers, at a parameter `q` which is not a root of unity.
-/

universe u

namespace QuantumGroup.QuantumAffine

open scoped Classical in
/-- Every nonzero finite-dimensional simple module of type 1 over the quantum affine algebra of
a simple Lie algebra is highest ℓ-weight.

Catalogue: qt-thm-w-finite-dimensional-simple-type-1-modules-of-quan
First proved or stated (we believe): Chari, Pressley (1991), Quantum affine algebras (sl_2 case); Chari, Pressley (1994), A Guide to Quantum Groups (general case). -/
theorem simple_typeOne_isHighestLWeight {I : Type} [Fintype I] (C : CartanDatum I)
    (hfin : C.IsFiniteType) (hind : C.IsIndecomposable) (hd : Finset.univ.gcd C.d = 1)
    (q : ℂˣ) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (V : Type u) [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
    [IsScalarTower ℂ (QuantumAffine C q) V] [FiniteDimensional ℂ V]
    [IsSimpleModule (QuantumAffine C q) V] (h1 : IsTypeOne C q V) :
    IsHighestLWeight C q V := sorry

open scoped Classical in
/-- Chari and Pressley's classification by tuples of monic polynomials with no root at `0`: a
finite-dimensional simple module of type 1 has exactly one such tuple `P` with the eigenvalue
series `q_i ^ deg P_i * P_i (q_i⁻² u) / P_i u`, two such modules are isomorphic exactly when their
tuples agree, and every tuple occurs.

Convention: the tuples are monic with nonzero constant terms; `HasDrinfeldTuple` takes constant term `1`, as on p.10 of Chari–Pressley, so it is asked of `P_i / P_i 0`, which has the same series.

Catalogue: qt-thm-w-drinfeld-polynomial-classification-of-simple-fin
First proved or stated (we believe): Chari, Pressley (1991), Quantum affine algebras [sl_2 case]; Chari, Pressley (1994), A Guide to Quantum Groups [general case, existence of the polynomials]; Chari, Pressley (1994), Quantum Affine Algebras and their Representations [general case, every tuple occurs]. -/
theorem simple_typeOne_classification {I : Type} [Fintype I] (C : CartanDatum I)
    (hfin : C.IsFiniteType) (hind : C.IsIndecomposable) (hd : Finset.univ.gcd C.d = 1)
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
          HasDrinfeldTuple C q V fun i => Polynomial.C ((P i).coeff 0)⁻¹ * P i) := sorry

end QuantumGroup.QuantumAffine
