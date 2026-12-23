import Canon.QuantumGroup.Yangian
import Canon.RootSystem.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Classification of the finite-dimensional irreducible modules of a Yangian
-/

universe u

namespace QuantumGroup.Yangian

open scoped Classical in
/-- Drinfeld's classification for the Yangian at `ħ = 1` of a simple Lie algebra, given by an
indecomposable Cartan datum of finite type with coprime symmetrizers.  A finite-dimensional
irreducible module has a highest weight vector, unique up to a nonzero scalar; at each node its
eigenvalues come from exactly one monic polynomial; two such modules are isomorphic exactly when
their polynomials agree; and every tuple of monic polynomials occurs.

Catalogue: qt-thm-w-drinfeld-s-classification-of-finite-dimensional
First proved or stated (we believe): Tarasov (1984), Structure of quantum L-operators for the R-matrix of the XXZ-model [sl_2 case]; Tarasov (1985), Irreducible monodromy matrices for the R-matrix of the XXZ-model and lattice local quantum Hamiltonians [sl_2 case]; Drinfeld (1988), A new realization of Yangians and quantized affine algebras [general case]. -/
theorem irreducible_classification {I : Type} [Fintype I] (C : CartanDatum I)
    (hfin : C.IsFiniteType) (hind : C.IsIndecomposable) (hd : Finset.univ.gcd C.d = 1) :
    (∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [Module (Yangian C 1) V]
        [IsScalarTower ℂ (Yangian C 1) V] [FiniteDimensional ℂ V]
        [IsSimpleModule (Yangian C 1) V],
      ∃ (c : I → ℕ → ℂ) (v : V), IsHighestWeightVector C 1 c v ∧
        (∀ (c' : I → ℕ → ℂ) (v' : V), IsHighestWeightVector C 1 c' v' →
          ∃ a : ℂ, a ≠ 0 ∧ v' = a • v) ∧
        ∀ i, ∃! P : Polynomial ℂ, IsDrinfeldPolynomial 1 (C.d i : ℂ) (c i) P) ∧
    (∀ (V W : Type u) [AddCommGroup V] [Module ℂ V] [Module (Yangian C 1) V]
        [IsScalarTower ℂ (Yangian C 1) V] [FiniteDimensional ℂ V]
        [IsSimpleModule (Yangian C 1) V]
        [AddCommGroup W] [Module ℂ W] [Module (Yangian C 1) W]
        [IsScalarTower ℂ (Yangian C 1) W] [FiniteDimensional ℂ W]
        [IsSimpleModule (Yangian C 1) W]
        (P Q : I → Polynomial ℂ), HasDrinfeldPolynomials C 1 V P →
          HasDrinfeldPolynomials C 1 W Q →
            (P = Q ↔ Nonempty (V ≃ₗ[Yangian C 1] W))) ∧
    (∀ P : I → Polynomial ℂ, (∀ i, (P i).Monic) →
      ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module (Yangian C 1) V)
        (_ : IsScalarTower ℂ (Yangian C 1) V),
        FiniteDimensional ℂ V ∧ IsSimpleModule (Yangian C 1) V ∧
          HasDrinfeldPolynomials C 1 V P) := sorry

end QuantumGroup.Yangian
