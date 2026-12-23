import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.RootSystem.Base


namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

def IsRegularWeight (l : M) : Prop :=
  ∀ i, P.toLinearMap l (P.coroot i) ≠ 0

def integralWeights (Θ : Set ι) : AddSubgroup M where
  carrier := {l | ∀ i ∈ Θ, ∃ n : ℤ, P.toLinearMap l (P.coroot i) = n}
  zero_mem' := fun i _ => ⟨0, by simp only [map_zero, LinearMap.zero_apply, Int.cast_zero]⟩
  add_mem' := fun {a c} ha hc i hi => by
    obtain ⟨m, hm⟩ := ha i hi
    obtain ⟨n, hn⟩ := hc i hi
    exact ⟨m + n, by simp only [map_add, LinearMap.add_apply, hm, hn, Int.cast_add]⟩
  neg_mem' := fun {a} ha i hi => by
    obtain ⟨m, hm⟩ := ha i hi
    exact ⟨-m, by simp only [map_neg, LinearMap.neg_apply, hm, Int.cast_neg]⟩

def dominantWeights (Θ : Set ι) : AddSubmonoid M where
  carrier := {l | ∀ i ∈ Θ, ∃ n : ℕ, P.toLinearMap l (P.coroot i) = n}
  zero_mem' := fun i _ => ⟨0, by simp only [map_zero, LinearMap.zero_apply, Nat.cast_zero]⟩
  add_mem' := fun {a c} ha hc i hi => by
    obtain ⟨m, hm⟩ := ha i hi
    obtain ⟨n, hn⟩ := hc i hi
    exact ⟨m + n, by simp only [map_add, LinearMap.add_apply, hm, hn, Nat.cast_add]⟩

end RootPairing

namespace LieSubalgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

def derived (p : LieSubalgebra R L) : LieSubalgebra R L :=
  lieSpan R L {z | ∃ x ∈ p, ∃ y ∈ p, ⁅x, y⁆ = z}

end LieSubalgebra

namespace LieAlgebra.IsKilling

open LieModule Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]

def standardParabolic (b : (rootSystem H).Base) (Θ : Set H.root) : LieSubalgebra K L :=
  LieSubalgebra.lieSpan K L ((H : Set L) ∪ (⋃ (i : H.root) (_ : b.IsPos i),
    (rootSpace H (i.1 : H → K) : Set L)) ∪ ⋃ i ∈ Θ, (rootSpace H (-(i.1 : H → K)) : Set L))

structure ParabolicHighestWeightRep (b : (rootSystem H).Base) (Θ : Set H.root) (ν : Dual K H) where
  n : ℕ
  ρ : standardParabolic H b Θ →ₗ⁅K⁆ Module.End K (Fin n → K)
  isIrreducible : ∀ W : Submodule K (Fin n → K), (∀ x, ∀ w ∈ W, ρ x w ∈ W) → W = ⊥ ∨ W = ⊤
  nilradical_trivial : ∀ (x : standardParabolic H b Θ) (i : H.root), b.IsPos i →
    (rootSystem H).root i ∉ AddSubgroup.closure ((rootSystem H).root '' Θ) →
    (x : L) ∈ rootSpace H (i.1 : H → K) → ρ x = 0
  v : Fin n → K
  v_ne_zero : v ≠ 0
  weight : ∀ (x : standardParabolic H b Θ) (h : H), (x : L) = h → ρ x v = ν h • v
  highest : ∀ (x : standardParabolic H b Θ) (i : H.root), b.IsPos i →
    (x : L) ∈ rootSpace H (i.1 : H → K) → ρ x v = 0

end LieAlgebra.IsKilling
