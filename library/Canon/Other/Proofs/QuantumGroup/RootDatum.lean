import Canon.Other.Proofs.QuantumGroup.CartanDatum
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Root data

A root datum of a Cartan datum places the simple roots in a lattice and gives the simple coroots as
integral functionals on it. The lattice serves both as weight lattice and as index group of the
Cartan part of a quantum group.
-/

noncomputable section

open Finsupp

namespace Canon

variable {I : Type*}

/-- A root datum for `D` with lattice `X`: simple roots `root i : X` and simple coroots
`coroot i : X → ℤ`, with `coroot i (root j) = a i j`.


-/
structure RootDatum (D : CartanDatum I) (X : Type*) [AddCommGroup X] where
  /-- The simple root. -/
  root : I → X
  /-- The simple coroot as a functional. -/
  coroot : I → (X →ₗ[ℤ] ℤ)
  coroot_root : ∀ i j, coroot i (root j) = D.a i j

namespace RootDatum

variable {D : CartanDatum I} {X : Type*} [AddCommGroup X] (R : RootDatum D X)

/-- A weight is dominant when every simple coroot is non-negative on it.


-/
def IsDominant (x : X) : Prop := ∀ i, 0 ≤ R.coroot i x

/-- The simple reflection `s_i : x ↦ x - ⟨h_i, x⟩ α_i` of a simple root `α_i`.


-/
def reflection (i : I) : X ≃ₗ[ℤ] X :=
  LinearEquiv.ofInvolutive (LinearMap.id - (R.coroot i).smulRight (R.root i)) fun x => by
    simp only [LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.coe_smulRight, map_sub,
      map_smul, R.coroot_root, D.a_self]
    module

lemma reflection_apply (i : I) (x : X) : R.reflection i x = x - R.coroot i x • R.root i := rfl

/-- The map of the root lattice to `X` that sends each basis vector to its simple root. -/
def rootHom : (I →₀ ℤ) →ₗ[ℤ] X := linearCombination ℤ R.root

@[simp] lemma rootHom_single (i : I) (n : ℤ) : R.rootHom (single i n) = n • R.root i := by
  simp [rootHom, linearCombination_single]

end RootDatum

namespace CartanDatum

variable (D : CartanDatum I)

/-- The root datum whose lattice is the root lattice.

-/
def rootLattice : RootDatum D (I →₀ ℤ) where
  root i := single i 1
  coroot i := linearCombination ℤ (D.a i)
  coroot_root i j := by simp [linearCombination_single]

/-- The root datum whose lattice is the weight lattice, written in the basis of fundamental
weights: the `i`-th coordinate of a weight is its value on the `i`-th simple coroot.


-/
def weightLattice : RootDatum D (I → ℤ) where
  root j i := D.a i j
  coroot i := LinearMap.proj i
  coroot_root _ _ := rfl

/-- The Weyl vector, every fundamental coordinate equal to one.


-/
def weylVector (_D : CartanDatum I) : I → ℤ := fun _ => 1

end CartanDatum

end Canon
