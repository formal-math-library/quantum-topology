/-
Bead values of signed Gauss words.
-/
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Bead values of signed Gauss words

A signed Gauss word system has for every component the list of its passages at the crossings, a
passage saying whether the component is the upper strand, and a sign for every crossing.  For a
family of pairs of elements of a Hopf algebra the first member lies on the upper strand, behind
the antipode at a negative crossing, the second on the lower one.  Every component then carries
the product of its beads, later ones to the left, which a form evaluates.

## Main definitions

* `HandleCalculus.gaussBead`: the bead of a passage.
* `HandleCalculus.gaussWord`: the product of the beads of a component.
* `HandleCalculus.gaussValue`: the sum over the legs of the products of the forms at the products.

## Main results

* `HandleCalculus.gaussValue_sum_weights`: the value is linear in the forms.
-/

noncomputable section

open Finset

namespace HandleCalculus

universe u v

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [HopfAlgebra k A] {J C I : Type*}

variable (k) in
/-- The bead of a passage: at `ρ c` the first member for the upper strand, behind the antipode at
a negative crossing (`ε c = false`), the second for the lower strand. -/
def gaussBead (ρ : J → A × A) (ε : C → Bool) (f : C → J) (p : C × Bool) : A :=
  if p.2 then
    if ε p.1 then (ρ (f p.1)).1 else HopfAlgebra.antipode k (ρ (f p.1)).1
  else (ρ (f p.1)).2

variable (k) in
/-- The product of the beads along a component, later ones to the left. -/
def gaussWord (ρ : J → A × A) (ε : C → Bool) (f : C → J) (L : List (C × Bool)) : A :=
  (L.map (gaussBead k ρ ε f)).reverse.prod

variable [Fintype J] [Fintype C] [DecidableEq C] [Fintype I]

/-- The sum over the legs at the crossings of the products over the components of the forms at
the products of their beads. -/
def gaussValue (ρ : J → A × A) (ε : C → Bool) (L : I → List (C × Bool))
    (μ : I → A →ₗ[k] k) : k :=
  ∑ f : C → J, ∏ i, μ i (gaussWord k ρ ε f (L i))

/-- The value is linear in the forms: weighted forms give the weighted sum over all choices. -/
theorem gaussValue_sum_weights [DecidableEq I] {Λ : Type*} [Fintype Λ] (ρ : J → A × A)
    (ε : C → Bool) (L : I → List (C × Bool)) (w : I → Λ → k) (χ : Λ → A →ₗ[k] k) :
    gaussValue ρ ε L (fun i => ∑ a, w i a • χ a) =
      ∑ c : I → Λ, (∏ i, w i (c i)) * gaussValue ρ ε L fun i => χ (c i) := by
  simp only [gaussValue, Finset.mul_sum, ← Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact Fintype.prod_sum fun i a => w i a * χ a (gaussWord k ρ ε f (L i))

end HandleCalculus

end
