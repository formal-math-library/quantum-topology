/-
Tensor products of matrix factorizations with the factorization of a product of two elements.
-/
import Canon.Algebra.Homology.MatrixFactorization.Duplex
import Mathlib.Tactic.Module

/-!
# Tensor products with a Koszul factorization of rank one

Two elements `a`, `b` of a commutative ring `R` give the factorization `{a, b}` of `a b`, in which
`a` and `b` multiply between two copies of `R`.  Its tensor product with a factorization `M` of `w`
is a factorization of `a b + w`, made of two copies of `M`.

## Main definitions

* `Published3.Factorization.koszulTensor`: the tensor product `{a, b} ⊗ M`.
-/

universe v u

namespace Published3.Factorization

variable {R : Type u} [CommRing R] {w w' : R}

/-- The tensor product `{a, b} ⊗ M` of the Koszul factorization `{a, b} = (R --a--> R --b--> R)`
with a factorization `M` of `w`, a factorization of `w' = a b + w`: the total factorization of
`M --a--> M --b--> M`.  Its even part consists of the pairs `(x, y)` with `x ∈ M⁰` and `y ∈ M¹`, its
odd part of those with `x ∈ M¹` and `y ∈ M⁰`, and `d (x, y) = (d x + b y, a x - d y)`.

See more: khovanov-rozansky-matrix-factorizations-i p.15
See more: dowlin-spectral-sequence-khovanov p.7
Convention: the factor {a, b} stands on the left, so d changes its sign on the copy of M that belongs to the odd part of {a, b}; the modules of M need not be free. -/
def koszulTensor (a b : R) (hw : a * b + w = w') (M : Duplex.{v} R w) : Duplex.{v} R w' where
  X₀ := ModuleCat.of R (M.X₀ × M.X₁)
  X₁ := ModuleCat.of R (M.X₁ × M.X₀)
  d₀ := (M.d₀.coprod (b • LinearMap.id)).prod ((a • LinearMap.id).coprod (-M.d₁))
  d₁ := (M.d₁.coprod (b • LinearMap.id)).prod ((a • LinearMap.id).coprod (-M.d₀))
  d₁_comp_d₀ := by
    subst hw
    have h (x : M.X₀) : M.d₁ (M.d₀ x) = w • x := LinearMap.congr_fun M.d₁_comp_d₀ x
    have h' (x : M.X₁) : M.d₀ (M.d₁ x) = w • x := LinearMap.congr_fun M.d₀_comp_d₁ x
    refine LinearMap.ext fun x => Prod.ext ?_ ?_
    · simp [h]
      module
    · simp [h']
      module
  d₀_comp_d₁ := by
    subst hw
    have h (x : M.X₀) : M.d₁ (M.d₀ x) = w • x := LinearMap.congr_fun M.d₁_comp_d₀ x
    have h' (x : M.X₁) : M.d₀ (M.d₁ x) = w • x := LinearMap.congr_fun M.d₀_comp_d₁ x
    refine LinearMap.ext fun x => Prod.ext ?_ ?_
    · simp [h']
      module
    · simp [h]
      module

end Published3.Factorization
