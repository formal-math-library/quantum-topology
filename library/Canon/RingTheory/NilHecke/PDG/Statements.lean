/-
The p-DG structure on the nilHecke algebras: statement.
-/
import Canon.Algebra.PDG.Basic
import Canon.RingTheory.NilHecke.Strands
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The p-DG structure on the nilHecke algebras

The nilHecke algebras over a field of characteristic `p` carry a derivation of degree two whose
`p`-th iterate vanishes, compatible with the inclusions of `NH_n ⊗ NH_m` into `NH_{n+m}`.
-/

open scoped TensorProduct

namespace NilHecke

universe u

/-- **The p-DG structure on the nilHecke algebras.**  Let `k` be a field of characteristic `p`.

1. For every `n` the algebra `NH_n` acts faithfully on `k[x_0, …, x_{n-1}]`, `x_i` by
   multiplication and `δ_j` by the divided difference `f ↦ (f - s_j f)/(x_j - x_{j+1})`; it has
   exactly one derivation `∂` with `∂ x_i = x_i²` and `∂ δ_j = -x_j δ_j - δ_j x_{j+1}`;
   with the grading `deg x_i = 2`, `deg δ_j = -2` this is a p-DG algebra with differential of degree `2`.
2. For all `n`, `m` the juxtaposition `ι : NH_n ⊗ NH_m → NH_{n+m}` is an injective homomorphism
   of algebras, and it intertwines `∂_n ⊗ 1 + 1 ⊗ ∂_m` with `∂_{n+m}`.

Catalogue: qt-thm-w-p-dg-structure-on-the-nilhecke-algebras

First proved or stated (we believe): Khovanov, Qi (2012), An approach to categorification of some small quantum groups.
See more: khovanov-qi-approach-categorification-some p.4

Convention: the page's parameter `a` is `1`; strands are numbered from `0`. -/
theorem exists_unique_pdg_derivation_nilHecke (p : ℕ) [Fact p.Prime] (k : Type u) [Field k]
    [CharP k p] :
    (∀ n : ℕ,
      (∃ ρ : StrandAlgebra k n →ₐ[k] Module.End k (MvPolynomial (Fin n) k),
        Function.Injective ρ ∧
          (∀ i, ρ (dot k i) = LinearMap.mulLeft k (MvPolynomial.X i)) ∧
          ∀ j f, (MvPolynomial.X (⟨j.1, by omega⟩ : Fin n) - MvPolynomial.X
            (⟨j.1 + 1, by omega⟩ : Fin n)) *
              ρ (crossing k j) f =
            f - MvPolynomial.rename (Equiv.swap (⟨j.1, by omega⟩ : Fin n)
              (⟨j.1 + 1, by omega⟩ : Fin n)) f) ∧
      ∃ D : StrandAlgebra k n →ₗ[k] StrandAlgebra k n,
        (∀ i, D (dot k i) = dot k i ^ 2) ∧
        (∀ j, D (crossing k j) =
          -(dot k (⟨j.1, by omega⟩ : Fin n) * crossing k j) - crossing k j * dot k
            (⟨j.1 + 1, by omega⟩ : Fin n)) ∧
        PDG.IsPDGAlgebra p 2 (strandGrading k n) D ∧
        ∀ D' : StrandAlgebra k n →ₗ[k] StrandAlgebra k n,
          PDG.IsLeibniz D' → (∀ i, D' (dot k i) = dot k i ^ 2) →
          (∀ j, D' (crossing k j) =
            -(dot k (⟨j.1, by omega⟩ : Fin n) * crossing k j) - crossing k j * dot k
              (⟨j.1 + 1, by omega⟩ : Fin n)) →
          D' = D) ∧
    ∀ n m : ℕ, ∃ ι : StrandAlgebra k n ⊗[k] StrandAlgebra k m →ₐ[k]
        StrandAlgebra k (n + m),
      Function.Injective ι ∧
      (∀ i : Fin n, ι (dot k i ⊗ₜ 1) = dot k (Fin.castAdd m i)) ∧
      (∀ j : Fin (n - 1), ι (crossing k j ⊗ₜ 1) = crossing k ⟨j, by omega⟩) ∧
      (∀ i : Fin m, ι (1 ⊗ₜ dot k i) = dot k (Fin.natAdd n i)) ∧
      (∀ j : Fin (m - 1), ι (1 ⊗ₜ crossing k j) = crossing k ⟨n + j, by omega⟩) ∧
      ∀ (Dn : StrandAlgebra k n →ₗ[k] StrandAlgebra k n)
        (Dm : StrandAlgebra k m →ₗ[k] StrandAlgebra k m)
        (Dnm : StrandAlgebra k (n + m) →ₗ[k] StrandAlgebra k (n + m)),
        PDG.IsLeibniz Dn → (∀ i, Dn (dot k i) = dot k i ^ 2) →
        (∀ j, Dn (crossing k j) =
          -(dot k (⟨j.1, by omega⟩ : Fin n) * crossing k j) - crossing k j * dot k
            (⟨j.1 + 1, by omega⟩ : Fin n)) →
        PDG.IsLeibniz Dm → (∀ i, Dm (dot k i) = dot k i ^ 2) →
        (∀ j, Dm (crossing k j) =
          -(dot k (⟨j.1, by omega⟩ : Fin m) * crossing k j) - crossing k j * dot k
            (⟨j.1 + 1, by omega⟩ : Fin m)) →
        PDG.IsLeibniz Dnm → (∀ i, Dnm (dot k i) = dot k i ^ 2) →
        (∀ j, Dnm (crossing k j) =
          -(dot k (⟨j.1, by omega⟩ : Fin (n + m)) * crossing k j) - crossing k j * dot k
            (⟨j.1 + 1, by omega⟩ : Fin (n + m))) →
        Dnm ∘ₗ ι.toLinearMap =
          ι.toLinearMap ∘ₗ (Dn.rTensor (StrandAlgebra k m) + Dm.lTensor (StrandAlgebra k n)) :=
  sorry

end NilHecke
