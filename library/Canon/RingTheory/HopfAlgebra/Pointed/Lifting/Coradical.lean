import Canon.RingTheory.Coalgebra.Coradical
import Canon.RingTheory.HopfAlgebra.Pointed.Lifting

noncomputable section

open Coalgebra TensorProduct

namespace Coalgebra

variable {k D C : Type*} [Field k] [AddCommGroup D] [Module k D] [Coalgebra k D]
  [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- A linear map `ψ : D → C` from a graded coalgebra `D = ⨁ₙ D(n)` lifts the family
`eₙ : D(n) ≃ C_n / C_{n-1}` and makes it an isomorphism of graded coalgebras `D ≅ gr C`: `ψ` sends
`D(n)` into the `n`-th term `C_n` of the coradical filtration, `ψ(d) + C_{n-1} = eₙ(d)`, and on
`D(n)` the map `ψ` intertwines the comultiplications up to the degree-`(n-1)` part
`∑_{a+b=n-1} C_a ⊗ C_b` of the filtration of `C ⊗ C` (so the induced map on `gr` is
comultiplicative), and the counits on `D(0)`.
See more: egno-tensor-categories, §1.13, unnumbered.
Catalogue: qt-def-lifting-of-a-coradically-graded-coalgebra. -/
structure IsLiftingSection (𝒟 : ℕ → Submodule k D) [GradedCoalgebra 𝒟]
    (e : ∀ n, 𝒟 n ≃ₗ[k] AssociatedGradedPiece k C n) (ψ : D →ₗ[k] C) : Prop where
  /-- `ψ(D(n)) ⊆ C_n`. -/
  mem : ∀ n, ∀ d ∈ 𝒟 n, ψ d ∈ coradicalFiltration k C n
  /-- `ψ(d) + C_{n-1} = eₙ(d)` for `d ∈ D(n)`. -/
  mk_eq : ∀ n (d : 𝒟 n), Submodule.Quotient.mk ⟨ψ d, mem n d d.2⟩ = e n d
  /-- `Δ(ψ d) ≡ (ψ ⊗ ψ)(Δ d)` modulo `∑_{a+b=n-1} C_a ⊗ C_b`, for `d ∈ D(n)`. -/
  comul_sub_mem : ∀ n, ∀ d ∈ 𝒟 n,
    comul (R := k) (ψ d) - _root_.TensorProduct.map ψ ψ (comul (R := k) d) ∈
      ⨆ (pq : ℕ × ℕ) (_ : pq.1 + pq.2 + 1 = n), Submodule.map₂ (TensorProduct.mk k C C)
        (coradicalFiltration k C pq.1) (coradicalFiltration k C pq.2)
  /-- `ε(ψ d) = ε(d)` for `d ∈ D(0)`. -/
  counit_eq : ∀ d ∈ 𝒟 0, counit (R := k) (ψ d) = counit (R := k) d

/-- A lifting of a graded coalgebra `D = ⨁ₙ D(n)` (the source takes `D` coradically graded): a
coalgebra `C` together with an identification `gr C = D` of graded coalgebras, given as linear
isomorphisms `eₙ : D(n) ≃ C_n / C_{n-1}` which some lift `ψ : D → C` makes comultiplicative
(`Coalgebra.IsLiftingSection`).
See more: egno-tensor-categories, §1.13, unnumbered.
Catalogue: qt-def-lifting-of-a-coradically-graded-coalgebra. -/
structure Lifting (𝒟 : ℕ → Submodule k D) [GradedCoalgebra 𝒟] (C : Type*) [AddCommGroup C]
    [Module k C] [Coalgebra k C] where
  /-- The identification `eₙ : D(n) ≃ gr C(n) = C_n / C_{n-1}`. -/
  equiv : ∀ n, 𝒟 n ≃ₗ[k] AssociatedGradedPiece k C n
  /-- The identification is one of graded coalgebras. -/
  exists_isLiftingSection : ∃ ψ : D →ₗ[k] C, IsLiftingSection 𝒟 equiv ψ

end Coalgebra

namespace HopfAlgebra

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

/-- A lifting of a graded Hopf algebra `A = ⨁ₙ A(n)` (the source takes `A` coradically graded,
typically `A = B(V) # k[Γ]`): a pointed Hopf algebra `H` together with an identification
`gr H = A` of graded Hopf algebras, given as linear isomorphisms `eₙ : A(n) ≃ H_n / H_{n-1}` which
some lift `ψ : A → H` makes comultiplicative (`Coalgebra.IsLiftingSection`), unital and
multiplicative: `ψ(1) = 1` and `ψ(ab) - ψ(a)ψ(b) ∈ H_{i+j-1}` for `a ∈ A(i)`, `b ∈ A(j)`.
See more: egno-tensor-categories, §5.11, unnumbered.
See more: andruskiewitsch-schneider-pointed-hopf, Introduction, unnumbered (p. 3, item (2)).
Catalogue: qt-def-lifting-of-a-hopf-algebra. -/
structure Lifting (𝒜 : ℕ → Submodule k A) [GradedBialgebra 𝒜] (H : Type*) [Ring H]
    [HopfAlgebra k H] where
  /-- The identification `eₙ : A(n) ≃ gr H(n) = H_n / H_{n-1}`. -/
  equiv : ∀ n, 𝒜 n ≃ₗ[k] AssociatedGradedPiece k H n
  /-- `H` is pointed. -/
  isPointed : IsPointed k H
  /-- The identification is one of graded Hopf algebras. -/
  exists_section : ∃ ψ : A →ₗ[k] H, Coalgebra.IsLiftingSection 𝒜 equiv ψ ∧ ψ 1 = 1 ∧
    ∀ i j, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, ψ (a * b) - ψ a * ψ b ∈ coradicalFiltrationPred k H (i + j)

end HopfAlgebra
