import Mathlib.Algebra.WithConv
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.DividedPowerAlgebra.Init
import Mathlib.Topology.Constructions

open TensorProduct

namespace DividedPowerAlgebra

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The weight-`k` part of the divided power algebra `Γ(M)`: the `R`-span of the products
`m₁^(r₁) ⋯ m_j^(r_j)` (`m^(r) = dp R r m`) with `r₁ + ⋯ + r_j = k`, a product being indexed by a
multiset of pairs `(r, m)`. For `M = R` this is Hatcher's degree-`n·k` part `R·α_k` of `Γ_R[α]`,
`α` in dimension `n`.
Original citation: Hatcher, Algebraic Topology, §3.C.
See more: Chambert-Loir–de Frutos-Fernández, Formalizing Polynomial Laws and the Universal Divided
Power Algebra, arXiv:2512.05750, Definition 3.2.
Catalogue: ht-def-divided-power-algebra. -/
noncomputable def grade (k : ℕ) : Submodule R (DividedPowerAlgebra R M) :=
  Submodule.span R {x | ∃ s : Multiset (ℕ × M),
    (s.map Prod.fst).sum = k ∧ (s.map fun p => dp R p.1 p.2).prod = x}

end DividedPowerAlgebra

namespace TensorPower

/-- The `(n, m)`-shuffles: the permutations `σ` of `{0, …, n+m-1}` increasing on the first `n`
letters and on the last `m`. They are the representatives of the cosets `σ(Sₙ × Sₘ)` in
`S_{n+m}` that Hazewinkel's product on `SM` sums over.
See more: Hazewinkel, Formal groups and applications, Note (E.6.4), p. 516.
Catalogue: ht-con-the-free-commutative-coalgebra-sm-on-a-module. -/
def shuffles (n m : ℕ) : Finset (Equiv.Perm (Fin (n + m))) :=
  Finset.univ.filter fun σ =>
    (∀ i j : Fin n, i < j → σ (Fin.castAdd m i) < σ (Fin.castAdd m j)) ∧
      ∀ i j : Fin m, i < j → σ (Fin.natAdd n i) < σ (Fin.natAdd n j)

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The shuffle product `M^{⊗n} × M^{⊗m} → M^{⊗(n+m)}`, `x·y = Σ_σ σ(x ⊗ y)` over the
`(n, m)`-shuffles `σ`, where `σ` moves the tensor factor in position `i` to position `σ i`. On
symmetric tensors this is Hazewinkel's product `SⁿM × SᵐM → S^{n+m}M` on the free commutative
coalgebra `SM`.
See more: Hazewinkel, Formal groups and applications, Note (E.6.4), p. 516.
Catalogue: ht-con-the-free-commutative-coalgebra-sm-on-a-module. -/
noncomputable def shuffleMul (n m : ℕ) : ⨂[R]^n M →ₗ[R] ⨂[R]^m M →ₗ[R] ⨂[R]^(n + m) M :=
  (TensorProduct.mk R _ _).compr₂
    (∑ σ ∈ shuffles n m,
      ((PiTensorProduct.reindex R (fun _ : Fin (n + m) => M) σ).toLinearMap ∘ₗ
        (mulEquiv : ⨂[R]^n M ⊗[R] ⨂[R]^m M ≃ₗ[R] ⨂[R]^(n + m) M).toLinearMap))

end TensorPower

namespace Coalgebra

variable (R C : Type*) [CommSemiring R] [AddCommMonoid C] [Module R C]

/-- The coradical topology on the `R`-linear dual `C^∨ = Hom_R(C, R)` of a coalgebra `C`, written
`WithConv (C →ₗ[R] R)` for its convolution ring structure: the topology induced by the pointwise
evaluation embedding `C^∨ ⊆ ∏_{x ∈ C} R`, with each factor `R` discrete. Its basic neighbourhoods
of `φ` are the sets of `ψ` agreeing with `φ` on finitely many elements of `C`.
See more: Lurie, Elliptic cohomology II: orientations, Definition 1.3.11, p. 33.
Catalogue: ht-def-coradical-topology. -/
@[instance_reducible]
def coradicalTopology : TopologicalSpace (WithConv (C →ₗ[R] R)) :=
  TopologicalSpace.induced (fun φ : WithConv (C →ₗ[R] R) => fun x : C => φ.ofConv x)
    (@Pi.topologicalSpace C (fun _ => R) fun _ => ⊥)

end Coalgebra
