import Canon.LinearAlgebra.RootSystem.WeightLattice
import Canon.RepresentationTheory.Lie.CategoryO.Verma
import Mathlib.Algebra.Lie.TensorProduct

universe u

open LieAlgebra Module TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieModule

variable (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]

/-- The multiplicity `dim_K Hom_L(U, V ⊗ W)` of a Lie module `U` in the tensor product `V ⊗ W`
of two Lie modules, `L` acting on `V ⊗ W` by `x (v ⊗ w) = x v ⊗ w + v ⊗ x w`. For `U` simple
with `End_L(U) = K` and `V ⊗ W` a direct sum of simple modules, it is the number of summands,
when that number is finite, isomorphic to `U`. An infinite-dimensional space of homomorphisms
gives `0` (the convention of `Module.finrank`); the print speaks only of finite-dimensional
modules.
See more: Sawin, Quantum groups at roots of unity and modularity, §5, eq. (6), pdf p. 22.

Catalogue: rt-def-classical-tensor-multiplicity. -/
noncomputable def tensorMultiplicity (U V W : Type*) [AddCommGroup U] [Module K U]
    [LieRingModule L U] [LieModule K L U] [AddCommGroup V] [Module K V] [LieRingModule L V]
    [LieModule K L V] [AddCommGroup W] [Module K W] [LieRingModule L W] [LieModule K L W] : ℕ :=
  finrank K (U →ₗ⁅K, L⁆ V ⊗[K] W)

end LieModule

namespace UniversalEnvelopingAlgebra

variable (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L]

/-- A module `M` over the universal enveloping algebra `U(L)` as a Lie module over `L`:
`⁅x, m⁆ = ι x • m`. Not an instance: it is applied where it is named.
See more: Sawin, Quantum groups at roots of unity and modularity, §5, eq. (6), pdf p. 22.

Catalogue: rt-def-classical-tensor-multiplicity. -/
abbrev lieRingModuleOfModule (M : Type*) [AddCommGroup M]
    [Module (UniversalEnvelopingAlgebra K L) M] : LieRingModule L M :=
  letI := LieRingModule.ofAssociativeModule (A := UniversalEnvelopingAlgebra K L) (M := M)
  LieRingModule.compLieHom M (ι K (L := L))

/-- The Lie module `M` of `lieRingModuleOfModule` is `K`-linear: `⁅t • x, m⁆ = t • ⁅x, m⁆` and
`⁅x, t • m⁆ = t • ⁅x, m⁆`, for `M` a `U(L)`-module whose `K`-structure is that of `U(L)`.
See more: Sawin, Quantum groups at roots of unity and modularity, §5, eq. (6), pdf p. 22.

Catalogue: rt-def-classical-tensor-multiplicity. -/
theorem lieModuleOfModule (M : Type*) [AddCommGroup M]
    [Module (UniversalEnvelopingAlgebra K L) M] [Module K M]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) M] :
    letI := lieRingModuleOfModule K L M
    LieModule K L M := by
  let _ := lieRingModuleOfModule K L M
  refine { smul_lie := fun t x m => ?_, lie_smul := fun t x m => ?_ }
  · change ι K (t • x) • m = t • (ι K x • m)
    rw [map_smul, smul_assoc]
  · change ι K x • (t • m) = t • (ι K x • m)
    rw [smul_comm]

end UniversalEnvelopingAlgebra

namespace LieAlgebra.IsKilling

open LieModule UniversalEnvelopingAlgebra

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

/-- The classical tensor multiplicity `N^μ_{λ,γ}`: for dominant weights `λ, γ, μ ∈ Λ⁺`, the
multiplicity of `W^μ` in `W^λ ⊗ W^γ ≅ ⊕_{μ ∈ Λ⁺} N^μ_{λ,γ} W^μ`, read as
`dim_K Hom_𝔤(W^μ, W^λ ⊗ W^γ)`, where `W^λ` is the simple highest-weight module `L(λ)`.
Regime: the source takes `𝔤` complex simple; here `𝔤` is any Killing Lie algebra, with a
splitting Cartan subalgebra `H` and a base `b`.
The source's quantum variant (generic `q`) is not treated here. Also unproved here: that
`L(λ) ≠ 0`. Until finiteness is proved, an infinite-dimensional `Hom` would give `0`
(`Module.finrank`).
Arguments: `l = λ`, `g = γ`, `m = μ`.
See more: Sawin, Quantum groups at roots of unity and modularity, §5, eq. (6), pdf p. 22.
Catalogue: rt-def-classical-tensor-multiplicity. -/
noncomputable def classicalTensorMultiplicity (l g m : b.dominantWeightMonoid) : ℕ :=
  letI := lieRingModuleOfModule K L (simpleQuotientVerma H b (m : Dual K H))
  letI := lieRingModuleOfModule K L (simpleQuotientVerma H b (l : Dual K H))
  letI := lieRingModuleOfModule K L (simpleQuotientVerma H b (g : Dual K H))
  haveI := lieModuleOfModule K L (simpleQuotientVerma H b (m : Dual K H))
  haveI := lieModuleOfModule K L (simpleQuotientVerma H b (l : Dual K H))
  haveI := lieModuleOfModule K L (simpleQuotientVerma H b (g : Dual K H))
  LieModule.tensorMultiplicity K L (simpleQuotientVerma H b (m : Dual K H))
    (simpleQuotientVerma H b (l : Dual K H)) (simpleQuotientVerma H b (g : Dual K H))

end LieAlgebra.IsKilling
