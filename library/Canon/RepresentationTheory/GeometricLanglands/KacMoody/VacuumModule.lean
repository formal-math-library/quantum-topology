import Canon.LinearAlgebra.RootSystem.GeneralizedCartan
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Level
import Canon.RepresentationTheory.HarishChandraModule.Profinite
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.DirectSum
import Mathlib.RingTheory.Derivation.Lie

universe u v w

open scoped TensorProduct DirectSum

noncomputable section

namespace LieAlgebra.ProfiniteStructure

variable {k : Type u} [Field k] {h : Type v} [LieRing h] [LieAlgebra k h] {ι : Type w}
  [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]

/-- A discrete (smooth) module over a profinite-dimensional `𝔥` (Canon's `ProfiniteStructure`), for
a Lie-ring module `V`: every stabilizer is open, i.e. contains some `𝔥_i` (on `U(𝔥)`-modules, the
condition defining `ProfiniteStructure.moduleCat`).
See more: Raskin, W-algebras and Whittaker categories, footnote 83, p. 77.
Catalogue: rt-def-discrete-module. -/
def IsDiscreteModule (P : ProfiniteStructure k h ι) (V : Type*) [AddCommGroup V]
    [LieRingModule h V] : Prop :=
  ∀ v : V, ∃ i, ∀ x ∈ P.ideal i, ⁅x, v⁆ = 0

end LieAlgebra.ProfiniteStructure

namespace LieAlgebra.IsKilling

open LieModule UniversalEnvelopingAlgebra

variable {K L : Type u} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

/-- The universal Verma module `M_univ = U(𝔤) ⊗_{U(𝔫)} k`, `𝔫` the span of the positive root
spaces of `b` acting by `0`: the Verma module with its highest weight deformed (`U(𝔥)` acts freely).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
§9.3, unnumbered, p. 70.
Catalogue: rt-con-universal-verma-module. -/
abbrev universalVerma : Type u :=
  inducedCharacterModule (LieSubalgebra.lieSpan K L
    (⋃ (i : H.root) (_ : b.IsPos i), (rootSpace H (i.1 : H → K) : Set L))) 0

end LieAlgebra.IsKilling

namespace LieAlgebra

variable (k : Type u) [Field k] [CharZero k] {ι : Type w} [Fintype ι] (m : ι → Type v)
  [∀ i, LieRing (m i)] [∀ i, LieAlgebra k (m i)]

/-- The invariant form `κ = Σᵢ κᵢ` on `𝔪 = ⊕ᵢ 𝔪ᵢ` determined by forms `κᵢ` on the summands.
See more: Frenkel, Langlands correspondence for loop groups, §6.3.2, unnumbered, prose, p. 184.
Catalogue: rt-con-critical-inner-products-kappa-i-c-m-i-affine-kac-moody-algeb. -/
def directSumForm (κ : ∀ i, LinearMap.BilinForm k (m i)) : LinearMap.BilinForm k (⨁ i, m i) :=
  ∑ i, (κ i).compl₁₂ (DirectSum.component k ι m i) (DirectSum.component k ι m i)

/-- The vacuum module `V_(κ)(𝔪) = U_κ(𝔪̂)/U_κ(𝔪̂)·𝔪[[t]]` over the affine Kac–Moody algebra
`𝔪̂^(κ) = FormalAffineKacMoody k 𝔪 (Σᵢ κᵢ)`, `𝔪 = ⊕ᵢ 𝔪ᵢ` (`≅ ⊗ᵢ V_{κᵢ}(𝔪ᵢ)`).
See more: Frenkel, Langlands correspondence for loop groups, §6.3.2, unnumbered, prose, p. 184.
Catalogue: rt-con-critical-inner-products-kappa-i-c-m-i-affine-kac-moody-algeb. -/
abbrev leviVacuumModule (κ : ∀ i, LinearMap.BilinForm k (m i))
    (hκ : (directSumForm k m κ).lieInvariant (⨁ i, m i)) (hκs : (directSumForm k m κ).IsSymm) :
    Type _ :=
  FormalAffineKacMoody.VacuumModule k (⨁ i, m i) (directSumForm k m κ) hκ hκs

end LieAlgebra

namespace LieAlgebra

open UniversalEnvelopingAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The Whittaker module `U_ℏ(𝔩) ⊗_{U_ℏ(𝔫_-^L)} ψ_L = U(𝔩)/U(𝔩)·{y - ψ(y) : y ∈ 𝔫_-^L}`.
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
p. 16, prose.
Catalogue: rt-con-verma-whittaker-module-levi-subalgebra. -/
abbrev leviWhittaker (l : LieSubalgebra R L) (n : LieSubalgebra R l) (ψ : LieCharacter R n) :
    Type _ :=
  UniversalEnvelopingAlgebra R l ⧸ Submodule.span (UniversalEnvelopingAlgebra R l)
    (Set.range fun y : n ↦ ι R (y : l) - algebraMap R _ (ψ y))

/-- The Verma–Whittaker module `MW_L = U_ℏ ⊗_{U_ℏ(𝔭_L)} W⁻_L(μ)`: `𝔭_L` acts through `π : 𝔭_L → 𝔩`
on the Whittaker module twisted by the shift `μ` (`x ↦ x + μ(x)`).
See more: Bezrukavnikov–Finkelberg, Equivariant Satake category and Kostant–Whittaker reduction,
p. 16, prose.
Catalogue: rt-con-verma-whittaker-module-levi-subalgebra. -/
abbrev vermaWhittaker (l p : LieSubalgebra R L) (n : LieSubalgebra R l) (ψ : LieCharacter R n)
    (π : p →ₗ⁅R⁆ l) (μ : LieCharacter R l) : Type _ :=
  (UniversalEnvelopingAlgebra R L ⊗[R] leviWhittaker l n ψ) ⧸
    Submodule.span (UniversalEnvelopingAlgebra R L) (Set.range fun q : p × leviWhittaker l n ψ ↦
      ι R (q.1 : L) ⊗ₜ[R] q.2 - (1 : UniversalEnvelopingAlgebra R L) ⊗ₜ[R]
        ((ι R (π q.1) + algebraMap R _ (μ (π q.1))) • q.2))

/-- The generators `e_i^R` of the right action `a` of the line `𝔫_{α_i} ⊆ 𝔫₊` on `U`: the fields
`a(e)`, `0 ≠ e ∈ 𝔫_{α_i}` (canonical up to a scalar when the line is one-dimensional).
See more: Frenkel, Langlands correspondence for loop groups, §5.4.2, p. 146, prose.
Catalogue: rt-con-canonical-generators-e-i-r-right-action-n-i-u-u. -/
def simpleRootVectorFields {k n A ι : Type*} [Field k] [LieRing n] [LieAlgebra k n] [CommRing A]
    [Algebra k A] (a : n →ₗ⁅k⁆ Derivation k A A) (line : ι → Submodule k n) (i : ι) :
    Set (Derivation k A A) :=
  a '' ((line i : Set n) \ {0})

end LieAlgebra
