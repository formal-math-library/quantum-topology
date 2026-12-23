import Mathlib.Topology.Homotopy.HSpaces
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.TensorProduct.Graded.Internal
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.FreeModule.Basic

universe u v

open scoped TensorProduct

/-- A *topological Lie group* is a topological group whose underlying space is a manifold: a
Hausdorff space in which every point has a neighbourhood homeomorphic to an open subset of `ℝⁿ`,
for one `n`. The manifold is topological; by Gleason–Montgomery–Zippin such a group carries a
unique compatible analytic Lie group structure, which is Mathlib's `LieGroup`. Discrete groups are
the Lie groups of dimension `0`.

Original citation: Hatcher, Algebraic Topology, §3.C.
See more: Etingof, Lie groups and Lie algebras, arXiv:2201.09397, Remark 2.3; Definition 1.2; Cohen,
Bundles, Homotopy, and Manifolds, Definition 3.20; Kirillov, Introduction to Lie Groups and Lie
Algebras, Definition 2.1.
Catalogue: ht-def-lie-group. -/
class IsTopologicalLieGroup (G : Type u) [Group G] [TopologicalSpace G] : Prop
    extends IsTopologicalGroup G, T2Space G where
  /-- `G` is locally Euclidean of some dimension `n`: it has an atlas of charts onto open subsets
  of `ℝⁿ`. -/
  exists_chartedSpace : ∃ n : ℕ, Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) G)

/-- An *H-space structure* on a space `X` (in the sense of Hatcher's *Vector bundles and
K-theory*): a continuous multiplication `μ : X × X → X` with a strict two-sided identity `e`,
`μ (e, x) = x = μ (x, e)`. Neither associativity nor inverses are assumed. The empty space carries
no such structure. It is stronger than Mathlib's `HSpace`, whose unit laws hold up to homotopy.

Original citation: Hatcher, Vector Bundles and K-Theory, §2.3.
See more: Cutler, H-Spaces I, Lemma 1.1, Example 1.1(2).
Catalogue: ht-def-h-space-3. -/
structure StrictHSpace (X : Type u) [TopologicalSpace X] where
  /-- The multiplication `μ : X × X → X`. -/
  hmul : C(X × X, X)
  /-- The two-sided identity element. -/
  e : X
  /-- `e` is a left identity. -/
  e_hmul : ∀ x, hmul (e, x) = x
  /-- `e` is a right identity. -/
  hmul_e : ∀ x, hmul (x, e) = x

/-- The H-space structure given by the multiplication of a topological unital magma, for example
the unit spheres `S¹ ⊂ ℂ` and `S³ ⊂ ℍ`.

Original citation: Hatcher, Vector Bundles and K-Theory, §2.3.
See more: Cutler, H-Spaces I, Lemma 1.1, Example 1.1(2).
Catalogue: ht-def-h-space-3. -/
def StrictHSpace.ofContinuousMul (M : Type u) [TopologicalSpace M] [MulOneClass M]
    [ContinuousMul M] : StrictHSpace M where
  hmul := ⟨fun p => p.1 * p.2, continuous_mul⟩
  e := 1
  e_hmul x := one_mul x
  hmul_e x := mul_one x

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- The `R`-linear map `A → A ⊗ A` underlying an algebra map `ψ : A → 𝒜 ᵍ⊗ 𝒜` into the graded
tensor product (forgetting the Koszul-signed product of the target).

Original citation: May, Ponto, More Concise Algebraic Topology, §9.1.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 1, Definitions 2.3 and 3.1.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
noncomputable def GradedQuasiHopfAlgebra.linearComul (ψ : A →ₐ[R] 𝒜 ᵍ⊗[R] 𝒜) :
    A →ₗ[R] A ⊗[R] A :=
  (GradedTensorProduct.of R 𝒜 𝒜).symm.toLinearMap ∘ₗ ψ.toLinearMap

/-- An *associative quasi-Hopf algebra* structure on an `ℕ`-graded associative unital
`R`-algebra `A = ⨁ 𝒜 n`: a coproduct `ψ : A → A ⊗ A` which is a map of algebras for the
Koszul-signed product on `A ⊗ A` and preserves degree, a counit `ε : A → R`, an algebra map
vanishing in positive degrees, with `(ε ⊗ id) ψ = id = (id ⊗ ε) ψ`, a left antipode
`χ_L : A → A` with `μ (χ_L ⊗ id) ψ = η ε` and a right antipode `χ_R : A → A` with
`μ (id ⊗ χ_R) ψ = η ε` (the Hopf part; May–Ponto Def. 20.3.1 asks for one two-sided antipode of a
coassociative bialgebra). The coproduct need not be coassociative (⸢quasi⸣), as for the rational
cohomology of an H-space that is not homotopy associative. Then convolution is not associative
and the two antipodes can differ: for `ℚ[a, b, c, d]` (degrees 2, 2, 4, 6, `a`, `b` primitive,
`ψ c = c ⊗ 1 + 1 ⊗ c + a ⊗ b`, `ψ d = d ⊗ 1 + 1 ⊗ d + c ⊗ a`), the rational cohomology of an
H-space structure on `K(ℚ,2)² × K(ℚ,4) × K(ℚ,6)`, `χ_L d = -d + ca - a²b` but `χ_R d = -d + ca`,
so no single `χ` satisfies both laws. In the connected case both one-sided antipodes exist and are
unique (recursion on degree); for coassociative `ψ` they coincide. The product is associative (a
`Ring`),
as in the standard example `H*(X; ℚ)`; May–Ponto also allow non-associative quasi-Hopf algebras
(Lemma 21.1.1, Cor. 22.3.3(i)), which this structure does not cover. Commutativity and
connectedness are adjectives, not fields.

Original citation: May, Ponto, More Concise Algebraic Topology, §9.1.
See more: May, Hopf algebra notes, Ch. 1, Definitions 2.3 and 3.1.
Catalogue: ht-def-quasi-hopf-algebra-non-coassociative-hopf-algebra. -/
structure GradedQuasiHopfAlgebra where
  /-- The coproduct, an algebra map into the graded (Koszul-signed) tensor product. -/
  comul : A →ₐ[R] 𝒜 ᵍ⊗[R] 𝒜
  /-- The counit. -/
  counit : A →ₐ[R] R
  /-- The coproduct of an element of degree `n` lies in `⨁_{i+j=n} 𝒜 i ⊗ 𝒜 j`. -/
  comul_mem : ∀ n, ∀ a ∈ 𝒜 n, GradedQuasiHopfAlgebra.linearComul 𝒜 comul a ∈
    ⨆ (i : ℕ) (j : ℕ) (_ : i + j = n),
      LinearMap.range (TensorProduct.map (𝒜 i).subtype (𝒜 j).subtype)
  /-- The counit vanishes in positive degrees. -/
  counit_eq_zero : ∀ n, 0 < n → ∀ a ∈ 𝒜 n, counit a = 0
  /-- Left counitality `(ε ⊗ id) ψ = id`. -/
  lid_rTensor_counit : ∀ a, TensorProduct.lid R A
    (counit.toLinearMap.rTensor A (GradedQuasiHopfAlgebra.linearComul 𝒜 comul a)) = a
  /-- Right counitality `(id ⊗ ε) ψ = id`. -/
  rid_lTensor_counit : ∀ a, TensorProduct.rid R A
    (counit.toLinearMap.lTensor A (GradedQuasiHopfAlgebra.linearComul 𝒜 comul a)) = a
  /-- The left antipode `χ_L`. -/
  leftAntipode : A →ₗ[R] A
  /-- Left antipode law `μ (χ_L ⊗ id) ψ = η ε`. -/
  mul_leftAntipode_rTensor_comul : LinearMap.mul' R A ∘ₗ leftAntipode.rTensor A ∘ₗ
      GradedQuasiHopfAlgebra.linearComul 𝒜 comul = Algebra.linearMap R A ∘ₗ counit.toLinearMap
  /-- The right antipode `χ_R`. -/
  rightAntipode : A →ₗ[R] A
  /-- Right antipode law `μ (id ⊗ χ_R) ψ = η ε`. -/
  mul_rightAntipode_lTensor_comul : LinearMap.mul' R A ∘ₗ rightAntipode.lTensor A ∘ₗ
      GradedQuasiHopfAlgebra.linearComul 𝒜 comul = Algebra.linearMap R A ∘ₗ counit.toLinearMap

namespace ComponentHopfAlgebra

/-- The set `πA` of grouplike elements of degree `0` for a coproduct `Δ`: the nonzero `g ∈ A₀`
with `Δ g = g ⊗ g`.

Original citation: May, Ponto, More Concise Algebraic Topology, Ch. 21.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 2 opening; Definition 3.1(ii)–(iii);
Kauffman, Right integrals and invariants of three-manifolds, arXiv:math/9911252.
Catalogue: ht-def-component-hopf-algebra. -/
def grouplikes (Δ : A →ₗ[R] A ⊗[R] A) : Set A :=
  {g | g ∈ 𝒜 0 ∧ g ≠ 0 ∧ Δ g = g ⊗ₜ g}

/-- The component `A_g = R g ⊕ Ā_g` of `g` for a coproduct `Δ`, where `Ā_g` is spanned by the
elements `x` of positive degree with `Δ x = x ⊗ g + Σ x' ⊗ x'' + g ⊗ x`, `x'` and `x''` of
positive degree.

Original citation: May, Ponto, More Concise Algebraic Topology, Ch. 21.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 2 opening; Definition 3.1(ii)–(iii);
Kauffman, Right integrals and invariants of three-manifolds, arXiv:math/9911252.
Catalogue: ht-def-component-hopf-algebra. -/
def component (Δ : A →ₗ[R] A ⊗[R] A) (g : A) : Submodule R A :=
  R ∙ g ⊔ Submodule.span R {x | ∃ n, 0 < n ∧ x ∈ 𝒜 n ∧ Δ x - (x ⊗ₜ g + g ⊗ₜ x) ∈
    ⨆ (i : ℕ) (j : ℕ) (_ : 0 < i) (_ : 0 < j),
      LinearMap.range (TensorProduct.map (𝒜 i).subtype (𝒜 j).subtype)}

end ComponentHopfAlgebra

open ComponentHopfAlgebra Classical in
/-- A *component Hopf algebra*: a graded associative quasi-Hopf algebra `A` whose coproduct is
coassociative and whose left and right antipodes agree, so that `A` is an associative graded Hopf
algebra with the two-sided antipode `χ = χ_L = χ_R` (for coassociative `ψ` the agreement also
follows from associativity of convolution, `χ_L = χ_L * (id * χ_R) = (χ_L * id) * χ_R = χ_R`),
whose underlying coalgebra is a component coalgebra (`A₀` is `R`-free, each component `A_g`,
`g ∈ πA`, is a subcoalgebra, and `A = ⨁_{g ∈ πA} A_g`), and whose set `πA` of grouplike elements
is a group under the product. It is the structure on the homology of a grouplike homotopy
associative H-space that need not be connected; concentrated in degree `0` it is a group algebra.

The base ring `R` is assumed (`hR`) to have no idempotents other than `0` and `1`, for example a
field, a domain or a local ring. This is the source's implicit hypothesis: May–Ponto infer
`ε(g) = 1` for every grouplike `g` from the freeness of `A₀`, but counitality only gives
`ε(g) g = g`, so `ε(g)` is a nonzero idempotent, which is `1` exactly under `hR`. Without it, over
a ring with an idempotent `e ≠ 0, 1` (such as `ℤ/6`), `e • 1` and `1` would be distinct grouplikes
whose components both contain `e • 1`, and no algebra, not even `R` or a group algebra `R[G]`,
would satisfy the remaining axioms.

Original citation: May, Ponto, More Concise Algebraic Topology, Ch. 21.
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 2 opening; Definition 3.1(ii)–(iii);
Kauffman, Right integrals and invariants of three-manifolds, arXiv:math/9911252.
Catalogue: ht-def-component-hopf-algebra. -/
structure ComponentHopfAlgebra (hR : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    extends GradedQuasiHopfAlgebra 𝒜 where
  /-- Coassociativity `(ψ ⊗ id) ψ = (id ⊗ ψ) ψ`. -/
  coassoc : ∀ a, TensorProduct.assoc R A A A
      ((GradedQuasiHopfAlgebra.linearComul 𝒜 comul).rTensor A
        (GradedQuasiHopfAlgebra.linearComul 𝒜 comul a)) =
    (GradedQuasiHopfAlgebra.linearComul 𝒜 comul).lTensor A
      (GradedQuasiHopfAlgebra.linearComul 𝒜 comul a)
  /-- The left and right antipodes agree, giving a two-sided antipode. -/
  leftAntipode_eq_rightAntipode : leftAntipode = rightAntipode
  /-- The degree-`0` part is a free `R`-module. -/
  free_zero : Module.Free R (𝒜 0)
  /-- Each component is a subcoalgebra. -/
  comul_mem_component : ∀ g ∈ grouplikes 𝒜 (GradedQuasiHopfAlgebra.linearComul 𝒜 comul),
    ∀ x ∈ component 𝒜 (GradedQuasiHopfAlgebra.linearComul 𝒜 comul) g,
      GradedQuasiHopfAlgebra.linearComul 𝒜 comul x ∈ LinearMap.range (TensorProduct.map
        (component 𝒜 (GradedQuasiHopfAlgebra.linearComul 𝒜 comul) g).subtype
        (component 𝒜 (GradedQuasiHopfAlgebra.linearComul 𝒜 comul) g).subtype)
  /-- `A` is the internal direct sum of its components. -/
  isInternal : DirectSum.IsInternal fun g : grouplikes 𝒜
    (GradedQuasiHopfAlgebra.linearComul 𝒜 comul) =>
      component 𝒜 (GradedQuasiHopfAlgebra.linearComul 𝒜 comul) g
  /-- Every grouplike element has a grouplike two-sided inverse. -/
  exists_inv : ∀ g ∈ grouplikes 𝒜 (GradedQuasiHopfAlgebra.linearComul 𝒜 comul),
    ∃ h ∈ grouplikes 𝒜 (GradedQuasiHopfAlgebra.linearComul 𝒜 comul), g * h = 1 ∧ h * g = 1
