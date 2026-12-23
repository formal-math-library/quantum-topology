import Canon.Topology.VectorBundle.Classical.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology

open Bundle Topology

/-- The *complex conjugate* `V̄` of a complex vector space `V`: the same additive group (and
topology, norm), with scalar multiplication `λ ·_V̄ v = λ̄ ·_V v`. A type synonym, so that `V` and
`V̄` carry different `ℂ`-module structures.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Complex conjugate bundles');
Freed, Differential geometry; Dereziński, Introduction to representations of the canonical
commutation and anticommutation relations, arXiv:math-ph/0511030.
Original citation: Milnor, Stasheff, Characteristic Classes, §14.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3, 'Complex conjugate bundles';
Freed, Differential geometry; Dereziński, Introduction to representations of the canonical
commutation and anticommutation relations, arXiv:math-ph/0511030.
Catalogue: ht-def-conjugate-bundle.

Convention: this is the carrier alone; the addition of `V` and the conjugated scalars are instances on it, proved equal to those of `Module.Conjugate`.
See more: standard textbooks -/
def ConjugateSpace (V : Type*) : Type _ := V

namespace ConjugateSpace

variable {V : Type*}

/-- The identity map `V → V̄`, conjugate-linear.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Complex conjugate bundles');
Freed, Differential geometry; Dereziński, Introduction to representations of the canonical
commutation and anticommutation relations, arXiv:math-ph/0511030.
Original citation: Milnor, Stasheff, Characteristic Classes, §14.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3, 'Complex conjugate bundles';
Freed, Differential geometry; Dereziński, Introduction to representations of the canonical
commutation and anticommutation relations, arXiv:math-ph/0511030.
Catalogue: ht-def-conjugate-bundle. -/
def toConj : V ≃ ConjugateSpace V := Equiv.refl V

/-- `V̄` has the additive group of `V`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Complex conjugate bundles');
Freed, Differential geometry; Dereziński, Introduction to representations of the canonical
commutation and anticommutation relations, arXiv:math-ph/0511030.
Original citation: Milnor, Stasheff, Characteristic Classes, §14.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3, 'Complex conjugate bundles';
Freed, Differential geometry; Dereziński, Introduction to representations of the canonical
commutation and anticommutation relations, arXiv:math-ph/0511030.
Catalogue: ht-def-conjugate-bundle. -/
instance [AddCommGroup V] : AddCommGroup (ConjugateSpace V) := ‹AddCommGroup V›

/-- The conjugated scalar multiplication `λ ·_V̄ v = λ̄ ·_V v`, i.e. `V` viewed as a module along
complex conjugation `starRingEnd ℂ : ℂ →+* ℂ`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Complex conjugate bundles');
Freed, Differential geometry; Dereziński, Introduction to representations of the canonical
commutation and anticommutation relations, arXiv:math-ph/0511030.
Original citation: Milnor, Stasheff, Characteristic Classes, §14.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3, 'Complex conjugate bundles';
Freed, Differential geometry; Dereziński, Introduction to representations of the canonical
commutation and anticommutation relations, arXiv:math-ph/0511030.
Catalogue: ht-def-conjugate-bundle. -/
instance [AddCommGroup V] [Module ℂ V] : Module ℂ (ConjugateSpace V) :=
  Module.compHom V (starRingEnd ℂ)

/-- `V̄` has the topology of `V`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Complex conjugate bundles');
Freed, Differential geometry; Dereziński, Introduction to representations of the canonical
commutation and anticommutation relations, arXiv:math-ph/0511030.
Original citation: Milnor, Stasheff, Characteristic Classes, §14.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3, 'Complex conjugate bundles';
Freed, Differential geometry; Dereziński, Introduction to representations of the canonical
commutation and anticommutation relations, arXiv:math-ph/0511030.
Catalogue: ht-def-conjugate-bundle. -/
instance [TopologicalSpace V] : TopologicalSpace (ConjugateSpace V) := ‹TopologicalSpace V›

/-- `V̄` has the norm of `V`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Complex conjugate bundles');
Freed, Differential geometry; Dereziński, Introduction to representations of the canonical
commutation and anticommutation relations, arXiv:math-ph/0511030.
Original citation: Milnor, Stasheff, Characteristic Classes, §14.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3, 'Complex conjugate bundles';
Freed, Differential geometry; Dereziński, Introduction to representations of the canonical
commutation and anticommutation relations, arXiv:math-ph/0511030.
Catalogue: ht-def-conjugate-bundle. -/
instance [NormedAddCommGroup V] : NormedAddCommGroup (ConjugateSpace V) := ‹NormedAddCommGroup V›

/-- A normed complex space `V` has normed conjugate `V̄`: `‖λ̄ v‖ = ‖λ‖ ‖v‖`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Complex conjugate bundles');
Freed, Differential geometry; Dereziński, Introduction to representations of the canonical
commutation and anticommutation relations, arXiv:math-ph/0511030.
Original citation: Milnor, Stasheff, Characteristic Classes, §14.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3, 'Complex conjugate bundles';
Freed, Differential geometry; Dereziński, Introduction to representations of the canonical
commutation and anticommutation relations, arXiv:math-ph/0511030.
Catalogue: ht-def-conjugate-bundle. -/
instance [NormedAddCommGroup V] [NormedSpace ℂ V] : NormedSpace ℂ (ConjugateSpace V) where
  norm_smul_le c v := (norm_smul_le (starRingEnd ℂ c) (toConj.symm v)).trans_eq
    (by rw [Complex.norm_conj]; rfl)

end ConjugateSpace

namespace Bundle

section Endomorphism

variable (R : Type*) {B : Type*} (F : Type*) (E : B → Type*) [Semiring R]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module R (E b)] [TopologicalSpace (TotalSpace F E)]

/-- An *endomorphism* `a : E → E` of a vector bundle: a linear map `a(b) : E b → E b` of each
fibre into itself, not necessarily invertible, such that the total map `⟨b, v⟩ ↦ ⟨b, a(b) v⟩` is
continuous. Any coefficient ring (Hatcher's chapter 2 takes `ℂ`); the zero bundle has exactly
one endomorphism.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Definition 2.1.31; Randal-Williams,
Characteristic classes and K-theory, §1.1.1 and §4.2.
Catalogue: ht-def-vector-bundle-endomorphism. -/
structure VectorBundleEnd where
  /-- The linear map `a(b) : E b → E b` on the fibre over `b`. -/
  fiberMap : ∀ b, E b →ₗ[R] E b
  /-- The total map `⟨b, v⟩ ↦ ⟨b, a(b) v⟩` is continuous. -/
  continuous_toFun : Continuous fun x : TotalSpace F E =>
    TotalSpace.mk' F x.proj (fiberMap x.proj x.snd)

end Endomorphism

variable {B : Type*}

/-- The *conjugate bundle* `Ē` of a complex vector bundle `(F, E)`: fibres `Ē b = (E b)̄`, the
same vectors with conjugated scalar multiplication, model fibre `F̄`, and (instance below) the same
total space. The charts of `E`, read `Ē b → F̄`, are `ℂ`-linear, so they are charts of `Ē`;
composed with `F̄ ≅ ℂⁿ`, `z ↦ z̄`, for `F = ℂⁿ`, they are Hatcher's, with conjugate gluing
functions. Any base and any rank, rank zero included.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Complex conjugate bundles').
Original citation: Milnor, Stasheff, Characteristic Classes, §14.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3, 'Complex conjugate bundles';
Freed, Differential geometry; Dereziński, Introduction to representations of the canonical
commutation and anticommutation relations, arXiv:math-ph/0511030.
Catalogue: ht-def-conjugate-bundle. -/
abbrev ConjugateBundle (E : B → Type*) : B → Type _ := fun b => ConjugateSpace (E b)

/-- The total space of `Ē` (model `F̄`) is the total space of `E`, with its topology.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Complex conjugate bundles');
Freed, Differential geometry; Dereziński, Introduction to representations of the canonical
commutation and anticommutation relations, arXiv:math-ph/0511030.
Original citation: Milnor, Stasheff, Characteristic Classes, §14.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3, 'Complex conjugate bundles';
Freed, Differential geometry; Dereziński, Introduction to representations of the canonical
commutation and anticommutation relations, arXiv:math-ph/0511030.
Catalogue: ht-def-conjugate-bundle. -/
instance ConjugateBundle.TotalSpace.topologicalSpace {F : Type*} {E : B → Type*}
    [TopologicalSpace (TotalSpace F E)] :
    TopologicalSpace (TotalSpace (ConjugateSpace F) (ConjugateBundle E)) :=
  ‹TopologicalSpace (TotalSpace F E)›

section ExteriorPower

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] (k : ℕ) (E : B → Type*)
  [∀ b, AddCommGroup (E b)] [∀ b, Module 𝕜 (E b)]

/-- The fibres `λᵏ(E) b = ⋀ᵏ(E b)` of the `k`-th *exterior power bundle* of a (real or complex)
vector bundle `E`; model fibre `⋀ᵏ F`. `λ⁰(E)` has fibres `𝕜` and `λᵏ(E) = 0` for `k > rank`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Complex conjugate bundles');
Freed, Differential geometry; Dereziński, Introduction to representations of the canonical
commutation and anticommutation relations, arXiv:math-ph/0511030.
See more: May, A concise course in algebraic topology, §3, unnumbered, prose (p. 210).
Catalogue: ht-def-exterior-power-bundle-e. -/
abbrev ExteriorPowerBundle : B → Type _ := fun b => ⋀[𝕜]^k (E b)

variable [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace (TotalSpace F E)]

namespace ExteriorPowerBundle

variable {E}

/-- The chart `U × ⋀ᵏ F → λᵏ(E)`, `(b, w) ↦ ⋀ᵏ(e_b⁻¹) w`, of a linear local trivialization `e`
of `E` over `U`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Complex conjugate bundles');
Freed, Differential geometry; Dereziński, Introduction to representations of the canonical
commutation and anticommutation relations, arXiv:math-ph/0511030.
See more: May, A concise course in algebraic topology, §3, unnumbered, prose (p. 210).
Catalogue: ht-def-exterior-power-bundle-e. -/
noncomputable def chart (e : Trivialization F (π F E)) [e.IsLinear 𝕜] :
    e.baseSet × ⋀[𝕜]^k F → TotalSpace (⋀[𝕜]^k F) (ExteriorPowerBundle 𝕜 k E) :=
  fun p => ⟨p.1, exteriorPower.map k (e.symmₗ 𝕜 (p.1 : B)) p.2⟩

variable (E) in
/-- The total space of `λᵏ(E)` is topologised via the local trivializations: the finest topology
making every chart `chart e`, `e` a linear local trivialization of `E`, continuous. The model
fibre `⋀ᵏ F` carries whatever topology is in scope, required to be its module topology
(`IsModuleTopology`); for finite-dimensional `F` over a complete field this is the Euclidean one.
For `𝕜 = ℝ` and finite-dimensional inner-product `F`, Mathlib's normed `⋀[ℝ]^k F`
(`Mathlib.Analysis.InnerProductSpace.ExteriorPower`) qualifies through
`isModuleTopologyOfFiniteDimensional`, so its norm topology is the one used and agrees with
Hatcher's; otherwise supply `moduleTopology 𝕜 (⋀[𝕜]^k F)` with `letI`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.3 ('Complex conjugate bundles').
See more: May, A concise course in algebraic topology, §3, unnumbered, prose (p. 210).
Catalogue: ht-def-exterior-power-bundle-e. -/
noncomputable instance TotalSpace.topologicalSpace [TopologicalSpace (⋀[𝕜]^k F)]
    [IsModuleTopology 𝕜 (⋀[𝕜]^k F)] :
    TopologicalSpace (TotalSpace (⋀[𝕜]^k F) (ExteriorPowerBundle 𝕜 k E)) :=
  ⨆ (e : Trivialization F (π F E)) (h : e.IsLinear 𝕜),
    .coinduced (letI := h; chart 𝕜 k e) inferInstance

end ExteriorPowerBundle

end ExteriorPower

section Stable

variable (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [TopologicalSpace X] (F₁ : Type*) (E₁ : X → Type*)
  (F₂ : Type*) (E₂ : X → Type*) [∀ x, AddCommMonoid (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [∀ x, AddCommMonoid (E₂ x)] [∀ x, Module 𝕜 (E₂ x)] [TopologicalSpace (TotalSpace F₁ E₁)]
  [TopologicalSpace (TotalSpace F₂ E₂)]

/-- Two `𝕜`-vector bundles over the same base `X` are *stably isomorphic*, `E₁ ≈s E₂`, if
`E₁ ⊕ εⁿ ≈ E₂ ⊕ εⁿ` for some common `n ≥ 0`. Any base and `𝕜 = ℝ` or `ℂ` (Hatcher's chapter 2:
complex, `X` compact Hausdorff). Distinct from `Bundle.StablyEquivalent`: it preserves rank.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Randal-Williams, Characteristic classes and K-theory; Friedl, Algebraic topology I-VI.
Catalogue: ht-def-stable-isomorphism-of-vector-bundles. -/
def StablyIsomorphic : Prop :=
  ∃ n : ℕ, Nonempty (VectorBundleIso 𝕜 (F₁ × EuclideanSpace 𝕜 (Fin n))
    (E₁ ×ᵇ TrivialOfRank 𝕜 X n) (F₂ × EuclideanSpace 𝕜 (Fin n)) (E₂ ×ᵇ TrivialOfRank 𝕜 X n))

/-- Two `𝕜`-vector bundles over the same base `X` are *stably equivalent*, `E₁ ∼ E₂`, if
`E₁ ⊕ εⁿ ≈ E₂ ⊕ εᵐ` for some `n, m ≥ 0`, possibly different; so `εⁿ ∼ εᵐ` for all `n, m`. Any
base and `𝕜 = ℝ` or `ℂ`.
Original citation: Hatcher, Vector Bundles and K-Theory, p. 1.
See more: Cohen, Bundles, Homotopy, and Manifolds, Definition 3.16; Benedetti, Lectures on
Differential Topology, arXiv:1907.10297, Definition 4.14.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 8.14.
See more: Cohen, Bundles, Homotopy, and Manifolds, Definition 3.16; Benedetti, Lectures on
Differential Topology, arXiv:1907.10297, Definition 4.14.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Randal-Williams, Characteristic classes and K-theory; Friedl, Algebraic topology I-VI.
Catalogue: ht-def-stable-equivalence-of-vector-bundles. -/
def StablyEquivalent : Prop :=
  ∃ n m : ℕ, Nonempty (VectorBundleIso 𝕜 (F₁ × EuclideanSpace 𝕜 (Fin n))
    (E₁ ×ᵇ TrivialOfRank 𝕜 X n) (F₂ × EuclideanSpace 𝕜 (Fin m)) (E₂ ×ᵇ TrivialOfRank 𝕜 X m))

end Stable

end Bundle
