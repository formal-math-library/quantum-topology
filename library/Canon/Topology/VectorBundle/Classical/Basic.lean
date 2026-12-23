import Canon.Topology.FiberBundle.Numerable
import Canon.Topology.VectorBundle.Trivialization
import Mathlib.LinearAlgebra.Orientation

open Bundle Filter Topology

namespace Bundle

section Iso

variable (R : Type*) {B : Type*} (F₁ : Type*) (E₁ : B → Type*) (F₂ : Type*)
  (E₂ : B → Type*) [Semiring R] [∀ b, AddCommMonoid (E₁ b)] [∀ b, Module R (E₁ b)]
  [∀ b, AddCommMonoid (E₂ b)] [∀ b, Module R (E₂ b)] [TopologicalSpace (TotalSpace F₁ E₁)]
  [TopologicalSpace (TotalSpace F₂ E₂)]

/-- An *isomorphism* `E₁ ≈ E₂` of vector bundles over the same base `B`: a linear isomorphism
`E₁ b ≃ E₂ b` of each fibre such that the total map `⟨b, v⟩ ↦ ⟨b, h_b v⟩` and its inverse are
continuous, i.e. a homeomorphism of total spaces over `B` that is linear on fibres. Both
continuity fields are kept: for arbitrary topologised families the inverse need not be
continuous.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.1.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 187).
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.1; Nicolaescu, Lectures on the
Geometry of Manifolds.
Catalogue: ht-def-vector-bundle-isomorphism. -/
structure VectorBundleIso where
  /-- The linear isomorphism `h_b : E₁ b ≃ E₂ b` on the fibre over `b`. -/
  fiberEquiv : ∀ b, E₁ b ≃ₗ[R] E₂ b
  /-- The total map `⟨b, v⟩ ↦ ⟨b, h_b v⟩` is continuous. -/
  continuous_toFun : Continuous fun x : TotalSpace F₁ E₁ =>
    TotalSpace.mk' F₂ x.proj (fiberEquiv x.proj x.snd)
  /-- The inverse total map `⟨b, w⟩ ↦ ⟨b, h_b⁻¹ w⟩` is continuous. -/
  continuous_invFun : Continuous fun x : TotalSpace F₂ E₂ =>
    TotalSpace.mk' F₁ x.proj ((fiberEquiv x.proj).symm x.snd)

variable {R F₁ E₁ F₂ E₂}

/-- The map of total spaces `⟨b, v⟩ ↦ ⟨b, h_b v⟩` of a vector bundle isomorphism.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.1.
See more: May, A concise course in algebraic topology, §1, unnumbered, prose (p. 187).
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Randal-Williams, Characteristic classes and K-theory, §1.1.1; Nicolaescu, Lectures on the
Geometry of Manifolds.
Catalogue: ht-def-vector-bundle-isomorphism. -/
def VectorBundleIso.toFun (h : VectorBundleIso R F₁ E₁ F₂ E₂) :
    TotalSpace F₁ E₁ → TotalSpace F₂ E₂ :=
  fun x => TotalSpace.mk' F₂ x.proj (h.fiberEquiv x.proj x.snd)

end Iso

/-- The trivial `n`-dimensional `𝕜`-vector bundle `εⁿ = X × 𝕜ⁿ → X` over a base `X`, with
fibre `𝕜ⁿ = EuclideanSpace 𝕜 (Fin n)`; Hatcher's chapter-2 `εⁿ` is `𝕜 = ℂ`, and `𝕜 = ℝ` is
`Bundle.EuclideanTrivial X n`; here `X` is any type, possibly empty, and `n : ℕ` may be `0`.
Original citation: Hatcher, Vector Bundles and K-Theory, §2.1.
See more: Randal-Williams, Characteristic classes and K-theory, Example 1.1.2; Robbin–Salamon,
Introduction to Differential Topology, Example 7.1.5; Nicolaescu, Lectures on the Geometry of
Manifolds.
Catalogue: ht-not-notation-for-the-trivial-n-dimensional-vector-bundle. -/
abbrev TrivialOfRank (𝕜 : Type*) (X : Type*) (n : ℕ) : X → Type _ :=
  Trivial X (EuclideanSpace 𝕜 (Fin n))

section Subbundle

variable {R B : Type*} {E : B → Type*} [NontriviallyNormedField R] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module R (E b)]

/-- The fibre `S b ⊆ E b` of the candidate subbundle `E₀ = ⋃_b S b` of the bundle `(F, E)`
(the model fibre `F` of `E` is recorded so that `E₀` is topologised as a subspace of
`TotalSpace F E`).
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.3; Gathmann, Algebraic
Topology of Smooth Manifolds, Definition 12.7; Michor, Topics in Differential Geometry, 8.7.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.3; Gathmann, Algebraic
Topology of Smooth Manifolds, Definition 12.7.
Catalogue: ht-def-vector-subbundle. -/
@[nolint unusedArguments]
def VectorSubbundle.Fiber (_F : Type*) (S : ∀ b, Submodule R (E b)) (b : B) : Type _ := S b

variable {F F₀ : Type*} {S : ∀ b, Submodule R (E b)}

/-- The fibre `S b` of `E₀` is an additive monoid, as a submodule of `E b`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.3; Gathmann, Algebraic
Topology of Smooth Manifolds, Definition 12.7; Michor, Topics in Differential Geometry, 8.7.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.3; Gathmann, Algebraic
Topology of Smooth Manifolds, Definition 12.7.
Catalogue: ht-def-vector-subbundle. -/
instance (b : B) : AddCommMonoid (VectorSubbundle.Fiber F S b) :=
  inferInstanceAs (AddCommMonoid (S b))

/-- The fibre `S b` of `E₀` is an `R`-module, as a submodule of `E b`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.3; Gathmann, Algebraic
Topology of Smooth Manifolds, Definition 12.7; Michor, Topics in Differential Geometry, 8.7.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.3; Gathmann, Algebraic
Topology of Smooth Manifolds, Definition 12.7.
Catalogue: ht-def-vector-subbundle. -/
instance (b : B) : Module R (VectorSubbundle.Fiber F S b) := inferInstanceAs (Module R (S b))

/-- The fibre `S b` of `E₀` carries the subspace topology of `E b`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.3; Gathmann, Algebraic
Topology of Smooth Manifolds, Definition 12.7; Michor, Topics in Differential Geometry, 8.7.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.3; Gathmann, Algebraic
Topology of Smooth Manifolds, Definition 12.7.
Catalogue: ht-def-vector-subbundle. -/
instance [∀ b, TopologicalSpace (E b)] (b : B) :
    TopologicalSpace (VectorSubbundle.Fiber F S b) :=
  inferInstanceAs (TopologicalSpace (S b))

/-- The inclusion `E₀ ↪ E` of a candidate subbundle recorded with model fibre `F₀`,
`⟨b, v⟩ ↦ ⟨b, v⟩` for `v ∈ S b ⊆ E b`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.3; Gathmann, Algebraic
Topology of Smooth Manifolds, Definition 12.7; Michor, Topics in Differential Geometry, 8.7.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.3; Gathmann, Algebraic
Topology of Smooth Manifolds, Definition 12.7.
Catalogue: ht-def-vector-subbundle. -/
def VectorSubbundle.inclusion (x : TotalSpace F₀ (VectorSubbundle.Fiber F S)) :
    TotalSpace F E :=
  ⟨x.proj, (x.snd : S x.proj).1⟩

/-- `E₀ = ⋃_b S b` carries the subspace topology of `E`, induced by the inclusion.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.3; Gathmann, Algebraic
Topology of Smooth Manifolds, Definition 12.7; Michor, Topics in Differential Geometry, 8.7.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.3; Gathmann, Algebraic
Topology of Smooth Manifolds, Definition 12.7.
Catalogue: ht-def-vector-subbundle. -/
instance [TopologicalSpace (TotalSpace F E)] :
    TopologicalSpace (TotalSpace F₀ (VectorSubbundle.Fiber F S)) :=
  TopologicalSpace.induced VectorSubbundle.inclusion inferInstance

variable (R F F₀) in
/-- `E₀ = ⋃_b S b ⊆ E` is a *vector subbundle* of `(F, E)` with model fibre `F₀`: it meets
each fibre `E b` in the subspace `S b`, and `p : E₀ → B`, with the subspace topology of `E`, is
itself a vector bundle (some fibre-bundle atlas with model `F₀` whose charts are linear).
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.3; Gathmann, Algebraic
Topology of Smooth Manifolds, Definition 12.7; Michor, Topics in Differential Geometry, 8.7.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.3; Gathmann, Algebraic
Topology of Smooth Manifolds, Definition 12.7.
Catalogue: ht-def-vector-subbundle. -/
def IsVectorSubbundle [NormedAddCommGroup F₀] [NormedSpace R F₀]
    [TopologicalSpace B] [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    (S : ∀ b, Submodule R (E b)) : Prop :=
  ∃ _ : FiberBundle F₀ (VectorSubbundle.Fiber F S),
    VectorBundle R F₀ (VectorSubbundle.Fiber F S)

end Subbundle

section Orientation

variable {B : Type*} (F : Type*) (E : B → Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace B] [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- A *coherent orientation* of a real vector bundle of rank `n = dim F`: an orientation of
each fibre `E b`, locally constant in the charts, i.e. near each `b₀` the orientations of the
nearby fibres, read in `F` through the chart at `b₀`, agree with that of `E b₀`. This is
Milnor–Stasheff's local coordinate system `h_b : ℝⁿ → E b` preserving orientation near each
point (chart-independent, coordinate changes being continuous). Rank `0` bundles and the empty
base are orientable.
Original citation: Hatcher, Vector Bundles and K-Theory, p. 2.
See more: Cohen, Bundles, Homotopy, and Manifolds, Definition 2.10 and the paragraph before it; Freed,
Bordism: old and new, Definition 2.14; Bauer, Characteristic classes in topology, geometry, and
algebra.
Catalogue: ht-def-orientability-of-a-vector-bundle. -/
structure CoherentOrientation where
  /-- The orientation of the fibre `E b`. -/
  orientation : ∀ b, Orientation ℝ (E b) (Fin (Module.finrank ℝ F))
  /-- Near `b₀` the orientations, transported to `F` by the chart at `b₀`, are constant. -/
  coherent : ∀ b₀, ∀ᶠ b in 𝓝 b₀, ∃ hb : b ∈ (trivializationAt F E b₀).baseSet,
    Orientation.map _ ((trivializationAt F E b₀).linearEquivAt ℝ b hb) (orientation b) =
      Orientation.map _ ((trivializationAt F E b₀).linearEquivAt ℝ b₀
        (mem_baseSet_trivializationAt F E b₀)) (orientation b₀)

/-- A real vector bundle is *orientable* if its fibres can be coherently oriented.
Original citation: Hatcher, Vector Bundles and K-Theory, p. 2.
See more: Cohen, Bundles, Homotopy, and Manifolds, Definition 2.10 and the paragraph before it; Freed,
Bordism: old and new, Definition 2.14; Bauer, Characteristic classes in topology, geometry, and
algebra.
Catalogue: ht-def-orientability-of-a-vector-bundle. -/
def Orientable : Prop := Nonempty (CoherentOrientation F E)

end Orientation

end Bundle
