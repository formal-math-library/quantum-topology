import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.VectorBundle.Constructions

open Bundle Set

namespace Bundle

/-- The standard trivial `ℝⁿ`-bundle `ε^n_B` over `B`: total space `B × ℝⁿ`, projection
`(b, x) ↦ b`, each fibre `{b} × ℝⁿ` a copy of `ℝⁿ = EuclideanSpace ℝ (Fin n)` with its
coordinatewise vector space structure. It is Mathlib's trivial bundle `Bundle.Trivial B ℝⁿ`,
whose total space carries the product topology (`Bundle.Trivial.homeomorphProd`) and which is a
vector bundle over any topological space `B` (`Bundle.Trivial.vectorBundle`), with the single
global trivialization `Bundle.Trivial.trivialization` (the identity `B × ℝⁿ → B × ℝⁿ`). For
`n = 0` every fibre is the zero space and the total space is a copy of `B`; for `B = ∅` the
total space is empty.
See more: Randal-Williams, Characteristic classes and K-theory, Example 1.1.2; Robbin–Salamon,
Introduction to Differential Topology, Example 7.1.5; Nicolaescu, Lectures on the Geometry of
Manifolds, Definition 2.1.45.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.1.
See more: Randal-Williams, Characteristic classes and K-theory, Example 1.1.2; Robbin–Salamon,
Introduction to Differential Topology, Example 7.1.5; Nicolaescu, Lectures on the Geometry of
Manifolds, Definition 2.1.45.
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.1; Example 1.1.2;
Miller, Lectures on Algebraic Topology, Example 54.4; Cohen, Bundles, Manifolds, and Homotopy.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, §8.3.
See more: Miller, Lectures on Algebraic Topology (18.905/906), Example 54.4.
Catalogue: ht-con-trivial-vector-bundle. -/
abbrev EuclideanTrivial (B : Type*) (n : ℕ) : B → Type :=
  Bundle.Trivial B (EuclideanSpace ℝ (Fin n))

section NowhereDependent

variable {ι B : Type*} (R F : Type*) {E : B → Type*} [TopologicalSpace B] [Semiring R]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module R (E b)] [TopologicalSpace (TotalSpace F E)]

/-- A family `(s i)_{i : ι}` of cross-sections of a vector bundle `ξ` with fibres `E b` is
*nowhere dependent* (a frame in Milnor–Stasheff's sense) if each `s i` is a cross-section, i.e.
`b ↦ s i b ∈ π⁻¹(b)` is continuous into the total space, and for every `b ∈ B` the vectors
`(s i b)_i` are linearly independent in the fibre `F_b(ξ) = E b`. The usual `s₁, …, sₙ` is
the case `ι = Fin n`; independence does not ask the `s i b` to span `E b` (for `n` equal to the
rank it is a global frame, and the bundle is trivial). An empty family is nowhere dependent, and
over the empty base every family is.
Original citation: Milnor, Stasheff, Characteristic Classes, §2.
See more: Cohen, Bundles, Manifolds, and Homotopy, text after Definition 2.4; Nicolaescu, Lectures on
the Geometry of Manifolds.
Catalogue: ht-def-frame-of-a-vector-bundle. -/
structure IsNowhereDependent (s : ι → (b : B) → E b) : Prop where
  /-- Each `s i` is a cross-section: continuous as a map `B → E(ξ)`. -/
  continuous_section : ∀ i, Continuous fun b => TotalSpace.mk' F b (s i b)
  /-- At each point the values `s i b` are linearly independent in the fibre. -/
  linearIndependent : ∀ b, LinearIndependent R fun i => s i b

end NowhereDependent

section BundleMap

variable (R : Type*) {B₁ B₂ : Type*} (F₁ : Type*) (E₁ : B₁ → Type*) (F₂ : Type*)
  (E₂ : B₂ → Type*) [Semiring R] [∀ b, AddCommMonoid (E₁ b)] [∀ b, Module R (E₁ b)]
  [∀ b, AddCommMonoid (E₂ b)] [∀ b, Module R (E₂ b)] [TopologicalSpace (TotalSpace F₁ E₁)]
  [TopologicalSpace (TotalSpace F₂ E₂)]

/-- A *bundle map* `g : η → ξ` from the bundle with fibres `E₁ b` to the bundle with fibres
`E₂ b'`: a map of total spaces `g : E(η) → E(ξ)` which carries each fibre `F_b(η)` by a linear
isomorphism `fiberEquiv b` onto one of the fibres `F_{ḡ b}(ξ)`, and which is continuous. The
data are the base map `ḡ = baseMap`, `ḡ(b) = b'`, and the fibre isomorphisms; the total map
`g ⟨b, v⟩ = ⟨ḡ b, fiberEquiv b v⟩` is `Bundle.BundleMap.toFun`. Continuity of `ḡ` is not a
field: for vector bundles it follows from that of `g` (`ḡ = π ∘ g ∘` zero section). The base
map need not be injective or surjective and the two bases are arbitrary.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: May, A Concise Course in Algebraic Topology, Ch. 23, §1; Miller, Lectures on Algebraic
Topology.
Catalogue: ht-def-bundle-map. -/
structure BundleMap where
  /-- The map of base spaces `ḡ`. -/
  baseMap : B₁ → B₂
  /-- The isomorphism `F_b(η) ≅ F_{ḡ b}(ξ)` by which `g` carries the fibre over `b`. -/
  fiberEquiv : ∀ b, E₁ b ≃ₗ[R] E₂ (baseMap b)
  /-- The map of total spaces `g ⟨b, v⟩ = ⟨ḡ b, fiberEquiv b v⟩` is continuous. -/
  continuous_toFun : Continuous fun x : TotalSpace F₁ E₁ =>
    TotalSpace.mk' F₂ (baseMap x.proj) (fiberEquiv x.proj x.snd)

variable {R F₁ E₁ F₂ E₂}

/-- The map of total spaces `g : E(η) → E(ξ)` of a bundle map, `g ⟨b, v⟩ = ⟨ḡ b, g_b v⟩`.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: May, A Concise Course in Algebraic Topology, Ch. 23, §1; Miller, Lectures on Algebraic
Topology.
Catalogue: ht-def-bundle-map. -/
def BundleMap.toFun (g : BundleMap R F₁ E₁ F₂ E₂) : TotalSpace F₁ E₁ → TotalSpace F₂ E₂ :=
  fun x => TotalSpace.mk' F₂ (g.baseMap x.proj) (g.fiberEquiv x.proj x.snd)

/-- The total map of a bundle map on a point `⟨b, v⟩` of the fibre over `b`.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: May, A Concise Course in Algebraic Topology, Ch. 23, §1; Miller, Lectures on Algebraic
Topology.
Catalogue: ht-def-bundle-map. -/
@[simp]
theorem BundleMap.toFun_mk (g : BundleMap R F₁ E₁ F₂ E₂) (b : B₁) (v : E₁ b) :
    g.toFun ⟨b, v⟩ = ⟨g.baseMap b, g.fiberEquiv b v⟩ :=
  rfl

/-- The total map of a bundle map covers the base map: `π ∘ g = ḡ ∘ π`.
Original citation: Milnor, Stasheff, Characteristic Classes, §3.
See more: May, A Concise Course in Algebraic Topology, Ch. 23, §1; Miller, Lectures on Algebraic
Topology.
Catalogue: ht-def-bundle-map. -/
@[simp]
theorem BundleMap.proj_toFun (g : BundleMap R F₁ E₁ F₂ E₂) (x : TotalSpace F₁ E₁) :
    (g.toFun x).proj = g.baseMap x.proj :=
  rfl

end BundleMap

end Bundle
