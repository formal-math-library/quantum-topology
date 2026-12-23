import Canon.Topology.VectorBundle.Trivialization

/-!
# Vector bundles of rank `n` and their isomorphism classes

## Main definitions

* `Bundle.VectorBundleOfRank 𝕜 B n`: real or complex vector bundles of rank `n` over a space `B`.
* `Bundle.VectorBundleOfRank.Isomorphic`: isomorphism of such bundles over the base.
* `Bundle.VectOfRank 𝕜 B n`: their isomorphism classes, pointed by the trivial bundle.
-/

open Bundle

namespace Bundle

variable (𝕜 : Type) [RCLike 𝕜] (B : Type*) [TopologicalSpace B] (n : ℕ)

/-- A *rank-`n` (`n`-dimensional) vector bundle* over `B` with scalars `𝕜` (`ℝ` or `ℂ`): fibres
`E b` that are `𝕜`-vector spaces, a topology on the total space `E = TotalSpace 𝕜ⁿ E` (the
`𝕜ⁿ = EuclideanSpace 𝕜 (Fin n)` in `TotalSpace` is Mathlib's tag for the model fibre), local
trivializations `π⁻¹(U) ≅ U × 𝕜ⁿ` around every point (`FiberBundle`) that are linear on fibres
and change into one another by continuous maps into `GLₙ(𝕜)` (`VectorBundle`). Every fibre then
has dimension `n`. The topology of a fibre is the one induced from the total space.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.94.
See more: Cohen, Bundles, Manifolds, and Homotopy (draft), Definition 2.3; Gathmann, Algebraic Topology
of Smooth Manifolds
Convention: the scalars are ℝ or ℂ, the base is any space (empty allowed) and n may be 0; fibres live in Type, which loses no bundle up to isomorphism; the atlas of linear charts is part of the data and need not be maximal, isomorphism does not see it.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.1, Example 1.1.2,
§1.1.1, §1.5; May, A Concise Course in Algebraic Topology.
Catalogue: ht-not-vect-b-and-vect-c-b-isomorphism-classes-of-rank-n-vector-bun. -/
structure VectorBundleOfRank where
  /-- The fibre `E b` over `b`. -/
  E : B → Type
  [addCommGroup : ∀ b, AddCommGroup (E b)]
  [module : ∀ b, Module 𝕜 (E b)]
  [topologicalSpaceFiber : ∀ b, TopologicalSpace (E b)]
  /-- The topology of the total space. -/
  [totalSpace : TopologicalSpace (TotalSpace (EuclideanSpace 𝕜 (Fin n)) E)]
  /-- Local triviality with model fibre `𝕜ⁿ`. -/
  [fiberBundle : FiberBundle (EuclideanSpace 𝕜 (Fin n)) E]
  /-- The local trivializations are linear on fibres. -/
  [vectorBundle : VectorBundle 𝕜 (EuclideanSpace 𝕜 (Fin n)) E]

namespace VectorBundleOfRank

attribute [instance] addCommGroup VectorBundleOfRank.module topologicalSpaceFiber totalSpace
  fiberBundle vectorBundle

variable {𝕜 B n}

/-- Two rank-`n` bundles `ξ, η` over `B` are *isomorphic* if there are linear isomorphisms
`h_b : E_ξ b ≃ E_η b` of the fibres such that `⟨b, v⟩ ↦ ⟨b, h_b v⟩` is a homeomorphism of total
spaces (it and its inverse are continuous): a homeomorphism `E(ξ) ≅ E(η)` over `B`, linear on
fibres.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.1, Example 1.1.2,
§1.1.1, §1.5; May, A Concise Course in Algebraic Topology.
Catalogue: ht-not-vect-b-and-vect-c-b-isomorphism-classes-of-rank-n-vector-bun. -/
def Isomorphic (ξ η : VectorBundleOfRank 𝕜 B n) : Prop :=
  ∃ h : ∀ b, ξ.E b ≃ₗ[𝕜] η.E b,
    Continuous (fun p : TotalSpace (EuclideanSpace 𝕜 (Fin n)) ξ.E =>
      TotalSpace.mk' (EuclideanSpace 𝕜 (Fin n)) p.proj (h p.proj p.snd)) ∧
    Continuous fun p : TotalSpace (EuclideanSpace 𝕜 (Fin n)) η.E =>
      TotalSpace.mk' (EuclideanSpace 𝕜 (Fin n)) p.proj ((h p.proj).symm p.snd)

variable (𝕜 B n) in
/-- Isomorphism of rank-`n` vector bundles over `B` is an equivalence relation.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.1, Example 1.1.2,
§1.1.1, §1.5; May, A Concise Course in Algebraic Topology.
Catalogue: ht-not-vect-b-and-vect-c-b-isomorphism-classes-of-rank-n-vector-bun. -/
def isoSetoid : Setoid (VectorBundleOfRank 𝕜 B n) where
  r := Isomorphic
  iseqv :=
    { refl := fun ξ => ⟨fun b => LinearEquiv.refl 𝕜 (ξ.E b), continuous_id, continuous_id⟩
      symm := fun ⟨h, h₁, h₂⟩ =>
        ⟨fun b => (h b).symm, h₂, by simpa only [LinearEquiv.symm_symm] using h₁⟩
      trans := fun ⟨h, h₁, h₂⟩ ⟨k, k₁, k₂⟩ =>
        ⟨fun b => (h b).trans (k b), k₁.comp h₁, h₂.comp k₂⟩ }

variable (𝕜 B n) in
/-- The trivial rank-`n` bundle `εⁿ = B × 𝕜ⁿ` (Mathlib's `Bundle.Trivial B 𝕜ⁿ`, product topology on
the total space); for `𝕜 = ℝ` it is `Bundle.EuclideanTrivial B n`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.1, Example 1.1.2,
§1.1.1, §1.5; May, A Concise Course in Algebraic Topology.
Catalogue: ht-not-vect-b-and-vect-c-b-isomorphism-classes-of-rank-n-vector-bun. -/
noncomputable def trivial : VectorBundleOfRank 𝕜 B n where
  E := Trivial B (EuclideanSpace 𝕜 (Fin n))

end VectorBundleOfRank

/-- `Vectⁿ_𝕜(B)`: rank-`n` bundles over `B` with scalars `𝕜`, up to isomorphism.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.1, Example 1.1.2,
§1.1.1, §1.5; May, A Concise Course in Algebraic Topology.
Catalogue: ht-not-vect-b-and-vect-c-b-isomorphism-classes-of-rank-n-vector-bun. -/
def VectOfRank : Type _ := Quotient (VectorBundleOfRank.isoSetoid 𝕜 B n)

/-- `Vectⁿ(B)`: rank-`n` real bundles over `B`, up to isomorphism.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.1, Example 1.1.2,
§1.1.1, §1.5; May, A Concise Course in Algebraic Topology.
Catalogue: ht-not-vect-b-and-vect-c-b-isomorphism-classes-of-rank-n-vector-bun. -/
abbrev RealVectOfRank : Type _ := VectOfRank ℝ B n

/-- `Vectⁿ_ℂ(B)`: the set of isomorphism classes of `n`-dimensional complex vector bundles over
`B`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.1, Example 1.1.2,
§1.1.1, §1.5; May, A Concise Course in Algebraic Topology.
Catalogue: ht-not-vect-b-and-vect-c-b-isomorphism-classes-of-rank-n-vector-bun. -/
abbrev ComplexVectOfRank : Type _ := VectOfRank ℂ B n

variable {𝕜 B n}

/-- The class `[ξ] ∈ Vectⁿ_𝕜(B)` of a rank-`n` bundle.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Randal-Williams, Characteristic classes and K-theory, Definition 1.1.1, Example 1.1.2,
§1.1.1, §1.5; May, A Concise Course in Algebraic Topology.
Catalogue: ht-not-vect-b-and-vect-c-b-isomorphism-classes-of-rank-n-vector-bun. -/
def VectOfRank.mk (ξ : VectorBundleOfRank 𝕜 B n) : VectOfRank 𝕜 B n := Quotient.mk _ ξ

/-- `Vectⁿ_𝕜(B)` is pointed by the class `[εⁿ]` of the trivial bundle. -/
noncomputable instance : Inhabited (VectOfRank 𝕜 B n) :=
  ⟨VectOfRank.mk (VectorBundleOfRank.trivial 𝕜 B n)⟩

end Bundle
