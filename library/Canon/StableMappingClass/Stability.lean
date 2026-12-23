/-
Gluing a surface onto one boundary circle of another, and what this does to mapping class groups.
-/
import Canon.Surface.Basic
import Canon.Surface.MappingClassGroup

/-!
# Gluing on surfaces, and extending mapping classes by the identity

Suppose an oriented surface `S'` contains `S` as a closed piece, and write `T` for the closure of
the rest.  We say that `S'` is obtained by gluing `T` to `S` when `T` is a surface of some type
`(k, r)`, the two pieces share exactly one boundary circle of `S`, and the remaining boundary
circles of `S` lie in the boundary of `S'`.  A diffeomorphism of `S` which is the identity near the
boundary then extends to `S'`, by the identity on `T`; passing to isotopy classes yields a
homomorphism of mapping class groups.  Taking for `T` a torus with two boundary circles produces
the stabilisation map `Γ_{g,1} → Γ_{g+1,1}`, while a disc produces the capping map `Γ_{g,1} → Γ_g`.

## Main definitions

* `StableMappingClass.IsGluingOn σ σ' ι k r`: the map `ι` exhibits `S'` as `S` with a surface of
  type `(k, r)` glued to one of its boundary circles.
* `StableMappingClass.IsExtensionHom σ σ' ι ρ`: extending by the identity along `ι` induces the
  homomorphism `ρ` of mapping class groups.
-/

open scoped Topology Manifold ContDiff

namespace StableMappingClass

variable
  -- the smaller surface, with its model
  {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {B : Type*}
  [TopologicalSpace B] {J : ModelWithCorners ℝ V B} {S : Type*}
  [TopologicalSpace S] [ChartedSpace B S]
  [IsManifold J ∞ S]
  -- the larger surface, with its model
  {V' : Type*} [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {B' : Type*}
  [TopologicalSpace B'] {J' : ModelWithCorners ℝ V' B'} {S' : Type*}
  [TopologicalSpace S'] [ChartedSpace B' S']
  [IsManifold J' ∞ S']
  -- an orientation of each, and the map from one to the other
  (σ : Manifold.Orientation J S)
  (σ' : Manifold.Orientation J' S')
  (ι : S → S')

/-- The map `ι` presents the oriented surface `S'` as the oriented surface `S` with **a surface of
genus `k` with `r` boundary circles glued to one of its boundary circles**.  The conditions are:

* `ι` is a closed topological embedding, smooth with injective differential at each point, and it
  respects the orientations;
* the part of the boundary of `S` that does not land in the boundary of `S'` is a single connected
  component of the boundary of `S`; this is the circle where the gluing happens;
* what lies outside the image of `ι` has a surface of type `(k, r)` as its closure.

A torus with two boundary circles is the case `(k, r) = (1, 2)`, and a disc is the case `(0, 1)`.

See more: gmtw-homotopy-type-cobordism p.33
Convention: the glued surface is read inside `S'` as the closure of the complement of the image, so its circles are the glued one and those of `S'` off the image; it has no marked point (that is the extra datum of `IsPointedExtensionHom`); `S` need not be compact, but its image is closed. -/
def IsGluingOn (k r : ℕ) : Prop :=
  Topology.IsClosedEmbedding ι ∧ ContMDiff J J' ∞ ι
    ∧ (∀ p : S, Function.Injective (mfderiv J J' ι p))
    ∧ σ.Preserves σ' ι
    ∧ (∃ b, b ∈ J.boundary S ∧
        J.boundary S \ ι ⁻¹' J'.boundary S' =
          connectedComponentIn (J.boundary S) b)
    ∧ Surface.IsOfType
        ↥(closure <| (Set.range ι)ᶜ) k r 0

/-- Let `ι : S → S'` be a smooth closed embedding respecting orientations.  The homomorphism `ρ`
of mapping class groups is **induced by the inclusion** `ι` if it sends a class in `π₀ Diff⁺(S; ∂)`
to its extension by the identity.  In detail, `ρ u = v` is to hold exactly when there are
representatives `f` of `u` and `f'` of `v` for which `f` is the identity near the boundary,
`f' ∘ ι = ι ∘ f`, and `f'` is the identity off the image of `ι`.

The definition does not claim that there is such a `ρ`: this needs a proof that every class has a
representative which is the identity near the boundary.  For marked points and punctures see
`IsPointedExtensionHom`.

See more: gmtw-homotopy-type-cobordism p.33; korkmaz-low-dimensional-homology p.4; putman-johnson-homomorphism-its p.7
Convention: read on groups of components of `Diff⁺(W; ∂)`, not classifying spaces, as the survey has it; only representatives fixing a neighbourhood of the boundary extend, and `φ` being induced needs one in each class; any dimension, any closed embedding in equal dimension; no marked points. -/
def IsExtensionHom
    (ρ : Surface.Mod σ (∅ : Set S) →*
      Surface.Mod σ' (∅ : Set S')) :
    Prop :=
  Topology.IsClosedEmbedding ι ∧ ContMDiff J J' ∞ ι ∧ σ.Preserves σ' ι
    ∧ ∀ (u : Surface.Mod σ (∅ : Set S))
        (v : Surface.Mod σ' (∅ : Set S')),
      ρ u = v ↔
        ∃ f : Surface.diffeoGroup σ (∅ : Set S),
        ∃ f' : Surface.diffeoGroup σ' (∅ : Set S'),
          QuotientGroup.mk f = u ∧ QuotientGroup.mk f' = v
            ∧ (∀ b, b ∈ J.boundary S → ∀ᶠ p in 𝓝 b, (f : S ≃ₜ S) p = p)
            ∧ (∀ p : S, (f' : S' ≃ₜ S') (ι p) = ι ((f : S ≃ₜ S) p))
            ∧ ∀ q : S', q ∉ Set.range ι → (f' : S' ≃ₜ S') q = q

end StableMappingClass
