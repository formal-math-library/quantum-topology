/-
The double of a manifold with boundary, with its orientation in singular homology.
-/
import Canon.Lemmas.SingularHomology.LocalMap
import Canon.TopManifold.Boundary
import Canon.TopManifold.ROrientation

/-!
# The double of a manifold

The double of a manifold with boundary `M` is the space `M ∪_∂M M` made of two copies of `M`
with the two copies of each boundary point identified.  When `M` carries an `R`-orientation, an
`R`-orientation of its interior `M ∖ ∂M`, the double carries the `R`-orientation which is the
given one on the first copy and its negative on the second copy.

As for other glued spaces in this library, being a double is a predicate on a pair of maps
`j₁ j₂ : M → N`, the inclusions of the two copies: the double is determined up to a unique
homeomorphism that matches the inclusions, and the predicate holds for all these models, among
them the quotient of the disjoint union `M ⊕ M`.  The orientations are compared through the maps
`AlgebraicTopology.homologyAlong.map` which the inclusions of the interior induce on local
homology.

## Main definitions

* `TopManifold.IsGluedDouble n j₁ j₂`: the maps `j₁ j₂ : M → N` exhibit the space `N` as two
  copies of `M` glued along the boundary; this is the double without orientations.
* `TopManifold.IsDouble μ ν j₁ j₂`: the maps `j₁ j₂ : M → N` exhibit the space `N` with the
  `R`-orientation `ν` as the double of `M` with the `R`-orientation `μ`.
-/

open AlgebraicTopology Set Topology

universe u v

namespace TopManifold

/-- The maps `j₁ j₂ : M → N` exhibit the space `N` as two copies of the space `M`, seen as a
manifold with boundary of dimension `n`, glued along the boundary `∂M` by the identity: both maps
are closed embeddings, their images cover `N`, and a point of the first copy is identified with a
point of the second copy exactly when the two are the same boundary point of `M`.  So the two
copies meet exactly in the image of `∂M`, and `N` is the quotient of the disjoint union of two
copies of `M` by the identification of the two copies of each boundary point; the boundary is
then closed in `M`, as it is in every manifold with boundary.  For `M` without boundary points
the space `N` is the disjoint union of two copies. -/
def IsGluedDouble (n : ℕ) [NeZero n] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (j₁ j₂ : M → N) : Prop :=
  IsClosedEmbedding j₁ ∧ IsClosedEmbedding j₂ ∧ range j₁ ∪ range j₂ = univ ∧
    ∀ x y : M, j₁ x = j₂ y ↔ x = y ∧ x ∈ boundary n M

/-- The maps `j₁ j₂ : M → N` exhibit the space `N`, with the `R`-orientation `ν`, as the
**double** `M ∪_∂M M` of the space `M`, seen as a manifold with boundary of dimension `n > 0`
whose interior `M ∖ ∂M` carries the `R`-orientation `μ`.

* The space `N` is two copies of `M`, embedded by `j₁` and `j₂`, glued along the boundary by the
  identity: the two copies cover `N` and meet exactly in the image of `∂M`.
* On the first copy the orientation of `N` is that of `M`: for every interior point `x` the
  inclusion of the interior by `j₁` sends `μ_x` to `ν_(j₁ x)` in `H_n(N | j₁ x; R)`.
* On the second copy the orientation of `N` is the negative of that of `M`: the inclusion of the
  interior by `j₂` sends `μ_x` to `-ν_(j₂ x)`.

For a compact manifold with boundary `M` the double `N` is a closed manifold; the orientation
`μ` and the two maps determine `ν` on the interiors of the two copies.

See more: detcherry-kalfagianni-yang-tv-volume p.11
See more: atiyah-tqft-1988 p.8
See more: detcherry-kalfagianni-gromov-norm p.10
Convention: a predicate on the inclusions of the two copies, which holds for every model of the quotient of M ⊔ M. M may be any space, not necessarily compact or a manifold, with ∂M = TopManifold.boundary n M closed; the orientation of M is an R-orientation of M ∖ ∂M. -/
structure IsDouble {R : Type v} [CommRing R] {n : ℕ} [NeZero n] {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N] (μ : ROrientation R n ↥(boundary n M)ᶜ)
    (ν : ROrientation R n N) (j₁ j₂ : M → N) : Prop where
  /-- The space `N` is two copies of `M` glued along the boundary by the identity. -/
  isGluedDouble : IsGluedDouble n j₁ j₂
  /-- On the first copy the orientation of `N` agrees with the orientation of `M`. -/
  map_left : ∀ x : ↥(boundary n M)ᶜ,
    (homologyAlong.map R (j₁ ∘ Subtype.val)
      (isGluedDouble.1.continuous.comp continuous_subtype_val)
      (isGluedDouble.1.injective.comp Subtype.val_injective) x n).hom (μ.toFun x).val =
        (ν.toFun (j₁ x)).val
  /-- On the second copy the orientation of `N` agrees with the negative of the orientation of
  `M`. -/
  map_right : ∀ x : ↥(boundary n M)ᶜ,
    (homologyAlong.map R (j₂ ∘ Subtype.val)
      (isGluedDouble.2.1.continuous.comp continuous_subtype_val)
      (isGluedDouble.2.1.injective.comp Subtype.val_injective) x n).hom (μ.toFun x).val =
        -(ν.toFun (j₂ x)).val

end TopManifold
