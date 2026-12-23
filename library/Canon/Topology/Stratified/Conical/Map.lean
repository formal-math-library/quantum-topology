/-
Conically smooth maps.
-/
import Canon.Topology.Stratified.Conical.Space

/-!
# Conically smooth maps and embeddings

## Main definitions

* `Topology.IsConicallySmoothMap f`: a conically smooth map of conically smooth stratified
  spaces.
* `Topology.IsConicallySmoothEmbedding f`, `Topology.IsConicallySmoothOpenEmbedding f`: the
  embeddings and the open embeddings among them.
-/

open Set
open scoped NNReal

noncomputable section

namespace Topology

variable {X Y : ConicallySmoothStratifiedSpace}

/-- A conically smooth map: a continuous map `f` over a map of posets, conically smooth in charts.
The map of posets is continuous for the upper topologies. From a finite poset this is any monotone
map, as in the source (`Topology.isConicallySmoothMap_iff_overMonotone`); from an infinite one it
asks more. No theorem depends on this: those on factorization homology use conically smooth maps
only in the finite disjoint unions of basics, which stay the same with monotone maps throughout
(`BManifold.isDisk_eq_overMonotone`).

In charts: for every chart `φ` of the source and `ψ` of the target with `f` taking the image of the
cone-locus of `φ` into that of `ψ`, the map `g = ψ⁻¹ ∘ f ∘ φ`, on the open set where it is defined,
takes the cone-locus into the cone-locus, is `C^k` along it for every `k`, and is conically smooth
away from it, that is on each chart `η` of the link of the source, as a map into the whole target
basic; this last notion is the one defined by recursion on the links. It is enough that `g` is
`C^k` along the cone-locus for every `k`, in all these pairs of charts
(`Topology.isConicallySmoothMap_iff_along`).

See more: standard textbooks
See more: ayala-francis-tanaka-stratified p.8
Convention: `C^{k+1}` along the cone-locus: continuous, with the conjugate by the scalings extending continuously to time `0` by a derivative that is `C^k` along its cone-locus; away from the cone-locus the half-line is read as the line by `exp`. -/
def IsConicallySmoothMap (f : X.carrier → Y.carrier) : Prop :=
  (∃ F : StratifiedHom X.toStratifiedSpace.strat Y.toStratifiedSpace.strat,
      ⇑F.toContinuousMap = f) ∧
    ∀ φ ∈ X.charts, ∀ ψ ∈ Y.charts,
      (∀ p, f (φ.map (p, OpenCone.apex)) ∈ range fun q => ψ.map (q, OpenCone.apex)) →
      ∀ g : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier →
          EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier,
        EqOn (ψ.map ∘ g) (f ∘ φ.map) ((f ∘ φ.map) ⁻¹' range ψ.map) →
          (∀ p, (g (p, OpenCone.apex)).2 = OpenCone.apex) ∧
          (∀ k, ConicallyContDiffAlong k (EuclideanSpace ℝ (Fin φ.dim))
            (EuclideanSpace ℝ (Fin ψ.dim)) ((f ∘ φ.map) ⁻¹' range ψ.map) g) ∧
          ∀ η ∈ φ.str.charts, conicallySmoothLevel.SmoothOn η.str ψ.str
            (EuclideanSpace ℝ (Fin φ.dim) × ℝ × EuclideanSpace ℝ (Fin η.dim))
            (EuclideanSpace ℝ (Fin ψ.dim))
            (η.coneChart (EuclideanSpace ℝ (Fin φ.dim)) ⁻¹' ((f ∘ φ.map) ⁻¹' range ψ.map))
            (g ∘ η.coneChart (EuclideanSpace ℝ (Fin φ.dim)))

/-- A stratified subspace of `Y`: at each of its points `y` some chart `ℝ^j × C(Z)` of `Y`
centred at `y` shows it as `V × C(Z₀)`, for a linear subspace `V` of `ℝ^j` and a closed subset
`Z₀` of the link which is in turn a stratified subspace of `Z`. The recursion is on the rank. -/
def IsStratifiedSubspace (Y : ConicallySmoothStratifiedSpace) (A : Set Y.carrier) : Prop :=
  ∀ y ∈ A, ∃ ψ, ∃ _ : ψ ∈ Y.str.charts, ∃ (V : Submodule ℝ (EuclideanSpace ℝ (Fin ψ.dim)))
    (Z₀ : Set ψ.link.carrier), ψ.map (0, OpenCone.apex) = y ∧ IsClosed Z₀ ∧
      ψ.map ⁻¹' A = (V : Set (EuclideanSpace ℝ (Fin ψ.dim))) ×ˢ
        insert OpenCone.apex (image2 OpenCone.mk univ Z₀) ∧
      IsStratifiedSubspace ⟨ψ.link, ψ.str⟩ Z₀
termination_by Y.str.1
decreasing_by exact conicallySmoothLevel.rank_link_lt Y.str ψ ‹_›

/-- An embedding of conically smooth stratified spaces: a conically smooth map `f` which is an
isomorphism onto its image. By `isConicallySmoothEmbedding_iff_isomorphism_onto_image` the map `f`
is an embedding exactly when its image has a conically smooth structure as a subspace of `Y`, in
charts a standard inclusion, for which `X → f(X)` is conically smooth with a conically smooth
inverse. The definition says this in terms of maps: the image is a stratified subspace and `f` is a
homeomorphism onto it; between the strata that are met `f` reflects the order, so that its inverse
is stratified too; and the inverse is conically smooth: if a stratified map into `X` becomes
conically smooth after composing with `f`, it is conically smooth.

See more: standard textbooks
See more: ayala-francis-tanaka-stratified p.8
Convention: `f(X)` is straight in charts, as a submanifold is; it is stratified by the strata of `Y` that it meets, ordered as in `Y`; its conically smooth maps are the stratified maps into it that are conically smooth to `Y`; poset values that no point takes are disregarded. -/
def IsConicallySmoothEmbedding (f : X.carrier → Y.carrier) : Prop :=
  IsConicallySmoothMap f ∧ IsEmbedding f ∧
    (∀ x x', Y.toStratifiedSpace.strat (f x) ≤ Y.toStratifiedSpace.strat (f x') →
      X.toStratifiedSpace.strat x ≤ X.toStratifiedSpace.strat x') ∧
    (∀ (W : ConicallySmoothStratifiedSpace) (g : W.carrier → X.carrier),
      (∃ G : StratifiedHom W.toStratifiedSpace.strat X.toStratifiedSpace.strat,
        ⇑G.toContinuousMap = g) →
        IsConicallySmoothMap (f ∘ g) → IsConicallySmoothMap g) ∧
    IsStratifiedSubspace Y (range f)

/-- An open embedding of conically smooth stratified spaces: an embedding which is an open map.

See more: ayala-francis-tanaka-stratified p.8
See more: ayala-francis-tanaka-stratified p.8
Convention: as for `IsConicallySmoothEmbedding`. -/
def IsConicallySmoothOpenEmbedding (f : X.carrier → Y.carrier) : Prop :=
  IsConicallySmoothEmbedding f ∧ IsOpenMap f

end Topology
