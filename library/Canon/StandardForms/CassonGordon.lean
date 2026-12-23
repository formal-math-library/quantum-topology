/-
Weakly reducing collections of discs and the surfaces compressed along them.
-/
import Canon.Manifold3.WeakReducibility
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Compressing a Heegaard surface along a weakly reducing collection

Let `(H₁, H₂)` be a Heegaard splitting with surface `P` and `Δ = Δ₁ ∪ Δ₂` a weakly reducing
collection of discs.  Choose pairwise disjoint tubes about the discs, each a smooth chart in which
the disc is the unit disc at height `0` and its piece is the solid cylinder `‖z‖ ≤ 1`.  In such a
tube a regular neighbourhood of the disc is the region `|t| ≤ σ z` over the unit disc, for a
positive function `σ` which is `1` on the unit circle.  Removing the open regular neighbourhoods of
one family from its piece and adding those of the other family gives the two new pieces; their
common boundary is the compressed surface `P(Δ)`, and the functions `σ` are chosen so that it is
smooth, which is the rounding of the corners.

## Main definitions

* `StandardForms.CassonGordon.IsWeaklyReducingCollection H₁ H₂ Δ₁ Δ₂`: a weakly reducing
  collection of discs.
* `StandardForms.CassonGordon.IsCompression H₁ H₂ Δ₁ Δ₂ H₁' H₂'`: the pieces `H₁'`, `H₂'` are
  obtained from the splitting by regular neighbourhoods of the discs of `Δ`; the surface `P(Δ)`
  is `H₁' ∩ H₂'`.
* `StandardForms.CassonGordon.reducedSurface hc`: the surface `P̂(Δ)` of a compression, which is
  `P(Δ)` less those of its components that lie wholly in `H₁` or wholly in `H₂`.
* `StandardForms.CassonGordon.sphereReducedSurface hc`: `P(Δ)` less the spheres bounding balls in
  a compressed piece.
-/

open Set Metric
open scoped Manifold ContDiff

namespace StandardForms.CassonGordon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The pair `(Δ₁, Δ₂)` is a weakly reducing collection of discs for the splitting `(H₁, H₂)`:
each `Δᵢ` is a nonempty finite set of pairwise disjoint essential discs of `Hᵢ`, and the boundary
circles of the discs of `Δ₁` miss those of the discs of `Δ₂`.

See more: tsuyoshi-scharlemann-thompson-untelescoping p.5
Convention: a collection of discs is finite, as it must be to have regular neighbourhoods; stated for any ordered pair of subsets and used together with `Manifold3.IsSmoothHeegaardSplitting`. -/
structure IsWeaklyReducingCollection (H₁ H₂ : Set M) (Δ₁ Δ₂ : Set (Set M)) : Prop where
  /-- The first family is finite. -/
  finite_fst : Δ₁.Finite
  /-- The second family is finite. -/
  finite_snd : Δ₂.Finite
  /-- The first family is not empty. -/
  nonempty_fst : Δ₁.Nonempty
  /-- The second family is not empty. -/
  nonempty_snd : Δ₂.Nonempty
  /-- The first family consists of essential discs of the first piece. -/
  essential_fst : ∀ D ∈ Δ₁, Manifold3.IsEssentialDiscIn H₁ D
  /-- The second family consists of essential discs of the second piece. -/
  essential_snd : ∀ D ∈ Δ₂, Manifold3.IsEssentialDiscIn H₂ D
  /-- The discs of the first family are pairwise disjoint. -/
  pairwiseDisjoint_fst : Δ₁.PairwiseDisjoint id
  /-- The discs of the second family are pairwise disjoint. -/
  pairwiseDisjoint_snd : Δ₂.PairwiseDisjoint id
  /-- The boundary circles of the two families are disjoint. -/
  disjoint_boundary : ∀ D ∈ Δ₁, ∀ E ∈ Δ₂, Disjoint (D ∩ frontier H₁) (E ∩ frontier H₂)

/-- The solid cylinder `‖z‖ ≤ 1`, `|t| ≤ 1` that a tube carries. -/
def cylinder : Set (ℂ × ℝ) := closedBall 0 1 ×ˢ Icc (-1) 1

/-- The map `e` is a tube about the disc `D` of the piece `H`: a diffeomorphism of an open subset
of `ℂ × ℝ` containing the closed cylinder `{(z, t) | ‖z‖ ≤ 1, |t| ≤ 1}` onto an open subset of
`M`, carrying the middle disc onto `D`, in which the piece is the solid cylinder `‖z‖ ≤ 1`.  So
the tube meets the boundary of the piece in the annulus `‖z‖ = 1` about the boundary of `D`. -/
def IsTube (H D : Set M)
    (e : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (ℂ × ℝ) M ∞) : Prop :=
  cylinder ⊆ e.source ∧
    e '' (closedBall (0 : ℂ) 1 ×ˢ {0}) = D ∧ ∀ p ∈ e.source, (e p ∈ H ↔ ‖p.1‖ ≤ 1)

/-- The regular neighbourhood of half-thickness `σ` of the middle disc of a cylinder. -/
def closedNeighbourhood (σ : ℂ → ℝ) : Set (ℂ × ℝ) := {p | ‖p.1‖ ≤ 1 ∧ |p.2| ≤ σ p.1}

/-- The same neighbourhood, open relative to the cylinder. -/
def openNeighbourhood (σ : ℂ → ℝ) : Set (ℂ × ℝ) := {p | ‖p.1‖ ≤ 1 ∧ |p.2| < σ p.1}

/-- The pieces `H₁'` and `H₂'` come from the splitting `(H₁, H₂)` by compressing along the discs of
`Δ₁` in `H₁` and of `Δ₂` in `H₂`.  About the discs there are tubes with disjoint cylinders and, in
each of them, a regular neighbourhood `{(z, t) | ‖z‖ ≤ 1, |t| ≤ σ z}` of the disc, with `σ`
continuous, `0 < σ ≤ 1`, and `σ = 1` on the boundary circle; `H₁'` is `H₁` less the open
neighbourhoods of the discs of `Δ₁`, together with the closed ones of the discs of `Δ₂`, and
symmetrically for `H₂'`; and their common boundary `P(Δ) = H₁' ∩ H₂'` is a smooth surface.  So
`P(Δ)` is `P` with the open annulus about each boundary circle replaced by two copies of the disc,
one on each side of it, the corners rounded.

See more: tsuyoshi-scharlemann-thompson-untelescoping p.5; tsuyoshi-scharlemann-thompson-untelescoping p.6
Convention: a relation, the regular neighbourhoods being chosen; in the smooth category the corners are rounded, which is asked as smoothness of the common boundary; stated for any pair of subsets and any two families. -/
def IsCompression (H₁ H₂ : Set M) (Δ₁ Δ₂ : Set (Set M)) (H₁' H₂' : Set M) : Prop :=
  ∃ (e : Set M → PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (ℂ × ℝ) M ∞) (σ : Set M → ℂ → ℝ),
    (∀ D ∈ Δ₁, IsTube H₁ D (e D)) ∧ (∀ D ∈ Δ₂, IsTube H₂ D (e D)) ∧
    (Δ₁ ∪ Δ₂).PairwiseDisjoint (fun D => e D '' cylinder) ∧
    (∀ D ∈ Δ₁ ∪ Δ₂, ContinuousOn (σ D) (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, 0 < σ D z ∧ σ D z ≤ 1 ∧ (‖z‖ = 1 → σ D z = 1)) ∧
    H₁' = (H₁ \ ⋃ D ∈ Δ₁, e D '' openNeighbourhood (σ D)) ∪
      ⋃ D ∈ Δ₂, e D '' closedNeighbourhood (σ D) ∧
    H₂' = (H₂ \ ⋃ D ∈ Δ₂, e D '' openNeighbourhood (σ D)) ∪
      ⋃ D ∈ Δ₁, e D '' closedNeighbourhood (σ D) ∧
    Manifold3.IsSmoothSurface (H₁' ∩ H₂')

variable {H₁ H₂ H₁' H₂' : Set M} {Δ₁ Δ₂ : Set (Set M)}

/-- The surface `P̂(Δ)` of a compression `(H₁', H₂')` of `(H₁, H₂)` along `Δ`: the compressed
surface `P(Δ) = H₁' ∩ H₂'` less each of its components lying wholly in `H₁` or wholly in `H₂`.
What is kept are the components having points strictly inside both original pieces.

See more: tsuyoshi-scharlemann-thompson-untelescoping p.5
Convention: of a chosen compression, which is stated for any pair of subsets; sources differ on what P̂ discards (components in H₁ or H₂; all 2-spheres; the 2-spheres bounding balls in a compressed piece): the page's rule is taken, and a result worded with another says the two sets coincide. -/
def reducedSurface (_hc : IsCompression H₁ H₂ Δ₁ Δ₂ H₁' H₂') : Set M :=
  {x ∈ H₁' ∩ H₂' | ¬ connectedComponentIn (H₁' ∩ H₂') x ⊆ H₁ ∧
    ¬ connectedComponentIn (H₁' ∩ H₂') x ⊆ H₂}

/-- The surface `P̂(Δ)` in the form that speaks of spheres: the compressed surface `P(Δ)` less
those of its components that are 2-spheres bounding a 3-ball in one of the compressed pieces.

See more: standard textbooks
Convention: the two forms of `P̂(Δ)` are different in general (`reducedSurface` takes away whatever lies in one original piece); the theorem of Casson and Gordon says that they agree for the collection it gives. -/
def sphereReducedSurface (_hc : IsCompression H₁ H₂ Δ₁ Δ₂ H₁' H₂') : Set M :=
  {x ∈ H₁' ∩ H₂' |
    ¬ (Nonempty (connectedComponentIn (H₁' ∩ H₂') x ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (Manifold3.BoundsBall (M := ↥H₁')
          (Subtype.val ⁻¹' connectedComponentIn (H₁' ∩ H₂') x) ∨
        Manifold3.BoundsBall (M := ↥H₂')
          (Subtype.val ⁻¹' connectedComponentIn (H₁' ∩ H₂') x)))}

end StandardForms.CassonGordon
