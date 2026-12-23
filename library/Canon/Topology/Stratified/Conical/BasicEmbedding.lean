/-
Conically smooth open embeddings between basics.
-/
import Canon.Topology.Stratified.Conical.Space

/-!
# Conically smooth open embeddings between basics

The condition on a transition map in the outline of the inductive definition: off the cone-locus
it is a chart of the complement of the cone-locus, at the cone-locus it has iterated one-sided
directional derivatives, and its inverse is conically smooth on the image.

## Main definitions

* `Topology.ConicallyContDiffAt k f`: `f` is `C^k` at the cone-locus by pointwise limits.
* `Topology.IsConicallySmoothBasicEmbedding Y Z f`: a conically smooth open embedding of basics.
-/

open Set Filter
open scoped NNReal

noncomputable section

namespace Topology

/-- `f` is conically `C^k` at the cone-locus: for `k = 0` it is continuous; for `k + 1` it takes
the cone-locus into the cone-locus and has at every point the derivative
`(p, v, c) ↦ (f(p).1, lim_{t → 0+} γ⁻¹ ∘ f ∘ γ)`, the limit taken point by point, and this
derivative is conically `C^k`. -/
def ConicallyContDiffAt {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] :
    ℕ → ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
      [NormedSpace ℝ F], (E × OpenCone Y → F × OpenCone Z) → Prop
  | 0 => fun _ _ _ _ _ _ f => Continuous f
  | k + 1 => fun E F _ _ _ _ f =>
    (∀ p, (f (p, OpenCone.apex)).2 = OpenCone.apex) ∧
    ∃ Df : (E × E) × OpenCone Y → (F × F) × OpenCone Z,
      ConicallyContDiffAt k (E × E) (F × F) Df ∧
      ∀ x, (Df x).1.1 = (f (x.1.1, OpenCone.apex)).1 ∧
        Tendsto (fun t : ℝ≥0 => coneQuotient f (t, x)) (𝓝[>] 0) (𝓝 ((Df x).1.2, (Df x).2))

/-- A conically smooth open embedding `f : ℝ^i × C(Y) → ℝ^j × C(Z)` of basics, `Y` and `Z`
compact conically smooth stratified spaces: an open embedding of stratified spaces such that
(1) composed with every chart off the cone-locus coming from a chart of `Y`, it avoids the
cone-locus and belongs to the atlas of its complement, that is, it is a conically smooth
isomorphism onto an open image; (2) if it meets the cone-locus of the target, it is conically
`C^k` at the cone-locus for every `k`; (3) if it misses it, then every local expression of it at
the source cone-locus in a chart `χ` of `Z` which takes the cone-locus into that of `χ` is
conically `C^k` there for every `k`.

See more: ayala-francis-tanaka-stratified p.7
See more: ayala-francis-tanaka-stratified p.8
See more: ayala-francis-tanaka-stratified p.7
Convention: the derivative carries the base point, the open embeddings keep different non-empty strata apart, and (3) is imposed when the target cone-locus is missed, as the entry allows; the half-line is read as the line by `exp`. -/
def IsConicallySmoothBasicEmbedding (Y Z : ConicallySmoothStratifiedSpace)
    [CompactSpace Y.carrier] [CompactSpace Z.carrier] {i j : ℕ}
    (f : EuclideanSpace ℝ (Fin i) × OpenCone Y.carrier →
      EuclideanSpace ℝ (Fin j) × OpenCone Z.carrier) : Prop :=
  IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin i)) Y.toStratifiedSpace)
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin j)) Z.toStratifiedSpace) f ∧
    (∀ ψ ∈ Y.charts,
      (∀ x, (f (ψ.coneChart (EuclideanSpace ℝ (Fin i)) x)).2 ≠ OpenCone.apex) ∧
        conicallySmoothLevel.IsSmoothOpenEmbedding ψ.str Z.str
          (EuclideanSpace ℝ (Fin i) × ℝ × EuclideanSpace ℝ (Fin ψ.dim))
          (EuclideanSpace ℝ (Fin j)) (f ∘ ψ.coneChart (EuclideanSpace ℝ (Fin i)))) ∧
    ((∃ p, (f (p, OpenCone.apex)).2 = OpenCone.apex) →
      ∀ k, ConicallyContDiffAt k (EuclideanSpace ℝ (Fin i)) (EuclideanSpace ℝ (Fin j)) f) ∧
    ((∀ p, (f (p, OpenCone.apex)).2 ≠ OpenCone.apex) →
      ∀ χ ∈ Z.charts,
      ∀ ω : EuclideanSpace ℝ (Fin i) × OpenCone Y.carrier →
          EuclideanSpace ℝ (Fin i) × OpenCone Y.carrier,
        IsOpenEmbedding ω →
        (∀ k, ConicallyContDiffAt k (EuclideanSpace ℝ (Fin i)) (EuclideanSpace ℝ (Fin i)) ω) →
        ∀ g : EuclideanSpace ℝ (Fin i) × OpenCone Y.carrier →
            (EuclideanSpace ℝ (Fin j) × ℝ × EuclideanSpace ℝ (Fin χ.dim)) ×
              OpenCone χ.link.carrier,
          χ.coneChart (EuclideanSpace ℝ (Fin j)) ∘ g = f ∘ ω →
          (∀ p, (g (p, OpenCone.apex)).2 = OpenCone.apex) →
            ∀ k, ConicallyContDiffAt k (EuclideanSpace ℝ (Fin i))
              (EuclideanSpace ℝ (Fin j) × ℝ × EuclideanSpace ℝ (Fin χ.dim)) g) ∧
    ∀ h : EuclideanSpace ℝ (Fin j) × OpenCone Z.carrier →
        EuclideanSpace ℝ (Fin i) × OpenCone Y.carrier,
      Function.LeftInverse h f →
        conicallySmoothLevel.SmoothOn Z.str Y.str (EuclideanSpace ℝ (Fin j))
          (EuclideanSpace ℝ (Fin i)) (range f) h

end Topology
