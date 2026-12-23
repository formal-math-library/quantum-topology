import Canon.Skein.Algebra.Surface
import Canon.Skein.MultiCurve.DehnThurston

noncomputable section

open Set unitInterval CurveDiagram
open scoped ContDiff
open scoped Manifold

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓝 : ModelWithCorners ℝ E H) (F : Type*) [TopologicalSpace F] [ChartedSpace H F]

/-- A pants decomposition of `F`: a maximal family of disjoint simple closed curves in the interior
of `F`, none contractible, parallel to `∂F` or bounding a once-punctured disc (peripheral: the end
`A(·, 0)` of a closed embedding `A` of the half-open annulus `S¹ × [0, 1)`), no two (ambient)
isotopic. Punctures are thereby treated like boundary components. The boundary curves
`γ_1, …, γ_d` are the components of `∂F` and are not recorded.
See more: przytycki-sikora-skein-algebras-surfaces, §1.8, unnumbered (p. 8). The source's
definition corresponds to the field `maximal`; its further statement about such a family (the
counts and the complement of the curves when `F ≠ A`) is not a field.
Catalogue: qt-con-pants-decomposition-of-a-surface. -/
structure PantsDecomposition extends SurfaceLink 𝓝 F where
  /-- No curve `γ_{d+j}` is contractible. -/
  not_nullhomotopic : ∀ k, ¬(toFun k).Nullhomotopic
  /-- No curve `γ_{d+j}` is parallel to `∂F`. -/
  not_boundaryParallel : ∀ k, ¬toSurfaceLink.IsBoundaryParallel k
  /-- No curve `γ_{d+j}` bounds a once-punctured disc. -/
  not_peripheral : ∀ k, ¬∃ A : C(Circle × Ico (0 : ℝ) 1, F), Topology.IsClosedEmbedding A ∧
    ∀ θ, A (θ, 0) = toFun k θ
  /-- No two curves are isotopic. -/
  not_isotopic : Pairwise fun k k' ↦
    ¬SimpleCurveSystem.IsotopicRel ∅ (range (toFun k)) (range (toFun k'))
  /-- Maximality: an admissible family containing every `γ_{d+j}` has no further curve. -/
  maximal : ∀ L : SurfaceLink 𝓝 F, (∀ k, ¬(L.toFun k).Nullhomotopic ∧ ¬L.IsBoundaryParallel k ∧
      ¬∃ A : C(Circle × Ico (0 : ℝ) 1, F), Topology.IsClosedEmbedding A ∧
        ∀ θ, A (θ, 0) = L.toFun k θ) →
    (Pairwise fun k k' ↦ ¬SimpleCurveSystem.IsotopicRel ∅ (range (L.toFun k))
      (range (L.toFun k'))) → (∀ k, ∃ k', L.toFun k' = toFun k) → Nat.card L.ι ≤ Nat.card ι

namespace ParametrizedPantsDecomposition

variable {𝓝 F} {B : Finset F} (P : ParametrizedPantsDecomposition 𝓝 F B)

/-- The annular neighbourhood `A_i`: the image of `S¹ × [-1, 1]` under the chart of `A_i`.
See more: przytycki-sikora-skein-algebras-surfaces, §2, unnumbered.
Catalogue: qt-con-annular-neighborhoods-oriented-boundary-components-and-base. -/
def annularNbhd (i : Fin (P.d + P.s)) : Set F := P.annulus i '' univ ×ˢ Icc (-1) 1

/-- The oriented side `γ_{i,+}` (`ε = true`, image of `S¹ × {1}`) or `γ_{i,-}` (`ε = false`, image
of `S¹ × {-1}`, which is `γ_i ⊆ ∂F` for `i < d`) of `A_i`, parametrised in the direction of `S¹`.
See more: przytycki-sikora-skein-algebras-surfaces, §2, unnumbered.
Catalogue: qt-con-annular-neighborhoods-oriented-boundary-components-and-base. -/
def boundaryCurve (i : Fin (P.d + P.s)) (ε : Bool) (z : Circle) : F :=
  P.annulus i (z, if ε then 1 else -1)

/-- The base interval of `A_i`: the image of `{*} × [-1, 1]`, basepoint `* = 1 ∈ S¹`.
See more: przytycki-sikora-skein-algebras-surfaces, §2, unnumbered.
Catalogue: qt-con-annular-neighborhoods-oriented-boundary-components-and-base. -/
def baseInterval (i : Fin (P.d + P.s)) : Set F := P.annulus i '' {1} ×ˢ Icc (-1) 1

/-- The pair of pants `P_{i,j,k}` of index `p`, bounded by `γ_{leg p 0}, γ_{leg p 1}, γ_{leg p 2}`:
the image of the model `P` (`DehnThurston.pants`) under its chart.
See more: przytycki-sikora-skein-algebras-surfaces, §2, unnumbered.
Catalogue: qt-con-pair-of-pants-with-spine-y-graph. -/
def pantsPiece (p : P.Pants) : Set F := P.chart p '' DehnThurston.pants

/-- The spine of `P_{i,j,k}`: the image under the chart of `p` of the model `Y`-graph
(`DehnThurston.pantsY`), a graph with three feet.
See more: przytycki-sikora-skein-algebras-surfaces, §2, unnumbered.
Catalogue: qt-con-pair-of-pants-with-spine-y-graph. -/
def spine (p : P.Pants) : Set F := P.chart p '' DehnThurston.pantsY

end ParametrizedPantsDecomposition
