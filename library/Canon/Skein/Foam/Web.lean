import Canon.AlgebraicTopology.SingularCohomology.Basic
import Canon.Skein.Web.Kuperberg
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set Metric LaurentPolynomial CategoryTheory
open scoped Manifold ContDiff

namespace Kuperberg

open LabeledManifoldGraph LabeledManifoldGraph.WithCrossings

/-- Oriented diagrams in the plane `ℂ`: labels in `{0, ±1}`, possibly with crossings.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 6.
Catalogue: qt-def-closed-web-kuperberg-spider. -/
abbrev PlaneDiagram : Type := WithCrossings 𝓘(ℝ, ℂ) ℂ (Neg.neg : SignType → SignType)

/-- A closed web: an A2-web in the plane with no external vertex and no crossing, i.e. an oriented
trivalent plane graph, vertex-free oriented circles allowed, each vertex a sink or a source.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 6.
Catalogue: qt-def-closed-web-kuperberg-spider. -/
def IsClosedWeb (D : PlaneDiagram) : Prop := D.IsA2Web ∅ 0 ∧ D.X = ∅

/-- A theta web: a closed web with exactly two vertices and no vertex-free circle (its three edges
then join the two vertices, and all such webs are isotopic).
See more: Khovanov, sl(3) link homology, Figure 3.
Catalogue: qt-def-theta-web. -/
def IsThetaWeb (D : PlaneDiagram) : Prop := IsClosedWeb D ∧ D.nC = 0 ∧ D.V.ncard = 2

/-- Digon webs: a single circle, or a closed web from which deleting a digon face (a disc meeting
it in two vertices and two rim points, replaced by arcs) leaves a digon web.
See more: Khovanov, sl(3) link homology, §6, unnumbered, prose.
Catalogue: qt-def-digon-web. -/
inductive IsDigonWeb : PlaneDiagram → Prop
  | circle {D : PlaneDiagram} : IsClosedWeb D → D.V = ∅ → D.nC = 1 → IsDigonWeb D
  | digon {D D' : PlaneDiagram} (φ : ℂ → ℂ) : IsClosedWeb D →
      Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ → AgreeOffDisc φ D D' →
      IsBlob φ D 2 0 2 → IsArcs φ D' → IsDigonWeb D' → IsDigonWeb D

/-- `D'` is the `f`-flattening of the crossing of `D` in the disc `φ`, of sign `s = ±1` for the
orientation `o`: the oriented smoothing if `(s, f) = (1, 1)` or `(-1, 0)`, else the web with two
trivalent vertices (an `H`). The index `f` is that of Figure 9 for the crossing as it is drawn
there. The sign `s` is the usual one (`s = 1`: right-handed), the opposite of the name Figure 8
prints: the source's ⸤positive⸥ crossing, whose `0`-flattening is the smoothing, is `s = -1`, and
its ⸤negative⸥ crossing, whose `1`-flattening is the smoothing, is `s = 1`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
def IsFlattening (o : ManifoldOrientation 𝓘(ℝ, ℂ) ℂ) (φ : ℂ → ℂ) (D D' : PlaneDiagram)
    (s : SignType) (f : Bool) : Prop :=
  IsOrientedEmbeddedDisc o φ ∧ D.IsA2Web ∅ 0 ∧ D'.IsA2Web ∅ 0 ∧ AgreeOffDisc φ D D' ∧
    IsBlob φ D 1 1 4 ∧ (s = 1 ∨ s = -1) ∧ CrossingSign φ D s ∧
    if (s = 1 ↔ f = true) then IsArcs φ D' else IsBlob φ D' 2 0 4

/-- `IsKuperbergBracket Γ p`: `⟨Γ⟩ = p` follows from Figure 7 — the empty web is `1`; deleting a
circle multiplies by `[3]`, a digon face by `[2]`; a square face is the sum of its two
smoothings.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
inductive IsKuperbergBracket : PlaneDiagram → LaurentPolynomial ℤ → Prop
  | empty {D : PlaneDiagram} : IsClosedWeb D → D.V = ∅ → D.nC = 0 → IsKuperbergBracket D 1
  | circle {D D' : PlaneDiagram} {p : LaurentPolynomial ℤ} (φ : ℂ → ℂ) : IsClosedWeb D →
      Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ → AgreeOffDisc φ D D' →
      IsBlob φ D 0 0 0 → D'.support ∩ φ '' closedBall 0 1 = ∅ → IsKuperbergBracket D' p →
      IsKuperbergBracket D ((T 2 + 1 + T (-2)) * p)
  | digon {D D' : PlaneDiagram} {p : LaurentPolynomial ℤ} (φ : ℂ → ℂ) : IsClosedWeb D →
      Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ → AgreeOffDisc φ D D' →
      IsBlob φ D 2 0 2 → IsArcs φ D' → IsKuperbergBracket D' p →
      IsKuperbergBracket D ((T 1 + T (-1)) * p)
  | square {D D₁ D₂ : PlaneDiagram} {p₁ p₂ : LaurentPolynomial ℤ} (φ : ℂ → ℂ) : IsClosedWeb D →
      Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ → AgreeOffDisc φ D D₁ →
      AgreeOffDisc φ D D₂ → IsBlob φ D 4 0 4 → (∃ C ⊆ φ '' ball 0 1, D.IsTrueNGon C 4) →
      IsArcs φ D₁ → IsArcs φ D₂ → (∃ y ∈ φ '' sphere 0 1, ∃ z ∈ φ '' sphere 0 1,
        D₁.RimJoined φ y z ∧ ¬ D₂.RimJoined φ y z) →
      IsKuperbergBracket D₁ p₁ → IsKuperbergBracket D₂ p₂ → IsKuperbergBracket D (p₁ + p₂)

open Classical in
/-- The Kuperberg bracket `⟨Γ⟩ ∈ ℤ[q, q⁻¹]` of a closed web: the value the rules of Figure 7
determine (`0` should they determine none).
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
noncomputable def kuperbergBracket (Γ : {D : PlaneDiagram // IsClosedWeb D}) :
    LaurentPolynomial ℤ :=
  if h : ∃ p, IsKuperbergBracket Γ.1 p then h.choose else 0

/-- The weight `b` of the `f`-flattening of a crossing of sign `s` (Figure 10): `-q³`, `q²` for
`(1, 0)`, `(1, 1)`; `q⁻²`, `-q⁻³` for `(-1, 0)`, `(-1, 1)`: the smoothing has `q^{±2}`, the `H`-web
`-q^{±3}`. The sign `s` is the usual one: `s = 1` is the crossing that Figure 8 names ⸤negative⸥
(the second row of Figure 10) and `s = -1` the one that it names ⸤positive⸥ (the first row).
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 10.
Catalogue: qt-def-sl-3-state-sum-bracket-of-a-link-diagram. -/
noncomputable def flatteningWeight (s : SignType) (f : Bool) : LaurentPolynomial ℤ :=
  if s = 1 then (if f then T 2 else -T 3) else (if f then -T (-3) else T (-2))

/-- `HasStateSum o D p`: `⟨D⟩ = Σ_f b_f ⟨D_f⟩ = p`, expanded one crossing at a time: a closed web
has its Kuperberg bracket, and `⟨D⟩ = b_0 ⟨D_0⟩ + b_1 ⟨D_1⟩` for the flattenings of a crossing.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 10.
Catalogue: qt-def-sl-3-state-sum-bracket-of-a-link-diagram. -/
inductive HasStateSum (o : ManifoldOrientation 𝓘(ℝ, ℂ) ℂ) :
    PlaneDiagram → LaurentPolynomial ℤ → Prop
  | web {D : PlaneDiagram} {p : LaurentPolynomial ℤ} : IsKuperbergBracket D p → HasStateSum o D p
  | flatten {D D₀ D₁ : PlaneDiagram} {p₀ p₁ : LaurentPolynomial ℤ} (φ : ℂ → ℂ) (s : SignType) :
      IsFlattening o φ D D₀ s false → IsFlattening o φ D D₁ s true → HasStateSum o D₀ p₀ →
      HasStateSum o D₁ p₁ →
      HasStateSum o D (flatteningWeight s false * p₀ + flatteningWeight s true * p₁)

end Kuperberg

/-- The full flag variety `Fl₃` of `ℂ³` (standard Hermitian product): pairs `V₁ ≤ V₂` of
subspaces of dimensions `1`, `2`, topologised by their orthogonal projections.
See more: Khovanov, sl(3) link homology, §1, unnumbered, prose.
Catalogue: qt-def-full-flag-variety. -/
def FullFlagVariety3 : Type :=
  {V : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) × Submodule ℂ (EuclideanSpace ℂ (Fin 3)) //
    V.1 ≤ V.2 ∧ Module.finrank ℂ V.1 = 1 ∧ Module.finrank ℂ V.2 = 2}

/-- The topology of `Fl₃` induced by `(V₁, V₂) ↦ (P_{V₁}, P_{V₂})`, orthogonal projections.
See more: Khovanov, sl(3) link homology, §1, unnumbered, prose.
Catalogue: qt-def-full-flag-variety. -/
noncomputable instance : TopologicalSpace FullFlagVariety3 :=
  TopologicalSpace.induced (fun V : FullFlagVariety3 ↦
    (V.1.1.starProjection, V.1.2.starProjection)) inferInstance

namespace Kuperberg

/-- The homology of the theta web, `F(Θ) = H*(Fl₃; ℤ){-3}`: in degree `i`, the singular cohomology
`H^{i+3}(Fl₃; ℤ)` (`TopCat.singularCohomology`), zero for `i < -3`.
Only the underlying graded abelian group is carried here, one `ℤ`-module a degree. The source is
understood to take `F(Θ)` to be the cohomology ring of `Fl₃`,
made an `A⊗3`-module (`A = ℤ[X]/X³`, the
cohomology ring of `P²`) by the embedding of `Fl₃` into `P² × P² × P²` as triples of pairwise
orthogonal lines; neither the product nor that module structure is part of this definition.
See more: Khovanov, sl(3) link homology, §1, unnumbered, prose.
Catalogue: qt-def-homology-of-the-theta-web. -/
noncomputable def thetaWebHomology (i : ℤ) : ModuleCat.{0} ℤ :=
  if 0 ≤ i + 3 then
    ModuleCat.of ℤ ((TopCat.of FullFlagVariety3).singularCohomology ℤ (i + 3).toNat)
  else ModuleCat.of ℤ PUnit

end Kuperberg
