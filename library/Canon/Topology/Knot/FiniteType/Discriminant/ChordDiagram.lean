import Canon.Topology.Knot.FiniteType.Discriminant.Resolution
import Canon.Topology.Knot.ColoredJones.QuantumTrace
import Canon.Topology.Knot.Invariant.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Lie.Free
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.Data.Finset.Sort

noncomputable section

/-- A *degenerate chord diagram*: a finite set of distinct pairs `(x_k, y_k)` of reals (the chords,
with left end `x_k` and right end `y_k`), `x_k ≤ y_k`. A chord with `x_k = y_k` is a singular point.
See more: cdm-vassiliev-book, §15.3.2, unnumbered.
Catalogue: qt-def-degenerate-chord-diagram. -/
structure DegenerateChordDiagram where
  /-- The chords `(x_k, y_k)`. -/
  chords : Finset (ℝ × ℝ)
  fst_le_snd : ∀ c ∈ chords, c.1 ≤ c.2

namespace DegenerateChordDiagram

variable (D : DegenerateChordDiagram)

/-- The *singularity vertices*: the points `x` with `(x, x)` a chord.
See more: cdm-vassiliev-book, §15.3.2, unnumbered.
Catalogue: qt-def-degenerate-chord-diagram. -/
def singularityVertices : Finset ℝ :=
  (D.chords.filter fun c => c.1 = c.2).image Prod.fst

/-- The *self-intersection vertices*: the endpoints of the chords with `x_k < y_k`.
See more: cdm-vassiliev-book, §15.3.2, unnumbered.
Catalogue: qt-def-degenerate-chord-diagram. -/
def selfIntersectionVertices : Finset ℝ :=
  (D.chords.filter fun c => c.1 < c.2).biUnion fun c => {c.1, c.2}

/-- The *internal graph*: the abstract graph on the self-intersection vertices whose edges are the
chords with distinct ends.
See more: cdm-vassiliev-book, §15.3.2, unnumbered.
Catalogue: qt-def-degenerate-chord-diagram. -/
def internalGraph : SimpleGraph D.selfIntersectionVertices :=
  SimpleGraph.fromRel fun u v => (u.1, v.1) ∈ D.chords

/-- Two reals lie in the same *group*: both are self-intersection vertices, and they are joined
by a path in the internal graph of `D`. The groups are `D.internalGraph.ConnectedComponent`.
See more: cdm-vassiliev-book, §15.3.2, unnumbered.
Catalogue: qt-def-degenerate-chord-diagram. -/
def SameGroup (x y : ℝ) : Prop :=
  ∃ (hx : x ∈ D.selfIntersectionVertices) (hy : y ∈ D.selfIntersectionVertices),
    D.internalGraph.Reachable ⟨x, hx⟩ ⟨y, hy⟩

/-- *Combinatorial equivalence*: an orientation-preserving self-homeomorphism of `ℝ` (an order
automorphism) carries the chords of `D₁` exactly onto those of `D₂`.
See more: cdm-vassiliev-book, §15.3.2, unnumbered.
Catalogue: qt-def-degenerate-chord-diagram. -/
def CombinatoriallyEquivalent (D₁ D₂ : DegenerateChordDiagram) : Prop :=
  ∃ φ : ℝ ≃o ℝ, ∀ x y, (x, y) ∈ D₁.chords ↔ (φ x, φ y) ∈ D₂.chords

/-- The *complexity*: the number of vertices (singularity and self-intersection vertices, a point
of both kinds counted twice) minus the number of groups of self-intersection vertices.
See more: cdm-vassiliev-book, §15.3.2, unnumbered.
Catalogue: qt-def-complexity-of-a-degenerate-chord-diagram. -/
def complexity : ℕ :=
  D.singularityVertices.card + D.selfIntersectionVertices.card -
    Nat.card D.internalGraph.ConnectedComponent

/-- *Equivalence*: `D₁` is combinatorially equivalent to a diagram `D` that has the same
singularity vertices and the same groups as `D₂`.
See more: cdm-vassiliev-book, §15.3.2, unnumbered.
Catalogue: qt-def-equivalence-of-degenerate-chord-diagrams-a-b-configuration. -/
def Equivalent (D₁ D₂ : DegenerateChordDiagram) : Prop :=
  ∃ D, CombinatoriallyEquivalent D₁ D ∧ D.singularityVertices = D₂.singularityVertices ∧
    D.SameGroup = D₂.SameGroup

end DegenerateChordDiagram

/-- An *(A, b)-configuration*: an equivalence class of degenerate chord diagrams.
See more: cdm-vassiliev-book, §15.3.2, unnumbered.
Catalogue: qt-def-equivalence-of-degenerate-chord-diagrams-a-b-configuration. -/
def ABConfiguration : Type := Quot DegenerateChordDiagram.Equivalent

namespace LongCurve

/-- A singular knot `f` *respects* `D`: it glues together the points of each group of
self-intersection vertices, and its tangent vector vanishes at each singularity vertex.
See more: cdm-vassiliev-book, §15.3.2, unnumbered (closing paragraph) and §15.3.3 opening sentence.
Catalogue: qt-con-the-degenerate-chord-diagram-of-a-singular-knot-and-the-rela. -/
def Respects (f : LongCurve) (D : DegenerateChordDiagram) : Prop :=
  (∀ x y, D.SameGroup x y → f x = f y) ∧ ∀ x ∈ D.singularityVertices, deriv f x = 0

/-- The pairs `x ≤ y` with `x ≠ y`, `f x = f y` (a self-intersection) or `x = y`, `f' x = 0` (a
singular point): the fibre over `f` of the incidence space `Σ̃`.
See more: cdm-vassiliev-book, §15.3.2, unnumbered (closing paragraph) and §15.3.3 opening sentence.
Catalogue: qt-con-the-degenerate-chord-diagram-of-a-singular-knot-and-the-rela. -/
def incidencePairs (f : LongCurve) : Set (ℝ × ℝ) :=
  {p | p.1 ≤ p.2 ∧ ((p.1 ≠ p.2 ∧ f p.1 = f p.2) ∨ (p.1 = p.2 ∧ deriv f p.1 = 0))}

/-- The degenerate chord diagram of a singular knot, i.e. a long curve `f` with finitely many
self-intersections (finitely many incidence pairs): every incidence pair is a chord, so the groups
are the multi-point fibres of `f` and the singularity vertices the zeros of `f'`.
See more: cdm-vassiliev-book, §15.3.2, unnumbered (closing paragraph) and §15.3.3 opening sentence.
Catalogue: qt-con-the-degenerate-chord-diagram-of-a-singular-knot-and-the-rela. -/
def chordDiagram (f : LongCurve) (hf : f.incidencePairs.Finite) : DegenerateChordDiagram where
  chords := hf.toFinset
  fst_le_snd _ hc := ((Set.Finite.mem_toFinset hf).1 hc).1

/-- The (A, b)-configuration of a singular knot with finitely many incidence pairs.
See more: cdm-vassiliev-book, §15.3.2, unnumbered (closing paragraph) and §15.3.3 opening sentence.
Catalogue: qt-con-the-degenerate-chord-diagram-of-a-singular-knot-and-the-rela. -/
def abConfiguration (f : LongCurve) (hf : f.incidencePairs.Finite) : ABConfiguration :=
  Quot.mk _ (f.chordDiagram hf)

/-- The filtration `σ_i ⊆ σ` of the resolution of the discriminant: the points `(f, τ)` of `σ` whose
diagram `D`, the chords labelling the vertices of the open simplex containing `τ` (the support of
`τ`), has complexity at most `i`.
See more: cdm-vassiliev-book, §15.3.3, unnumbered.
Catalogue: qt-con-the-filtration-of-by-complexity. -/
def discriminantResolutionFiltration (U : Set LongCurve) (i : ℕ) :
    Set (LongCurve × ((ℝ × ℝ) →₀ ℝ)) :=
  {q | q ∈ discriminantResolution U ∧
    ∃ D : DegenerateChordDiagram, D.chords = q.2.support ∧ D.complexity ≤ i}

end LongCurve

/-- The left-normed iterated bracket `[⋯[[x_{i₁}, x_{i₂}], x_{i₃}]⋯, x_{i_k}]` of a list of
generators of the free Lie algebra (`0` for the empty list).
See more: cdm-vassiliev-book, §15.5, unnumbered (prose construction).
Catalogue: qt-con-poisson-monomial-associated-to-a-degenerate-chord-diagram. -/
def FreeLieAlgebra.iteratedBracket (R : Type*) {X : Type*} [CommRing R] :
    List X → FreeLieAlgebra R X
  | [] => 0
  | x :: l => l.foldl (fun a y => ⁅a, FreeLieAlgebra.of R y⁆) (FreeLieAlgebra.of R x)

namespace DegenerateChordDiagram

variable (D : DegenerateChordDiagram)

/-- The self-intersection vertex labelled `i`, labelling by `0, …, n - 1` in the order on `ℝ`.
See more: cdm-vassiliev-book, §15.5, unnumbered (prose construction).
Catalogue: qt-con-poisson-monomial-associated-to-a-degenerate-chord-diagram. -/
def vertexAt (i : Fin D.selfIntersectionVertices.card) : D.selfIntersectionVertices :=
  ⟨D.selfIntersectionVertices.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem _ _ _⟩

open Classical in
/-- The partition of the labels `{0, …, n - 1}` into the groups of self-intersection vertices.
See more: cdm-vassiliev-book, §15.5, unnumbered (prose construction).
Catalogue: qt-con-poisson-monomial-associated-to-a-degenerate-chord-diagram. -/
def groupLabels : Finset (Finset (Fin D.selfIntersectionVertices.card)) :=
  Finset.univ.image fun i =>
    Finset.univ.filter fun j => D.internalGraph.Reachable (D.vertexAt i) (D.vertexAt j)

/-- The *Poisson monomial* of a diagram without singularity vertices: the product, over the groups
`{i₁ < ⋯ < i_k}` of labels, of the iterated brackets `[⋯[x_{i₁}, x_{i₂}]⋯, x_{i_k}]`, in the free
Poisson algebra on `x_0, …, x_{n-1}`, i.e. in the symmetric algebra of the free Lie algebra.
See more: cdm-vassiliev-book, §15.5, unnumbered (prose construction).
Catalogue: qt-con-poisson-monomial-associated-to-a-degenerate-chord-diagram. -/
def poissonMonomial (R : Type*) [CommRing R] (_ : D.singularityVertices = ∅) :
    SymmetricAlgebra R (FreeLieAlgebra R (Fin D.selfIntersectionVertices.card)) :=
  ∏ s ∈ D.groupLabels, SymmetricAlgebra.ι R _ (FreeLieAlgebra.iteratedBracket R (s.sort))

end DegenerateChordDiagram
