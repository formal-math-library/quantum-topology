/-
The degree d colourings of the modified graph of a spine, some of which index bases of the graded
state spaces of closed surfaces.
-/
import Canon.Skein.TQFT.SpineBasis
import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule

/-!
# Degree `d` colourings on the modified graph of a spine

A spine of a handlebody has an underlying finite oriented graph that is trivalent, or a circle
without vertices in genus one, and a cohomology class of the boundary surface induces a colouring
of its edges by `ℂ/2ℤ`, the values on their meridians.  One edge `e₁` outside a maximal tree is cut
by three points, to each of which a new edge with a univalent end is attached.  A colouring of
degree `d` of the graph obtained gives its edges weights, which the class fixes modulo `2ℤ` only, so
that there can be infinitely many colourings.  Finitely many of them index a basis of the degree `-d`
part of the state space of the surface: see `RefinedNotions.SpineColouring.basisColourings`.

## Main definitions

* `SpineGraph`: a connected finite oriented trivalent graph, or one circle without vertices.
* `SpineGraph.SplitEdge`, `SpineGraph.SplitVertex`: the edges and the vertices of the modified
  graph, with `SpineGraph.splitSrc` and `SpineGraph.splitTgt`.
* `SpineGraph.DegreeColouring`: the degree `d` colourings of the modified graph, by the weights
  of the old edges and pieces and the module `colour` on each edge.
-/

open QuantumSl2

noncomputable section


/-- The underlying oriented graph of a spine of a handlebody of positive genus: a connected
finite graph with an edge, in which each edge runs from a vertex to a vertex or is a circle
without vertices and three edge ends meet at each vertex, a loop giving two.  By connectedness
such a graph has no circle, or is one circle.

See more: standard textbooks
Convention: a circle without vertices is the spine of a solid torus; the point, the spine of a ball, is left out. -/
structure SpineGraph (V E : Type) [Fintype E] [DecidableEq V] where
  /-- The initial vertex of an edge, none for a circle. -/
  src : E → Option V
  /-- The final vertex of an edge, none for a circle. -/
  tgt : E → Option V
  src_eq_none_iff : ∀ e, src e = none ↔ tgt e = none
  trivalent : ∀ v, (Finset.univ.filter fun e => src e = some v).card +
    (Finset.univ.filter fun e => tgt e = some v).card = 3
  /-- There is an edge. -/
  nonempty : Nonempty E
  /-- Any two edges are linked by edges of which each shares a vertex with the next. -/
  connected : ∀ e e', Relation.ReflTransGen
    (fun a b => ∃ v, (src a = some v ∨ tgt a = some v) ∧ (src b = some v ∨ tgt b = some v)) e e'

namespace SpineGraph

variable {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V]

/-- The group `ℂ/2ℤ` of the degrees of modules. -/
abbrev DegreeGroup : Type := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)

/-- The edges of the modified graph: the edges other than `e₁`; the pieces `0`, `1`, `2`, `3` of
`e₁` in the direction of `e₁`, which are `e₀`, `e₀'`, `e₁'`, `e₁`; and the three new edges, with
the labels `-1`, `0`, `1`. -/
abbrev SplitEdge (e₁ : E) : Type := ({e : E // e ≠ e₁} ⊕ Fin 4) ⊕ SignType

/-- The vertices of the modified graph: those of the graph, and for each label a point on `e₁` and
the free end of the new edge at that point. -/
abbrev SplitVertex (V : Type) : Type := V ⊕ SignType ⊕ SignType

variable (Γ : SpineGraph V E) (e₁ : E)

/-- The initial vertex of an edge of the modified graph: the three points on `e₁` come in the
order `-1`, `0`, `1`, and a new edge starts at its point. -/
def splitSrc : SplitEdge e₁ → Option (SplitVertex V)
  | .inl (.inl e) => (Γ.src e).map .inl
  | .inl (.inr i) => ![(Γ.src e₁).map .inl, some (.inr (.inl .neg)), some (.inr (.inl .zero)),
      some (.inr (.inl .pos))] i
  | .inr j => some (.inr (.inl j))

/-- The final vertex of an edge of the modified graph: a new edge ends at its free end. -/
def splitTgt : SplitEdge e₁ → Option (SplitVertex V)
  | .inl (.inl e) => (Γ.tgt e).map .inl
  | .inl (.inr i) => ![some (.inr (.inl .neg)), some (.inr (.inl .zero)), some (.inr (.inl .pos)),
      (Γ.tgt e₁).map .inl] i
  | .inr j => some (.inr (.inr j))

/-- The weights that enter the vertex sums, from those of the old edges and the pieces: the new
edges count `0`, as `V₀` is the module of weight `0`; the middle one, which carries `σ^d`, does
not enter, no sum being formed at its point. -/
def splitWeight (α : {e : E // e ≠ e₁} ⊕ Fin 4 → ℂ) : SplitEdge e₁ → ℂ :=
  Sum.elim α fun _ => 0

/-- The sum of the weights of the edges at a vertex, with the sign `+` for an edge that ends there
and `-` for one that starts there. -/
def vertexSum (f : SplitEdge e₁ → ℂ) (v : SplitVertex V) : ℂ :=
  ∑ x, ((if Γ.splitTgt e₁ x = some v then f x else 0) -
    if Γ.splitSrc e₁ x = some v then f x else 0)

/-- A colouring of degree `d` of the modified graph `Γ'` of a spine `Γ`, for the edge `e₁` that is
cut and the values `g e = ω(m_e)` of the cohomology class on the meridians of the edges.  It
assigns to each edge of `Γ` other than `e₁` and to each of the four pieces of `e₁` a weight
`α ∈ C̈`, standing for the module `V_α`, so that the degree of `V_α`, the class of `α + r - 1`, is
the value of `g` on the edge, for `e₀` and `e₁` that on `e₁`; the new edges carry `V₀`, `σ^d` and
`V₀`.  The pieces satisfy `e₀ = e₁ + 2 r' d`, `e₀' = e₀ + ε` and `e₁' = e₁ + ε`, and at each
trivalent vertex other than the middle point of `e₁` the signed sum of the weights is in `H_r`.

A graph can have infinitely many colourings of degree `d`, as even integers can be added to the
weights around a cycle.  The finite set of those that index a basis of a state space is
`RefinedNotions.SpineColouring.basisColourings`.

See more: standard textbooks
See more: bcgp-non-semisimple-tqft p.44
Convention: a SpineGraph and any values g on its meridians stand for spine and class; e₁ is any edge, the tree only choosing it; the new edges point to their free ends; on a circle e₀, e₁ are one arc; weight records α where Col is V_α; r ≥ 2 is allowed. -/
structure DegreeColouring (r : ℕ) [r.AtLeastTwo] (g : E → DegreeGroup) (d : ℤ) where
  /-- The weight of an edge other than `e₁` or of a piece of `e₁`. -/
  weight : {e : E // e ≠ e₁} ⊕ Fin 4 → ℂ
  mem_typical : ∀ x, weight x ∈ typicalColours r
  degree_edge : ∀ e : {e : E // e ≠ e₁},
    ((weight (.inl e) + (r : ℂ) - 1 : ℂ) : DegreeGroup) = g e
  degree_first : ((weight (.inr 0) + (r : ℂ) - 1 : ℂ) : DegreeGroup) = g e₁
  degree_last : ((weight (.inr 3) + (r : ℂ) - 1 : ℂ) : DegreeGroup) = g e₁
  piece_zero : weight (.inr 0) = weight (.inr 3) + 2 * (rPrime r : ℂ) * d
  piece_one : weight (.inr 1) = weight (.inr 0) + parityShift r
  piece_two : weight (.inr 2) = weight (.inr 3) + parityShift r
  closed : Γ.src e₁ = none → weight (.inr 0) = weight (.inr 3)
  vertex_sum : ∀ v : V,
    ∃ h ∈ weightSetH r, Γ.vertexSum e₁ (splitWeight e₁ weight) (.inl v) = h
  point_sum : ∀ j : SignType, j ≠ 0 →
    ∃ h ∈ weightSetH r, Γ.vertexSum e₁ (splitWeight e₁ weight) (.inr (.inl j)) = h
  /-- The colouring `Col`: the module on each edge of the modified graph. -/
  colour : SplitEdge e₁ → WeightModule.{0} r :=
    Sum.elim (fun x => WeightModule.typical r (weight x) (mem_typical x))
      fun j => if j = 0 then WeightModule.sigmaPow r d
        else WeightModule.typical r 0 (Or.inr ⟨0, by simp⟩)
  /-- `Col` is `V_α` on an old edge or a piece of weight `α`, `σ^d` on the middle new edge and
  `V₀` on the two others. -/
  colour_eq : colour = Sum.elim (fun x => WeightModule.typical r (weight x) (mem_typical x))
      fun j => if j = 0 then WeightModule.sigmaPow r d
        else WeightModule.typical r 0 (Or.inr ⟨0, by simp⟩) := by rfl

end SpineGraph
