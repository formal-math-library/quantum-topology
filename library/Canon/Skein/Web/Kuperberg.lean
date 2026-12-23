/-
Webs of rank at most two on surfaces, and the linear relations between them.
-/
import Canon.Skein.Web.Diagram

/-!
# Webs on surfaces

Sikora and Westbury (*Confluence theory for graphs*, Sections 4 to 6) draw Kuperberg's webs in an
arbitrary surface: labelled graphs whose ends on the boundary are prescribed and whose other
vertices are of a few kinds. Formal combinations of webs are divided by isotopy and by relations
which change a web inside a disc.

The picture that a web shows in a disc `φ` is put into words by the predicates of the first part:
how many vertices, crossings and points of the rim there are, whether the web is connected there,
and which points of the rim it joins.

A web may have an over or under mark at every end of an edge, but only the marks at crossings mean
anything, and isotopy (`LabeledManifoldGraph.WithCrossings.Isotopic`) compares only those.

## Main definitions

* `LabeledManifoldGraph.WithCrossings.Isotopic`: isotopy of graphs with crossings.
* `LabeledManifoldGraph.WithCrossings.WebQuotient`: combinations of webs up to isotopy and given
  relations.
* `LabeledManifoldGraph.WithCrossings.IsA1Web`, `IsA2Web`, `IsB2Web`, `IsB2ExtWeb`: the webs.
* `Kuperberg.A2WebSpace`, `Kuperberg.B2WebSpace`: the web spaces of types A2 and B2.

The relation for the tetravalent vertices of `IsB2ExtWeb` is `Kuperberg.b2TetravalentRelations`, and
the space of webs with such vertices is `Kuperberg.B2TetravalentWebSpace`.

## See more

* A. S. Sikora, B. W. Westbury, *Confluence theory for graphs*
* G. Kuperberg, *Spiders for rank 2 Lie algebras*
-/

open Set Metric
open scoped Manifold ContDiff

namespace LabeledManifoldGraph.WithCrossings

open ManifoldGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {Λ : Type*} {τ : Λ → Λ}

/-- Two graphs with crossings are isotopic: an isotopy of the manifold, fixed on the boundary,
carries the first onto the second, each label to the label of the arriving direction, crossings to
crossings, and at each crossing the upper strand to the upper strand. The over and under marks at
ends of edges which are not at a crossing play no part. -/
def Isotopic (D D' : WithCrossings I M τ) : Prop :=
  ∃ h : D.Isotopy D'.toManifoldGraph, (∀ c b, D'.label (h.σ c) (b ^^ h.rev c) = D.label c b) ∧
    h.toFun 1 '' D.X = D'.X ∧
    ∀ i j b, h.σ (.inl i) = .inl j → D.endPt (i, b) ∈ D.X →
      D'.over (j, b ^^ h.rev (.inl i)) = D.over (i, b)

/-- Where the graph meets the rim of the disc `φ`, it passes from the inside to the outside. -/
def RimTransverse (φ : ℂ → M) (D : WithCrossings I M τ) : Prop :=
  ∀ y ∈ D.support ∩ φ '' sphere 0 1, y ∈ closure (D.support ∩ φ '' ball 0 1) ∧
    y ∈ closure (D.support \ φ '' closedBall 0 1)

/-- Two graphs differ only inside the open disc `φ`: outside they have the same points, vertices,
labels, crossings and upper strands. No vertex is on the rim, and both graphs pass through it. -/
def AgreeOffDisc (φ : ℂ → M) (D D' : WithCrossings I M τ) : Prop :=
  AgreesOff (φ '' ball 0 1) D.1 D'.1 ∧ AgreesOff (φ '' ball 0 1) D'.1 D.1 ∧
    Disjoint D.V (φ '' sphere 0 1) ∧ D.X \ φ '' ball 0 1 = D'.X \ φ '' ball 0 1 ∧
    (∀ x ∈ D.X \ φ '' closedBall 0 1, D.overRays x = D'.overRays x) ∧
    D.RimTransverse φ ∧ D'.RimTransverse φ

/-- In the closed disc `φ` the graph has `v` vertices, `x` of them crossings, and is connected; it
meets the rim in `r` points. -/
def IsBlob (φ : ℂ → M) (D : WithCrossings I M τ) (v x : ℕ) (r : ℕ∞) : Prop :=
  (D.V ∩ φ '' closedBall 0 1).ncard = v ∧ (D.X ∩ φ '' closedBall 0 1).ncard = x ∧
    (D.support ∩ φ '' sphere 0 1).encard = r ∧ IsConnected (D.support ∩ φ '' closedBall 0 1)

/-- In the closed disc `φ` the graph consists of arcs with ends on the rim: there is no vertex, and
no closed curve lies inside. -/
def IsArcs (φ : ℂ → M) (D : WithCrossings I M τ) : Prop :=
  D.V ∩ φ '' closedBall 0 1 = ∅ ∧ LocalMove.RimReached D (φ '' closedBall 0 1) (φ '' sphere 0 1)

/-- One strand joins the points `y` and `z` inside the closed disc `φ`. -/
def RimJoined (φ : ℂ → M) (D : WithCrossings I M τ) (y z : M) : Prop :=
  ∃ a, D.Reaches (φ '' closedBall 0 1) a y ∧ D.Reaches (φ '' closedBall 0 1) a z

/-- The edge leaving from its end `p` gets to the point `y` without leaving the closed disc `φ`. -/
def EndReaches (φ : ℂ → M) (D : WithCrossings I M τ) (p : Fin D.nE × Bool) (y : M) : Prop :=
  ∃ t ∈ Icc (0 : ℝ) 1, D.edge p.1 t = y ∧
    D.edge p.1 '' uIcc (if p.2 then 1 else 0) t ⊆ φ '' closedBall 0 1

/-- Edges from one vertex in the closed disc `φ` lead to `y` and to `z` inside the disc. -/
def VertexPaired (φ : ℂ → M) (D : WithCrossings I M τ) (y z : M) : Prop :=
  ∃ p q, D.endPt p ∈ φ '' closedBall 0 1 ∧ D.endPt q = D.endPt p ∧ D.EndReaches φ p y ∧
    D.EndReaches φ q z

/-- Every edge or loop which meets `S` has the label `l` in the direction of its parameter. -/
def LabelOn (S : Set M) (D : WithCrossings I M τ) (l : Λ) : Prop :=
  ∀ c, ∀ s ∈ D.dom c, D.path c s ∈ S → D.label c true = l

variable (I) in
/-- At the point `x` the pair of tangent vectors `v`, `w` has the sign `ε` in the coordinates
`φ`: `1` when `w` is to the left of `v`. -/
def FrameSign (φ : ℂ → M) (x : M) (v w : E) (ε : SignType) : Prop :=
  ∃ z a b, φ z = x ∧ (mfderiv 𝓘(ℝ, ℂ) I φ z a : E) = v ∧ (mfderiv 𝓘(ℝ, ℂ) I φ z b : E) = w ∧
    SignType.sign (a.re * b.im - a.im * b.re) = ε

/-- In the disc `φ` the graph `D'` shows arcs only, and they join each upper end at the crossing of
`D` to the lower end next to it: counterclockwise in the coordinates `φ` for `ε = 1`, clockwise for
`ε = -1`. -/
def IsSmoothing (φ : ℂ → M) (D D' : WithCrossings I M τ) (ε : SignType) : Prop :=
  IsArcs φ D' ∧ ∀ y ∈ φ '' sphere 0 1, ∀ z ∈ φ '' sphere 0 1, y ≠ z → (D'.RimJoined φ y z ↔
    ∃ p q, D.endPt p ∈ D.X ∩ φ '' closedBall 0 1 ∧ D.endPt q = D.endPt p ∧ D.over p ≠ D.over q ∧
      D.EndReaches φ p y ∧ D.EndReaches φ q z ∧ FrameSign I φ (D.endPt p)
        (outwardTangent I (D.edge p.1) p.2) (outwardTangent I (D.edge q.1) q.2)
        (if D.over p then ε else -ε))

/-- The oriented graph has in the disc `φ` a crossing at which the directions (upper, lower) in
which the strands leave have the sign `ε`. -/
def CrossingSign (φ : ℂ → M) (D : WithCrossings I M (Neg.neg : SignType → SignType))
    (ε : SignType) : Prop :=
  ∃ p q, D.endPt p ∈ D.X ∩ φ '' closedBall 0 1 ∧ D.endPt q = D.endPt p ∧ D.over p = true ∧
    D.over q = false ∧ D.label (.inl p.1) (!p.2) = 1 ∧ D.label (.inl q.1) (!q.2) = 1 ∧
    FrameSign I φ (D.endPt p) (outwardTangent I (D.edge p.1) p.2)
      (outwardTangent I (D.edge q.1) q.2) ε

/-- A1-webs: unoriented diagrams with the ends `B` on the boundary, all other vertices being
crossings. -/
def IsA1Web (B : Set M) (D : WithCrossings I M (id : Unit → Unit)) : Prop :=
  D.V ∩ I.boundary M = B ∧ D.V \ I.boundary M = D.X

/-- A2-webs: oriented graphs with the ends `B` on the boundary, whose other vertices are crossings
or trivalent sinks and sources. The edge at a point of `B` points into the surface where `ε` is `1`
and out of it where `ε` is `-1`. -/
def IsA2Web (B : Set M) (ε : M → SignType)
    (D : WithCrossings I M (Neg.neg : SignType → SignType)) : Prop :=
  D.V ∩ I.boundary M = B ∧ (∀ c b, D.label c b ≠ 0) ∧
    (∀ p, D.endPt p ∈ B → D.label (.inl p.1) p.2 = -ε (D.endPt p)) ∧ ∀ v ∈ D.V \ I.boundary M,
      v ∈ D.X ∨ D.valence v = 3 ∧ ∃ s, ∀ p, D.endPt p = v → D.label (.inl p.1) p.2 = s

/-- The vertices of B2-webs: three ends, exactly one of them of a double edge (label `2`). -/
def IsB2Vertex (D : WithCrossings I M (id : ℕ → ℕ)) (v : M) : Prop :=
  D.valence v = 3 ∧ Nat.card {p // D.endPt p = v ∧ D.label (.inl p.1) p.2 = 2} = 1

/-- B2-webs: graphs without crossings, with single and double edges (labels `1` and `2`) and the
ends `B` on the boundary, labelled there by `β`, whose other vertices have two single ends and a
double one. -/
def IsB2Web (B : Set M) (β : M → ℕ) (D : WithCrossings I M (id : ℕ → ℕ)) : Prop :=
  D.X = ∅ ∧ D.V ∩ I.boundary M = B ∧ (∀ c b, D.label c b = 1 ∨ D.label c b = 2) ∧
    (∀ p, D.endPt p ∈ B → D.label (.inl p.1) p.2 = β (D.endPt p)) ∧
    ∀ v ∈ D.V \ I.boundary M, IsB2Vertex D v

/-- B2-webs which may also have vertices with four single ends, each standing for a combination of
webs without it (`Kuperberg.b2TetravalentRelations`). -/
def IsB2ExtWeb (B : Set M) (β : M → ℕ) (D : WithCrossings I M (id : ℕ → ℕ)) : Prop :=
  D.X = ∅ ∧ D.V ∩ I.boundary M = B ∧ (∀ c b, D.label c b = 1 ∨ D.label c b = 2) ∧
    (∀ p, D.endPt p ∈ B → D.label (.inl p.1) p.2 = β (D.endPt p)) ∧ ∀ v ∈ D.V \ I.boundary M,
      IsB2Vertex D v ∨ D.valence v = 4 ∧ ∀ p, D.endPt p = v → D.label (.inl p.1) p.2 = 1

variable (R : Type*) [Ring R]

/-- The `R`-linear combinations of the graphs with the property `P`, with isotopic graphs
identified, modulo the combinations in `T`. -/
abbrev WebQuotient (P : WithCrossings I M τ → Prop) (T : Set (Subtype P →₀ R)) : Type _ :=
  (Subtype P →₀ R) ⧸ Submodule.span R
    ({x | ∃ D D' : Subtype P, Isotopic D.1 D'.1 ∧ x = .single D 1 - .single D' 1} ∪ T)

variable [FiniteDimensional ℝ E]

/-- The disc `φ` is smoothly embedded in the surface, as coordinates positive for the orientation
`o`. -/
def IsOrientedEmbeddedDisc (o : ManifoldOrientation I M) (φ : ℂ → M) : Prop :=
  Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ ∧
    ∀ z, ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E, b.orientation = o.toFun (φ z) ∧
      ∀ i, b i = if (i : ℕ) = 0 then (mfderiv 𝓘(ℝ, ℂ) I φ z (1 : ℂ) : E)
        else (mfderiv 𝓘(ℝ, ℂ) I φ z (Complex.I : ℂ) : E)

end LabeledManifoldGraph.WithCrossings

namespace Kuperberg

open LabeledManifoldGraph LabeledManifoldGraph.WithCrossings

section A2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] (R : Type*) [Ring R] (t : Rˣ)
  (o : ManifoldOrientation I M) (B : Set M) (ε : M → SignType)

/-- The relations of A2-webs, `t` being a sixth root of the source's `q`: a circle is a number, a
bigon is a multiple of an edge, a square is the sum of the two pairs of arcs, and a crossing is a
combination of the two webs without it. -/
def a2Relations [Fact (Module.finrank ℝ E = 2)] : Set (Subtype (IsA2Web (I := I) B ε) →₀ R) :=
  {x | ∃ (φ : ℂ → M) (D D' : Subtype (IsA2Web (I := I) B ε)), IsOrientedEmbeddedDisc o φ ∧
    AgreeOffDisc φ D.1 D'.1 ∧ IsBlob φ D.1 0 0 0 ∧ D'.1.support ∩ φ '' closedBall 0 1 = ∅ ∧
    x = .single D 1 - .single D' ((t : R) ^ 6 + 1 + (↑t⁻¹ : R) ^ 6)} ∪
  {x | ∃ (φ : ℂ → M) (D D' : Subtype (IsA2Web (I := I) B ε)), IsOrientedEmbeddedDisc o φ ∧
    AgreeOffDisc φ D.1 D'.1 ∧ IsBlob φ D.1 2 0 2 ∧ IsArcs φ D'.1 ∧
    x = .single D 1 + .single D' ((t : R) ^ 3 + (↑t⁻¹ : R) ^ 3)} ∪
  {x | ∃ (φ : ℂ → M) (D D₁ D₂ : Subtype (IsA2Web (I := I) B ε)), IsOrientedEmbeddedDisc o φ ∧
    AgreeOffDisc φ D.1 D₁.1 ∧ AgreeOffDisc φ D.1 D₂.1 ∧ IsBlob φ D.1 4 0 4 ∧
    (∃ C ⊆ φ '' ball 0 1, D.1.IsTrueNGon C 4) ∧ IsArcs φ D₁.1 ∧ IsArcs φ D₂.1 ∧
    (∃ y ∈ φ '' sphere 0 1, ∃ z ∈ φ '' sphere 0 1, D₁.1.RimJoined φ y z ∧ ¬ D₂.1.RimJoined φ y z) ∧
    x = .single D 1 - .single D₁ 1 - .single D₂ 1} ∪
  {x | ∃ (φ : ℂ → M) (D D₁ D₂ : Subtype (IsA2Web (I := I) B ε)) (s : SignType),
    IsOrientedEmbeddedDisc o φ ∧ AgreeOffDisc φ D.1 D₁.1 ∧ AgreeOffDisc φ D.1 D₂.1 ∧
    IsBlob φ D.1 1 1 4 ∧ CrossingSign φ D.1 s ∧ IsArcs φ D₁.1 ∧ IsBlob φ D₂.1 2 0 4 ∧
    x = .single D 1 - .single D₁ (↑(t ^ (-2 * (s : ℤ))) : R) - .single D₂ (↑(t ^ (s : ℤ)) : R)}

/-- The A2-web space of an oriented surface: combinations of A2-webs up to isotopy and the
relations `Kuperberg.a2Relations`. -/
abbrev A2WebSpace [Fact (Module.finrank ℝ E = 2)] : Type _ :=
  WebQuotient R (IsA2Web (I := I) B ε) (a2Relations I R t o B ε)

end A2

section B2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] (R : Type*) [Ring R] (q : Rˣ) (B : Set M) (β : M → ℕ)

/-- The relations of B2-webs which make a web a multiple of another one, for webs with the property
`P`: a circle of either kind is a number, a monogon and a triangle with double legs are zero, and a
bigon with double legs is a multiple of a double edge. -/
def b2Relations [Fact (Module.finrank ℝ E = 2)] (P : WithCrossings I M (id : ℕ → ℕ) → Prop) :
    Set (Subtype P →₀ R) :=
  {x | ∃ (φ : ℂ → M) (D D' : Subtype P) (l : ℕ), Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ ∧
    AgreeOffDisc φ D.1 D'.1 ∧ IsBlob φ D.1 0 0 0 ∧ LabelOn (φ '' closedBall 0 1) D.1 l ∧
    D'.1.support ∩ φ '' closedBall 0 1 = ∅ ∧ x = .single D 1 - .single D' (if l = 1 then
      -((q : R) ^ 2 + q + ↑q⁻¹ + ↑q⁻¹ ^ 2) else (q : R) ^ 3 + q + 1 + ↑q⁻¹ + ↑q⁻¹ ^ 3)} ∪
  {x | ∃ (φ : ℂ → M) (D : Subtype P), Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ ∧
    D.1.RimTransverse φ ∧ Disjoint D.1.V (φ '' sphere 0 1) ∧
    (∀ v ∈ D.1.V ∩ φ '' closedBall 0 1, D.1.valence v = 3) ∧
    (IsBlob φ D.1 1 0 1 ∨ IsBlob φ D.1 3 0 3 ∧ LabelOn (φ '' sphere 0 1) D.1 2) ∧ x = .single D 1} ∪
  {x | ∃ (φ : ℂ → M) (D D' : Subtype P), Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ ∧
    AgreeOffDisc φ D.1 D'.1 ∧ IsBlob φ D.1 2 0 2 ∧ LabelOn (φ '' sphere 0 1) D.1 2 ∧ IsArcs φ D'.1 ∧
    x = .single D 1 + .single D' ((q : R) + 2 + ↑q⁻¹)}

/-- The relation of B2-webs for an inner double edge with four single legs: its difference from the
web with the double edge turned is the difference of the pairs of arcs which join the legs in the
same way. -/
def b2SquareRelations [Fact (Module.finrank ℝ E = 2)] : Set (Subtype (IsB2Web (I := I) B β) →₀ R) :=
  {x | ∃ (φ : ℂ → M) (W₀ W₁ A₀ A₁ : Subtype (IsB2Web (I := I) B β)),
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ ∧
    AgreeOffDisc φ W₀.1 W₁.1 ∧ AgreeOffDisc φ W₀.1 A₀.1 ∧ AgreeOffDisc φ W₀.1 A₁.1 ∧
    IsBlob φ W₀.1 2 0 4 ∧ IsBlob φ W₁.1 2 0 4 ∧ LabelOn (φ '' sphere 0 1) W₀.1 1 ∧ IsArcs φ A₀.1 ∧
    IsArcs φ A₁.1 ∧ (∀ y ∈ φ '' sphere 0 1, ∀ z ∈ φ '' sphere 0 1,
      (W₀.1.VertexPaired φ y z ↔ A₀.1.RimJoined φ y z) ∧
        (W₁.1.VertexPaired φ y z ↔ A₁.1.RimJoined φ y z)) ∧
    (∃ y ∈ φ '' sphere 0 1, ∃ z ∈ φ '' sphere 0 1,
      W₀.1.VertexPaired φ y z ∧ ¬ W₁.1.VertexPaired φ y z) ∧
    x = .single W₀ 1 - .single W₁ 1 - .single A₀ 1 + .single A₁ 1}

/-- The B2-web space of a surface, which need not be orientable: combinations of B2-webs up to
isotopy and the relations `Kuperberg.b2Relations` and `Kuperberg.b2SquareRelations`. -/
abbrev B2WebSpace [Fact (Module.finrank ℝ E = 2)] : Type _ :=
  WebQuotient R (IsB2Web (I := I) B β)
    (b2Relations I R q (IsB2Web (I := I) B β) ∪ b2SquareRelations I R B β)

end B2

end Kuperberg
