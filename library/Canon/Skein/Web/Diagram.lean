/-
Graph diagrams on surfaces, with over/under information at crossings, and the local moves
that relate them.
-/
import Canon.Topology.ManifoldGraph.Overlap

/-!
# Diagrams with crossings, and local moves

A link or graph in an interval bundle over a surface can be drawn as a labelled graph in the
surface itself. This is done by Sikora and Westbury (*Confluence theory for graphs*, Sections 5
and 9): certain four-valent vertices are declared to be crossings, and at each of them one records
which strand is the upper one. Two diagrams present the same graph when they are related by
isotopies of the surface together with a finite sequence of local moves, every one of which takes
place in a small disc.

Tangent directions determine how the four ends at a crossing pair up: a strand leaves in two
opposite directions, and the two strands meet transversally. To follow strands, we take the
parameters of all pieces of the diagram and glue them at the vertices, but without identifying
the upper with the lower strand at a crossing. Statements about which arc runs to which end are
made in the resulting space.

## Main definitions

* `LabeledManifoldGraph.WithCrossings`: labelled graphs with a choice of crossings.
* `LabeledManifoldGraph.WithCrossings.LocalMove`: a pair of diagrams equal outside a disc.
* `LabeledManifoldGraph.WithCrossings.ReidemeisterMove`: the three moves RI, RII, RIII.
* `LabeledManifoldGraph.WithCrossings.LocalMove.IsRIb`: the balanced version of the first move.
* `LabeledManifoldGraph.WithCrossings.LocalMove.IsV`,
  `LabeledManifoldGraph.WithCrossings.LocalMove.IsVkl`: moves involving a vertex.

## See more

* A. S. Sikora, B. W. Westbury, *Confluence theory for graphs*
-/

open Set Metric
open scoped Manifold ContDiff

namespace ManifoldGraph

variable {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The direction in which the edge `c` leaves its end `t`. At the initial end (`t = false`,
parameter `0`) this is the velocity of `c`; at the final end (`t = true`, parameter `1`) it is the
velocity with its sign reversed. -/
noncomputable def outwardTangent (J : ModelWithCorners ℝ E H)
    (c : ℝ → M) (t : Bool) : E :=
  (if t then -1 else 1 : ℝ) •
    (mfderivWithin 𝓘(ℝ, ℝ) J c (Icc 0 1)
      (if t then 1 else 0) (1 : ℝ) : E)

end ManifoldGraph

namespace LabeledManifoldGraph

open ManifoldGraph
  (outwardTangent)

variable {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {Λ : Type*} {τ : Λ → Λ}

variable (I M τ) in
/-- A labelled graph together with a set of internal vertices regarded as crossings. Each crossing
is the endpoint of precisely four edge ends, two on the upper strand and two on the lower. Ends on
the same strand point in opposite directions, and their labels agree once the strand is oriented
straight through; ends on different strands have independent tangents. On a surface this forces
the ends of the two strands to alternate as one goes round the crossing.

See more: sikora-westbury-confluence p.16
See more: sikora-westbury-confluence p.16
Convention: opposite ends and transversality stand for the cyclic order, so crossings are smooth and transversal; the end `(i, b)` of edge `i` is at parameter `1` for `b = true`, the label in direction `b` being that of the direction arriving there; meant for surfaces, stated in every manifold. -/
structure WithCrossings
    extends LabeledManifoldGraph I M Λ τ where
  /-- The set of vertices regarded as crossings. -/
  X : Set M
  /-- Crossings are vertices in the interior of the manifold. -/
  X_subset : X ⊆ V \ I.boundary M
  /-- Tells whether an edge end belongs to the upper strand; only its values at crossings
  matter. -/
  over : Fin nE × Bool → Bool
  /-- At a crossing, the upper and the lower strand have two ends each. -/
  card_strand : ∀ x ∈ X, ∀ s, Nat.card {e : Fin nE × Bool //
    edge e.1 (if e.2 then 1 else 0) = x ∧ over e = s} = 2
  /-- Two ends of the same strand leave in opposite directions, with the label carried through. -/
  opposite : ∀ e f : Fin nE × Bool, e ≠ f →
    edge e.1 (if e.2 then 1 else 0) ∈ X →
    edge f.1 (if f.2 then 1 else 0) = edge e.1 (if e.2 then 1 else 0) →
    over f = over e →
    (∃ r : ℝ, r < 0 ∧ outwardTangent I (edge f.1) f.2 = r • outwardTangent I (edge e.1) e.2) ∧
      label (.inl e.1) e.2 = label (.inl f.1) (!f.2)
  /-- Ends of different strands have linearly independent tangents. -/
  transverse : ∀ e f : Fin nE × Bool,
    edge e.1 (if e.2 then 1 else 0) ∈ X →
    edge f.1 (if f.2 then 1 else 0) = edge e.1 (if e.2 then 1 else 0) →
    over f ≠ over e →
    LinearIndependent ℝ ![outwardTangent I (edge e.1) e.2, outwardTangent I (edge f.1) f.2]

namespace WithCrossings

variable (D : WithCrossings I M τ)

/-- Where the edge end `q` sits in the manifold. -/
def endPt (q : Fin D.nE × Bool) : M :=
  D.edge q.1 (if q.2 then 1 else 0)

/-- The relation that glues parameters into strands: both parameters are mapped to the same point
and, should that point be a crossing at which both are edge ends, these ends are both upper or
both lower. -/
def SameStrandPoint (s t : (Fin D.nE ⊕ Fin D.nC) × ℝ) : Prop :=
  s.2 ∈ D.dom s.1 ∧ t.2 ∈ D.dom t.1 ∧
    D.path s.1 s.2 = D.path t.1 t.2 ∧
    ∀ e f : Fin D.nE × Bool,
      s = (.inl e.1, if e.2 then 1 else 0) →
      t = (.inl f.1, if f.2 then 1 else 0) →
      D.path s.1 s.2 ∈ D.X → D.over e = D.over f

/-- The strands of the diagram as a space: the quotient of the parameters of all its pieces by
`SameStrandPoint`. -/
def Strands : Type :=
  Quot (SameStrandPoint D)

instance : TopologicalSpace D.Strands :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The edge end `q`, seen as a point of the space of strands. -/
def endLift (q : Fin D.nE × Bool) : D.Strands :=
  Quot.mk _ (.inl q.1, if q.2 then 1 else 0)

/-- One can pass from `s` to `t` along the strands while staying over `N`: a connected set in the
space of strands contains both and consists of points lying over `N`. -/
def JoinedIn (N : Set M) (s t : D.Strands) : Prop :=
  ∃ C : Set D.Strands, IsPreconnected C ∧ s ∈ C ∧ t ∈ C ∧
    ∀ w ∈ C, ∃ i r, r ∈ D.dom i ∧ D.path i r ∈ N ∧ Quot.mk _ (i, r) = w

/-- Starting from `s` and following its strand within `N`, one arrives at `p`. -/
def Reaches (N : Set M) (s : D.Strands) (p : M) : Prop :=
  ∃ i r, D.path i r = p ∧ D.JoinedIn N s (Quot.mk _ (i, r))

/-- Some strand within `N` passes through both `p` and `q`. -/
def Connects (N : Set M) (p q : M) : Prop :=
  ∃ s, D.Reaches N s p ∧ D.Reaches N s q

/-- There is a crossing in `N` whose upper strand leads to `p` and whose lower strand leads
to `q`. -/
def Above (N : Set M) (p q : M) : Prop :=
  ∃ e f, D.endPt e ∈ D.X ∩ N ∧ D.endPt f = D.endPt e ∧ D.over e = true ∧ D.over f = false ∧
    D.Reaches N (D.endLift e) p ∧ D.Reaches N (D.endLift f) q

/-- The strand that enters `N` at `p` has its first crossing with the strand that leads to `q`. -/
def MeetsFirst (N : Set M) (p q : M) : Prop :=
  ∃ e f, D.endPt e ∈ D.X ∩ N ∧ D.endPt f = D.endPt e ∧ D.over f ≠ D.over e ∧
    D.Reaches (N \ (D.X \ {D.endPt e})) (D.endLift e) p ∧ D.Reaches N (D.endLift f) q

/-- All multiples of the tangents of upper ends at `p`. When `p` is a crossing, this is the
tangent line of the upper strand. -/
def overRays (p : M) : Set E :=
  {v | ∃ e, D.endPt e = p ∧ D.over e = true ∧
    ∃ r : ℝ, v = r • outwardTangent I (D.edge e.1) e.2}

/-- The edge `k` forms a kink with sign `σ`, as measured in the coordinates `ψ`. That is, `k`
begins and ends at one crossing, once on the upper and once on the lower strand, and `σ` is the
orientation of the pair (upper velocity, lower velocity) at that crossing. Reversing the direction
of travel along the loop does not affect it. -/
def IsKink (ψ : ℂ → M) (k : Fin D.nE) (σ : SignType) : Prop :=
  D.edge k 0 = D.edge k 1 ∧
    D.edge k 0 ∈ D.X ∧
    D.over (k, false) ≠ D.over (k, true) ∧
    ∃ p u v, ψ p = D.edge k 0 ∧
      (mfderiv 𝓘(ℝ, ℂ) I ψ p u : E) =
        (if D.over (k, false) then 1 else -1 : ℝ) •
          outwardTangent I (D.edge k) false ∧
      (mfderiv 𝓘(ℝ, ℂ) I ψ p v : E) = -outwardTangent I (D.edge k) true ∧
      SignType.sign (u.re * v.im - u.im * v.re) = σ

/-- What all local moves have in common: a disc outside which two diagrams are equal. The disc is
the image of the unit disc under a smooth embedding `φ` of the plane. Off its interior, the
diagrams share their points, vertices, labels and crossings, and the choice of upper strands. The
rim contains no vertex, and wherever a diagram meets the rim it continues to both sides, so that
the two inner pictures end at the same points of the rim.

See more: sikora-westbury-confluence p.29
See more: sikora-westbury-confluence p.29
Convention: a local change of any kind, so nothing is asked of the picture inside, which each kind of move (`IsRI`, `IsBigon`, `IsRIII`, `IsRIb`, `IsV`, `IsVkl`) prescribes; the disc is closed, in smooth coordinates, off the boundary, with no vertex on its rim, and a diagram meets the rim by passing from one side to the other, which is all that the pictures use of transversality and is the same up to isotopy. -/
structure LocalMove (G : WithCrossings I M τ) where
  /-- A parametrization of a neighbourhood of the disc by the plane. -/
  φ : ℂ → M
  /-- The parametrization is a smooth embedding. -/
  isSmoothEmbedding :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) I ∞ φ
  /-- The closed disc contains no boundary point of the manifold. -/
  disjoint_boundary :
    Disjoint (φ '' closedBall 0 1) (I.boundary M)
  /-- The labelled graphs are equal away from the open disc. -/
  agreesOff :
    AgreesOff (φ '' ball 0 1) D.1 G.1 ∧
      AgreesOff (φ '' ball 0 1) G.1 D.1
  /-- The rim avoids the vertices. -/
  disjoint_V :
    Disjoint D.V (φ '' sphere 0 1)
  /-- Both diagrams have the same crossings away from the open disc. -/
  X_eq :
    D.X \ φ '' ball 0 1 = G.X \ φ '' ball 0 1
  /-- At crossings off the disc, the diagrams agree on which strand is upper. -/
  overRays_eq : ∀ p ∈ D.X \ φ '' closedBall 0 1,
    D.overRays p = G.overRays p
  /-- Where the diagrams meet the rim, they extend both inwards and outwards. -/
  crosses : ∀ p ∈ D.support ∩ φ '' sphere 0 1,
    p ∈ closure (D.support ∩ φ '' ball 0 1) ∧
      p ∈ closure (G.support ∩ φ '' ball 0 1) ∧
      p ∈ closure (D.support \ φ '' closedBall 0 1)

namespace LocalMove

variable {D}
variable {D' : WithCrossings I M τ}
variable (m : D.LocalMove D')

/-- The closed disc in which the move takes place. -/
def disc : Set M :=
  m.φ '' closedBall 0 1

/-- The circle bounding the disc of the move. -/
def rim : Set M :=
  m.φ '' sphere 0 1

/-- No strand is confined to the inside of `N`: from each point of the diagram in `N` one can
follow the strand within `N` to a point of `S`. -/
def RimReached (G : WithCrossings I M τ) (N S : Set M) : Prop :=
  ∀ i r, r ∈ G.dom i → G.path i r ∈ N → ∃ p ∈ S, G.Reaches N (Quot.mk _ (i, r)) p

/-- One side of a move `V_{k,l}`, namely the picture in `N` (with rim `S`) of a strand passing a
vertex and crossing `a` of its edges. The only vertex in `N` that is not a crossing is `u`, and its
`d` edges run out to `S`. There is one more strand, ending at `p`; it carries the mark `t` at every
crossing, and what it crosses there is always an edge coming directly from `u`, with the opposite
mark. -/
def StrandPastVertex (G : WithCrossings I M τ) (N S : Set M)
    (u p : M) (t : Bool) (d a : ℕ) : Prop :=
  G.V ∩ N = insert u (G.X ∩ N) ∧
    u ∉ G.X ∧ (G.X ∩ N).ncard = a ∧
    G.valence u = d ∧
    (G.support ∩ S).ncard = d + 2 ∧
    {w ∈ S | ∃ e, G.endPt e = u ∧ G.Reaches N (G.endLift e) w}.ncard = d ∧
    RimReached G N S ∧
    p ∈ G.support ∩ S ∧
    (∀ e, G.endPt e = u → ¬ G.Reaches N (G.endLift e) p) ∧
    ∀ x ∈ G.X ∩ N,
      (∀ e, G.endPt e = x → G.over e = t → G.Reaches N (G.endLift e) p) ∧
      ∃ f, G.endPt f = u ∧ G.endPt (f.1, !f.2) = x ∧ G.over (f.1, !f.2) ≠ t ∧
        G.edge f.1 '' Icc 0 1 ⊆ N

/-- Before and after the move, the strands in the disc join up the points of the rim in the same
way. -/
def SameEnds : Prop :=
  ∀ x ∈ m.rim, ∀ w ∈ m.rim, D.Connects m.disc x w ↔ D'.Connects m.disc x w

/-- The move RI, which undoes a kink: an arc with a single self-crossing is replaced by an arc
without crossings. -/
def IsRI : Prop :=
  (D.support ∩ m.rim).ncard = 2 ∧
    (D.X ∩ m.disc).ncard = 1 ∧
    D.V ∩ m.disc ⊆ D.X ∧ D'.V ∩ m.disc = ∅ ∧
    IsConnected (D.support ∩ m.disc) ∧ IsConnected (D'.support ∩ m.disc)

/-- The move RII, which undoes a bigon: at first there are two arcs without self-crossings, one
lying over the other at both of their two common crossings; afterwards the arcs are disjoint and
their ends are unchanged. -/
def IsBigon : Prop :=
  (D.support ∩ m.rim).ncard = 4 ∧
    (D.X ∩ m.disc).ncard = 2 ∧
    D.V ∩ m.disc ⊆ D.X ∧ D'.V ∩ m.disc = ∅ ∧
    RimReached D m.disc m.rim ∧ RimReached D' m.disc m.rim ∧ m.SameEnds ∧
    ∀ e f, D.endPt e ∈ D.X ∩ m.disc → D.endPt f ∈ D.X ∩ m.disc →
      (D.JoinedIn m.disc (D.endLift e) (D.endLift f) ↔ D.over e = D.over f)

/-- The picture in the disc is a triangle: it consists of three arcs without self-crossings, any
two of which cross, and there are exactly three crossings. -/
def IsTriangle (G : WithCrossings I M τ) (N S : Set M) : Prop :=
  (G.support ∩ S).ncard = 6 ∧
    (G.X ∩ N).ncard = 3 ∧
    G.V ∩ N ⊆ G.X ∧ RimReached G N S ∧
    (∀ e f, G.endPt e ∈ G.X ∩ N → G.endPt f = G.endPt e → G.over e ≠ G.over f →
      ¬ G.JoinedIn N (G.endLift e) (G.endLift f)) ∧
    ∀ p ∈ G.support ∩ S, ∀ q ∈ G.support ∩ S,
      ¬ G.Connects N p q → G.Above N p q ∨ G.Above N q p

/-- The move RIII, which slides an arc of a triangle across the crossing of the two other arcs; the
sliding arc has to be above both of them or below both of them. Ends of arcs are preserved, as is
the relation of being above, whereas the order in which an arc meets the two others is reversed.

See more: sikora-westbury-confluence p.29
Convention: the picture of the move is put into words: three arcs, each two crossing once, one arc on one level throughout. -/
def IsRIII : Prop :=
  IsTriangle D m.disc m.rim ∧
    IsTriangle D' m.disc m.rim ∧
    m.SameEnds ∧
    (∀ x ∈ m.rim, ∀ w ∈ m.rim, D.Above m.disc x w ↔ D'.Above m.disc x w) ∧
    (∀ x ∈ m.rim, ∀ w ∈ m.rim, D.MeetsFirst m.disc x w → ¬ D'.MeetsFirst m.disc x w) ∧
    ∃ x ∈ D.support ∩ m.rim,
      (∀ w ∈ D.support ∩ m.rim, ¬ D.Connects m.disc x w → D.Above m.disc x w) ∨
        ∀ w ∈ D.support ∩ m.rim, ¬ D.Connects m.disc x w → D.Above m.disc w x

/-- The move RIb, a first Reidemeister move in balanced form, read in either direction. One of the
diagrams shows an arc with two kinks in the disc, whose signs in the coordinates of the disc are
opposite; the other shows an arc with the same ends and no crossing.

See more: sikora-westbury-confluence p.30
See more: sikora-westbury-confluence p.30
Convention: the sign of a kink is that of the velocities (upper, lower) at its crossing in the coordinates of the disc, so no orientation of the surface is needed; whatever is outside the disc is arbitrary. -/
def IsRIb : Prop :=
  ∃ F G : WithCrossings I M τ,
    (F = D ∧ G = D' ∨ F = D' ∧ G = D) ∧
    (F.support ∩ m.rim).ncard = 2 ∧
    (F.X ∩ m.disc).ncard = 2 ∧
    F.V ∩ m.disc ⊆ F.X ∧
    G.V ∩ m.disc = ∅ ∧
    IsConnected (F.support ∩ m.disc) ∧
    IsConnected (G.support ∩ m.disc) ∧
    ∃ i j, F.edge i '' Icc 0 1 ⊆ m.disc ∧ F.edge j '' Icc 0 1 ⊆ m.disc ∧
      F.IsKink m.φ i 1 ∧ F.IsKink m.φ j (-1)

/-- The move V at a vertex, read in either direction. One diagram shows in the disc just a vertex
whose edges run directly to the rim. In the other diagram two of the edges, once they have left
the vertex, cross each other a single time, and it does not matter which of them is on top. In the
move `A ↔ B ↔ C` the picture without a crossing is `B`, and the crossing leads from it to `A` or
to `C`.

See more: sikora-westbury-confluence p.29
See more: sikora-westbury-confluence p.29
Convention: one step is between `B` and one of `A`, `C`; two edges that cross once before reaching the rim are adjacent at the vertex, so adjacency is not asked separately. -/
def IsV : Prop :=
  ∃ F G : WithCrossings I M τ,
    (F = D ∧ G = D' ∨ F = D' ∧ G = D) ∧
    ∃ x,
      F.V ∩ m.disc = insert x (F.X ∩ m.disc) ∧ x ∉ F.X ∧
      (F.X ∩ m.disc).ncard = 1 ∧
      G.V ∩ m.disc = {x} ∧ x ∉ G.X ∧
      IsConnected (F.support ∩ m.disc) ∧
      IsConnected (G.support ∩ m.disc) ∧
      (F.support ∩ m.rim).ncard = F.valence x ∧
      G.valence x = F.valence x ∧
      ∃ a b : Fin F.nE × Bool,
        a.1 ≠ b.1 ∧
        F.endPt a ∈ F.X ∩ m.disc ∧ F.endPt b = F.endPt a ∧
        F.over a ≠ F.over b ∧
        F.endPt (a.1, !a.2) = x ∧ F.endPt (b.1, !b.2) = x ∧
        F.edge a.1 '' Icc 0 1 ⊆ m.disc ∧ F.edge b.1 '' Icc 0 1 ⊆ m.disc

/-- The move `V_{k,l}` at a vertex, read in either direction. A strand that meets no vertex, and
that stays above everything or below everything, slides over a vertex of valency `k + l`. Before
the slide it crosses `l` of the edges there, once each; afterwards it crosses the `k` others. That
the strand has changed sides is expressed on the rim: the portion lying on the vertex's side of
the strand in the first picture has no point in common with the corresponding portion in the
second.

See more: sikora-westbury-confluence p.29
See more: sikora-westbury-confluence p.29
Convention: as no vertex is bivalent, there is no such move with `k + l = 2`; "pushed across" says that the two sides of the strand containing `v` meet the rim in disjoint sets. -/
def IsVkl (k l : ℕ) : Prop :=
  ∃ F G : WithCrossings I M τ,
    (F = D ∧ G = D' ∨ F = D' ∧ G = D) ∧
    ∃ x z s,
      StrandPastVertex F m.disc m.rim x z s (k + l) l ∧
      StrandPastVertex G m.disc m.rim x z s (k + l) k ∧
      m.SameEnds ∧
      Disjoint
        (connectedComponentIn (m.disc \ {u | F.Connects m.disc z u}) x ∩ m.rim)
        (connectedComponentIn (m.disc \ {u | G.Connects m.disc z u}) x ∩ m.rim)

end LocalMove

/-- Two diagrams are related by a Reidemeister move if a single application of RI, RII or RIII,
forwards or backwards, leads from one to the other. The change takes place in a closed disc whose
only vertices are crossings.

See more: sikora-westbury-confluence p.29
See more: sikora-westbury-confluence p.29
Convention: a single move is meant, isotopies of the surface and sequences of moves being left to the relation that these generate; the moves at vertices are `LocalMove.IsV` and `LocalMove.IsVkl`. -/
def ReidemeisterMove
    (K : WithCrossings I M τ) : Prop :=
  ∃ F G : WithCrossings I M τ,
    (F = D ∧ G = K ∨ F = K ∧ G = D) ∧
    ∃ μ : F.LocalMove G, μ.IsRI ∨ μ.IsBigon ∨ μ.IsRIII

end WithCrossings

end LabeledManifoldGraph
