/-
Graphs in manifolds: the graphs themselves, labels on them, embeddings between them, and the
orientations of manifolds needed for the oriented version of the theory.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UnitInterval

/-!
# Graphs in manifolds

This file sets up graphs in a manifold `M`, following Section 3 of Sikora and Westbury,
*Confluence theory for graphs*. Such a graph is described by parametrised pieces: a finite set of
vertices, `nE` edges with parameter in `[0, 1]`, and `nC` loops that are `1`-periodic functions on
`ℝ`. Their union, `ManifoldGraph.support`, is the graph as a subspace. The choice of parameters
is immaterial: all relations between graphs defined below permit a change of parameter.

Directions are encoded by Booleans. On an edge or a loop, `true` is the direction in which the
parameter grows; for an edge it also denotes the end that this direction points to, the one with
parameter `1`.

## Main definitions

* `ManifoldGraph`: graphs in a manifold; see also `ManifoldGraph.dom`, `ManifoldGraph.support`,
  `ManifoldGraph.extVertices` and `ManifoldGraph.valence`.
* `ManifoldGraph.Isotopy`, `ManifoldGraph.IsotopyClass`: isotopies of the ambient manifold relative
  to its boundary, and the resulting classes of graphs.
* `ManifoldGraph.Embedding`: embeddings between graphs.
* `ManifoldOrientation`: orientations of a manifold, described through charts.
* `ManifoldGraph.OrientationFlavor`, its `Data`, and `ManifoldGraph.Embedding.IsAdmissible`: the
  choice between working with orientations and without.
* `LabeledManifoldGraph` and `PartiallyOrientedManifoldGraph`: graphs carrying labels.
* `LabeledManifoldGraph.WithBoundary` and `LabeledManifoldGraph.LinearManifoldGraph`: graphs whose
  boundary is given, and formal linear combinations of their isotopy classes.
* `ManifoldGraph.IsFace`, `IsInternalFace`, `IsSimple`, `IsNGon`, `IsZeroGon`: terminology for the
  faces of a graph in a surface.
-/

open Set Metric Topology
open scoped Manifold ContDiff Real

namespace ManifoldGraph

/-- Where the parameter of a piece ranges: over `[0, 1]` if the piece is an edge, over the whole
of `ℝ` if it is a loop. -/
abbrev cellDomain {p q : ℕ} : Fin p ⊕ Fin q → Set ℝ :=
  Sum.elim (fun _ ↦ Icc (0 : ℝ) 1) (fun _ ↦ univ)

/-- A set of parameters meeting every point of a piece exactly once, except that the ends of an
edge are omitted: `(0, 1)` if the piece is an edge, the single period `[0, 1)` if it is a loop. -/
abbrev cellInterior {p q : ℕ} : Fin p ⊕ Fin q → Set ℝ :=
  Sum.elim (fun _ ↦ Ioo (0 : ℝ) 1) (fun _ ↦ Ico (0 : ℝ) 1)

/-- All edge ends located at `y`. An edge has two ends, `false` for parameter `0` and `true` for
parameter `1`. -/
abbrev EndsAt {Y : Type*} {p : ℕ} (γ : Fin p → ℝ → Y) (y : Y) : Type :=
  {d : Fin p × Bool // γ d.1 (if d.2 then 1 else 0) = y}

/-- `g` is a strictly monotone change of parameter on `A`: decreasing if `b` is `true`, increasing
otherwise. -/
abbrev Reparametrizes (b : Bool) (g : ℝ → ℝ) (A : Set ℝ) : Prop :=
  if b then StrictAntiOn g A else StrictMonoOn g A

end ManifoldGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

open ManifoldGraph (EndsAt cellInterior) in
/-- A graph in the manifold `M`. It consists of a finite vertex set `V` together with finitely many
edges and periodic loops, all smooth and immersed, subject to these conditions:

* each edge starts and finishes at a vertex;
* apart from the ends of edges, the pieces avoid both the vertices and the boundary of `M`, and
  they neither cross themselves nor meet each other;
* the number of edge ends at a vertex is never two, and it is one when the vertex lies on the
  boundary.

Vertices on the boundary are called external, the others internal; an internal vertex is allowed to
be isolated.

See more: sikora-westbury-confluence p.8
See more: sikora-westbury-confluence p.8
Convention: the graph is given by parametrised pieces and is compact, so it has finitely many vertices, edges and loops; isotopies and embeddings see the parametrisations only up to monotone change of parameter. -/
structure ManifoldGraph where
  /-- The set of all vertices, on the boundary or not. -/
  V : Set M
  /-- The vertex set is finite. -/
  finite_V : V.Finite
  /-- How many edges there are. -/
  nE : ℕ
  /-- How many loops there are. -/
  nC : ℕ
  /-- The parametrised edges; only their values on `[0, 1]` matter. -/
  edge : Fin nE → ℝ → M
  /-- The parametrised loops. -/
  loop : Fin nC → ℝ → M
  /-- Every edge is smooth on the closed interval. -/
  contMDiffOn_edge : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (edge k) (Icc 0 1)
  /-- The velocity of an edge vanishes nowhere on the closed interval. -/
  mfderivWithin_edge_ne_zero : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1,
    mfderivWithin 𝓘(ℝ, ℝ) I (edge k) (Icc 0 1) s ≠ 0
  /-- Every loop is smooth. -/
  contMDiff_loop : ∀ k, ContMDiff 𝓘(ℝ, ℝ) I ∞ (loop k)
  /-- The velocity of a loop vanishes nowhere. -/
  mfderiv_loop_ne_zero : ∀ k s, mfderiv 𝓘(ℝ, ℝ) I (loop k) s ≠ 0
  /-- Every loop has period one. -/
  periodic_loop : ∀ k, Function.Periodic (loop k) 1
  /-- Both ends of an edge are vertices. -/
  edge_end_mem : ∀ k (ε : Bool), edge k (if ε then 1 else 0) ∈ V
  /-- Apart from the ends of edges, pieces avoid the vertices and the boundary. -/
  cell_notMem : ∀ a (t : ℝ), t ∈ cellInterior a → Sum.elim edge loop a t ∉ V ∪ I.boundary M
  /-- Apart from the ends of edges, no point is passed twice, by one piece or by two. -/
  cell_inj : ∀ a b (t u : ℝ), t ∈ cellInterior a → u ∈ cellInterior b →
    Sum.elim edge loop a t = Sum.elim edge loop b u → a = b ∧ t = u
  /-- Vertices of valency two are excluded. -/
  valence_ne_two : ∀ x ∈ V, Nat.card (EndsAt edge x) ≠ 2
  /-- A vertex on the boundary has valency one. -/
  valence_ext : ∀ x ∈ V, x ∈ I.boundary M → Nat.card (EndsAt edge x) = 1

namespace ManifoldGraph

variable {I M}

/-- The parametrised curve belonging to a piece, whether that is an edge or a loop. -/
def path (G : ManifoldGraph I M) : Fin G.nE ⊕ Fin G.nC → ℝ → M :=
  Sum.elim G.edge G.loop

/-- The range of the parameter for each piece of the graph, namely `[0, 1]` for edges and `ℝ` for
loops.

See more: sikora-westbury-confluence p.8 -/
def dom (G : ManifoldGraph I M) : Fin G.nE ⊕ Fin G.nC → Set ℝ :=
  cellDomain

/-- The graph as a subset of `M`, that is, the union of the vertex set with all edges and loops.

See more: sikora-westbury-confluence p.8 -/
def support (G : ManifoldGraph I M) : Set M :=
  G.V ∪ ⋃ a, G.path a '' G.dom a

/-- The vertices lying on the boundary of `M`, called external.

See more: sikora-westbury-confluence p.8 -/
def extVertices (G : ManifoldGraph I M) : Set M :=
  G.V ∩ I.boundary M

/-- The number of edge ends at a point, its valency. An edge that both starts and finishes there
contributes two.

See more: sikora-westbury-confluence p.8
Convention: the valency is read at vertices; at a point that is no vertex its value is `0`. -/
noncomputable def valence (G : ManifoldGraph I M) (y : M) : ℕ :=
  Nat.card (EndsAt G.edge y)

/-- Under `g`, the piece `a` of `G` is mapped onto the piece `b` of `G'` by a monotone change of
parameter, which reverses the direction exactly when `flip` is `true`. -/
abbrev CarriesOnto {X : Type*} [TopologicalSpace X] {B : Type*} [TopologicalSpace B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {J : ModelWithCorners ℝ F B}
    [ChartedSpace B X] (G : ManifoldGraph I M) (G' : ManifoldGraph J X) (g : M → X)
    (a : Fin G.nE ⊕ Fin G.nC) (b : Fin G'.nE ⊕ Fin G'.nC) (flip : Bool) : Prop :=
  ∃ ψ : ℝ → ℝ, Reparametrizes flip ψ (G.dom a) ∧ ψ '' G.dom a = G'.dom b ∧
    ∀ s ∈ G.dom a, g (G.path a s) = G'.path b (ψ s)

/-- An isotopy from `G` to `G'` relative to the boundary of `M`. This is a continuous path of
homeomorphisms of `M` that begins at the identity and ends at a homeomorphism matching the vertices
of `G` with those of `G'` and the edges and loops of `G` with those of `G'`. Which piece goes to
which, and whether its direction is reversed, belongs to the data.

See more: sikora-westbury-confluence p.8
Convention: an isotopy of the manifold is a continuous family of homeomorphisms, not of diffeomorphisms, so that the arcs at a vertex may turn independently of one another. -/
structure Isotopy (G G' : ManifoldGraph I M) where
  /-- The path of homeomorphisms. -/
  toFun : unitInterval → M ≃ₜ M
  /-- Joint continuity in the time and the point. -/
  continuous_uncurry : Continuous fun q : unitInterval × M ↦ toFun q.1 q.2
  /-- At time zero nothing has moved. -/
  toFun_zero : toFun 0 = .refl M
  /-- The boundary is fixed pointwise at all times. -/
  fix_boundary : ∀ s, ∀ y ∈ I.boundary M, toFun s y = y
  /-- The final homeomorphism maps the one vertex set onto the other. -/
  image_V : toFun 1 '' G.V = G'.V
  /-- The bijection between the pieces of the two graphs. -/
  σ : Fin G.nE ⊕ Fin G.nC ≃ Fin G'.nE ⊕ Fin G'.nC
  /-- The pieces marked `true` have their direction reversed. -/
  rev : Fin G.nE ⊕ Fin G.nC → Bool
  /-- The final homeomorphism maps every piece onto the one assigned to it, with the direction as
  marked. -/
  reparam : ∀ a, G.CarriesOnto G' (toFun 1) a (σ a) (rev a)

/-- Graphs are isotopic if there is an isotopy of `M`, relative to the boundary, from the first to
the second. -/
def Isotopic (G G' : ManifoldGraph I M) : Prop :=
  Nonempty (G.Isotopy G')

variable (I M) in
/-- The isotopy classes of graphs in `M`, for isotopies relative to the boundary.

See more: sikora-westbury-confluence p.8 -/
def IsotopyClass : Type _ :=
  Quot (Isotopic (I := I) (M := M))

variable {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
  {J : ModelWithCorners ℝ E B} {J' : ModelWithCorners ℝ E B'}
  {N N' : Type*} [TopologicalSpace N] [ChartedSpace B N] [TopologicalSpace N'] [ChartedSpace B' N']

/-- An embedding of graphs. It is given by a smooth embedding between the ambient manifolds, which
have the same dimension, that maps `G` into `G'` and whose restriction to `G` without its
external vertices is an open map to `G'`. Smooth embeddings are Mathlib's. Between manifolds of
dimension one these carry end points to end points. The sources' graphs lie on surfaces.

See more: standard textbooks
See more: sikora-westbury-confluence p.8
Convention: an embedding is given on representatives; passing to isotopy classes of graphs is `ManifoldGraph.Embeds`, and identifying isotopic embeddings is `ManifoldGraph.Embedding.Isotopic`. -/
structure Embedding (G : ManifoldGraph J N) (G' : ManifoldGraph J' N') where
  /-- The underlying map between the ambient manifolds. -/
  toFun : N → N'
  /-- The underlying map embeds smoothly. -/
  isSmoothEmbedding : Manifold.IsSmoothEmbedding J J' ∞ toFun
  /-- Points of `G` are sent to points of `G'`. -/
  mapsTo : MapsTo toFun G.support G'.support
  /-- Once external vertices are discarded, the induced map into `G'` is open. -/
  isOpenMap :
    IsOpenMap ((mapsTo.mono_left sdiff_subset).restrict toFun (G.support \ G.extVertices) _)

/-- Embeddability of isotopy classes: there are graphs isotopic to `G` and to `G'` such that the
first embeds in the second. -/
def Embeds (G : ManifoldGraph J N) (G' : ManifoldGraph J' N') : Prop :=
  ∃ K K', G.Isotopic K ∧ G'.Isotopic K' ∧ Nonempty (K.Embedding K')

/-- Isotopy of embeddings. It asks for a smooth family of maps `N → N'` from `e` to `e'`, along
with a continuous family `θ` of homeomorphisms of `N'` that starts at the identity and moves `G'`.
At every time the current map has to be an embedding of `G` into the current position of `G'`, and
at the last time `G'` has to be back in its original place. -/
def Embedding.Isotopic {G : ManifoldGraph J N} {G' : ManifoldGraph J' N'}
    (e e' : G.Embedding G') : Prop :=
  ∃ (Φ : ℝ × N → N') (θ : unitInterval → N' ≃ₜ N'),
    ContMDiffOn (𝓘(ℝ, ℝ).prod J) J' ∞ Φ (Icc 0 1 ×ˢ univ) ∧
    (∀ y, Φ (0, y) = e.toFun y) ∧ (∀ y, Φ (1, y) = e'.toFun y) ∧
    Continuous (fun q : unitInterval × N' ↦ θ q.1 q.2) ∧ θ 0 = Homeomorph.refl N' ∧
    (∃ k : G'.Isotopy G', k.toFun 1 = θ 1) ∧
    ∀ s : unitInterval, ∃ K, ∃ k : G'.Isotopy K, k.toFun 1 = θ s ∧
      ∃ d : G.Embedding K, d.toFun = fun y ↦ Φ (s, y)

end ManifoldGraph

/-- An orientation of a manifold. Every tangent space, identified with the model vector space, gets
an orientation, and these must not jump when seen in a chart: if `y` is close enough to `x`, then
the chart at `x` has a derivative at `y` that turns each positive basis at `y` into a family with
positive determinant relative to each positive basis at `x`.

See more: standard textbooks
Convention: stated for every charted space and meant for `C¹` manifolds, where it agrees with locally constant orientations of the tangent bundle; in dimension zero it is any choice of sign at each point. -/
structure ManifoldOrientation
    [FiniteDimensional ℝ E] where
  /-- The chosen orientation of each tangent space. -/
  toFun (z : M) : Orientation ℝ E (Fin (Module.finrank ℝ E))
  /-- Seen in the chart at a point, the orientation does not change near that point. -/
  eventually_det_pos : ∀ x, ∀ᶠ y in 𝓝 x, ∀ u w : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
    u.orientation = toFun x → w.orientation = toFun y →
      0 < u.det fun k ↦ mfderiv I 𝓘(ℝ, E) (extChartAt I x) y (w k)

namespace ManifoldGraph

variable {I M}
variable [FiniteDimensional ℝ E]
variable {H₁ H₂ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
  {I₁ : ModelWithCorners ℝ E H₁} {I₂ : ModelWithCorners ℝ E H₂}
  {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [TopologicalSpace M₂]
  [ChartedSpace H₂ M₂]

/-- The embedding `j` respects the orientations `o` and `o'`: each of its derivatives is a linear
isomorphism under which the orientation at the point becomes the one at its image. -/
def Embedding.IsOrientationPreserving {G : ManifoldGraph I₁ M₁} {G' : ManifoldGraph I₂ M₂}
    (j : G.Embedding G') (o : ManifoldOrientation I₁ M₁) (o' : ManifoldOrientation I₂ M₂) : Prop :=
  ∀ y, ∃ L : E ≃ₗ[ℝ] E, (∀ w, L w = mfderiv I₁ I₂ j.toFun y w) ∧
    Orientation.map (Fin (Module.finrank ℝ E)) L (o.toFun y) = o'.toFun (j.toFun y)

/-- The theory of graphs in manifolds comes in two versions, with and without orientations; this
type names them.

See more: sikora-westbury-confluence p.9
See more: sikora-westbury-confluence p.8
See more: sikora-westbury-confluence p.9 -/
inductive OrientationFlavor
  /-- Every manifold carries an orientation, which embeddings must respect. -/
  | oriented
  /-- Manifolds carry no orientation and embeddings are unrestricted. -/
  | unoriented
  deriving DecidableEq

variable (I) in
/-- The extra structure on a manifold that a setting asks for. In the oriented setting this is an
orientation of the manifold; in the unoriented setting there is none.

See more: sikora-westbury-confluence p.9
See more: sikora-westbury-confluence p.8 -/
def OrientationFlavor.Data (X : Type*) [TopologicalSpace X]
    [ChartedSpace H X] : OrientationFlavor → Type _
  | .oriented => ManifoldOrientation I X
  | _ => PUnit

/-- The embeddings that count in a given setting: every embedding when orientations play no part,
and only those preserving the orientations when the manifolds are oriented.

See more: sikora-westbury-confluence p.9
See more: sikora-westbury-confluence p.8 -/
def Embedding.IsAdmissible
    {G : ManifoldGraph I₁ M₁} {G' : ManifoldGraph I₂ M₂} :
    (setting : OrientationFlavor) → setting.Data I₁ M₁ → setting.Data I₂ M₂ →
      G.Embedding G' → Prop
  | .oriented, o, o', j => j.IsOrientationPreserving o o'
  | _, _, _, _ => True

end ManifoldGraph

/-- A graph in `M` with labels from `L`, a set with involution `ι`. Every edge and every loop is
labelled once for each direction in which it can be run through, and `ι` interchanges the two
labels.

See more: sikora-westbury-confluence p.8
See more: sikora-westbury-confluence p.8
Convention: the direction `true` of an edge or loop is that of increasing parameter and `false` the opposite one. -/
structure LabeledManifoldGraph (L : Type*) (ι : L → L)
    extends ManifoldGraph I M where
  /-- The label that an edge or loop has when run through in the given direction. -/
  label : Fin nE ⊕ Fin nC → Bool → L
  /-- Applying `ι` twice changes nothing. -/
  involutive : Function.Involutive ι
  /-- The label of the opposite direction is obtained by `ι`. -/
  label_not : ∀ piece dir, label piece (!dir) = ι (label piece dir)

/-- A partially oriented graph, that is, a graph whose labels are the signs `-1`, `0` and `1`, the
involution being the change of sign. -/
abbrev PartiallyOrientedManifoldGraph :=
  LabeledManifoldGraph I M _ (Neg.neg : SignType → SignType)

variable {I M}

/-- The parametrisation of the piece `a` that runs in the direction `dir`. For `true` it is the
given one; for `false` the parameter `t` is replaced by `1 - t`. -/
def ManifoldGraph.traversal (G : ManifoldGraph I M)
    (a : Fin G.nE ⊕ Fin G.nC) (dir : Bool) : ℝ → M :=
  fun t ↦ G.path a (if dir then t else 1 - t)

/-- How a partially oriented graph orients one of its pieces. A piece labelled `0` is left
unoriented; any other piece is run through in that direction which carries the label `1`.

See more: sikora-westbury-confluence p.8
Convention: an orientation of a piece is given by a parametrised traversal of it, on the same parameters as the piece. -/
def PartiallyOrientedManifoldGraph.orientation
    (G : PartiallyOrientedManifoldGraph I M) (a : Fin G.nE ⊕ Fin G.nC) :
    Option (ℝ → M) :=
  match G.label a true with
  | .zero => none
  | .pos => some (G.traversal a true)
  | .neg => some (G.traversal a false)

namespace LabeledManifoldGraph

variable {L : Type*} {ι : L → L}

/-- Isotopy of labelled graphs: some isotopy of `M`, fixed on the boundary, joins the underlying
graphs, and each direction of a piece has the same label as the direction in which it arrives.

See more: sikora-westbury-confluence p.8 -/
def Isotopic (G G' : LabeledManifoldGraph I M L ι) : Prop :=
  ∃ k : G.Isotopy G'.toManifoldGraph,
    ∀ piece dir, G'.label (k.σ piece) (dir ^^ k.rev piece) = G.label piece dir

variable {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
  {J : ModelWithCorners ℝ E B} {J' : ModelWithCorners ℝ E B'}
  {N N' : Type*} [TopologicalSpace N] [ChartedSpace B N] [TopologicalSpace N'] [ChartedSpace B' N']
  {L₁ L₂ : Type*} {ι₁ : L₁ → L₁} {ι₂ : L₂ → L₂}

/-- An embedding of one labelled graph into another. It consists of an embedding of the underlying
graphs together with an injective map of labels; every piece lands within a single piece of the
target, and the label of each of its directions is mapped to the label of the direction which that
one induces there.

See more: standard textbooks
See more: sikora-westbury-confluence p.8 -/
structure Embedding
    (G : LabeledManifoldGraph J N L₁ ι₁) (G' : LabeledManifoldGraph J' N' L₂ ι₂)
    extends G.toManifoldGraph.Embedding G'.toManifoldGraph where
  /-- How labels are mapped, injectively. -/
  labelMap : L₁ ↪ L₂
  /-- A piece lands within one piece of the target, and its labels go along with its directions. -/
  map_cell : ∀ p, ∃ q turned, ∃ u : ℝ → ℝ,
    ManifoldGraph.Reparametrizes turned u (G.dom p) ∧
    MapsTo u (G.dom p) (G'.dom q) ∧
    (∀ s ∈ G.dom p, toFun (G.path p s) = G'.path q (u s)) ∧
    ∀ dir, G'.label q (dir ^^ turned) = labelMap (G.label p dir)

/-- Embedding of isotopy classes of labelled graphs: `G` and `G'` are isotopic to labelled graphs
of which the first embeds in the second. -/
def Embeds
    (G : LabeledManifoldGraph J N L₁ ι₁) (G' : LabeledManifoldGraph J' N' L₂ ι₂) : Prop :=
  ∃ K K', G.Isotopic K ∧ G'.Isotopic K' ∧ Nonempty (K.Embedding K')

variable (I M ι) in
/-- A labelled graph whose boundary is prescribed by `(P, f)`. The set of its external vertices is
`P`, and the edge that ends at a point of `P`, when directed outwards, is labelled by the value of
`f` at that point.

See more: standard textbooks -/
structure WithBoundary (P : Set M) (f : M → L)
    extends LabeledManifoldGraph I M L ι where
  /-- `P` is the set of external vertices. -/
  ext_eq : V ∩ I.boundary M = P
  /-- An edge directed towards its end in `P` has the label that `f` prescribes there. -/
  label_outward : ∀ k side, edge k (if side then 1 else 0) ∈ P →
    label (.inl k) side = f (edge k (if side then 1 else 0))

variable (I M ι) in
/-- Linear graphs over `S` with prescribed boundary: the finite formal sums, with coefficients in
`S`, of isotopy classes of labelled graphs in `M` that have `P` as external vertices and `f` as
outward labels. The isotopies are fixed on the boundary of `M`.

See more: standard textbooks
See more: sikora-westbury-confluence p.9
Convention: each term of a combination is taken up to isotopy on its own, so that the combinations form the free module on isotopy classes. -/
abbrev LinearManifoldGraph (S : Type*) [Zero S]
    (P : Set M) (f : M → L) : Type _ :=
  Quot (fun G G' : WithBoundary I M ι P f ↦ G.Isotopic G'.toLabeledManifoldGraph) →₀ S

end LabeledManifoldGraph

namespace ManifoldGraph

variable (G : ManifoldGraph I M)

/-- The faces of a graph are the connected components of what remains of `M` when the graph is
taken out. -/
def IsFace (F : Set M) : Prop :=
  ∃ p ∉ G.support, connectedComponentIn G.supportᶜ p = F

/-- A face is internal if it contains no boundary point of the manifold. -/
def IsInternalFace (F : Set M) : Prop :=
  G.IsFace F ∧ Disjoint F (I.boundary M)

/-- Simplicity of a graph in a surface: the graph is connected, and each of its faces is either a
disc, some of whose rim may belong to the boundary of the surface, or an annulus with one rim on
that boundary and the other on the graph. -/
def IsSimple : Prop :=
  IsConnected G.support ∧ ∀ D, G.IsFace D →
    (∃ S ⊆ sphere (0 : ℂ) 1, ∃ h : D ≃ₜ ↥(ball (0 : ℂ) 1 ∪ S),
      ∀ x, (h x : ℂ) ∈ S ↔ (x : M) ∈ I.boundary M) ∨
    ∃ f : Circle × Icc (0 : ℝ) 1 → M,
      Continuous f ∧
      (∃ h : Circle × Ico (0 : ℝ) 1 ≃ₜ D,
        ∀ q, (h q : M) = f (q.1, ⟨q.2, Ico_subset_Icc_self q.2.2⟩)) ∧
      (∀ w (t : Icc (0 : ℝ) 1), (t : ℝ) < 1 → (f (w, t) ∈ I.boundary M ↔ (t : ℝ) = 0)) ∧
      ∀ w, f (w, ⟨1, right_mem_Icc.2 zero_le_one⟩) ∈ G.support

/-- The map `f`, continuous on the closed unit disc, identifies the open unit disc with `F`: there
it is injective and open, and its image is `F`. -/
abbrev IsDiscParametrization (f : ℂ → M) (F : Set M) : Prop :=
  ContinuousOn f (closedBall 0 1) ∧
    InjOn f (ball 0 1) ∧
    f '' ball 0 1 = F ∧
    ∀ W ⊆ ball 0 1, IsOpen W → IsOpen (f '' W)

/-- `F` is an `n`-gon whose sides are, in order, the edges `sides`. This means that `F` is an
internal face and a disc, and that going once round its rim one runs along these edges one after
another, each of them in either direction. -/
def IsNGonAlong (F : Set M) {n : ℕ} (sides : Fin n → Fin G.nE) : Prop :=
  G.IsInternalFace F ∧ ∃ f : ℂ → M,
    IsDiscParametrization f F ∧
    f '' sphere 0 1 ⊆ ⋃ i, G.edge (sides i) '' Icc 0 1 ∧
    ∀ i : Fin n, ∃ back : Bool, ∀ t ∈ Icc (0 : ℝ) 1,
      f (Circle.exp (2 * π * (((i : ℕ) + t) / n)) : ℂ) =
        G.edge (sides i) (if back then 1 - t else t)

/-- An `n`-gon: an internal disc face around which `n` edges follow one another, whichever edges
these are. -/
def IsNGon (F : Set M) (n : ℕ) : Prop :=
  ∃ sides, G.IsNGonAlong F (n := n) sides

/-- A true `n`-gon is one with no edge repeated among its `n` sides. -/
def IsTrueNGon (F : Set M) (n : ℕ) : Prop :=
  ∃ sides, G.IsNGonAlong F (n := n) sides ∧ Function.Injective sides

/-- A fake `n`-gon is one that has the same edge as a side more than once. -/
def IsFakeNGon (F : Set M) (n : ℕ) : Prop :=
  ∃ sides, G.IsNGonAlong F (n := n) sides ∧ ¬ Function.Injective sides

/-- A `0`-gon: the face `F` is a disc, and its rim runs once along the loop `l`, in one direction
or the other. -/
def IsZeroGon (l : Fin G.nC) (F : Set M) : Prop :=
  G.IsFace F ∧ ∃ f : ℂ → M,
    IsDiscParametrization f F ∧
    ∃ back : Bool, ∀ t : ℝ,
      f (Circle.exp (2 * π * t) : ℂ) = G.loop l (if back then -t else t)

end ManifoldGraph
