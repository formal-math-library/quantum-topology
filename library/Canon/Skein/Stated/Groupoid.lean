import Canon.Lemmas.ComplementaryLemmas.FatGraph.Generation
import Canon.Skein.Stated.Diagram
import Canon.Skein.Stated.Splitting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.CategoryTheory.Groupoid.Subgroupoid
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Permutation


noncomputable section

open Set unitInterval CategoryTheory
open scoped Manifold Kronecker

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

namespace ArcMarkedSurface

variable (S : ArcMarkedSurface 𝓝 F)

/-- The midpoint `v_a = ϕ_a(1/2)` of the boundary arc `a` of a marked surface. -/
def basepoint (a : S.Edge) : F := S.edge a ½

/-- The fundamental groupoid `Π₁(Σ, V)` of a marked surface based at the set `V` of the midpoints
of its boundary arcs: the full subcategory of the fundamental groupoid of the surface on the
points `v_a`. Its objects are the arcs `a`, each standing for its midpoint `v_a` (distinct arcs
have distinct midpoints), and a morphism `a ⟶ b` is a homotopy class, relative to the endpoints,
of paths from `v_a` to `v_b`.
See more: karuo-korinman-semi-weight p.16 -/
abbrev FundamentalGroupoid : Type :=
  InducedCategory (_root_.FundamentalGroupoid F) fun a : S.Edge => ⟨S.basepoint a⟩

variable {S} in
/-- The morphism `a ⟶ b` of `Π₁(Σ, V)` defined by a path from the midpoint `v_a` to the midpoint
`v_b`: its homotopy class relative to the endpoints. The source of the morphism is the arc at
which the path starts, and its target the arc at which it ends; composition is concatenation of
paths, in the order in which they are travelled, and the identity at `a` is the class of the
constant path at `v_a`.
See more: karuo-korinman-semi-weight p.16 -/
def pathClass {a b : S.FundamentalGroupoid} (p : Path (S.basepoint a) (S.basepoint b)) : a ⟶ b :=
  InducedCategory.homMk (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p))

/-- A set of generators of the groupoid `Π₁(Σ, V)` of a marked surface: finitely many paths `β_i`
between midpoints of boundary arcs, such that every morphism of `Π₁(Σ, V)` is a product
`β_{i₁}^{ε₁} ⋯ β_{i_k}^{ε_k}` with signs `ε_l = ±1`. -/
structure GroupoidGenerators where
  /-- The index set of the paths. -/
  ι : Type
  [fintype : Fintype ι]
  /-- The arc at whose midpoint a path starts. -/
  src : ι → S.Edge
  /-- The arc at whose midpoint a path ends. -/
  tgt : ι → S.Edge
  /-- The paths `β_i`. -/
  path : ∀ i, Path (S.basepoint (src i)) (S.basepoint (tgt i))
  /-- The only subgroupoid that contains all identities and all paths `β_i` is the whole groupoid.
  -/
  eq_top : ∀ P : Subgroupoid S.FundamentalGroupoid, P.IsWide →
    (∀ i, pathClass (path i) ∈ P.arrows _ _) → P = ⊤

attribute [instance] GroupoidGenerators.fintype

variable {S}

/-- The vertices of the quiver whose arrows are the generators: the boundary arcs. -/
def GroupoidGenerators.Vertex (_G : S.GroupoidGenerators) : Type := S.Edge

/-- An arrow from `a` to `b` is a generator that runs from `v_a` to `v_b`. -/
instance (G : S.GroupoidGenerators) : Quiver G.Vertex :=
  ⟨fun a b => {i : G.ι // G.src i = a ∧ G.tgt i = b}⟩

/-- The classes of the generators in `Π₁(Σ, V)`. -/
def GroupoidGenerators.prefunctor (G : S.GroupoidGenerators) :
    G.Vertex ⥤q S.FundamentalGroupoid where
  obj a := a
  map {_ _} g := eqToHom g.2.1.symm ≫ pathClass (G.path g.1) ≫ eqToHom g.2.2

/-- Every morphism of `Π₁(Σ, V)` is the value of a word in the generators and their inverses. This
is the law of a set of generators, stated with the free groupoid. -/
def GroupoidGenerators.IsGenerating (G : S.GroupoidGenerators) : Prop :=
  (Quiver.FreeGroupoid.lift G.prefunctor).Full

/-- The morphism of the free groupoid on the generators that is given by a word in the generators
and their inverses. -/
def GroupoidGenerators.wordHom (G : S.GroupoidGenerators) {a b : G.Vertex}
    (w : @Quiver.Path (Quiver.Symmetrify G.Vertex) _ a b) :
    (⟨a⟩ : Quiver.FreeGroupoid G.Vertex) ⟶ ⟨b⟩ :=
  Quot.mk _ w

/-- The relations `R_k = 1` in the free groupoid on the generators, for closed words `R_k`. -/
inductive GroupoidGenerators.relationRel (G : S.GroupoidGenerators) {κ : Type} (base : κ → G.Vertex)
    (word : ∀ k, @Quiver.Path (Quiver.Symmetrify G.Vertex) _ (base k) (base k)) :
    HomRel (Quiver.FreeGroupoid G.Vertex)
  | rel (k : κ) : relationRel G base word (G.wordHom (word k)) (𝟙 _)

/-- The generators and the finitely many closed words `R_k` are a presentation of `Π₁(Σ, V)`: two
words have the same value in `Π₁(Σ, V)` exactly when they agree modulo the relations `R_k = 1`. -/
def GroupoidGenerators.IsPresentation (G : S.GroupoidGenerators) {κ : Type} (base : κ → G.Vertex)
    (word : ∀ k, @Quiver.Path (Quiver.Symmetrify G.Vertex) _ (base k) (base k)) : Prop :=
  Finite κ ∧ G.IsGenerating ∧ ∀ ⦃X Y : Quiver.FreeGroupoid G.Vertex⦄ (f g : X ⟶ Y),
    (Quiver.FreeGroupoid.lift G.prefunctor).map f = (Quiver.FreeGroupoid.lift G.prefunctor).map g ↔
      (Quotient.functor (G.relationRel base word)).map f =
        (Quotient.functor (G.relationRel base word)).map g

/-- The five types of an oriented arc of a marked surface that is lifted to a tangle: `a` for an
arc between two boundary edges, and `b`, `c`, `d`, `e` for an arc with both ends on one edge,
according to the order of its ends along the edge and to their heights
(`ArcMarkedSurface.Tangle.IsOfLiftType`). -/
inductive ArcLiftType | a | b | c | d | e
  deriving DecidableEq

/-- The oriented arc `α` has both ends on one boundary edge. If `first` holds its start comes before
its end along the edge, otherwise after it; if `higher` holds its start lies above its end,
otherwise below it. -/
def Tangle.IsLoopLift [FiniteDimensional ℝ E]
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)) (α : S.Tangle)
    (first higher : Bool) : Prop :=
  ∃ b, α.IsArc b b ∧ ∀ k, cond first (S.EdgeLT o b (α.arc k (½, 0, ½)).1 (α.arc k (½, 1, ½)).1)
      (S.EdgeLT o b (α.arc k (½, 1, ½)).1 (α.arc k (½, 0, ½)).1) ∧
    cond higher (((α.arc k (½, 1, ½)).2 : ℝ) < (α.arc k (½, 0, ½)).2)
      (((α.arc k (½, 0, ½)).2 : ℝ) < (α.arc k (½, 1, ½)).2)

/-- The oriented arc `α` is of the type `t`. An arc between two different edges has type `a`. For
an arc with both ends on one edge let `v` be its start and `w` its end:

* type `b`: `w` comes before `v` along the edge, and `v` is the lower end;
* type `c`: `v` comes before `w`, and `v` is the higher end;
* type `d`: `v` comes before `w`, and `v` is the lower end;
* type `e`: `w` comes before `v`, and `v` is the higher end.

The order along the edge is `ArcMarkedSurface.EdgeLT`. The source draws the five types and describes
only the type `d` in words; that description is the one used here. An arc of type `b` or `d` is an
arc of type `c` or `e`, respectively, with the opposite orientation. -/
def Tangle.IsOfLiftType [FiniteDimensional ℝ E]
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)) (α : S.Tangle) :
    ArcLiftType → Prop
  | .a => ∃ b b', b ≠ b' ∧ α.IsArc b b'
  | .b => α.IsLoopLift o false false
  | .c => α.IsLoopLift o true true
  | .d => α.IsLoopLift o true false
  | .e => α.IsLoopLift o false true

variable (𝓝 F) in
/-- The surface is a Hausdorff surface of genus `g` with `n` boundary components: its interior is a
closed surface of genus `g` without `n` points. -/
def HasGenusBoundary [CompactSpace F] (g n : ℕ) : Prop :=
  T2Space F ∧ Nat.card (ConnectedComponents (𝓝.boundary F)) = n ∧
    ∃ V : Finset (ClosedSurface g), V.card = n ∧ Nonempty (𝓝.interior F ≃ₜ FiniteTypeSurface g V)

end ArcMarkedSurface

/-- A finite graph with oriented edges and a total order on the half-edges at each vertex. The
half-edge `(e, false)` is the beginning of the edge `e`, and `(e, true)` its end; the order at a
vertex is that of the numbers `rank`. -/
structure OrientedCiliatedGraph where
  /-- The vertices. -/
  V : Type
  /-- The edges. -/
  E : Type
  [fintypeV : Fintype V]
  [fintypeE : Fintype E]
  /-- The vertex at which an edge begins. -/
  src : E → V
  /-- The vertex at which an edge ends. -/
  tgt : E → V
  /-- The numbers that order the half-edges at each vertex. -/
  rank : E × Bool → ℕ
  rank_injOn : ∀ v, InjOn rank {h | cond h.2 (tgt h.1) (src h.1) = v}

namespace OrientedCiliatedGraph

/-- The vertex of a half-edge. -/
def endpoint (Γ : OrientedCiliatedGraph) (h : Γ.E × Bool) : Γ.V := cond h.2 (Γ.tgt h.1) (Γ.src h.1)

/-- A marked surface is the surface `Σ(Γ)` of the graph `Γ`: a disc for every vertex and a band for
every edge, each end of a band being glued to the disc of its vertex in the order of the half-edges.
The arc of a vertex is the side `y = 0` of its disc, and the bands are glued to the side `y = 1`. -/
structure FatGraphStructure (Γ : OrientedCiliatedGraph) (S : ArcMarkedSurface 𝓝 F) where
  /-- The boundary arc of a vertex. -/
  vertexEdge : Γ.V ≃ S.Edge
  /-- The disc of a vertex. -/
  rect : Γ.V → C(I × I, F)
  /-- The band of an edge. Its ends are the sides `x = 0` and `x = 1`. -/
  band : Γ.E → C(I × I, F)
  /-- The part of the side `y = 1` of a disc to which the end of a band is glued. -/
  attach : Γ.E × Bool → C(I, I)
  isEmbedding : (∀ v, Topology.IsEmbedding (rect v)) ∧ ∀ e, Topology.IsEmbedding (band e)
  cover : (⋃ v, range (rect v)) ∪ (⋃ e, range (band e)) = univ
  edge_eq : ∀ v t, S.edge (vertexEdge v) t = rect v (t, 0)
  disjoint : (∀ v w, v ≠ w → Disjoint (range (rect v)) (range (rect w))) ∧
    ∀ e e', e ≠ e' → Disjoint (range (band e)) (range (band e'))
  mem_rect : ∀ e v p, band e p ∈ range (rect v) ↔ ∃ b, p.1 = cond b 1 0 ∧ Γ.endpoint (e, b) = v
  band_end : ∀ e b u, band e (cond b 1 0, u) = rect (Γ.endpoint (e, b)) (attach (e, b) u, 1)
  attach_mono : ∀ e, StrictMono (attach (e, false)) ∧ StrictAnti (attach (e, true))
  attach_lt : ∀ h h', Γ.endpoint h = Γ.endpoint h' → Γ.rank h < Γ.rank h' →
    ∀ u u', attach h u < attach h' u'

variable {Γ : OrientedCiliatedGraph} {S : ArcMarkedSurface 𝓝 F}

/-- The path of an edge: from the midpoint of the arc of its first vertex through the disc to the
band, along the middle line of the band, and through the other disc to the midpoint of the arc
there. -/
def FatGraphStructure.edgePath (X : FatGraphStructure Γ S) (e : Γ.E) :
    Path (S.basepoint (X.vertexEdge (Γ.src e))) (S.basepoint (X.vertexEdge (Γ.tgt e))) :=
  haveI : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩)
  have hD := fun v => isPathConnected_range (X.rect v).continuous
  ((((hD _).joinedIn _ ⟨(_, 0), (X.edge_eq _ _).symm⟩ _
      ⟨_, (X.band_end e false ½).symm⟩).somePath.trans
    ⟨⟨fun s => X.band e (s, ½), by fun_prop⟩, rfl, rfl⟩).trans
    ((hD _).joinedIn _ ⟨_, (X.band_end e true ½).symm⟩ _ ⟨(_, 0), (X.edge_eq _ _).symm⟩).somePath)

open ComplementaryLemmas.FatGraphPaths in
/-- Every path between midpoints of arcs is homotopic to a product of the paths that run through the
bands and of their inverses. -/
theorem FatGraphStructure.eq_top (X : FatGraphStructure Γ S)
    (P : Subgroupoid S.FundamentalGroupoid) (hP : P.IsWide)
    (h : ∀ e, ArcMarkedSurface.pathClass (X.edgePath e) ∈ P.arrows _ _) : P = ⊤ := by
  have := S.t2Space
  have := Γ.fintypeV
  have := Γ.fintypeE
  have hX : IsFatGraph X.rect X.band Γ.endpoint :=
    { disc_injective v := (X.isEmbedding.1 v).injective
      band_injective e := (X.isEmbedding.2 e).injective
      cover := X.cover
      disc_disjoint := X.disjoint.1
      band_disjoint := X.disjoint.2
      mem_disc := X.mem_rect }
  have hI : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩)
  have hD := fun v => isPathConnected_range (X.rect v).continuous
  have hb : ∀ v, S.basepoint (X.vertexEdge v) ∈ range (X.rect v) := fun v =>
    ⟨(_, 0), (X.edge_eq v _).symm⟩
  let o : Γ.V → S.FundamentalGroupoid := X.vertexEdge
  let b : Γ.V → F := fun v => S.basepoint (X.vertexEdge v)
  let k : ∀ v w, (FundamentalGroupoid.mk (b v) ⟶ FundamentalGroupoid.mk (b w)) → (o v ⟶ o w) :=
    fun _ _ g => InducedCategory.homMk g
  have key : ∀ v w g, k v w g ∈ P.arrows (o v) (o w) := by
    refine forall_path (m := ½) hX (fun v => hP.id_mem _) (fun _ _ _ _ _ hf hg => P.mul hf hg)
      (fun v w g hg => ?_) (fun e => ?_) hb
    · rw [← Groupoid.inv_eq_inv]
      exact P.inv hg
    · have j₁ : JoinedIn (range (X.rect (Γ.src e))) (b (Γ.src e)) (X.band e (0, ½)) :=
        (hD _).joinedIn _ (hb _) _ (hX.band_end_mem e false ½)
      have j₂ : JoinedIn (range (X.rect (Γ.tgt e))) (X.band e (1, ½)) (b (Γ.tgt e)) :=
        (hD _).joinedIn _ (hX.band_end_mem e true ½) _ (hb _)
      refine ⟨j₁.somePath, j₂.somePath, range_subset_iff.2 j₁.somePath_mem,
        range_subset_iff.2 j₂.somePath_mem, ?_⟩
      rw [← Category.assoc]
      exact h e
  refine eq_top_iff.2 ((Subgroupoid.le_iff _ _).2 fun {c d} f _ => ?_)
  obtain ⟨v, rfl⟩ := X.vertexEdge.surjective c
  obtain ⟨w, rfl⟩ := X.vertexEdge.surjective d
  exact key v w f.hom

/-- The paths of the edges are a set of generators of `Π₁(Σ(Γ), V)`. -/
def FatGraphStructure.generators (X : FatGraphStructure Γ S) : S.GroupoidGenerators :=
  haveI := Γ.fintypeE
  ⟨Γ.E, fun e => X.vertexEdge (Γ.src e), fun e => X.vertexEdge (Γ.tgt e), X.edgePath,
    X.eq_top⟩

/-- The daisy graph: one vertex with `g` pairs of loops whose half-edges alternate, and `n` more
loops whose half-edges are neighbours. -/
def daisy (g n : ℕ) : OrientedCiliatedGraph where
  V := Unit
  E := Fin (2 * g + n)
  src _ := ()
  tgt _ := ()
  rank h :=
    if (h.1 : ℕ) < 2 * g then 4 * (h.1 / 2) + 2 * h.2.toNat + h.1 % 2 else 2 * h.1 + h.2.toNat
  rank_injOn _ := by
    rintro ⟨e, b⟩ - ⟨e', b'⟩ - h
    cases b <;> cases b' <;> simp only [Bool.toNat_false, Bool.toNat_true] at h <;>
      simp only [Prod.mk.injEq, Fin.ext_iff, reduceCtorEq, and_false, and_true] <;>
      split_ifs at h <;> omega

end OrientedCiliatedGraph

abbrev Matrix.flipMatrix (R : Type*) [Zero R] [One R] : Matrix (ℤˣ × ℤˣ) (ℤˣ × ℤˣ) R :=
  Equiv.Perm.permMatrix R (Equiv.prodComm ℤˣ ℤˣ)

namespace Kauffman

variable {S : ArcMarkedSurface 𝓝 F} [FiniteDimensional ℝ E]
    [IsManifold 𝓝 ((⊤ : ℕ∞) : WithTop ℕ∞) F]
    [SecondCountableTopology F] [Fact (Module.finrank ℝ E = 2)]
    (o : ManifoldOrientation (𝓝.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)) (R : Type*)
  [CommRing R] (ω : Rˣ) {B : Type*} [Ring B] [Algebra R B]

def arcMatrix (α : S.Tangle) : Matrix ℤˣ ℤˣ (StatedSkeinAlgebra S o R ω) :=
  Matrix.of fun i j => StatedSkeinAlgebra.arcClass S o R ω α i j

/-- The matrix `N(α)` in which the exchange relations of the arc `α` are written, for an arc of the
type `t` with the matrix `M = M(α)` of its stated arcs (`Kauffman.arcMatrix`). It is `M` for an arc
between two edges. For an arc with both ends on one edge it is the product of `M` with the matrix
`C` of the cap relation (`Kauffman.cMatrix`), with its transpose, or with the inverse of one of
them, so chosen that `N(α) = 1` when the arc can be pushed into the edge.

The source (Notations 2.30) lists the same five formulas, with those for `b` and `c` exchanged, and
those for `d` and `e`. With the types as they are defined here
(`ArcMarkedSurface.Tangle.IsOfLiftType`) the formulas as listed there would not give `1` for an arc
that can be pushed into the edge, and the exchange relations would fail for it. -/
def arcMatrixN (t : ArcMarkedSurface.ArcLiftType) (M : Matrix ℤˣ ℤˣ B) : Matrix ℤˣ ℤˣ B :=
  match t with
  | .a => M
  | .b => M * (cMatrix R ω).transpose.map (algebraMap R B)
  | .c => M * (cMatrix R ω).map (algebraMap R B)
  | .d => (cMatrix R ω)⁻¹.transpose.map (algebraMap R B) * M
  | .e => (cMatrix R ω)⁻¹.map (algebraMap R B) * M

/-- The ten relative positions of two oriented arcs `α` and `β` of a marked surface whose diagrams
have no crossings. Every position is one of these, after the orientation of one or both arcs has
been reversed or the two arcs have changed places. The ends on an edge are compared in the order
`ArcMarkedSurface.EdgeLT`, and the types are those of `ArcMarkedSurface.Tangle.IsOfLiftType`. -/
inductive ArcExchangeCase
  /-- No edge carries ends of both arcs. -/
  | i
  /-- The arcs start on different edges and end on a third one, `β` before `α`. -/
  | ii
  /-- The arcs run from one edge to another one. On the first `α` comes before `β`, and on the
  second `β` before `α`. -/
  | iii
  /-- The arcs run from one edge to another one, and `β` comes before `α` on both. -/
  | iv
  /-- The arc `α` runs from the edge of an arc `β` of type `c` to another edge, and its start comes
  before both ends of `β`. -/
  | v
  /-- As in case `v`, but the start of `α` comes after both ends of `β`. -/
  | vi
  /-- As in case `v`, but the start of `α` lies between the ends of `β`. -/
  | vii
  /-- The arcs are of type `e` on one edge, and both ends of `β` come before both ends of `α`. -/
  | viii
  /-- The arcs are of type `e` on one edge, and their ends alternate, beginning with an end of
  `β`. -/
  | ix
  /-- The arcs are of type `e` on one edge, and both ends of `β` lie between the ends of `α`. -/
  | x

/-- The arc exchange relation between the matrices `P = N(α)` and `Q = N(β)` of two arcs
(`Kauffman.arcMatrixN`), for each of their ten relative positions. It expresses the products of a
stated arc `α` over a stated arc `β` by products in the opposite order. `R` denotes the matrix
`Kauffman.rMatrix`, and `τ` the flip.

The source (the list before Theorem 2.31) prints the relations of the cases `vi` and `ix`
differently. Its case `vi` repeats the case `v`, and its case `ix` is the case `viii` multiplied by
`R⁻¹` on the left and by `R` on the right. For these two positions the relations here are the ones
that follow from the height exchange relations of the stated skein algebra. -/
def arcExchangeRelation (c : ArcExchangeCase) (P Q : Matrix ℤˣ ℤˣ B) : Prop :=
  let Rm := (rMatrix R (ω ^ 2)).map (algebraMap R B)
  let Ri := (rMatrix R (ω ^ 2))⁻¹.map (algebraMap R B)
  let τ := Matrix.flipMatrix B
  let e := (1 : Matrix ℤˣ ℤˣ B)
  match c with
  | .i => P ⊗ₖ Q = τ * (Q ⊗ₖ P) * τ
  | .ii => P ⊗ₖ Q = τ * (Q ⊗ₖ P) * Rm
  | .iii => P ⊗ₖ Q = Ri * (Q ⊗ₖ P) * Rm
  | .iv => P ⊗ₖ Q = Rm * (Q ⊗ₖ P) * Rm
  | .v => P ⊗ₖ Q = Ri * (Q ⊗ₖ e) * Rm * (P ⊗ₖ e)
  | .vi => P ⊗ₖ Q = Rm * (Q ⊗ₖ e) * Ri * (P ⊗ₖ e)
  | .vii => P ⊗ₖ Q = Rm * (Q ⊗ₖ e) * Rm * (P ⊗ₖ e)
  | .viii => (e ⊗ₖ P) * Rm * (e ⊗ₖ Q) * Ri = Rm * (e ⊗ₖ Q) * Ri * (e ⊗ₖ P)
  | .ix => Ri * (e ⊗ₖ P) * Ri * (e ⊗ₖ Q) = (e ⊗ₖ Q) * Ri * (e ⊗ₖ P) * Rm
  | .x => (e ⊗ₖ P) * Ri * (e ⊗ₖ Q) * Rm = Rm * (e ⊗ₖ Q) * Ri * (e ⊗ₖ P)

end Kauffman
