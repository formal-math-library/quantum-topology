import Canon.Topology.Knot.FiniteType.ForestScheme
import Canon.Clasper.GraphHomotopy

noncomputable section

open Set unitInterval
open scoped Manifold ContDiff

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

/-- A uni-trivalent graph on `α`: half-edges paired into edges by `pair` and into vertices by `rot`
(`h → rot h → rot² h` the cyclic order); `foot h` is the point of `α` at a univalent vertex.
`α` is any type, not only a 1-manifold; the vertices are the `rot`-orbits of the half-edges.
The 1-manifold enters only through the users typed on `P.Source` (among them `IsSTU`,
`HasFramingChord`, `IsIsotopic`, `IsGenerator`).
See more: habiro-claspers, §8.2, unnumbered, prose.
Catalogue: qt-def-uni-trivalent-graph-jacobi-diagram-chinese-character-diagram. -/
structure UniTrivalentGraph (α : Type*) where
  /-- The half-edges. -/
  HalfEdge : Type
  [fintype : Fintype HalfEdge]
  [decidableEq : DecidableEq HalfEdge]
  /-- The other half of the edge. -/
  pair : HalfEdge → HalfEdge
  pair_pair : ∀ h, pair (pair h) = h
  pair_ne : ∀ h, pair h ≠ h
  /-- The next half-edge at the same vertex, in its cyclic order. -/
  rot : HalfEdge → HalfEdge
  rot_rot_rot : ∀ h, rot (rot (rot h)) = h
  /-- The point of `α` carried by a univalent vertex on `α`. -/
  foot : HalfEdge → Option α
  rot_eq_of_foot : ∀ h a, foot h = some a → rot h = h
  foot_injective : ∀ h h' a, foot h = some a → foot h' = some a → h = h'

attribute [instance] UniTrivalentGraph.fintype UniTrivalentGraph.decidableEq

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace UniTrivalentGraph

variable {α : Type*} (D : UniTrivalentGraph α)

/-- `D` is strict: every univalent vertex is on `α` and every connected component has one.
See more: habiro-claspers, §8.2, unnumbered, prose.
Catalogue: qt-def-uni-trivalent-graph-jacobi-diagram-chinese-character-diagram. -/
def IsStrict : Prop :=
  (∀ h, D.rot h = h → D.foot h ≠ none) ∧ ∀ h, ∃ h', D.foot h' ≠ none ∧
    Relation.ReflTransGen (fun a b => b = D.pair a ∨ b = D.rot a) h h'

/-- The degree of the uni-trivalent graph `D`: half the number of its vertices, the univalent
and the trivalent ones counted together.  The vertices are counted through the half-edges: a
half-edge fixed by `rot` is a univalent vertex, and the other half-edges make up the trivalent
vertices, three at each.  The degree is defined for every uni-trivalent graph, strict or not, in
particular for a trivalent graph on the empty 1-manifold.

See more: habiro-claspers p.69
See more: ohtsuki-problems-invariants p.26
See more: habiro-claspers p.69
See more: ohtsuki-problems-invariants p.26 -/
def degree : ℕ :=
  ((Finset.univ.filter fun h => D.rot h = h).card +
    (Finset.univ.filter fun h => D.rot h ≠ h).card / 3) / 2

/-- `D` with its legs moved between slots by `τ`: the edge at `h` in `D` is at `τ h`.
Not a notion of the source: it re-glues half-edges by `τ`, keeping `rot` and `foot`; `asMove` and
`ihxMove` are its instances.
See more: habiro-claspers, §8.2, unnumbered, prose; Figure 45.
Catalogue: qt-def-antisymmetry-ihx-and-stu-relations. -/
def conjPair (τ : Equiv.Perm D.HalfEdge) : UniTrivalentGraph α :=
  { D with
    pair := fun h => τ (D.pair (τ.symm h))
    pair_pair := fun h => by
      simp only [Equiv.symm_apply_apply, D.pair_pair, Equiv.apply_symm_apply]
    pair_ne := fun h hh => D.pair_ne _ (τ.eq_symm_apply.2 hh) }

/-- AS: the cyclic order at the trivalent vertex of `h` reversed (slots `rot h`, `rot² h` swapped).
At a univalent half-edge the value is D.
See more: habiro-claspers, §8.2, unnumbered, prose; Figure 45.
Catalogue: qt-def-antisymmetry-ihx-and-stu-relations. -/
def asMove (h : D.HalfEdge) : UniTrivalentGraph α :=
  D.conjPair (Equiv.swap (D.rot h) (D.rot (D.rot h)))

/-- IHX at the edge `u — pair u`: the legs at `rot u`, `rot² u`, `rot (pair u)` move cyclically.
It is defined for every `u`. `graphRelations` uses it only where `rot u ≠ u`,
`rot (pair u) ≠ pair u` and `pair u` is neither `rot u` nor `rot² u`, and there takes the
all-plus form: `D`, `ihxMove u` and `(ihxMove u).ihxMove u` are summed, each with sign plus.
See more: habiro-claspers, §8.2, unnumbered, prose; Figure 45.
Catalogue: qt-def-antisymmetry-ihx-and-stu-relations. -/
def ihxMove (u : D.HalfEdge) : UniTrivalentGraph α :=
  D.conjPair (Equiv.swap (D.rot u) (D.rot (D.rot u)) *
    Equiv.swap (D.rot (D.rot u)) (D.rot (D.pair u)))

/-- `T` is `D` less `h₀` and the vertex of `x = pair h₀`, with `rot x` at `b` and `rot² x` at `a`.
See more: habiro-claspers, §8.2, unnumbered, prose.
Catalogue: qt-def-abelian-group-generated-by-degree-k-strict-uni-trivalent-gra. -/
def IsSTUResolution (T : UniTrivalentGraph α) (h₀ : D.HalfEdge) (a b : α) : Prop :=
  ∃ e : T.HalfEdge → D.HalfEdge, Function.Injective e ∧
    (∀ h, (∃ t, e t = h) ↔ h ≠ h₀ ∧ h ≠ D.pair h₀) ∧ ∀ t, D.pair (e t) = e (T.pair t) ∧
      if e t = D.rot (D.pair h₀) then T.rot t = t ∧ T.foot t = some b
      else if e t = D.rot (D.rot (D.pair h₀)) then T.rot t = t ∧ T.foot t = some a
      else D.rot (e t) = e (T.rot t) ∧ T.foot t = D.foot (e t)

variable {P : LinkPattern 𝓜 M}

/-- STU, `S = T - U`: `h₀` at `f 0` joins a trivalent vertex, the continuous oriented arc `f`
(so `range f` is the whole arc from `f 0` to `f 1`) meets no other foot; `T` (`U`) puts the left
branch at `f 0` (`f 1`).
See more: habiro-claspers, §8.2, unnumbered, prose.
Catalogue: qt-def-abelian-group-generated-by-degree-k-strict-uni-trivalent-gra. -/
def IsSTU (S T U : UniTrivalentGraph P.Source) : Prop :=
  ∃ (h₀ : S.HalfEdge) (f : I → P.Source), Continuous f ∧
    LinkPattern.Link.IsOrientedArc (P := P) f ∧ S.foot h₀ = some (f 0) ∧
    S.rot (S.pair h₀) ≠ S.pair h₀ ∧ (∀ h a, S.foot h = some a → a ∈ range f → h = h₀) ∧
    S.IsSTUResolution T h₀ (f 0) (f 1) ∧ S.IsSTUResolution U h₀ (f 1) (f 0)

/-- FI: `D` has an isolated chord whose ends `f 0`, `f 1` are adjacent along a continuous oriented
arc `f` (so `range f` is the whole arc from `f 0` to `f 1`, and it meets no other foot).
See more: habiro-claspers, §8.2, unnumbered, prose.
Catalogue: qt-def-abelian-group-generated-by-degree-k-strict-uni-trivalent-gra. -/
def HasFramingChord (D : UniTrivalentGraph P.Source) : Prop :=
  ∃ (h : D.HalfEdge) (f : I → P.Source), Continuous f ∧
    LinkPattern.Link.IsOrientedArc (P := P) f ∧ D.foot h = some (f 0) ∧
    D.foot (D.pair h) = some (f 1) ∧
      ∀ h' a, D.foot h' = some a → a ∈ range f → h' = h ∨ h' = D.pair h

/-- `D'` is `D` moved by an isotopy `φ` of `α` rel `∂α`, its half-edges renamed by `e`.
See more: habiro-claspers, §8.2, unnumbered, prose.
Catalogue: qt-def-abelian-group-generated-by-degree-k-strict-uni-trivalent-gra. -/
def IsIsotopic (D D' : UniTrivalentGraph P.Source) : Prop :=
  ∃ (e : D.HalfEdge ≃ D'.HalfEdge) (φ : C(P.Source, P.Source)),
    (ContinuousMap.id _).HomotopicWith φ (fun f => (∃ g : P.Source ≃ₜ P.Source, ⇑g = ⇑f) ∧
      ∀ x ∈ P.sourceBoundary, f x = x) ∧
    ∀ h, D'.pair (e h) = e (D.pair h) ∧ D'.rot (e h) = e (D.rot h) ∧
      D'.foot (e h) = (D.foot h).map φ

variable (P) in
/-- The generators of `A_k`: strict graphs of degree `k` on `α`, univalent vertices off `∂α`.
See more: habiro-claspers, §8.2, unnumbered, prose.
Catalogue: qt-def-abelian-group-generated-by-degree-k-strict-uni-trivalent-gra. -/
def IsGenerator (k : ℕ) (D : UniTrivalentGraph P.Source) : Prop :=
  D.IsStrict ∧ D.degree = k ∧ ∀ h a, D.foot h = some a → a ∉ P.sourceBoundary

variable (P) in
/-- The isotopy classes of generators of `A_k`.
See more: habiro-claspers, §8.2, unnumbered, prose.
Catalogue: qt-def-abelian-group-generated-by-degree-k-strict-uni-trivalent-gra. -/
def GeneratorClass (k : ℕ) : Type 1 :=
  Quot fun D D' : {D // IsGenerator P k D} => IsIsotopic D.1 D'.1

variable (P) in
/-- The relations of `A_k(γ₀)`: a graph with an isolated chord, and `S - T + U` for each STU
triple. -/
def jacobiRelations (k : ℕ) : AddSubgroup (FreeAbelianGroup (GeneratorClass P k)) :=
  AddSubgroup.closure
    ({x | ∃ D : {D // IsGenerator P k D}, D.1.HasFramingChord ∧ x = .of (Quot.mk _ D)} ∪
      {x | ∃ S T U : {D // IsGenerator P k D}, IsSTU S.1 T.1 U.1 ∧
        x = .of (Quot.mk _ S) - .of (Quot.mk _ T) + .of (Quot.mk _ U)})

variable (P) in
/-- `A_k(γ₀)`: the abelian group generated by the strict uni-trivalent graphs of degree `k` on the
1-manifold `P.Source` underlying `γ₀`, taken up to isotopy fixing the boundary and with their
univalent vertices off the boundary, modulo framing independence (a graph with an isolated chord
is `0`) and STU (`S - T + U = 0`).

The group depends on `γ₀` through its pattern `P` alone and is defined for every pattern; the
source takes `γ₀` to be an unlink in the 3-sphere or a trivial string link.

See more: habiro-claspers p.69
See more: habiro-claspers p.68
See more: habiro-claspers p.69 -/
abbrev JacobiGroup (k : ℕ) : Type 1 :=
  FreeAbelianGroup (GeneratorClass P k) ⧸ jacobiRelations P k

end UniTrivalentGraph

namespace Clasper

variable [IsManifold 𝓜 1 M] {P : LinkPattern 𝓜 M} {o : Manifold.Orientation 𝓜 M}

/-- The link `γ` runs upwards through the chart `φ` of a disk-leaf: on some oriented arc of the
source it follows a vertical segment of the chart, from below the disk to above it. -/
def CrossesUpwards (γ : P.Link) (φ : ℝ × ℂ → M) : Prop :=
  ∃ f : I → P.Source, LinkPattern.Link.IsOrientedArc (P := P) f ∧
    ∃ (ζ : ℂ) (h : I → ℝ), StrictMono h ∧ h 0 < 0 ∧ 0 < h 1 ∧
      ∀ t, (h t, ζ) ∈ diskLeafDomain ∧ γ.toFun (f t) = φ (h t, ζ)

open Classical in
/-- The graph `D` and the sign `ε` are read off from some atlas of star charts of the strict
graph clasper `G` for `γ`.  The half-edges are the ends of the edges, the edges pair them, the
cyclic order at a node is counterclockwise in its chart, and the foot at a disk-leaf is where
`γ` crosses it.  The sign is `-1` for each edge that turns the surface over between its two
charts and for each disk-leaf that `γ` does not cross upwards. -/
def GraphClasper.IsSignedGraphOf {γ : P.Link} (G : GraphClasper o (range γ.toFun))
    (D : UniTrivalentGraph P.Source) (ε : ℤ) : Prop :=
  G.numLeaves = 0 ∧
    ∃ (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
        Fin G.numEdges × Bool) (twist : Fin G.numEdges → Bool)
      (χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M)
      (e : D.HalfEdge ≃ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3),
    IsAtlas o (range γ.toFun) G.leaf G.diskLeaf G.node G.edge ends twist χ ∧
    (∀ h, ends (.inr (e (D.pair h))) = ((ends (.inr (e h))).1, !(ends (.inr (e h))).2)) ∧
    (∀ h, e (D.rot h) = Sum.map id (Prod.map id (· + 1)) (e h)) ∧
    (∀ h a, D.foot h = some a ↔ ∃ d, e h = .inl d ∧ γ.toFun a ∈ G.diskLeaf d) ∧
    ε = (∏ i, if twist i then -1 else 1) *
      ∏ d, if CrossesUpwards γ (χ (.inr (.inl d))) then 1 else -1

open Classical in
/-- The homomorphism `ι_k` from the group of homotopy classes of simple strict graph claspers of
degree `k` for `γ` to `A_k`: a class whose chosen representative is connected goes to its
uni-trivalent graph times its sign, and every other class to `0`.

See more: habiro-claspers p.69
See more: habiro-claspers p.70
See more: habiro-claspers p.69
Convention: the sign counts the edges turning the surface over and the disk-leaves crossed downwards; a class whose representative is not connected, or has no such reading, goes to `0`; any link pattern is allowed. -/
def graphToJacobi (o : Manifold.Orientation 𝓜 M) (γ : P.Link) (k : ℕ) :
    GraphClasper.HomotopyClassGroup o (range γ.toFun) k →+ UniTrivalentGraph.JacobiGroup P k :=
  FreeAbelianGroup.lift fun c =>
    if h : IsConnected (Quot.out c).1.carrier ∧
        ∃ (D : {D // UniTrivalentGraph.IsGenerator P k D}) (ε : ℤ),
          (Quot.out c).1.IsSignedGraphOf D.1 ε
    then h.2.choose_spec.choose • QuotientAddGroup.mk (.of (Quot.mk _ h.2.choose)) else 0

/-- The subgroup `R_k` spanned by the antisymmetry, IHX and STU sums of simple strict graph
claspers of degree `k` that agree outside a coordinate ball, read through their uni-trivalent
graphs with one common sign; in an STU sum the three claspers are connected.

See more: habiro-claspers p.68
See more: habiro-claspers p.68
Convention: the pictures of Figure 45 are read through the graphs: `G + G'` for antisymmetry, the cyclic sum of the three re-gluings for IHX, and `S - T + U` for STU, all three of one sign; the position inside the ball is not recorded. -/
def graphRelations (o : Manifold.Orientation 𝓜 M) (γ : P.Link) (k : ℕ) :
    AddSubgroup (GraphClasper.HomotopyClassGroup o (range γ.toFun) k) :=
  AddSubgroup.closure {x | ∃ (G : Fin 3 → GraphClasper.simpleStrictOfDegree o (range γ.toFun) k)
    (D : UniTrivalentGraph P.Source) (ε : ℤ) (φ : ℝ × ℂ → M),
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓜 ∞ φ (Metric.ball 0 1) ∧ InjOn φ (Metric.ball 0 1) ∧
      (∀ p ∈ Metric.ball (0 : ℝ × ℂ) 1, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt o φ p) ∧
      (∀ i j, (G i).1.carrier \ φ '' Metric.closedBall 0 (1 / 2) =
        (G j).1.carrier \ φ '' Metric.closedBall 0 (1 / 2)) ∧
      (G 0).1.IsSignedGraphOf D ε ∧
      let cls := fun i => GraphClasper.HomotopyClassGroup.of (G i)
      ((∃ u, D.rot u ≠ u ∧ (G 1).1.IsSignedGraphOf (D.asMove u) ε ∧ x = cls 0 + cls 1) ∨
        (∃ u, D.rot u ≠ u ∧ D.rot (D.pair u) ≠ D.pair u ∧ D.pair u ≠ D.rot u ∧
          D.pair u ≠ D.rot (D.rot u) ∧ (G 1).1.IsSignedGraphOf (D.ihxMove u) ε ∧
          (G 2).1.IsSignedGraphOf ((D.ihxMove u).ihxMove u) ε ∧ x = cls 0 + cls 1 + cls 2) ∨
        ∃ T U, D.IsSTU T U ∧ (∀ i, IsConnected (G i).1.carrier) ∧
          (G 1).1.IsSignedGraphOf T ε ∧ (G 2).1.IsSignedGraphOf U ε ∧
          x = cls 0 - cls 1 + cls 2)}

end Clasper
