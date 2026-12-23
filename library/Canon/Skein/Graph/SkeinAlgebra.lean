import Canon.Skein.Graph.Sum
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.RingQuot
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace

universe u v

open unitInterval

open scoped MatrixGroups

noncomputable section

namespace Skein

open SikoraGraph

/-- The point with parameter `t` of the edge or loop `a` in the realization of the graph `D`. -/
def SikoraGraph.cellPoint (D : SikoraGraph) (a : D.E ⊕ D.L) (t : I) : D.Realization :=
  Quot.mk _ (.inr (Sum.elim (fun e ↦ .inl (e, t)) (fun l ↦ .inr (l, t)) a))

/-- A graph cut into its cells, with a map of every cell to `Y`: a graph `D` and a function on
the cells of `D`, which need not agree where the cells are glued in the realization of `D`. -/
def CellMap (Y : Type u) : Type (max 1 u) := Σ D : SikoraGraph, (D.Cells → Y)

namespace CellMap

variable {Y Z : Type u}

/-- The cell map of a graph in `Y`: the restrictions of the map `m : D → Y` to the cells of `D`. -/
def ofMap [TopologicalSpace Y] (D : SikoraGraph) (m : C(D.Realization, Y)) : CellMap Y :=
  ⟨D, fun a ↦ m (Quot.mk _ a)⟩

/-- The disjoint sum of two cell maps: the disjoint sum of the graphs, with the two maps. -/
def union (C C' : CellMap Y) : CellMap Y :=
  ⟨C.1.sum C'.1, Sum.elim (Sum.elim (fun v ↦ C.2 (.inl v)) fun v ↦ C'.2 (.inl v))
    (Sum.elim
      (fun a ↦ Sum.elim (fun e ↦ C.2 (.inr (.inl (e, a.2)))) (fun e ↦ C'.2 (.inr (.inl (e, a.2))))
        a.1)
      fun a ↦ Sum.elim (fun l ↦ C.2 (.inr (.inr (l, a.2)))) (fun l ↦ C'.2 (.inr (.inr (l, a.2))))
        a.1)⟩

/-- The cell map `C` followed by a function `g : Y → Z`. -/
def postcomp (g : Y → Z) (C : CellMap Y) : CellMap Z :=
  ⟨C.1, g ∘ C.2⟩

/-- `C.IsRegluing del J D m`: the graph `m : D → Y` is the cell map `C` with the vertices in `del`
removed and, whenever `J e e'`, the end of the edge `e` joined to the beginning of the edge `e'`.

The vertices of `D` are the vertices of `C` outside `del`.  Every edge of `C` is a segment of an
edge or of a loop of `D`, traversed in its direction, and every loop of `C` is a loop of `D`; these
segments and loops cover `D` and overlap only at the ends of the segments.  Two edges of `C` lie
on the same edge or loop of `D` only if `J` joins them through a chain of edges, and where `J`
joins `e` to `e'` the segment of `e'` begins where the segment of `e` ends.  An end of an edge of
`C` at a vertex outside `del` is the corresponding end of the edge of `D`, at the same vertex and
with the same number.  The map `m` restricts on every cell of `C` to the map of `C`. -/
def IsRegluing [TopologicalSpace Y] (C : CellMap Y) (del : Set C.1.V) (J : C.1.E → C.1.E → Prop)
    (D : SikoraGraph) (m : C(D.Realization, Y)) : Prop :=
  ∃ (vert : D.V ≃ {u // u ∉ del}) (strand : C.1.E → D.E ⊕ D.L) (param : C.1.E → I → I)
    (loop : C.1.L → D.L),
    (∀ e, StrictMono (param e) ∧ Continuous (param e)) ∧ Function.Injective loop ∧
    (∀ e l, strand e ≠ .inr (loop l)) ∧
    (∀ a s, (∃ e t, strand e = a ∧ param e t = s) ∨ ∃ l, a = .inr (loop l)) ∧
    (∀ e e' t t', strand e = strand e' → param e t = param e' t' → 0 < t → t < 1 →
      e = e' ∧ t = t') ∧
    (∀ e e', strand e = strand e' → Relation.EqvGen J e e') ∧
    (∀ e e', J e e' → strand e = strand e' ∧
      (param e 1 = param e' 0 ∨ (strand e).isRight ∧ param e 1 = 1 ∧ param e' 0 = 0)) ∧
    (∀ e, C.1.src e ∉ del → ∃ a, strand e = .inl a ∧ param e 0 = 0 ∧
      (vert (D.src a)).1 = C.1.src e ∧
        D.incidenceIndex (a, false) = C.1.incidenceIndex (e, false)) ∧
    (∀ e, C.1.tgt e ∉ del → ∃ a, strand e = .inl a ∧ param e 1 = 1 ∧
      (vert (D.tgt a)).1 = C.1.tgt e ∧
        D.incidenceIndex (a, true) = C.1.incidenceIndex (e, true)) ∧
    (∀ w, m (D.vertex w) = C.2 (.inl (vert w).1)) ∧
    (∀ e t, m (D.cellPoint (strand e) (param e t)) = C.2 (.inr (.inl (e, t)))) ∧
    ∀ l t, m (D.cellPoint (.inr (loop l)) t) = C.2 (.inr (.inr (l, t)))

/-- The joining of the edges at a coupon labelled `τ` that replaces a source `w` and a sink `v`:
the end numbered `i + 1` at `v` is joined to the beginning numbered `τ i + 1` at `w`. -/
def couponJoins (C : CellMap Y) (n : ℕ) (τ : Equiv.Perm (Fin n)) (w v : C.1.V)
    (e e' : C.1.E) : Prop :=
  C.1.tgt e = v ∧ C.1.src e' = w ∧
    ∃ i : Fin n, C.1.incidenceIndex (e, true) = i + 1 ∧ C.1.incidenceIndex (e', false) = τ i + 1

end CellMap

open CellMap

variable (X : Type u) [TopologicalSpace X]

/-- A family of skein related graphs in `X`, in the absolute setting: a graph `base` in `X` with
an `n`-valent source `w` and an `n`-valent sink `v`, different vertices with the same image in
`X`, and for every permutation `τ` of the `n` numbers the graph `term τ` in `X` obtained from
`base` by removing `w` and `v` and inserting a coupon labelled `τ`.

Convention: this is the absolute setting of the passage and `RelSkeinFamily` the relative one; `X` is any space and `n` any natural number; the coupon labelled `τ` joins the edge numbered `i` at the sink `v` to the edge numbered `τ i` at the source `w`.

See more: sikora-sln-character-varieties-graphs p.8
See more: sikora-sln-character-varieties-graphs p.9 -/
structure SkeinFamily (n : ℕ) where
  base : GraphRep X n
  w : base.graph.V
  v : base.graph.V
  ne : w ≠ v
  isSource : base.graph.IsSource n w
  isSink : base.graph.IsSink n v
  map_eq : base.map (base.graph.vertex w) = base.map (base.graph.vertex v)
  term : Equiv.Perm (Fin n) → GraphRep X n
  isRegluing : ∀ τ, (ofMap base.graph base.map).IsRegluing {w, v}
    ((ofMap base.graph base.map).couponJoins n τ w v) (term τ).graph (term τ).map

/-- A family of skein related graphs in the relative setting: a relative graph `base` in
`X × [0, 1]` with base point `x₀`, with an `n`-valent source `w` and an `n`-valent sink `v`,
different vertices with the same image in `X × [0, 1]`, and for every permutation `τ` of the `n`
numbers the relative graph `term τ` obtained from `base` by removing `w` and `v` and inserting a
coupon labelled `τ`.

Convention: this is the relative setting of the passage and `SkeinFamily` the absolute one; `X` is any space and `n` any natural number; the coupon labelled `τ` joins the edge numbered `i` at the sink `v` to the edge numbered `τ i` at the source `w`.

See more: sikora-sln-character-varieties-graphs p.8
See more: sikora-sln-character-varieties-graphs p.9 -/
structure RelSkeinFamily (x₀ : X) (n : ℕ) where
  base : RelGraphRep X x₀ n
  w : base.graph.V
  v : base.graph.V
  ne : w ≠ v
  isSource : base.graph.IsSource n w
  isSink : base.graph.IsSink n v
  map_eq : base.map (base.graph.vertex w) = base.map (base.graph.vertex v)
  term : Equiv.Perm (Fin n) → RelGraphRep X x₀ n
  isRegluing : ∀ τ, (ofMap base.graph base.map).IsRegluing {w, v}
    ((ofMap base.graph base.map).couponJoins n τ w v) (term τ).graph (term τ).map

variable (R : Type v) [CommRing R] (n : ℕ)

/-- The relations of the algebra of graphs in `X`: the class of a disjoint sum of two graphs is
the product of their classes, and the class of the empty graph is `1`. -/
def unionRel (p q : MvPolynomial (GraphIn X n) R) : Prop :=
  (∃ f g h : GraphRep X n, ((ofMap f.graph f.map).union (ofMap g.graph g.map)).IsRegluing ∅
    (fun _ _ ↦ False) h.graph h.map ∧ p = .X (Quot.mk _ h) ∧
      q = .X (Quot.mk _ f) * .X (Quot.mk _ g)) ∨
  ∃ h : GraphRep X n, IsEmpty h.graph.V ∧ IsEmpty h.graph.E ∧ IsEmpty h.graph.L ∧
    p = .X (Quot.mk _ h) ∧ q = 1

/-- The algebra `RG_n(X)` of graphs in `X` over `R`: the commutative `R`-algebra generated by
the graphs in `X`, with the disjoint sum of graphs as product and the empty graph as identity
element. -/
abbrev GraphAlgebra := RingQuot (unionRel X R n)

/-- The class of the graph `c` in `X` in the algebra `RG_n(X)` of graphs in `X` over `R`, in which
the product of two graphs is their disjoint sum and the identity element is the empty graph.
Here `X` is any topological space and `n` any natural number; the source takes `X` path
connected and `n` positive.

See more: sikora-sln-character-varieties-graphs p.7
See more: sikora-sln-character-varieties-graphs p.8 -/
def GraphAlgebra.of (c : GraphIn X n) : GraphAlgebra X R n := RingQuot.mkAlgHom R _ (.X c)

/-- The skein relations of graphs in `X`: the base of a family of skein related graphs is the
signed sum of the graphs of the family, and the loop along a constant path is `n`. -/
def skeinRel (p q : GraphAlgebra X R n) : Prop :=
  (∃ F : SkeinFamily X n, p = GraphAlgebra.of X R n (Quot.mk _ F.base) ∧
    q = ∑ τ, (Equiv.Perm.sign τ : ℤ) • GraphAlgebra.of X R n (Quot.mk _ (F.term τ))) ∨
  ∃ x₀ : X, p = GraphAlgebra.of X R n (loopGraph n (1 : FundamentalGroup.Concat X x₀)) ∧ q = n

/-- The skein algebra `A_n(X)` of graphs in `X` over `R`: the algebra of graphs in `X`, in which
disjoint sum is the product, modulo the skein relation at a source and a sink with the same image
and the relation that a loop along a constant path is `n`.

See more: sikora-sln-character-varieties-graphs p.8
Convention: `X` is any space and `n` any natural number; for path connected `X` and positive `n` the change of sign under a renumbering at a vertex follows from the skein relation, so it is no further relation. -/
def GraphSkeinAlgebra := RingQuot (skeinRel X R n)

/-- The ring structure of the skein algebra of graphs in `X`, that of the quotient. -/
instance : CommRing (GraphSkeinAlgebra X R n) :=
  inferInstanceAs (CommRing (RingQuot (skeinRel X R n)))

/-- The algebra structure of the skein algebra of graphs in `X`, that of the quotient. -/
instance : Algebra R (GraphSkeinAlgebra X R n) :=
  inferInstanceAs (Algebra R (RingQuot (skeinRel X R n)))

/-- The class of the graph `c` in `X` in the skein algebra `A_n(X)` over `R`.

See more: sikora-sln-character-varieties-graphs p.8 -/
def GraphSkeinAlgebra.of (c : GraphIn X n) : GraphSkeinAlgebra X R n :=
  RingQuot.mkAlgHom R _ (GraphAlgebra.of X R n c)

variable (x₀ : X)

variable {X n x₀} in
/-- `IsStackingOf f g h`: the relative graph `h` is a stacking product of the relative graphs `f`
and `g`, with `f` below `g`.  It is the disjoint sum of `f` compressed into `X × [0, 1/2]` by
`(x, t) ↦ (x, t / 2)` and of `g` compressed into `X × [1/2, 1]` by `(x, t) ↦ (x, t / 2 + 1 / 2)`,
with the sink of `f` and the source of `g` removed and the edge of `f` that ends at its sink
joined to the edge of `g` that begins at its source. -/
def IsStackingOf (f g h : RelGraphRep X x₀ n) : Prop :=
  (((ofMap f.graph f.map).postcomp fun y ↦
      (y.1, Set.projIcc 0 1 zero_le_one ((y.2 : ℝ) / 2))).union
    ((ofMap g.graph g.map).postcomp fun y ↦
      (y.1, Set.projIcc 0 1 zero_le_one ((y.2 : ℝ) / 2 + 1 / 2)))
    ).IsRegluing {.inl f.t, .inr g.s}
    (fun e e' ↦ Sum.map f.graph.tgt g.graph.tgt e = .inl f.t ∧
      Sum.map f.graph.src g.graph.src e' = .inr g.s) h.graph h.map

/-- The relations of the relative graph algebra: the class of a stacking product of `f` and `g`
is the product of the classes of `f` and `g`, in this order, and the class of the single edge
along a constant loop, which runs along `{x₀} × [0, 1]`, is `1`. -/
def stackRel (p q : FreeAlgebra R (RelGraphIn X x₀ n)) : Prop :=
  (∃ f g h : RelGraphRep X x₀ n, IsStackingOf f g h ∧
    p = FreeAlgebra.ι R (Quot.mk _ h) ∧
      q = FreeAlgebra.ι R (Quot.mk _ f) * FreeAlgebra.ι R (Quot.mk _ g)) ∨
  p = FreeAlgebra.ι R (edgeGraph n (1 : FundamentalGroup.Concat X x₀)) ∧ q = 1

/-- The relative graph algebra `R𝒢_n(X, x₀)` over `R`: the `R`-algebra generated by the relative
graphs in `X × [0, 1]` with base point `x₀`, in which the stacking product of relative graphs is
the product and the edge `{x₀} × [0, 1]` is the identity element. -/
abbrev RelGraphAlgebra := RingQuot (stackRel X R n x₀)

/-- The class of the relative graph `c` in the relative graph algebra `R𝒢_n(X, x₀)` over `R`.  In
this algebra the class of a stacking product of two relative graphs, the first compressed into
`X × [0, 1/2]` and the second into `X × [1/2, 1]`, is the product of their classes, and the class
of the edge `{x₀} × [0, 1]` is the identity element.

Convention: the stacking product of the passage is the product of the algebra `R𝒢_n(X, x₀)`, presented by the classes `of c` with the relations `of h = of f * of g` for `h` a stacking of `f` below `g` and `of E = 1` for the edge `E` along `{x₀} × Icc 0 1`; `X` is any space and `n` any natural number.

See more: sikora-sln-character-varieties-graphs p.8
See more: sikora-sln-character-varieties-graphs p.7 -/
def RelGraphAlgebra.of (c : RelGraphIn X x₀ n) : RelGraphAlgebra X R n x₀ :=
  RingQuot.mkAlgHom R _ (FreeAlgebra.ι R c)

/-- The skein relations of relative graphs: the class of the base of a family of skein related
relative graphs is the signed sum of the classes of the graphs of the family, and the class of the
edge `{x₀} × [0, 1]` with a loop along a constant loop is `n`. -/
def relSkeinRel (p q : RelGraphAlgebra X R n x₀) : Prop :=
  (∃ F : RelSkeinFamily X x₀ n, p = RelGraphAlgebra.of X R n x₀ (Quot.mk _ F.base) ∧
    q = ∑ τ, (Equiv.Perm.sign τ : ℤ) • RelGraphAlgebra.of X R n x₀ (Quot.mk _ (F.term τ))) ∨
  p = RelGraphAlgebra.of X R n x₀ (edgeLoopGraph n (1 : FundamentalGroup.Concat X x₀)) ∧ q = n

/-- The relative skein algebra `A_n(X, x₀)` over `R`: the relative graph algebra `R𝒢_n(X, x₀)`
modulo the skein relations. -/
abbrev RelGraphSkeinAlgebra := RingQuot (relSkeinRel X R n x₀)

/-- The class of the relative graph `c` in the relative skein algebra `A_n(X, x₀)` over `R`, the
quotient of the relative graph algebra `R𝒢_n(X, x₀)` by the ideal generated by the elements
`f - ∑ σ, ε(σ) f_σ` for the families `(f, f_σ)` of skein related relative graphs and by the
element `EL_e - n`, where `EL_e` is the edge `{x₀} × [0, 1]` with a loop along a constant loop.

Convention: the algebra `A_n(X, x₀)` of the passage is the codomain `RelGraphSkeinAlgebra X R n x₀` of this map, which sends a relative graph to its class; `X` is any space and `n` any natural number, where the source takes `X` path connected and `n` positive.

See more: sikora-sln-character-varieties-graphs p.9
See more: sikora-sln-character-varieties-graphs p.8 -/
def RelGraphSkeinAlgebra.of (c : RelGraphIn X x₀ n) : RelGraphSkeinAlgebra X R n x₀ :=
  RingQuot.mkAlgHom R _ (RelGraphAlgebra.of X R n x₀ c)

/-- The character of a representation `ρ` of a group `G` in the special linear group `SL(m, A)`
over a commutative ring `A`: the function on `G` that sends `g` to the trace of the matrix `ρ g`.
The source takes for `G` the fundamental group of a compact orientable 3-manifold, `m = 2` and
`A = ℂ`.

See more: bullock-characters p.3 -/
def slCharacter {G A : Type*} [Group G] [CommRing A] {m : ℕ} (ρ : G →* SL(m, A)) (g : G) : A :=
  Matrix.trace (ρ g : Matrix (Fin m) (Fin m) A)

end Skein

end
