import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.SetTheory.Cardinal.NatCard

noncomputable section

open TensorProduct

namespace SimpleGraph

/-- Isomorphism of simple graphs on the sets `Fin n`, `n` varying, as a setoid.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §14.4, unnumbered.
Catalogue: qt-def-graded-vector-space-of-simple-graphs. -/
def finIsoSetoid : Setoid (Σ n : ℕ, SimpleGraph (Fin n)) where
  r G H := Nonempty (G.2 ≃g H.2)
  iseqv := ⟨fun _ => ⟨.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨f.comp e⟩⟩

/-- A graph in the sense of the source: a finite simple graph (no loops, no multiple edges) up to
isomorphism. The empty graph (no vertices) is one of them.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §14.4, unnumbered.
Catalogue: qt-def-graded-vector-space-of-simple-graphs. -/
def IsoClass : Type := Quotient finIsoSetoid

namespace IsoClass

/-- The isomorphism class of a simple graph on a finite vertex type.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §14.4, unnumbered.
Catalogue: qt-def-graded-vector-space-of-simple-graphs. -/
def mk {V : Type*} [Finite V] (G : SimpleGraph V) : IsoClass :=
  Quotient.mk _ ⟨Nat.card V, G.comap (Finite.equivFin V).symm⟩

/-- The disjoint union of graphs.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §14.4, item (1).
Catalogue: qt-con-disjoint-union-product-on-the-graph-algebra. -/
instance : Add IsoClass :=
  ⟨Quotient.lift₂ (fun G H => mk (G.2 ⊕g H.2)) fun _ _ _ _ e f =>
    Quotient.sound ⟨(Iso.comap _ _).symm.comp
      (((Classical.choice e).sumCongr (Classical.choice f)).comp (Iso.comap _ _))⟩⟩

/-- The empty graph, on no vertices.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §14.4, item (1).
Catalogue: qt-con-disjoint-union-product-on-the-graph-algebra. -/
instance : Zero IsoClass := ⟨mk (⊥ : SimpleGraph (Fin 0))⟩

end IsoClass

/-- The graph algebra `G`: the free `R`-module on all graphs, with the disjoint-union product
(`R[IsoClass]`, unit the empty graph).
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §14.4, unnumbered.
Catalogue: qt-def-graded-vector-space-of-simple-graphs. -/
abbrev GraphAlgebra (R : Type*) [CommRing R] : Type _ := AddMonoidAlgebra R IsoClass

namespace GraphAlgebra

variable (R : Type*) [CommRing R]

/-- `δ(G) = Σ_{U ⊆ V(G)} G(U) ⊗ G(V ∖ U)` for a graph `G` on a finite type, `G(U)` induced.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §14.4, item (2),
formula (14.4.0.1).
Catalogue: qt-con-coproduct-on-the-graph-algebra. -/
def comulTerm {V : Type*} [Fintype V] (G : SimpleGraph V) : GraphAlgebra R ⊗[R] GraphAlgebra R :=
  ∑ U : Finset V, AddMonoidAlgebra.single (IsoClass.mk (G.induce (U : Set V))) 1 ⊗ₜ
    AddMonoidAlgebra.single (IsoClass.mk (G.induce (U : Set V)ᶜ)) 1

end GraphAlgebra

namespace IsoClass

/-- Isomorphic graphs have the same class: the well-definedness obligation of
`IsoClass.instAdd` (discharged there inline, as it precedes this block),
`IsoClass.instAddCommMonoid` and `GraphAlgebra.comul`.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §14.4, unnumbered.
Catalogue: qt-def-graded-vector-space-of-simple-graphs. -/
private lemma mk_eq_mk {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : mk G = mk H :=
  Quotient.sound ⟨(Iso.comap _ H).symm.comp (e.comp (Iso.comap _ G))⟩

/-- A representative on `Fin n` has the class `IsoClass.mk` gives it: an obligation of
`IsoClass.instAddCommMonoid` (through `ind`).
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §14.4, unnumbered.
Catalogue: qt-def-graded-vector-space-of-simple-graphs. -/
private lemma mk_rep (G : Σ n : ℕ, SimpleGraph (Fin n)) : Quotient.mk finIsoSetoid G = mk G.2 :=
  Quotient.sound ⟨(Iso.comap _ G.2).symm⟩

/-- Induction over graph classes through graphs on `Fin n`: the obligation of the monoid laws of
`IsoClass.instAddCommMonoid`.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §14.4, unnumbered.
Catalogue: qt-def-graded-vector-space-of-simple-graphs. -/
@[elab_as_elim]
private lemma ind {motive : IsoClass → Prop}
    (mk' : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), motive (mk G)) (x : IsoClass) : motive x :=
  Quotient.inductionOn x fun G => by rw [mk_rep]; exact mk' _ _

/-- The sum of the classes of `G` and `H` is the class of `G ⊕g H`: the obligation of the monoid
laws of `IsoClass.instAddCommMonoid`.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §14.4, item (1).
Catalogue: qt-con-disjoint-union-product-on-the-graph-algebra. -/
private lemma mk_add_mk {V W : Type*} [Finite V] [Finite W] (G : SimpleGraph V)
    (H : SimpleGraph W) : mk G + mk H = mk (G ⊕g H) :=
  mk_eq_mk ((Iso.comap _ G).sumCongr (Iso.comap _ H))

end IsoClass

namespace GraphAlgebra

variable (R : Type*) [CommRing R]

/-- `comulTerm` is invariant under graph isomorphism: the well-definedness obligation of
`GraphAlgebra.comul` on graph classes.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §14.4, item (2),
formula (14.4.0.1).
Catalogue: qt-con-coproduct-on-the-graph-algebra. -/
private lemma comulTerm_congr {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : comulTerm R G = comulTerm R H := by
  have hs : ∀ U : Finset V, ((e.toEquiv.finsetCongr U : Finset W) : Set W) = e '' U :=
    fun U => by
      simp only [Equiv.finsetCongr_apply, Finset.coe_map, Function.Embedding.coeFn_mk,
        RelIso.coe_fn_toEquiv]
  refine Fintype.sum_equiv e.toEquiv.finsetCongr _ _ fun U => ?_
  rw [IsoClass.mk_eq_mk (e.induce (s := (U : Set V)) (t := ↑(e.toEquiv.finsetCongr U))
      (by rw [hs]; exact e.injective.injOn.bijOn_image)),
    IsoClass.mk_eq_mk (e.induce (s := (U : Set V)ᶜ) (t := (↑(e.toEquiv.finsetCongr U))ᶜ)
      (by rw [hs, ← Set.image_compl_eq e.bijective]; exact e.injective.injOn.bijOn_image))]

end GraphAlgebra

namespace IsoClass

/-- Graphs under disjoint union form a commutative monoid with unit the empty graph.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §14.4, item (1).
Catalogue: qt-con-disjoint-union-product-on-the-graph-algebra. -/
instance : AddCommMonoid IsoClass where
  add_assoc a b c := by
    induction a using ind; induction b using ind; induction c using ind
    rw [mk_add_mk, mk_add_mk, mk_add_mk, mk_add_mk]; exact mk_eq_mk (Iso.sumAssoc ..)
  zero_add a := by
    induction a using ind with | mk' n G => ?_
    rw [show (0 : IsoClass) = mk (⊥ : SimpleGraph (Fin 0)) from rfl, mk_add_mk]
    exact mk_eq_mk (⟨Equiv.emptySum (Fin 0) (Fin n), fun {a b} => by
      rcases a with a | a <;> rcases b with b | b <;>
        first
        | exact Fin.elim0 a
        | exact Fin.elim0 b
        | simp only [Equiv.emptySum_apply_inr, sum_adj]⟩ : _ ⊕g G ≃g G)
  add_zero a := by
    induction a using ind with | mk' n G => ?_
    rw [show (0 : IsoClass) = mk (⊥ : SimpleGraph (Fin 0)) from rfl, mk_add_mk]
    exact mk_eq_mk (⟨Equiv.sumEmpty (Fin n) (Fin 0), fun {a b} => by
      rcases a with a | a <;> rcases b with b | b <;>
        first
        | exact Fin.elim0 a
        | exact Fin.elim0 b
        | simp only [Equiv.sumEmpty_apply_inl, sum_adj]⟩ : G ⊕g _ ≃g G)
  add_comm a b := by
    induction a using ind; induction b using ind
    rw [mk_add_mk, mk_add_mk]; exact mk_eq_mk (Iso.sumComm ..)
  nsmul := nsmulRec

/-- The order of a graph, its number of vertices; additive under disjoint union.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §14.4, unnumbered.
Catalogue: qt-def-graded-vector-space-of-simple-graphs. -/
def order : IsoClass →+ ℕ where
  toFun := Quotient.lift (fun G => G.1) fun _ _ e =>
    Fin.equiv_iff_eq.mp ⟨(Classical.choice e).toEquiv⟩
  map_zero' := show Nat.card (Fin 0) = 0 by
    simp only [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  map_add' := by
    rintro ⟨a⟩ ⟨b⟩
    exact show Nat.card (Fin a.1 ⊕ Fin b.1) = a.1 + b.1 by
      simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
end IsoClass

namespace GraphAlgebra

variable (R : Type*) [CommRing R]

/-- The degree-`n` part `Gₙ` of the graph algebra, spanned by the graphs with `n` vertices.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §14.4, unnumbered.
Catalogue: qt-def-graded-vector-space-of-simple-graphs. -/
abbrev grading (n : ℕ) : Submodule R (GraphAlgebra R) :=
  AddMonoidAlgebra.gradeBy R IsoClass.order n

/-- The coproduct `δ` of the graph algebra: `δ(G) = Σ_{U ⊆ V(G)} G(U) ⊗ G(V ∖ U)` on a graph,
extended linearly.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §14.4, item (2),
formula (14.4.0.1).
Catalogue: qt-con-coproduct-on-the-graph-algebra. -/
def comul : GraphAlgebra R →ₗ[R] GraphAlgebra R ⊗[R] GraphAlgebra R :=
  (AddMonoidAlgebra.basis IsoClass R).constr R
    (Quotient.lift (fun G => comulTerm R G.2) fun _ _ e => comulTerm_congr R (Classical.choice e))

end GraphAlgebra

variable {V : Type*}

/-- `G'_{uv}`: `G` with the adjacency of `u` and `v` toggled (no change when `u = v`).
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §14.4, unnumbered
(before eq. 14.4.0.2).
Catalogue: qt-con-the-transformations-g-uv-and-g-uv-of-a-graph. -/
def toggleAdj (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  fromEdgeSet (symmDiff G.edgeSet {s(u, v)})

/-- `G̃_{uv}`: `G` with the adjacency of `u` and `w` toggled for every neighbour `w ≠ u` of `v`.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §14.4, unnumbered
(before eq. 14.4.0.2).
Catalogue: qt-con-the-transformations-g-uv-and-g-uv-of-a-graph. -/
def toggleNbhd (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  fromEdgeSet (symmDiff G.edgeSet ((fun w => s(u, w)) '' G.neighborSet v))

namespace GraphAlgebra

variable (R : Type*) [CommRing R]

/-- The four-term element `G - G'_{uv} - G̃_{uv} + G̃'_{uv}`, with `G̃'_{uv} = (G'_{uv})~_{uv}`.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §14.4, Definition,
formula (14.4.0.2).
Catalogue: qt-def-four-term-relation-for-graphs. -/
def fourTermRelator [Finite V] (G : SimpleGraph V) (u v : V) : GraphAlgebra R :=
  AddMonoidAlgebra.single (IsoClass.mk G) 1
    - AddMonoidAlgebra.single (IsoClass.mk (G.toggleAdj u v)) 1
    - AddMonoidAlgebra.single (IsoClass.mk (G.toggleNbhd u v)) 1
    + AddMonoidAlgebra.single (IsoClass.mk ((G.toggleAdj u v).toggleNbhd u v)) 1

/-- The four-term relations for graphs: `G - G'_{uv} = G̃_{uv} - G̃'_{uv}` for every graph `G` and
ordered pair of distinct vertices `u, v` (a graph on `Fin n` represents every class).
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §14.4, Definition,
formula (14.4.0.2).
Catalogue: qt-def-four-term-relation-for-graphs. -/
def fourTermRelations : Set (GraphAlgebra R) :=
  {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (u v : Fin n), u ≠ v ∧ x = fourTermRelator R G u v}

end GraphAlgebra

/-- Lando's graph bialgebra `L`: the graph algebra modulo the ideal generated by the four-term
relations. Its coproduct, grading and bialgebra laws are results (Theorem 14.4.1).
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev Knot Invariants*, §14.4, Definition.
Catalogue: qt-def-lando-s-graph-bialgebra. -/
abbrev LandoAlgebra (R : Type*) [CommRing R] : Type _ :=
  GraphAlgebra R ⧸ Ideal.span (GraphAlgebra.fourTermRelations R)

end SimpleGraph
