import Canon.Skein.Graph.SkeinAlgebra
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin

universe u v

open TensorProduct

open scoped MatrixGroups

noncomputable section

namespace Skein

open SikoraGraph

section Graphs

variable (G : Type u) [Group G] (n : ℕ)

/-- A labelling of a graph by `G`: an element of `G` on every edge and a conjugacy class of `G` on
every loop.
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, p. 11.
Catalogue: qt-def-graphs-in-gn-labeled-by-group-elements-and-conjugacy-classes. -/
structure SikoraGraph.Labelling (D : SikoraGraph) where
  /-- The label of an edge. -/
  edge : D.E → G
  /-- The label of a loop. -/
  loop : D.L → ConjClasses G

/-- A representative of an element of `𝒢_n(G)`: a graph `D ∈ 𝒢_n` with a labelling by `G`.
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, p. 11.
Catalogue: qt-def-graphs-in-gn-labeled-by-group-elements-and-conjugacy-classes. -/
structure LabelledGraphRep where
  /-- The graph. -/
  graph : SikoraGraph
  isGn : graph.IsGn n
  /-- Its labels. -/
  label : graph.Labelling G

/-- A representative of an element of `𝒢_n'(G)`: `D ∈ 𝒢_n'` with its 1-valent source `s` and sink
`t`, and a labelling by `G`.
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, p. 13.
Catalogue: qt-def-graphs-in-gn-labeled-by-group-elements-and-conjugacy-classes-2. -/
structure LabelledRelGraphRep where
  /-- The graph. -/
  graph : SikoraGraph
  /-- Its 1-valent source. -/
  s : graph.V
  /-- Its 1-valent sink. -/
  t : graph.V
  isGnPrime : graph.IsGnPrime n s t
  /-- Its labels. -/
  label : graph.Labelling G

variable {G n}

/-- Two labelled graphs are isomorphic: a graph isomorphism carrying labels to labels.
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, p. 11.
Catalogue: qt-def-graphs-in-gn-labeled-by-group-elements-and-conjugacy-classes. -/
def LabelledGraphRep.Isomorphic (D D' : LabelledGraphRep G n) : Prop :=
  ∃ φ : SikoraGraph.Iso D.graph D'.graph, (∀ e, D'.label.edge (φ.E e) = D.label.edge e) ∧
    ∀ l, D'.label.loop (φ.L l) = D.label.loop l

/-- Two labelled relative graphs are isomorphic: a label-preserving isomorphism fixing `s`, `t`.
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, p. 13.
Catalogue: qt-def-graphs-in-gn-labeled-by-group-elements-and-conjugacy-classes-2. -/
def LabelledRelGraphRep.Isomorphic (D D' : LabelledRelGraphRep G n) : Prop :=
  ∃ φ : SikoraGraph.Iso D.graph D'.graph, φ.V D.s = D'.s ∧ φ.V D.t = D'.t ∧
    (∀ e, D'.label.edge (φ.E e) = D.label.edge e) ∧ ∀ l, D'.label.loop (φ.L l) = D.label.loop l

variable (G n) in
/-- `𝒢_n(G)`: graphs of `𝒢_n` with edges labelled in `G` and loops by conjugacy classes of `G`, up
to label-preserving isomorphism (Sikora's set of representatives, one per class).
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, p. 11.
Catalogue: qt-def-graphs-in-gn-labeled-by-group-elements-and-conjugacy-classes. -/
def LabelledGn : Type (max 1 u) := Quot (@LabelledGraphRep.Isomorphic G _ n)

variable (G n) in
/-- `𝒢_n'(G)`: graphs of `𝒢_n'` labelled by `G`, up to label-preserving isomorphism.
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, p. 13.
Catalogue: qt-def-graphs-in-gn-labeled-by-group-elements-and-conjugacy-classes-2. -/
def LabelledGnPrime : Type (max 1 u) := Quot (@LabelledRelGraphRep.Isomorphic G _ n)

variable (n) in
/-- The single edge labelled `g`, from its source `false` to its sink `true`.
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, p. 13.
Catalogue: qt-con-concatenation-product-on-gn-g-and-the-associative-algebra-rg. -/
def LabelledRelGraphRep.interval (g : G) : LabelledRelGraphRep G n where
  graph := SikoraGraph.interval
  s := false
  t := true
  isGnPrime := by
    constructor <;> (try intro v) <;> (try cases v) <;>
      simp only [IsSource, IsSink, SikoraGraph.interval, ofSubsingleton, Set.ofPred_true,
        Set.ofPred_false, Set.ncard_univ, Set.ncard_empty, Nat.card_eq_fintype_card,
        Fintype.card_unique, ne_eq,
        Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true, not_true_eq_false,
        implies_true, and_self, imp_self, zero_ne_one, forall_const, and_true, and_false,
        or_false, false_or, IsEmpty.forall_iff]
  label := ⟨fun _ ↦ g, fun l ↦ l.elim⟩

/-- `D = D₁ ⊔ D₂`: vertices, edges and loops of `D` are those of `D₁` and of `D₂`, with their
incidences, numbering and labels.
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, p. 11.
Catalogue: qt-con-disjoint-union-product-on-gn-g-and-the-commutative-algebra-r. -/
def LabelledGraphRep.IsUnion (D₁ D₂ D : LabelledGraphRep G n) : Prop :=
  ∃ (eV : D.graph.V ≃ D₁.graph.V ⊕ D₂.graph.V) (eE : D.graph.E ≃ D₁.graph.E ⊕ D₂.graph.E)
    (eL : D.graph.L ≃ D₁.graph.L ⊕ D₂.graph.L),
    (∀ e, eV (D.graph.src e) = Sum.map D₁.graph.src D₂.graph.src (eE e)) ∧
    (∀ e, eV (D.graph.tgt e) = Sum.map D₁.graph.tgt D₂.graph.tgt (eE e)) ∧
    (∀ h, D.graph.incidenceIndex h = Sum.elim (fun e ↦ D₁.graph.incidenceIndex (e, h.2))
      (fun e ↦ D₂.graph.incidenceIndex (e, h.2)) (eE h.1)) ∧
    (∀ e, D.label.edge e = Sum.elim D₁.label.edge D₂.label.edge (eE e)) ∧
    ∀ l, D.label.loop l = Sum.elim D₁.label.loop D₂.label.loop (eL l)

/-- `D = D₁ * D₂`: the disjoint union with the source `v₁` of `D₁` identified with the sink `w₂`
of `D₂`; the edge `a₂` into `w₂` and the edge `a₁` out of `v₁` merge into one edge (`none`) labelled
`g₁ g₂` (`gᵢ` the label of `aᵢ`), running from the beginning of `a₂` to the end of `a₁`.
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, p. 13.
Catalogue: qt-con-concatenation-product-on-gn-g-and-the-associative-algebra-rg. -/
def LabelledRelGraphRep.IsConcat (D₁ D₂ D : LabelledRelGraphRep G n) : Prop :=
  ∃ (a₁ : D₁.graph.E) (a₂ : D₂.graph.E)
    (eV : D.graph.V ≃ {u : D₁.graph.V ⊕ D₂.graph.V // u ≠ .inl D₁.s ∧ u ≠ .inr D₂.t})
    (eE : D.graph.E ≃ Option {a : D₁.graph.E ⊕ D₂.graph.E // a ≠ .inl a₁ ∧ a ≠ .inr a₂})
    (eL : D.graph.L ≃ D₁.graph.L ⊕ D₂.graph.L),
    D₁.graph.src a₁ = D₁.s ∧ D₂.graph.tgt a₂ = D₂.t ∧
    (eV D.s).1 = .inr D₂.s ∧ (eV D.t).1 = .inl D₁.t ∧
    (∀ e, (eV (D.graph.src e)).1 =
      (eE e).elim (.inr (D₂.graph.src a₂)) fun a ↦ Sum.map D₁.graph.src D₂.graph.src a.1) ∧
    (∀ e, (eV (D.graph.tgt e)).1 =
      (eE e).elim (.inl (D₁.graph.tgt a₁)) fun a ↦ Sum.map D₁.graph.tgt D₂.graph.tgt a.1) ∧
    (∀ h, D.graph.incidenceIndex h = (eE h.1).elim
      (bif h.2 then D₁.graph.incidenceIndex (a₁, true) else D₂.graph.incidenceIndex (a₂, false))
      fun a ↦ Sum.elim (fun e ↦ D₁.graph.incidenceIndex (e, h.2))
        (fun e ↦ D₂.graph.incidenceIndex (e, h.2)) a.1) ∧
    (∀ e, D.label.edge e = (eE e).elim (D₁.label.edge a₁ * D₂.label.edge a₂)
      fun a ↦ Sum.elim D₁.label.edge D₂.label.edge a.1) ∧
    ∀ l, D.label.loop l = Sum.elim D₁.label.loop D₂.label.loop (eL l)

variable (G n) (R : Type v) [CommRing R]

/-- The relations presenting `R𝒢_n(G)`: `[D] = [D₁][D₂]` when `D = D₁ ⊔ D₂`, and `[∅] = 1`.
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, p. 11.
Catalogue: qt-con-disjoint-union-product-on-gn-g-and-the-commutative-algebra-r. -/
def labelledUnionRel (p q : MvPolynomial (LabelledGn G n) R) : Prop :=
  (∃ D₁ D₂ D : LabelledGraphRep G n, D₁.IsUnion D₂ D ∧ p = .X (Quot.mk _ D) ∧
    q = .X (Quot.mk _ D₁) * .X (Quot.mk _ D₂)) ∨
  ∃ D : LabelledGraphRep G n, IsEmpty D.graph.V ∧ IsEmpty D.graph.E ∧ IsEmpty D.graph.L ∧
    p = .X (Quot.mk _ D) ∧ q = 1

/-- `R𝒢_n(G)`, the commutative `R`-algebra on `𝒢_n(G)` with product the disjoint union and unit
the empty graph, presented as polynomials in the classes modulo `labelledUnionRel`.
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, p. 11.
Catalogue: qt-con-disjoint-union-product-on-gn-g-and-the-commutative-algebra-r. -/
abbrev LabelledGraphAlgebra := RingQuot (labelledUnionRel G n R)

/-- The element `[D] ∈ R𝒢_n(G)` of a labelled graph.
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, p. 11.
Catalogue: qt-con-disjoint-union-product-on-gn-g-and-the-commutative-algebra-r. -/
def LabelledGraphAlgebra.of (c : LabelledGn G n) : LabelledGraphAlgebra G n R :=
  RingQuot.mkAlgHom R _ (.X c)

/-- The relations presenting `R𝒢_n'(G)`: `[D] = [D₁][D₂]` when `D = D₁ * D₂`, and the edge
labelled `e ∈ G` is `1`.
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, p. 13.
Catalogue: qt-con-concatenation-product-on-gn-g-and-the-associative-algebra-rg. -/
def labelledConcatRel (p q : FreeAlgebra R (LabelledGnPrime G n)) : Prop :=
  (∃ D₁ D₂ D : LabelledRelGraphRep G n, D₁.IsConcat D₂ D ∧ p = FreeAlgebra.ι R (Quot.mk _ D) ∧
    q = FreeAlgebra.ι R (Quot.mk _ D₁) * FreeAlgebra.ι R (Quot.mk _ D₂)) ∨
  p = FreeAlgebra.ι R (Quot.mk _ (LabelledRelGraphRep.interval n (1 : G))) ∧ q = 1

/-- `R𝒢_n'(G)`, the associative `R`-algebra on `𝒢_n'(G)` with the concatenation product.
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, p. 13.
Catalogue: qt-con-concatenation-product-on-gn-g-and-the-associative-algebra-rg. -/
abbrev LabelledRelGraphAlgebra := RingQuot (labelledConcatRel G n R)

/-- The element `[D] ∈ R𝒢_n'(G)` of a labelled relative graph.
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, p. 13.
Catalogue: qt-con-concatenation-product-on-gn-g-and-the-associative-algebra-rg. -/
def LabelledRelGraphAlgebra.of (c : LabelledGnPrime G n) : LabelledRelGraphAlgebra G n R :=
  RingQuot.mkAlgHom R _ (FreeAlgebra.ι R c)

end Graphs

section Realization

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {n : ℕ}

/-- The map `|D| → X` of a graph labelled by `π₁(X, x₀)`: every vertex to `x₀`, an edge labelled `γ`
along a loop at `x₀` representing `γ`, and a loop labelled `c` along a loop at `x₀` representing
a chosen element of `c`. Labels are read in Mathlib's `FundamentalGroup X x₀`, whose product is
composition, `γ * δ = [δ · γ]`: the order of the concatenation product
(`LabelledRelGraphRep.IsConcat`) and of arc decompositions (later arcs on the left), so that the
edge labelled `γ * δ` runs along `δ` and then `γ`. As an element of the field's `π₁(X, x₀)`
(`FundamentalGroup.Concat`, used by `loopGraph` and `edgeGraph`) the label `γ` is `op γ`.
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, p. 11.
Catalogue: qt-def-graphs-in-gn-labeled-by-group-elements-and-conjugacy-classes. -/
def SikoraGraph.Labelling.realizeMap {D : SikoraGraph}
    (ℓ : D.Labelling (FundamentalGroup X x₀)) : C(D.Realization, X) :=
  let p : FundamentalGroup X x₀ → Path x₀ x₀ := fun γ ↦
    Quotient.out (s := Path.Homotopic.setoid x₀ x₀) (FundamentalGroup.toPath γ)
  liftCells ⟨Sum.elim (fun _ ↦ x₀) (Sum.elim (fun a ↦ p (ℓ.edge a.1) a.2)
      fun a ↦ p (ℓ.loop a.1).exists_rep.choose a.2),
    continuous_const.sumElim
      ((continuous_prod_of_discrete_left.2 fun e ↦ (p (ℓ.edge e)).continuous).sumElim
      (continuous_prod_of_discrete_left.2 fun l ↦ (p (ℓ.loop l).exists_rep.choose).continuous))⟩
    fun _ _ h ↦ by
    cases h with
    | src e => exact (p _).source
    | tgt e => exact (p _).target
    | loop l => exact (p _).source.trans (p _).target.symm

/-- The graph in `X` realising a `π₁(X, x₀)`-labelled graph `D`: the graph of `D` mapped by
`SikoraGraph.Labelling.realizeMap`, labels read in Mathlib's `FundamentalGroup X x₀` (composition
order, the order of the concatenation product).
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, p. 11.
Catalogue: qt-def-graphs-in-gn-labeled-by-group-elements-and-conjugacy-classes. -/
def LabelledGraphRep.realize (D : LabelledGraphRep (FundamentalGroup X x₀) n) :
    GraphRep X n :=
  ⟨D.graph, D.isGn, D.label.realizeMap⟩

variable (n) in
/-- The realisation `𝒢_n(π₁(X, x₀)) → 𝒢_n(X)`: a labelled graph goes to its graph with vertices at
`x₀`, each edge along a loop representing its label and each loop along a loop representing its
conjugacy class (`LabelledGraphRep.realize`), evaluated at a representative of the class. Labels
are read in Mathlib's `FundamentalGroup X x₀`, whose product `γ * δ` traverses `δ` first, as in
the concatenation product and the arc decompositions.
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, p. 11.
Catalogue: qt-def-graphs-in-gn-labeled-by-group-elements-and-conjugacy-classes. -/
def LabelledGn.realize (c : LabelledGn (FundamentalGroup X x₀) n) : GraphIn X n :=
  Quot.mk _ c.out.realize

/-- The height in `X × I` of a vertex of a relative graph: `0` at the source `s`, `1` at the sink
`t`, `1/2` at every other vertex.
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, p. 13.
Catalogue: qt-def-graphs-in-gn-labeled-by-group-elements-and-conjugacy-classes-2. -/
def LabelledRelGraphRep.height {G : Type u} [Group G] (D : LabelledRelGraphRep G n) :
    D.graph.V → unitInterval := by
  classical
  exact fun v ↦ if v = D.s then 0 else if v = D.t then 1 else ⟨1 / 2, by constructor <;> norm_num⟩

/-- The map `|D| → X × I` of a `π₁(X, x₀)`-labelled relative graph: a vertex `v` to
`(x₀, height v)` (so `s` to `(x₀, 0)` and `t` to `(x₀, 1)`), an edge labelled `γ` from `u` to `v`
to `τ ↦ (p τ, (1 - τ) height u + τ height v)` for a loop `p` at `x₀` representing `γ`, and a loop
labelled `c` to `τ ↦ (q τ, 1/2)` for a loop `q` at `x₀` representing a chosen element of `c`.
Labels are read in Mathlib's `FundamentalGroup X x₀`, whose product `γ * δ = [δ · γ]` traverses
`δ` first: the merged edge of `D₁ * D₂` (`LabelledRelGraphRep.IsConcat`), labelled `g₁ g₂`, runs
along `g₂` and then `g₁`, as it does in the graph. The field's `π₁(X, x₀)`
(`FundamentalGroup.Concat`, whose product is taken in the opposite order) would read the label
backwards.
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, p. 13.
Catalogue: qt-def-graphs-in-gn-labeled-by-group-elements-and-conjugacy-classes-2. -/
def LabelledRelGraphRep.realizeMap (D : LabelledRelGraphRep (FundamentalGroup X x₀) n) :
    C(D.graph.Realization, X × unitInterval) :=
  let p : FundamentalGroup X x₀ → Path x₀ x₀ := fun γ ↦
    Quotient.out (s := Path.Homotopic.setoid x₀ x₀) (FundamentalGroup.toPath γ)
  let ht : D.graph.E × unitInterval → unitInterval := fun a ↦
    ⟨(1 - (a.2 : ℝ)) * D.height (D.graph.src a.1) + (a.2 : ℝ) * D.height (D.graph.tgt a.1),
      convex_Icc (0 : ℝ) 1 (D.height _).2 (D.height _).2 (sub_nonneg.2 a.2.2.2) a.2.2.1
        (sub_add_cancel 1 _)⟩
  liftCells ⟨Sum.elim (fun v ↦ (x₀, D.height v))
      (Sum.elim (fun a ↦ (p (D.label.edge a.1) a.2, ht a)) fun a ↦
        (p (D.label.loop a.1).exists_rep.choose a.2, ⟨1 / 2, by constructor <;> norm_num⟩)),
    continuous_of_discreteTopology.sumElim
      ((continuous_prod_of_discrete_left.2 fun e ↦ (p (D.label.edge e)).continuous.prodMk
        (Continuous.subtype_mk (by fun_prop) _)).sumElim
      (continuous_prod_of_discrete_left.2 fun l ↦
        (p (D.label.loop l).exists_rep.choose).continuous.prodMk continuous_const))⟩
    fun _ _ h ↦ by
      cases h with
      | src e => exact Prod.ext (p _).source (Subtype.ext (by
          simp only [one_div, ContinuousMap.coe_mk, Sum.elim_inr, Sum.elim_inl, Path.source,
            Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, Subtype.coe_eta, ht]))
      | tgt e => exact Prod.ext (p _).target (Subtype.ext (by
          simp only [one_div, ContinuousMap.coe_mk, Sum.elim_inr, Sum.elim_inl, Path.target,
            Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, Subtype.coe_eta, ht]))
      | loop l => exact Prod.ext ((p _).source.trans (p _).target.symm) rfl

/-- The relative graph in `X × I` realising a `π₁(X, x₀)`-labelled relative graph `D`, labels read
in Mathlib's `FundamentalGroup X x₀` (composition order, that of the concatenation product).
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, p. 13.
Catalogue: qt-def-graphs-in-gn-labeled-by-group-elements-and-conjugacy-classes-2. -/
def LabelledRelGraphRep.realize (D : LabelledRelGraphRep (FundamentalGroup X x₀) n) :
    RelGraphRep X x₀ n where
  graph := D.graph
  s := D.s
  t := D.t
  isGnPrime := D.isGnPrime
  map := D.realizeMap
  map_s := by
    change (x₀, D.height D.s) = (x₀, 0)
    simp only [height, ↓reduceIte]
  map_t := by
    obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (D.isGnPrime.sink.1.symm ▸ one_ne_zero)
    have hst : D.t ≠ D.s := fun h ↦ D.isGnPrime.source.2 e (h ▸ he)
    change (x₀, D.height D.t) = (x₀, 1)
    simp only [height, hst, ↓reduceIte]

variable (n) in
/-- The realisation `𝒢_n'(π₁(X, x₀)) → 𝒢_n(X, x₀)`: a labelled relative graph goes to its graph in
`X × I` with `s` at `(x₀, 0)`, `t` at `(x₀, 1)`, each edge over a loop representing its label and
each loop over a loop representing its conjugacy class (`LabelledRelGraphRep.realize`),
evaluated at a representative of the class. Labels are read in Mathlib's `FundamentalGroup X x₀`
(with its product `γ * δ`), the order of the concatenation product, in which the merged
edge of `D₁ * D₂` is labelled `g₁ g₂` and traverses `g₂` first; the edge labelled `γ` realises to
`E_{op γ}` in the field's `π₁(X, x₀) = FundamentalGroup.Concat X x₀`.
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, p. 13.
Catalogue: qt-def-graphs-in-gn-labeled-by-group-elements-and-conjugacy-classes-2. -/
def LabelledGnPrime.realize (c : LabelledGnPrime (FundamentalGroup X x₀) n) :
    RelGraphIn X x₀ n :=
  Quot.mk _ c.out.realize

end Realization

variable (R : Type v) [CommRing R] (n : ℕ)

/-- `V* ⊗ V = End V = M_n(R)` for `V = Rⁿ` with its standard basis: `φ ⊗ v ↦ (x ↦ φ(x) v)`, then
the matrix in the standard basis, so `eⁱ ⊗ e_j` goes to the matrix unit `E_{ji}`.
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, p. 13.
Catalogue: qt-def-canonical-isomorphism-v-tensor-v-end-v. -/
def dualTensorMatrixEquiv :
    Module.Dual R (Fin n → R) ⊗[R] (Fin n → R) ≃ₗ[R] Matrix (Fin n) (Fin n) R :=
  (dualTensorHomEquiv R (Fin n → R) (Fin n → R)).trans LinearMap.toMatrix'

/-- The bracket `[v₁, …, v_n] = Det(v₁, …, v_n)` in the standard basis, an element of `Λⁿ V*`.
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, p. 16.
Catalogue: qt-not-bracket-of-classical-invariant-theory. -/
def bracket : (Fin n → R) [⋀^Fin n]→ₗ[R] R := (Pi.basisFun R (Fin n)).det

/-- The dual bracket `[φ₁, …, φ_n]* = Det(φ₁, …, φ_n)` in the dual basis, an element of `Λⁿ V`.
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, p. 16.
Catalogue: qt-not-bracket-of-classical-invariant-theory. -/
def dualBracket : Module.Dual R (Fin n → R) [⋀^Fin n]→ₗ[R] R :=
  (Pi.basisFun R (Fin n)).dualBasis.det

variable {R n} {G : Type u} [Group G]

/-- A decomposition of a labelled graph into arcs: each edge cut into a nonempty sequence of arcs
(listed from its beginning), each loop into a nonempty cyclic sequence, with labels whose product,
later arcs on the left as in the concatenation product, is the label of the edge (for a loop, lies
in its class); the remaining pieces are the vertices of the graph, its sources and sinks.
See more: Sikora, SL_n-character varieties as spaces of graphs, §4, unnumbered, pp. 13–14.
Catalogue: qt-con-decomposition-of-a-labeled-graph-into-arcs-sources-and-sinks. -/
structure SikoraGraph.Labelling.ArcDecomposition {D : SikoraGraph} (ℓ : D.Labelling G) where
  /-- The labels of the arcs of an edge, from its beginning. -/
  edgeArcs : D.E → List G
  /-- The labels of the arcs of a loop, from a cut point. -/
  loopArcs : D.L → List G
  edgeArcs_ne_nil : ∀ e, edgeArcs e ≠ []
  loopArcs_ne_nil : ∀ l, loopArcs l ≠ []
  edge_prod : ∀ e, (edgeArcs e).reverse.prod = ℓ.edge e
  loop_prod : ∀ l, ConjClasses.mk (loopArcs l).reverse.prod = ℓ.loop l

variable (R n) in
open scoped Classical in
/-- The coefficient, at the index assignment `f` of the half-edges, of the alternating tensor
`Σ_σ ε(σ) e_{σ1} ⊗ ⋯ ⊗ e_{σn}` at the beginnings (`b = false`) or its dual at the ends
(`b = true`) of the edges at `v`, the `k`-th factor on the half-edge numbered `k`; `1` if no
half-edge of that kind meets `v`. The vertex tensor is the product over both kinds.
See more: Sikora, SL_n-character varieties as spaces of graphs, (4.5).
Catalogue: qt-con-tensor-evaluation-functions-theta-gn-g-to-mn-r-and-theta-gn. -/
def SikoraGraph.vertexTensor (D : SikoraGraph) (v : D.V) (f : D.E × Bool → Fin n) : R :=
  ∏ b : Bool, if ∃ e, D.vertexOf (e, b) = v then ∑ σ : Equiv.Perm (Fin n),
    if ∀ e, D.vertexOf (e, b) = v → ∃ k : Fin n, D.incidenceIndex (e, b) = k + 1 ∧ f (e, b) = σ k
    then ((Equiv.Perm.sign σ : ℤ) : R) else 0 else 1

/-- The full contraction of the tensor network of `D` cut into one arc per edge and loop: each
edge `e` contributes `ρ(g_e)` at (index at its end, index at its beginning), each loop the trace of
`ρ` at its class, each vertex `v` the tensor `w v`; summed over index assignments of half-edges.
See more: Sikora, SL_n-character varieties as spaces of graphs, (4.5).
Catalogue: qt-con-tensor-evaluation-functions-theta-gn-g-to-mn-r-and-theta-gn. -/
def SikoraGraph.Labelling.contract {D : SikoraGraph} (ℓ : D.Labelling G) (ρ : G →* SL(n, R))
    (w : D.V → (D.E × Bool → Fin n) → R) : R :=
  (∏ᶠ l, Matrix.trace (ρ (ℓ.loop l).exists_rep.choose : Matrix (Fin n) (Fin n) R)) *
    ∑ᶠ f : D.E × Bool → Fin n,
      (∏ᶠ e, (ρ (ℓ.edge e) : Matrix (Fin n) (Fin n) R) (f (e, true)) (f (e, false))) *
        ∏ᶠ v, w v f

open scoped Classical in
/-- The full contraction of `T(D₀)` for the arc decomposition `D₀ = d`: one index for each end of
each arc (`true` its end, `false` its beginning), `ρ(g)` at (index at its end, index at its
beginning) on an arc labelled `g`, the contraction `V ⊗ V* → R` (a Kronecker delta) at each cut
point joining the end of an arc to the beginning of the next one (cyclically along a loop), and
the vertex tensor `w v` at each vertex `v`, read at the beginning of the first arc and at the end
of the last arc of each edge. A loop meets no vertex, so its arcs are contracted on their own.
See more: Sikora, SL_n-character varieties as spaces of graphs, (4.5).
Catalogue: qt-con-tensor-evaluation-functions-theta-gn-g-to-mn-r-and-theta-gn. -/
def SikoraGraph.Labelling.ArcDecomposition.contract {D : SikoraGraph} {ℓ : D.Labelling G}
    (d : ℓ.ArcDecomposition) (ρ : G →* SL(n, R)) (w : D.V → (D.E × Bool → Fin n) → R) : R :=
  (∏ᶠ l, ∑ᶠ b : Fin (d.loopArcs l).length × Bool → Fin n, ∏ i,
      (ρ (d.loopArcs l)[i] : Matrix (Fin n) (Fin n) R) (b (i, true)) (b (i, false)) *
        if b (i, true) = b (finRotate _ i, false) then 1 else 0) *
    ∑ᶠ a : (Σ e, Fin (d.edgeArcs e).length) × Bool → Fin n,
      (∏ᶠ x : Σ e, Fin (d.edgeArcs e).length,
        (ρ (d.edgeArcs x.1)[x.2] : Matrix (Fin n) (Fin n) R) (a (x, true)) (a (x, false)) *
          if h : x.2.val + 1 < (d.edgeArcs x.1).length then
            (if a (x, true) = a (⟨x.1, ⟨x.2.val + 1, h⟩⟩, false) then 1 else 0) else 1) *
        ∏ᶠ v, w v fun h ↦ bif h.2
          then a (⟨h.1, ⟨(d.edgeArcs h.1).length - 1,
            Nat.sub_lt (List.length_pos_of_ne_nil (d.edgeArcs_ne_nil h.1)) one_pos⟩⟩, true)
          else a (⟨h.1, ⟨0, List.length_pos_of_ne_nil (d.edgeArcs_ne_nil h.1)⟩⟩, false)

/-- `θ(D) ∈ R` for a representative `D` of `𝒢_n(G)`: the contraction with vertex tensors.
See more: Sikora, SL_n-character varieties as spaces of graphs, (4.5).
Catalogue: qt-con-tensor-evaluation-functions-theta-gn-g-to-mn-r-and-theta-gn. -/
def LabelledGraphRep.tensorEval (ρ : G →* SL(n, R)) (D : LabelledGraphRep G n) : R :=
  D.label.contract ρ (D.graph.vertexTensor R n)

open scoped Classical in
/-- `Θ(D) ∈ M_n(R)` for a representative `D` of `𝒢_n'(G)`: the `(i, j)` entry is the contraction
with the index `j` fixed at the source `s` and `i` at the sink `t`.
See more: Sikora, SL_n-character varieties as spaces of graphs, (4.5).
Catalogue: qt-con-tensor-evaluation-functions-theta-gn-g-to-mn-r-and-theta-gn. -/
def LabelledRelGraphRep.tensorEval (ρ : G →* SL(n, R)) (D : LabelledRelGraphRep G n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ D.label.contract ρ fun v f ↦
    if v = D.s then (if ∀ e, D.graph.src e = D.s → f (e, false) = j then 1 else 0)
    else if v = D.t then (if ∀ e, D.graph.tgt e = D.t → f (e, true) = i then 1 else 0)
    else D.graph.vertexTensor R n v f

/-- `θ : 𝒢_n(G) → R`, evaluated at a representative of the class.
See more: Sikora, SL_n-character varieties as spaces of graphs, (4.5).
Catalogue: qt-con-tensor-evaluation-functions-theta-gn-g-to-mn-r-and-theta-gn. -/
def LabelledGn.tensorEval (ρ : G →* SL(n, R)) (c : LabelledGn G n) : R := c.out.tensorEval ρ

/-- `Θ : 𝒢_n'(G) → M_n(R)`, evaluated at a representative of the class.
See more: Sikora, SL_n-character varieties as spaces of graphs, (4.5).
Catalogue: qt-con-tensor-evaluation-functions-theta-gn-g-to-mn-r-and-theta-gn. -/
def LabelledGnPrime.tensorEval (ρ : G →* SL(n, R)) (c : LabelledGnPrime G n) :
    Matrix (Fin n) (Fin n) R :=
  c.out.tensorEval ρ

end Skein

end
