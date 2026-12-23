import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Set.Pairwise.Basic

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) (1 : ℝ)

namespace Khovanov

/-- A resolution configuration `D`: a set `Z(D)` of pairwise-disjoint embedded circles in `S²` and
a totally ordered collection `A(D)` of disjoint embedded arcs in `S²` with `A(D) ∩ Z(D) = ∂A(D)`.

Readings ours, not the source's: (D1) finiteness of `Z(D)` and of `A(D)` is not printed and is an
added hypothesis; (D2) embedded is read topologically and no tangent data is carried; (D3) the
order on the arcs is the numbering of pdf p. 5, the order of `Fin index`. `S²` is the unit sphere
in `ℝ³`; circles and arcs are subsets of `S²`, images of embeddings of `Circle` and of `[0, 1]`;
disjoint arcs are disjoint together with their endpoints; `∂A` is the set of points of `A` whose
removal leaves `A` connected. The empty configuration (no circles, index 0) is allowed.

See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.1 (pdf p. 5).
Catalogue: qt-aux-resolution-configuration. -/
structure ResolutionConfiguration where
  /-- The circles `Z(D)`, as subsets of `S²`. -/
  circles : Set (Set S2)
  /-- Finitely many circles (an added hypothesis, D1). -/
  finite_circles : circles.Finite
  /-- Each circle is the image of a topological embedding of the circle. -/
  isEmbedding_circles : ∀ C ∈ circles, ∃ f : Circle → S2, Topology.IsEmbedding f ∧ Set.range f = C
  /-- The circles are pairwise disjoint. -/
  pairwiseDisjoint_circles : circles.PairwiseDisjoint id
  /-- The index `ind(D)`: the number of arcs of `D`.

  See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, after Definition 2.1 (pdf p. 5).
  Catalogue: qt-aux-index-of-a-resolution-configuration. -/
  index : ℕ
  /-- The arcs `A(D)`, numbered in their total order. -/
  arcs : Fin index → Set S2
  /-- Each arc is the image of a topological embedding of the unit interval. -/
  isEmbedding_arcs : ∀ i, ∃ g : unitInterval → S2, Topology.IsEmbedding g ∧ Set.range g = arcs i
  /-- Distinct arcs are disjoint, endpoints included. -/
  pairwise_disjoint_arcs : Pairwise (fun i j => Disjoint (arcs i) (arcs j))
  /-- `A(D) ∩ Z(D) = ∂A(D)`, for the unions of the arcs and of the circles. -/
  inter_eq_endpoints :
    (⋃ i, arcs i) ∩ ⋃₀ circles = ⋃ i, {x ∈ arcs i | IsPreconnected (arcs i \ {x})}

namespace ResolutionConfiguration

/-- The core `c(D)`: `D` with every circle deleted that is disjoint from all the arcs; the arcs and
their order are kept (D4). That the result is again a resolution configuration is proved here.

See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.4 (pdf p. 6).
Catalogue: qt-aux-core-of-a-resolution-configuration. -/
def core (D : ResolutionConfiguration) : ResolutionConfiguration where
  circles := {C ∈ D.circles | ∃ i, (C ∩ D.arcs i).Nonempty}
  finite_circles := D.finite_circles.subset (Set.sep_subset _ _)
  isEmbedding_circles C hC := D.isEmbedding_circles C hC.1
  pairwiseDisjoint_circles := D.pairwiseDisjoint_circles.subset (Set.sep_subset _ _)
  index := D.index
  arcs := D.arcs
  isEmbedding_arcs := D.isEmbedding_arcs
  pairwise_disjoint_arcs := D.pairwise_disjoint_arcs
  inter_eq_endpoints := by
    refine Eq.trans (Set.ext fun x => ?_) D.inter_eq_endpoints
    simp only [Set.mem_inter_iff, Set.mem_sUnion, Set.mem_sep_iff]
    constructor
    · rintro ⟨hA, C, ⟨hC, -⟩, hx⟩
      exact ⟨hA, C, hC, hx⟩
    · rintro ⟨hA, C, hC, hx⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hA
      exact ⟨hA, C, ⟨hC, i, x, hx, hi⟩, hx⟩

/-- `D` is basic: every circle of `Z(D)` intersects (has non-empty intersection with) some arc of
`A(D)`.

See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.4 (pdf p. 6).
Catalogue: qt-aux-basic-resolution-configuration. -/
def IsBasic (D : ResolutionConfiguration) : Prop :=
  ∀ C ∈ D.circles, ∃ i, (C ∩ D.arcs i).Nonempty

/-- `E` is a surgery of `D` along the set `A'` of arcs (a relation, ours, in place of the printed
`s_{A'}(D)`). The arcs of `E` are, as subsets, the arcs of `D` not in `A'`, in the induced order
(ours). Each arc of `A'` carries a band: an embedded square whose middle line is the arc, meeting
`Z(D)` exactly in its two vertical sides and meeting no other arc; the bands are pairwise disjoint.
The union of the circles of `E` is `Z(D)` minus the open vertical sides together with the
horizontal sides; only that union is fixed (the band model, ours).

See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
Catalogue: qt-aux-surgery-of-a-resolution-configuration. -/
def IsSurgery (D : ResolutionConfiguration) (A' : Finset (Fin D.index))
    (E : ResolutionConfiguration) : Prop :=
  (∃ e : Fin E.index ≃o {i : Fin D.index // i ∉ A'}, ∀ j, E.arcs j = D.arcs (e j)) ∧
  ∃ b : Fin D.index → unitInterval × unitInterval → S2,
    (∀ i ∈ A', Topology.IsEmbedding (b i)) ∧
    (∀ i ∈ A', b i '' {p | (p.2 : ℝ) = 1 / 2} = D.arcs i) ∧
    (∀ i ∈ A', Set.range (b i) ∩ ⋃₀ D.circles = b i '' {p | (p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1}) ∧
    (∀ i ∈ A', ∀ j, j ≠ i → Disjoint (Set.range (b i)) (D.arcs j)) ∧
    (∀ i ∈ A', ∀ j ∈ A', i ≠ j → Disjoint (Set.range (b i)) (Set.range (b j))) ∧
    ⋃₀ E.circles =
      (⋃₀ D.circles \ ⋃ i ∈ A', b i ''
        {p | ((p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1) ∧ 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) ∪
      ⋃ i ∈ A', b i '' {p | (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1}

/-- `E` is a maximal surgery of `D`: a surgery along all the arcs of `D` (a relation, ours, in
place of the printed `s(D)`).

See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, after Definition 2.5 (pdf p. 8).
Catalogue: qt-aux-maximal-surgery-of-a-resolution-configuration. -/
def IsMaximalSurgery (D E : ResolutionConfiguration) : Prop :=
  D.IsSurgery Finset.univ E

/-- `D` is a ladybug configuration: `D` has index 2 and is basic (clauses, ours), `Z(D)` is a single
circle `Z`, and `∂A₁`, `∂A₂` are linked in `Z`, read (ours) as: the two endpoints of `A₂` lie in
different connected components of `Z \ ∂A₁`. `A₁` is the first arc in the order, `A₂` the second.

See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §5.4, Definition 5.6 (pdf p. 40).
Catalogue: qt-aux-ladybug-configuration. -/
def IsLadybug (D : ResolutionConfiguration) : Prop :=
  ∃ h : D.index = 2, D.IsBasic ∧ ∃ Z, D.circles = {Z} ∧
    ∀ x ∈ {p ∈ D.arcs ⟨1, by omega⟩ | IsPreconnected (D.arcs ⟨1, by omega⟩ \ {p})},
    ∀ y ∈ {p ∈ D.arcs ⟨1, by omega⟩ | IsPreconnected (D.arcs ⟨1, by omega⟩ \ {p})}, x ≠ y →
      connectedComponentIn
          (Z \ {p ∈ D.arcs ⟨0, by omega⟩ | IsPreconnected (D.arcs ⟨0, by omega⟩ \ {p})}) x ≠
        connectedComponentIn
          (Z \ {p ∈ D.arcs ⟨0, by omega⟩ | IsPreconnected (D.arcs ⟨0, by omega⟩ \ {p})}) y

end ResolutionConfiguration

end Khovanov
