import Canon.Topology.Knot.Khovanov.ResolutionConfiguration

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) (1 : ℝ)

namespace Khovanov.ResolutionConfiguration

/-- A surgery `s_{A'}(D)` of a resolution configuration `D` along a set `A'` of its arcs, with its
choices as data: the resulting configuration `result`, and, for each arc `A` of `A'`, an embedded
band `band A` (a closed rectangle `[0, 1] × [-1, 1]` in `S²`) whose core `t ↦ band A (t, 0)`
parametrises the arc `A`, and whose short ends `nbhd A i` (at `t = cond i 1 0`) are the deleted
sub-arcs about the two endpoints of `A`. The sub-arcs are closed, each lies on one circle of `D`,
they are pairwise disjoint, and each holds no endpoint of an arc of `D` but the end of its own core.
Each band meets the circles of `D` exactly in its short ends and misses the other arcs; the bands
are pairwise disjoint. The circles of the result, taken together, consist of the circles of `D`
less the open short ends (their end points kept), together with the long edges `s = ±1` of the
bands (the parallel translates). The arcs of the result correspond to the arcs of `D` not in `A'`,
by an order isomorphism with the induced order that commutes with the arcs as subsets of `S²`.
Ours, not the source's: taking `A'` as a set of arc indices.

See more: Lipshitz–Sarkar, A Khovanov stable homotopy type, §2, Definition 2.5 (pdf p. 8).
Catalogue: qt-def-surgery-of-a-resolution-configuration. -/
structure Surgery (D : ResolutionConfiguration) (A' : Set (Fin D.index)) where
  /-- The resolution configuration `s_{A'}(D)` produced by the surgery. -/
  result : ResolutionConfiguration
  /-- The deleted sub-arc about the endpoint `cond i 1 0` of the core of the arc `A`. -/
  nbhd : A' → Bool → Set S2
  /-- The band along the arc `A`: a map of the rectangle `[0, 1] × [-1, 1]` into `S²`. -/
  band : A' → unitInterval × Set.Icc (-1 : ℝ) 1 → S2
  /-- Each band is a topological embedding. -/
  band_isEmbedding : ∀ A, Topology.IsEmbedding (band A)
  /-- The core `s = 0` of the band along `A` is the arc `A`. -/
  band_core : ∀ A, Set.range (fun t => band A (t, ⟨0, by norm_num, by norm_num⟩)) = D.arcs A.1
  /-- The deleted sub-arcs are the short ends of the bands. -/
  nbhd_eq : ∀ A i, nbhd A i = band A '' ({cond i 1 0} ×ˢ Set.univ)
  /-- Each deleted sub-arc lies on one circle of `D`. -/
  nbhd_sub : ∀ A i, ∃ C ∈ D.circles, nbhd A i ⊆ C
  /-- The deleted sub-arcs are pairwise disjoint. -/
  nbhd_disjoint : Pairwise (Function.onFun Disjoint fun p : A' × Bool => nbhd p.1 p.2)
  /-- A deleted sub-arc holds no endpoint of an arc of `D` but the end of its own core. -/
  nbhd_ends : ∀ A i (B : Fin D.index), ∀ x ∈ {p ∈ D.arcs B | IsPreconnected (D.arcs B \ {p})},
    x ∈ nbhd A i → B = A.1 ∧ x = band A (cond i 1 0, ⟨0, by norm_num, by norm_num⟩)
  /-- Each band meets the circles of `D` exactly in its short ends. -/
  band_meet_circles : ∀ A, band A ⁻¹' ⋃₀ D.circles = {x | x.1 = 0 ∨ x.1 = 1}
  /-- The bands are pairwise disjoint. -/
  band_disjoint : Pairwise (Function.onFun Disjoint fun A => Set.range (band A))
  /-- Each band misses the arcs of `D` other than its own. -/
  band_misses_arcs : ∀ A (B : Fin D.index), B ≠ A.1 → Disjoint (Set.range (band A)) (D.arcs B)
  /-- The circles of the result, as a union: the circles of `D` less the open short ends, together
  with the long edges of the bands. -/
  circles_eq : ⋃₀ result.circles =
    (⋃₀ D.circles \ ⋃ A, ⋃ i, band A '' ({cond i 1 0} ×ˢ {s | s.1 ≠ -1 ∧ s.1 ≠ 1})) ∪
      ⋃ A, band A '' (Set.univ ×ˢ {s | s.1 = -1 ∨ s.1 = 1})
  /-- The arcs of the result are the arcs of `D` not in `A'`, in the induced order. -/
  arcs_eq : Fin result.index ≃o {A : Fin D.index // A ∉ A'}
  /-- The identification of the arcs commutes with the arcs as subsets of `S²`. -/
  arc_eq : ∀ a, result.arcs a = D.arcs (arcs_eq a).1

end Khovanov.ResolutionConfiguration
