import Canon.Tangle.IsotopicPlaneDiagram
import Canon.Tangle.Diagram.Sanity

/-!
# Tests for plane diagrams of tangles and their isotopies

* The relation is `TangleB.DiagramIsotopic`; a tangle is related to itself exactly when its
  projection is generic, that is, when it has a plane diagram.
* Examples: the crossings, with any directions of their strands; the straight strand and the bent
  strand, two different subsets of the box joined by an isotopy of diagrams.
* Non-examples: a strand with a cusp, two strands with a tangency and three strands through one
  point of the plane have no plane diagram; the two crossings have the same projection and
  different crossing data; a strand with a curl and a straight strand, and two strands before and
  after a finger move, are isotopic tangles in generic position whose plane diagrams are not
  isotopic; two vertical strands over different points are joined by generic tangles, but not
  with fixed end points.
* The relation is symmetric and transitive; it keeps the end points, the number of crossings and
  the isotopy class of the tangle; a tangle in generic position and one with the same projection
  and the same crossing data are related.
-/

namespace TangleB

open Set

variable {a c : ℕ} {T T' T'' : TangleB a c}

/-! ### The general notion -/

/-- The relation is isotopy of plane diagrams, `TangleB.DiagramIsotopic`: tangles with isotopic
plane diagrams are in generic position. -/
theorem hasIsotopicPlaneDiagram_iff_diagramIsotopic :
    T.HasIsotopicPlaneDiagram T' ↔ T.DiagramIsotopic T' :=
  ⟨fun h => h.2.2, fun h => ⟨h.hasGenericProjection.1, h.hasGenericProjection.2, h⟩⟩

/-- A tangle has a plane diagram exactly when its projection is generic: the relation holds
between a tangle and itself if and only if the projection of the tangle has no cusps, no
tangencies and no triple points. -/
theorem hasIsotopicPlaneDiagram_self_iff :
    T.HasIsotopicPlaneDiagram T ↔ T.HasGenericProjection :=
  ⟨fun h => h.1, fun h => ⟨h, h, diagramIsotopic_refl h⟩⟩

/-! ### Examples -/

/-- Example. The elementary crossings `X₊` and `X₋`, with any directions of their strands, have
plane diagrams, and the diagram does not depend on the directions. -/
theorem hasIsotopicPlaneDiagram_crossing_reverse (pos up₀ up₁ : Bool) :
    (crossing pos true true).HasIsotopicPlaneDiagram (crossing pos up₀ up₁) :=
  hasIsotopicPlaneDiagram_iff_diagramIsotopic.2 (diagramIsotopic_crossing_reverse pos up₀ up₁)

/-- Example. The straight strand and the bent strand are different subsets of the box, and their
plane diagrams are isotopic: the family of bent strands is an isotopy of diagrams. -/
theorem hasIsotopicPlaneDiagram_bentStrand :
    (bentStrand 0).HasIsotopicPlaneDiagram (bentStrand 1) ∧
      (bentStrand 0).carrier ≠ (bentStrand 1).carrier :=
  ⟨hasIsotopicPlaneDiagram_iff_diagramIsotopic.2 diagramIsotopic_bentStrand,
    carrier_bentStrand_ne⟩

/-! ### Counterexamples -/

/-- Counterexample. A strand whose projection has a cusp has no plane diagram. -/
theorem not_hasIsotopicPlaneDiagram_cuspTangle :
    ¬ cuspTangle.HasIsotopicPlaneDiagram cuspTangle :=
  fun h => not_hasGenericProjection_cuspTangle h.1

/-- Counterexample. Two strands whose projections are tangent have no plane diagram. -/
theorem not_hasIsotopicPlaneDiagram_tangentTangle :
    ¬ tangentTangle.HasIsotopicPlaneDiagram tangentTangle :=
  fun h => not_hasGenericProjection_tangentTangle h.1

/-- Counterexample. Three strands that pass over one point of the plane have no plane diagram. -/
theorem not_hasIsotopicPlaneDiagram_tripleTangle :
    ¬ tripleTangle.HasIsotopicPlaneDiagram tripleTangle :=
  fun h => not_hasGenericProjection_tripleTangle h.1

/-- Counterexample. **The crossing data are part of a plane diagram.**  The crossings `X₊` and
`X₋` have the same projection to the `(x, z)`-plane, and over its double point the strand from the
lower left end point is in front in `X₊` and behind in `X₋`; their plane diagrams are not
isotopic. -/
theorem not_hasIsotopicPlaneDiagram_crossing :
    proj '' (crossing true true true).carrier = proj '' (crossing false true true).carrier ∧
      ¬ (crossing true true true).HasIsotopicPlaneDiagram (crossing false true true) :=
  ⟨(crossing_proj_eq_not_diagramIsotopic true true true true).1,
    fun h => (crossing_proj_eq_not_diagramIsotopic true true true true).2.2.2 h.2.2⟩

/-- Counterexample. **Every member of the family has a generic projection.**  The straight strand
and the strand with a curl are in generic position and are isotopic as tangles, with fixed end
points; their plane diagrams are not isotopic, since the crossing of the curl cannot be removed
without passing through a cusp. -/
theorem not_hasIsotopicPlaneDiagram_curlTangle (pos : Bool) :
    ¬ (curlTangle false pos).HasIsotopicPlaneDiagram (curlTangle true pos) :=
  fun h => not_diagramIsotopic_curlTangle pos h.2.2

/-- Counterexample. Two strands before and after a finger move, which pushes the first strand
across the second one, are in generic position and isotopic with fixed end points; their plane
diagrams are not isotopic, since the family passes through a tangency. -/
theorem not_hasIsotopicPlaneDiagram_fingerStrands :
    ¬ (fingerStrands 0).HasIsotopicPlaneDiagram (fingerStrands 1) :=
  fun h => not_diagramIsotopic_fingerStrands.2.2.2.2.2.2.2 h.2.2

/-- Counterexample. **The end points stay fixed.**  Two vertical strands over different points of
the bottom line do not have isotopic plane diagrams. -/
theorem not_hasIsotopicPlaneDiagram_slidingStrand :
    ¬ (slidingStrand 0).HasIsotopicPlaneDiagram (slidingStrand 1) :=
  fun h => not_diagramIsotopic_slidingStrand h.2.2

/-! ### Properties -/

/-- Isotopy of plane diagrams is symmetric. -/
theorem HasIsotopicPlaneDiagram.symm (h : T.HasIsotopicPlaneDiagram T') :
    T'.HasIsotopicPlaneDiagram T :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Isotopy of plane diagrams is transitive: with the two previous facts it is an equivalence
relation on the tangles in generic position. -/
theorem HasIsotopicPlaneDiagram.trans (h : T.HasIsotopicPlaneDiagram T')
    (h' : T'.HasIsotopicPlaneDiagram T'') : T.HasIsotopicPlaneDiagram T'' :=
  ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩

/-- The plane diagram does not depend on the parametrisation: a tangle in generic position and a
tangle with the same image in the same box have isotopic plane diagrams. -/
theorem hasIsotopicPlaneDiagram_of_carrier_eq (hT : T.HasGenericProjection)
    (hw : T.width = T'.width) (hh : T.height = T'.height) (hc : T.carrier = T'.carrier) :
    T.HasIsotopicPlaneDiagram T' :=
  hasIsotopicPlaneDiagram_iff_diagramIsotopic.2 (diagramIsotopic_of_carrier_eq hT hw hh hc)

/-- **One diagram gives one isotopy class.**  A tangle in generic position and a tangle in the
same box with the same projection to the `(x, z)`-plane, parameter by parameter, and the same
order of the `y`-coordinates at every double point have isotopic plane diagrams. -/
theorem hasIsotopicPlaneDiagram_of_same_projection
    (hT : T.HasGenericProjection) (hw : T.width = T'.width) (hh : T.height = T'.height)
    (hpa : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, proj (T'.arc i t) = proj (T.arc i t))
    (hpc : ∀ j t, proj (T'.circle j t) = proj (T.circle j t))
    (haa : ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      proj (T.arc i t) = proj (T.arc i' t') →
        ((T.arc i t).2.1 < (T.arc i' t').2.1 ↔ (T'.arc i t).2.1 < (T'.arc i' t').2.1))
    (hcc : ∀ j j' t t', proj (T.circle j t) = proj (T.circle j' t') →
      ((T.circle j t).2.1 < (T.circle j' t').2.1 ↔
        (T'.circle j t).2.1 < (T'.circle j' t').2.1))
    (hac : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t', proj (T.arc i t) = proj (T.circle j t') →
      ((T.arc i t).2.1 < (T.circle j t').2.1 ↔ (T'.arc i t).2.1 < (T'.circle j t').2.1)) :
    T.HasIsotopicPlaneDiagram T' :=
  hasIsotopicPlaneDiagram_iff_diagramIsotopic.2
    (diagramIsotopic_of_same_projection hT hw hh hpa hpc haa hcc hac)

/-- Tangles with isotopic plane diagrams have the same end points and the same number of
crossings. -/
theorem HasIsotopicPlaneDiagram.range_endPoint_encard_crossings
    (h : T.HasIsotopicPlaneDiagram T') :
    range T.endPoint = range T'.endPoint ∧ T.crossings.encard = T'.crossings.encard :=
  ⟨h.2.2.range_endPoint, diagramIsotopic_encard_crossings_eq h.2.2⟩

/-- Tangles with isotopic plane diagrams are isotopic: the first is isotopic with fixed end
points to a tangle with the image of the second. -/
theorem HasIsotopicPlaneDiagram.fixedEndIsotopic_carrier (h : T.HasIsotopicPlaneDiagram T') :
    ∃ S : TangleB a c, S.carrier = T'.carrier ∧ T.FixedEndIsotopic S :=
  h.2.2.fixedEndIsotopic_carrier

end TangleB
