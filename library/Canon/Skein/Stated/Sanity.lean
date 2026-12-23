/-
Tests for the stated skein module: the standard pictures and the defining relations.
-/
import Canon.Skein.Stated
import Canon.Lemmas.Skein.RelatorAlgebra
import Canon.Lemmas.Skein.ReturnArc
import Canon.Lemmas.Skein.ExchangeIsotopy
import Canon.Lemmas.Skein.ExchangeLoopIsotopy
import Canon.Lemmas.Skein.TangleEnds
import Canon.Lemmas.Skein.StatedEndWeight
import Canon.Lemmas.Skein.RibbonGrid
import Canon.Lemmas.Skein.PuncturedEndWeight
import Canon.Lemmas.Skein.ThreeEdges
import Canon.Lemmas.Skein.BigonTrianglePair
import Canon.Lemmas.Skein.BigonTriangleStateExchange
import Canon.Lemmas.Skein.PuncturedAnnulus
import Canon.Lemmas.Skein.StatedBaseChange
import Canon.Lemmas.Skein.BoundaryOrder
import Canon.Lemmas.Skein.BigonCapProduct
import Canon.Lemmas.Skein.BigonTriangleEndWeight
import Canon.Lemmas.Skein.StatedInsertion
import Canon.Lemmas.Skein.BigonCounitExists
import Canon.Lemmas.Skein.BigonBasis
import Canon.Lemmas.Skein.ReflectedReturnArc
import Canon.Lemmas.Skein.StatedDisjointSum
import Canon.Lemmas.Skein.BigonIso
import Canon.Lemmas.Skein.Cut.HeightExchange
import Canon.Lemmas.Skein.InterleavedArcs
import Canon.Lemmas.Skein.InterleavedExchange
import Canon.Lemmas.Skein.LoopInReturnArc
import Canon.Lemmas.Skein.LoopPairs
import Canon.Lemmas.Skein.MeridianLoop
import Canon.Lemmas.Skein.HalfPlaneDiagrams
import Canon.Lemmas.Skein.EmptyWeight
import Mathlib.Data.ZMod.Basic

/-!
# Tests for `Skein.StatedSkein`

The standard pictures of the boundary relations are checked point by point: the two ends, the
trivial arc, the two strands and the cap.  The standard orientation of the half-plane is that of the
outward normal followed by the direction of decreasing `x₁`, in which the boundary line runs from
the lower end to the upper end of the pictures.  The defining relations are then read as equations
in the stated skein module, and each boundary relation is shown on tangles of the thickened
half-plane: a trivial arc, and an arc and a loop related by an exchange of states.  Together with
two isotopies they give the value `-q^(-5/2)` of the trivial arc whose higher end has the state `-`
and whose lower end has the state `+`.  Whatever the chart through which a boundary relation of
the half-plane is read, its higher end lies later in the direction of the boundary than its
lower end: a chart cannot mirror the pictures.

The last section gives lower bounds.  When `3 = 0` and `r² = -1` in the ring of coefficients, as
in the field with nine elements, the end weight of a stated tangle is a linear form on the stated
skein module of the half-plane.  It shows that the empty tangle and a loop have non-zero
classes, that two trivial arcs with the same bands and different states have different classes,
and that the coefficients of the trivial arc relation and of the state exchange relation are the
only possible ones.

Two punctured bordered surfaces follow; the half-plane itself is a closed disc without one
boundary point.  The half-plane without the origin has two boundary edges: it is the bigon, a
closed disc without two boundary points; the arc around the origin joins the two boundary edges,
and its class is not zero for any of its four states, at the same parameter.  The half-plane
without two boundary points has three boundary edges: it is the ideal triangle, a closed disc
without three boundary points; two arcs end on the middle edge, and the two diagrams in which one
or the other of these two ends is the higher one have different classes, at the same parameter,
where `q = -1`.

These lower bounds pass to the generic parameter.  The ring `ℤ[T;T⁻¹]` of Laurent polynomials
maps to `𝔽₃[i]` by `T ↦ i`, and a ring homomorphism that respects the parameters induces a
semilinear map of stated skein modules that keeps the classes of stated tangles.  So over
`ℤ[T;T⁻¹]` at `r = T`, where `q = T²` is not a root of unity, the classes named above are again
different from zero or from one another.

The height exchange move of the source (Lemma 2.4) is proved for every ring of coefficients on a
second ideal triangle, the strip `[0, 1] × ℝ` without a point of its right edge: two parallel arcs
have two consecutive ends on the left edge.  When these have the same state, the diagram in
which they are in negative order is `q⁻¹` times the diagram in which they are in positive order.
When the first along the edge has the state `+` and the second the state `-`, the two diagrams
satisfy the relation (20) of the source, with a cap on its right side; for the two states in the
other order the factor is `q`, and when `q² = 1` it is `q` for all states.  The proofs use the
skein relation at a crossing, the trivial arc relation and the state exchange relation, so they
tie the order of the heights on a boundary edge to the sign of a crossing.  The classes in
these relations are not zero and the two orders have different classes, when `3 = 0` and
`r² = -1` and at the generic parameter, and over a field with `3 = 0` and `r² = -1` the factor
`q⁻¹` for equal states is the only possible one.

On the strip itself, a bigon, the trivial arc at the left edge is compared with the same arc in
negative order (Lemma 2.3, relation (18)): the second is `-q³` times the first, for all four
choices of the states of its ends.  The product of the source, by stacking, is well defined on
the stated skein module; the class of the empty tangle is its unit and the classes of two
tangles multiply to the class of their stack, which fixes the normalisation of the class of a
tangle.  The two stacks of two arcs of the strip without a point are the two diagrams of the
height exchange move, so the two arcs commute at `q = 1` for all states.  An injective chart at
a boundary point induces a linear map from the stated skein module of the half-plane, which
carries the value `-q^(-5/2)` of the trivial arc with the states `-`, `+` to every surface, and
this value holds as a local relation, next to any tangle.

The counit of the bigon is a linear form on the stated skein module of the strip with the value
`1` on the empty tangle and on every family of parallel arcs with equal states on the two sides,
and the value `0` on the other families of parallel arcs; it exists over every ring of
coefficients and for every parameter.  So no scalar other than `0` kills the class of the empty
tangle of the bigon, wherever the parameter lies, and over `ℤ[T;T⁻¹]` at `r = T` the trivial arc
in negative order does not have the values of the trivial arc in positive order: the trivial arc
relation holds in one of the two height orders only.

A surface with a closed boundary component is not a punctured bordered surface, and the source
remarks that the relations are then not consistent unless `q² = 1`.  This is shown on the closed
annulus without two points of its outer circle: two radial arcs with the same state on the inner
circle, which is a closed boundary component, have a class `x` with `(q² - 1) x = 0`, so the
class vanishes as soon as `q² - 1` is invertible.

The quotient map from the skein module of tangles imposes the boundary relations, and its kernel
is the image of the submodule of relations; for the half-plane it is not injective when
`q + q⁻¹ = 1`, as over `ℤ/13` with `r = 2`, whereas it is injective for a surface without
boundary.

The standard trivial arc of the half-plane is compared with its image under the reflection
`h ↦ 1 - h` of the heights, each end keeping its state.  The two have different classes over
every ring in which `q ≠ 1`: the class of a stated tangle keeps the order of the heights of its
ends, and a decreasing change of heights does not preserve it.  The comparison uses a linear
form on the stated skein module of the half-plane, which exists over every ring and for every
parameter: it has the value `1` on the empty tangle, so that no scalar other than `0` kills the
class of the empty tangle of the half-plane, and on the reflected arc it has the values of the
trivial arc in negative order.

Last, the stated skein module of a disjoint union of two surfaces is the tensor product of
their stated skein modules, by the one linear equivalence that sends the tensor product of the
classes of two stated tangles to the class of their union; and every smooth injective
orientation-preserving map of surfaces that sends boundary to boundary and keeps the boundary
components apart induces a linear map of stated skein modules, which sends the class of a stated
tangle to the class of its image.  The height exchange move holds in a chart of any oriented
surface, next to any tangle: the relations (19), (20) and (21) of the source express two strands
with consecutive ends in negative order through the strands in positive order and the cap.
The stated skein algebra of the bigon is `O_{q²}(SL(2))`, over
every ring and for every parameter: it is free, two of its arcs satisfy the rule
`b a = q² a b` and the quantum determinant relation, in which the class of the empty tangle is
the unit, it is commutative when `q² = 1`, and it is not commutative at a generic parameter.

The trivial arc relation is imposed only on an arc whose two ends are consecutive in the order
of the heights.  A second arc of the half-plane, outside the standard half-disc, has one end
between the two ends of the standard trivial arc; the two arcs together are then not `q^(-1/2)`
times the second arc: when `3 = 0` and `r² = -1` the only possible factor is `-r⁻¹`.

The state exchange relation, too, is imposed only at two consecutive ends.  Next to the second
arc, the arc and the loop of the exchange of states have the shape of the relation, but an end
of the second arc stands between the two ends that are exchanged; the three tangles then do not
satisfy the state exchange relation: when `3 = 0` and `r² = -1` the only possible coefficient of
the loop is `-r⁻¹`.

A trivial arc is added beside a tangle, not on it and not linked with it: the standard trivial
arc is not the union of a loop lying on its own ribbon with a trivial arc, and the arc together
with a loop around it is not the union of that loop with a trivial arc.  An exchange of states changes nothing but the
two labels and the piece inside the half-ball: a further loop in the third tangle, inside the
half-ball or outside it, or other bands in the second tangle, spoil it.
-/

namespace Skein.StatedSanity

open Set
open scoped Manifold ContDiff

/-! ### The standard pictures -/

/-- The point `(a, b)` of the half-plane `{x₀ ≥ 0}`, for `a ≥ 0`. -/
abbrev hp (a b : ℝ) (h : 0 ≤ a) : EuclideanHalfSpace 2 :=
  ⟨!₂[a, b], by simpa using h⟩

/-- The boundary point `(0, 0)` lies in the standard half-disc. -/
theorem origin_mem_standardHalfDisc : hp 0 0 le_rfl ∈ standardHalfDisc := by
  intro k
  fin_cases k <;> norm_num

/-- The point `(4, 0)` lies outside the standard half-disc. -/
theorem far_notMem_standardHalfDisc : hp 4 0 (by norm_num) ∉ standardHalfDisc := by
  intro h
  have := h 0
  norm_num at this

/-- The standard half-disc is the rectangle `0 ≤ x₀ ≤ 3`, `-3 ≤ x₁ ≤ 3`. -/
theorem mem_standardHalfDisc_iff (x : EuclideanHalfSpace 2) :
    x ∈ standardHalfDisc ↔ x.1 0 ≤ 3 ∧ -3 ≤ x.1 1 ∧ x.1 1 ≤ 3 := by
  have h0 : 0 ≤ x.1 0 := x.2
  change (∀ k, |x.1 k| ≤ 3) ↔ _
  rw [Fin.forall_fin_two, abs_le, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.2, h2.1, h2.2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by linarith, h1⟩, h2, h3⟩

/-- The corner `(3, 3)` at height `3` lies in the standard half-ball. -/
theorem corner_mem_standardHalfBall :
    (hp 3 3 (by norm_num), (3 : ℝ)) ∈ standardHalfBall := by
  refine ⟨?_, by norm_num, le_rfl⟩
  intro k
  fin_cases k <;> norm_num

/-- The point over the origin at height `4` lies outside the standard half-ball. -/
theorem high_notMem_standardHalfBall : (hp 0 0 le_rfl, (4 : ℝ)) ∉ standardHalfBall := by
  rintro ⟨-, -, h⟩
  norm_num at h

/-- The upper end lies over the boundary point `(0, -1)`, around height `1`. -/
theorem middle_mem_upperEnd : (hp 0 (-1) le_rfl, (1 : ℝ)) ∈ upperEnd := by
  norm_num

/-- The upper end reaches height `5/4`. -/
theorem top_mem_upperEnd : (hp 0 (-1) le_rfl, (5 / 4 : ℝ)) ∈ upperEnd := by
  norm_num

/-- The upper end does not reach height `1/2`. -/
theorem half_notMem_upperEnd : (hp 0 (-1) le_rfl, (1 / 2 : ℝ)) ∉ upperEnd := by
  norm_num [abs_of_neg]

/-- The lower end lies over the boundary point `(0, 1)`, around height `0`. -/
theorem middle_mem_lowerEnd : (hp 0 1 le_rfl, (0 : ℝ)) ∈ lowerEnd := by
  norm_num

/-- The lower end does not reach height `1/2`. -/
theorem half_notMem_lowerEnd : (hp 0 1 le_rfl, (1 / 2 : ℝ)) ∉ lowerEnd := by
  norm_num [abs_of_pos]

/-- The upper end lies over the point `(0, -1)` and the lower end over the point `(0, 1)`: the
boundary of the half-plane being oriented downwards, the upper end comes after the lower end. -/
theorem upperEnd_after_lowerEnd (p q : EuclideanHalfSpace 2 × ℝ) (hp : p ∈ upperEnd)
    (hq : q ∈ lowerEnd) : p.1.1 0 = 0 ∧ q.1.1 0 = 0 ∧ p.1.1 1 < q.1.1 1 := by
  obtain ⟨h1, h2, -⟩ := hp
  obtain ⟨h3, h4, -⟩ := hq
  exact ⟨h1, h3, by rw [h2, h4]; norm_num⟩

/-- Every point of the upper end is higher than every point of the lower end. -/
theorem lowerEnd_below_upperEnd (p q : EuclideanHalfSpace 2 × ℝ) (hp : p ∈ upperEnd)
    (hq : q ∈ lowerEnd) : q.2 < p.2 := by
  obtain ⟨-, -, h1⟩ := hp
  obtain ⟨-, -, h2⟩ := hq
  rw [abs_le] at h1 h2
  linarith [h1.1, h2.2]

/-- **The boundary of the half-plane is oriented from the lower end to the upper end.**  The
standard orientation of the half-plane `{x₀ ≥ 0}` is at every point the orientation of the basis
`(-e₀, -e₁)`: the outward normal `-e₀` followed by the vector `-e₁`.  With the outward normal
first, the boundary line is therefore oriented in the direction of decreasing `x₁`, which leads
from the lower end of the standard pictures, over `(0, 1)`, to their upper end, over `(0, -1)`:
the two ends are in positive order. -/
theorem halfPlaneOrientation_outward_first (x : EuclideanHalfSpace 2) :
    ∃ b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      b 0 = !₂[-1, 0] ∧ b 1 = !₂[0, -1] ∧
      halfPlaneOrientation.toFun x = Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm) b.orientation := by
  refine ⟨(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.unitsSMul fun _ => -1, ?_, ?_, ?_⟩
  · rw [Module.Basis.unitsSMul_apply]
    ext i
    fin_cases i <;> simp
  · rw [Module.Basis.unitsSMul_apply]
    ext i
    fin_cases i <;> simp
  · change Orientation.reindex ℝ _ _ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation = _
    rw [Module.Basis.orientation_unitsSMul]
    simp

/-- The other direction of the boundary line is not the positive one: a basis formed by the
outward normal `-e₀` followed by the vector `e₁`, which points in the direction of increasing
`x₁`, from the upper end of the standard pictures to their lower end, does not have the standard
orientation of the half-plane. -/
theorem halfPlaneOrientation_ne_of_increasing (x : EuclideanHalfSpace 2)
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (h0 : b 0 = !₂[-1, 0])
    (h1 : b 1 = !₂[0, 1]) :
    halfPlaneOrientation.toFun x ≠ Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm) b.orientation := by
  have hb : b = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.unitsSMul
      (Function.update 1 0 (-1)) := by
    refine Module.Basis.eq_of_apply_eq fun i => ?_
    rw [Module.Basis.unitsSMul_apply]
    fin_cases i
    · rw [show b ((fun i => i) ⟨0, by decide⟩) = b 0 from rfl, h0]
      ext j
      fin_cases j <;> simp
    · rw [show b ((fun i => i) ⟨1, by decide⟩) = b 1 from rfl, h1]
      ext j
      fin_cases j <;> simp
  rw [hb, Module.Basis.orientation_unitsSMul]
  change Orientation.reindex ℝ _ _ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation ≠ _
  intro h
  have h2 := congrArg (Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm).symm) h
  simp at h2
  rw [Module.Ray.units_smul_of_neg _ (by norm_num)] at h2
  exact Module.Ray.ne_neg_self _ h2

/-- The trivial arc starts over the boundary point `(0, -1)` at height `1`. -/
theorem start_mem_returnArc : (hp 0 (-1) le_rfl, (1 : ℝ)) ∈ returnArc := by
  norm_num

/-- The trivial arc turns back over the point `(1/4, 0)` at height `1/2`. -/
theorem apex_mem_returnArc : (hp (1 / 4) 0 (by norm_num), (1 / 2 : ℝ)) ∈ returnArc := by
  norm_num

/-- The trivial arc stops over the boundary point `(0, 1)` at height `0`. -/
theorem stop_mem_returnArc : (hp 0 1 le_rfl, (0 : ℝ)) ∈ returnArc := by
  norm_num

/-- The point `(1, 0)` at height `1/2` is not on the trivial arc. -/
theorem far_notMem_returnArc : (hp 1 0 zero_le_one, (1 / 2 : ℝ)) ∉ returnArc := by
  norm_num

/-- The trivial arc contains the upper end and the lower end. -/
theorem ends_subset_returnArc : upperEnd ∪ lowerEnd ⊆ returnArc := by
  rintro p (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
  · refine ⟨by rw [h1, h2]; norm_num, ?_⟩
    rw [h2]
    norm_num
    exact h3
  · refine ⟨by rw [h1, h2]; norm_num, ?_⟩
    rw [h2]
    norm_num
    exact h3

/-- The trivial arc meets the boundary of the thickened half-plane exactly in its two ends. -/
theorem returnArc_boundary (p : EuclideanHalfSpace 2 × ℝ) (hp : p ∈ returnArc)
    (h0 : p.1.1 0 = 0) : p ∈ upperEnd ∪ lowerEnd := by
  obtain ⟨h1, h2⟩ := hp
  rw [h0] at h1
  have h3 : (p.1.1 1 + 1) * (p.1.1 1 - 1) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h
  · have h4 : p.1.1 1 = -1 := by linarith
    left
    refine ⟨h0, h4, ?_⟩
    rw [h4] at h2
    norm_num at h2
    exact h2
  · have h4 : p.1.1 1 = 1 := by linarith
    right
    refine ⟨h0, h4, ?_⟩
    rw [h4] at h2
    norm_num at h2
    exact h2

/-- The trivial arc lies in the standard half-ball. -/
theorem returnArc_subset_standardHalfBall : returnArc ⊆ standardHalfBall := by
  rintro p ⟨h1, h2⟩
  have h0 : 0 ≤ p.1.1 0 := p.1.2
  rw [abs_le] at h2
  have hx : p.1.1 1 ^ 2 ≤ 1 := by linarith
  have hx' : |p.1.1 1| ≤ 1 := by
    rw [← abs_one, ← sq_le_sq]
    simpa using hx
  rw [abs_le] at hx'
  refine ⟨(mem_standardHalfDisc_iff _).2 ⟨?_, by linarith [hx'.1], by linarith [hx'.2]⟩,
    by linarith [hx'.2, h2.1], by linarith [hx'.1, h2.2]⟩
  nlinarith [sq_nonneg (p.1.1 1)]

/-- The first of the two strands ends over the boundary point `(0, -1)` at height `1`. -/
theorem start_mem_endStrands : (hp 0 (-1) le_rfl, (1 : ℝ)) ∈ endStrands := by
  left
  norm_num

/-- The first of the two strands has come down to height `0` over the point `(1, -1)`. -/
theorem down_mem_endStrands : (hp 1 (-1) zero_le_one, (0 : ℝ)) ∈ endStrands := by
  left
  norm_num

/-- The second of the two strands ends over the boundary point `(0, 1)` at height `0`. -/
theorem stop_mem_endStrands : (hp 0 1 le_rfl, (0 : ℝ)) ∈ endStrands := by
  right
  norm_num

/-- Over the boundary point `(0, -1)` the first strand is not at height `0`. -/
theorem low_notMem_endStrands : (hp 0 (-1) le_rfl, (0 : ℝ)) ∉ endStrands := by
  norm_num

/-- The two strands meet the boundary of the thickened half-plane exactly in the two ends. -/
theorem endStrands_boundary (p : EuclideanHalfSpace 2 × ℝ) (hp : p ∈ endStrands)
    (h0 : p.1.1 0 = 0) : p ∈ upperEnd ∪ lowerEnd := by
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [h0, sub_zero, Real.smoothTransition.one_of_one_le le_rfl] at h2
    exact ⟨h0, h1, h2⟩
  · exact Or.inr ⟨h0, h1, h2⟩

/-- Away from the boundary, where `x₀ ≥ 1`, the two strands run at height `0` over the lines
`x₁ = -1` and `x₁ = 1`. -/
theorem mem_endStrands_far (p : EuclideanHalfSpace 2 × ℝ) (h : 1 ≤ p.1.1 0) :
    p ∈ endStrands ↔ (p.1.1 1 = -1 ∨ p.1.1 1 = 1) ∧ |p.2| ≤ 1 / 4 := by
  have hz : Real.smoothTransition (1 - p.1.1 0) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp only [mem_union, mem_ofPred_eq, hz, sub_zero]
  tauto

/-- The cap passes over the point `(2, 1)` at height `0`. -/
theorem right_mem_endCap : (hp 2 1 (by norm_num), (0 : ℝ)) ∈ endCap := by
  norm_num

/-- The cap passes over the point `(2, -1)` at height `0`. -/
theorem left_mem_endCap : (hp 2 (-1) (by norm_num), (0 : ℝ)) ∈ endCap := by
  norm_num

/-- The smooth transition function takes the value `1/2` at `1/2`. -/
theorem smoothTransition_half : Real.smoothTransition (1 / 2) = 1 / 2 := by
  have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hpos : 0 < expNegInvGlue (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
  unfold Real.smoothTransition
  rw [h]
  field_simp
  ring

/-- The cap turns back over the point `(3/2, 0)`. -/
theorem apex_mem_endCap : (hp (3 / 2) 0 (by norm_num), (0 : ℝ)) ∈ endCap := by
  have h : (2 : ℝ) - 3 / 2 = 1 / 2 := by norm_num
  refine ⟨?_, by norm_num⟩
  change (0 : ℝ) * 0 + 2 * Real.smoothTransition (2 - 3 / 2) = 1
  rw [h, smoothTransition_half]
  norm_num

/-- The cap does not meet the boundary of the thickened half-plane. -/
theorem endCap_boundary (p : EuclideanHalfSpace 2 × ℝ) (hp : p ∈ endCap) : p.1.1 0 ≠ 0 := by
  intro h0
  obtain ⟨h1, -⟩ := hp
  rw [h0, sub_zero, Real.smoothTransition.one_of_one_le (by norm_num)] at h1
  nlinarith [mul_self_nonneg (p.1.1 1)]

/-- Where `x₀ ≥ 2` the cap coincides with the two strands. -/
theorem mem_endCap_far (p : EuclideanHalfSpace 2 × ℝ) (h : 2 ≤ p.1.1 0) :
    p ∈ endCap ↔ p ∈ endStrands := by
  rw [mem_endStrands_far p (by linarith)]
  have hz : Real.smoothTransition (2 - p.1.1 0) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp only [mem_ofPred_eq, hz, mul_zero, add_zero]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have : (p.1.1 1 + 1) * (p.1.1 1 - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro ⟨h1 | h1, h2⟩ <;> exact ⟨by rw [h1]; norm_num, h2⟩

/-- The cap stays in the region `x₀ ≥ 1`: it turns back before reaching the boundary. -/
theorem endCap_far (p : EuclideanHalfSpace 2 × ℝ) (hp : p ∈ endCap) : 1 ≤ p.1.1 0 := by
  obtain ⟨h1, -⟩ := hp
  by_contra hlt
  rw [Real.smoothTransition.one_of_one_le (by linarith)] at h1
  nlinarith [mul_self_nonneg (p.1.1 1)]

/-! ### Changes of heights and consecutive ends -/

/-- The identity is a change of heights. -/
theorem isHeightChange_id : IsHeightChange id :=
  ⟨contDiff_id, fun h => by simp⟩

/-- Reversing the heights is not a change of heights. -/
theorem not_isHeightChange_neg : ¬IsHeightChange fun h : ℝ => -h := by
  rintro ⟨-, h⟩
  have := h 0
  simp at this
  linarith

/-- A change of heights is strictly increasing: it keeps the order of the heights. -/
theorem IsHeightChange.strictMono {f : ℝ → ℝ} (hf : IsHeightChange f) : StrictMono f :=
  strictMono_of_deriv_pos hf.2

section NoEndBetween

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A boundary point of `B` over the boundary component of `x` whose height lies between the
height of a point of `V` and the height of a point of `U` separates `V` from `U`. -/
theorem not_noEndBetween {B V U : Set (S × ℝ)} {x : S} {p q q' : S × ℝ} (hp : p ∈ B)
    (hb : p.1 ∈ I.boundary S)
    (hc : connectedComponentIn (I.boundary S) p.1 = connectedComponentIn (I.boundary S) x)
    (hq : q ∈ V) (hq' : q' ∈ U) (h1 : q.2 ≤ p.2) (h2 : p.2 ≤ q'.2) : ¬NoEndBetween I B x V U :=
  fun h => h p hp hb hc q hq q' hq' ⟨h1, h2⟩

/-- A set all of whose points are lower than every point of `V` does not separate `V` from
`U`. -/
theorem noEndBetween_of_below {B V U : Set (S × ℝ)} (x : S)
    (h : ∀ p ∈ B, ∀ q ∈ V, p.2 < q.2) : NoEndBetween I B x V U :=
  fun p hp _ _ q hq _ _ hh => absurd hh.1 (not_le.2 (h p hp q hq))

/-- A set all of whose points are higher than every point of `U` does not separate `V` from
`U`. -/
theorem noEndBetween_of_above {B V U : Set (S × ℝ)} (x : S)
    (h : ∀ p ∈ B, ∀ q' ∈ U, q'.2 < p.2) : NoEndBetween I B x V U :=
  fun p hp _ _ _ _ q' hq' hh => absurd hh.2 (not_le.2 (h p hp q' hq'))

end NoEndBetween

/-- Adding two ends with distinct labels: the ends labelled `μ` gain the first new end. -/
theorem addEnds_left {M L : Type*} (e : L → Set M) (U V : Set M) (μ ν : L) (h : ν ≠ μ) :
    addEnds e U V μ ν μ = e μ ∪ U := by
  ext p
  simp [addEnds, h]

/-- Adding two ends with distinct labels: the ends labelled `ν` gain the second new end. -/
theorem addEnds_right {M L : Type*} (e : L → Set M) (U V : Set M) (μ ν : L) (h : μ ≠ ν) :
    addEnds e U V μ ν ν = e ν ∪ V := by
  ext p
  simp [addEnds, h]

/-- Adding two ends with the same label: the ends with this label gain both new ends. -/
theorem addEnds_same {M L : Type*} (e : L → Set M) (U V : Set M) (μ : L) :
    addEnds e U V μ μ μ = e μ ∪ U ∪ V := by
  ext p
  simp [addEnds]

/-- Adding two ends does not change the ends with any other label. -/
theorem addEnds_other {M L : Type*} (e : L → Set M) (U V : Set M) (μ ν l : L) (h : μ ≠ l)
    (h' : ν ≠ l) : addEnds e U V μ ν l = e l := by
  ext p
  simp [addEnds, h, h']

/-! ### The defining relations, read in the stated skein module -/

section Relations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)

/-- Isotopic stated tangles have the same class in the stated skein module. -/
theorem mk_eq_of_isotopic {T T' : StatedTangle I (I.boundary S) ℤˣ} (h : T.IsotopicB T') :
    StatedSkein.mk o R r T = StatedSkein.mk o R r T' := by
  unfold StatedSkein.mk
  rw [Quot.sound h]

/-- The skein relation: `T₊ = q T₀ + q⁻¹ T∞` with `q = r²`. -/
theorem mk_skeinTriple {Tp T0 Ti : StatedTangle I (I.boundary S) ℤˣ}
    (h : StatedTangle.IsSkeinTriple o Tp T0 Ti) :
    StatedSkein.mk o R r Tp =
      ((r ^ 2 : Rˣ) : R) • StatedSkein.mk o R r T0 +
        (((r ^ 2)⁻¹ : Rˣ) : R) • StatedSkein.mk o R r Ti := by
  have key : StatedSkein.mk o R r Tp - ((r ^ 2 : Rˣ) : R) • StatedSkein.mk o R r T0 -
      (((r ^ 2)⁻¹ : Rˣ) : R) • StatedSkein.mk o R r Ti = 0 :=
    (Submodule.Quotient.mk_eq_zero (statedSkeinSubmodule o R r)).2
      (Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inl ⟨Tp, T0, Ti, h, rfl⟩)))))
  exact sub_eq_zero.1 ((sub_sub _ _ _).symm.trans key)

/-- The trivial loop relation: `T ⊔ O = -(q² + q⁻²) T` with `q = r²`. -/
theorem mk_trivialLoop {T T' : StatedTangle I (I.boundary S) ℤˣ}
    (h : StatedTangle.IsTrivialLoopUnion o T T') :
    StatedSkein.mk o R r T' =
      -((((r ^ 2 : Rˣ) : R) * ((r ^ 2 : Rˣ) : R) +
        (((r ^ 2)⁻¹ : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R)) • StatedSkein.mk o R r T) := by
  have key : StatedSkein.mk o R r T' +
      (((r ^ 2 : Rˣ) : R) * ((r ^ 2 : Rˣ) : R) +
        (((r ^ 2)⁻¹ : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R)) • StatedSkein.mk o R r T = 0 :=
    (Submodule.Quotient.mk_eq_zero (statedSkeinSubmodule o R r)).2
      (Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inr ⟨T, T', h, rfl⟩)))))
  exact eq_neg_of_add_eq_zero_left key

/-- A trivial arc whose higher end has the state `+` and whose lower end has the state `-` has
the value `q^(-1/2) = r⁻¹`. -/
theorem mk_trivialArc_pos_neg {T T' : StatedTangle I (I.boundary S) ℤˣ}
    (h : StatedTangle.IsTrivialArcUnion o 1 (-1) T T') :
    StatedSkein.mk o R r T' = ((r⁻¹ : Rˣ) : R) • StatedSkein.mk o R r T :=
  sub_eq_zero.1 ((Submodule.Quotient.mk_eq_zero (statedSkeinSubmodule o R r)).2
    (Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨T, T', h, rfl⟩)))))

/-- A trivial arc both of whose ends have the state `+` has the value `0`. -/
theorem mk_trivialArc_pos_pos {T T' : StatedTangle I (I.boundary S) ℤˣ}
    (h : StatedTangle.IsTrivialArcUnion o 1 1 T T') : StatedSkein.mk o R r T' = 0 :=
  (Submodule.Quotient.mk_eq_zero (statedSkeinSubmodule o R r)).2
    (Submodule.subset_span (Or.inl (Or.inr ⟨T, T', Or.inl h, rfl⟩)))

/-- A trivial arc both of whose ends have the state `-` has the value `0`. -/
theorem mk_trivialArc_neg_neg {T T' : StatedTangle I (I.boundary S) ℤˣ}
    (h : StatedTangle.IsTrivialArcUnion o (-1) (-1) T T') : StatedSkein.mk o R r T' = 0 :=
  (Submodule.Quotient.mk_eq_zero (statedSkeinSubmodule o R r)).2
    (Submodule.subset_span (Or.inl (Or.inr ⟨T, T', Or.inr h, rfl⟩)))

/-- The state exchange relation: `T₁ = q² T₂ + q^(-1/2) T₃`, where `T₁` has the state `-` on the
higher and `+` on the lower of two consecutive ends, `T₂` has the two states exchanged and `T₃`
has a cap in place of the two strands; here `q² = r⁴` and `q^(-1/2) = r⁻¹`. -/
theorem mk_stateExchange {T₁ T₂ T₃ : StatedTangle I (I.boundary S) ℤˣ}
    (h : StatedTangle.IsStateExchange o (-1) 1 T₁ T₂ T₃) :
    StatedSkein.mk o R r T₁ =
      ((r ^ 4 : Rˣ) : R) • StatedSkein.mk o R r T₂ +
        ((r⁻¹ : Rˣ) : R) • StatedSkein.mk o R r T₃ := by
  have key : StatedSkein.mk o R r T₁ - ((r ^ 4 : Rˣ) : R) • StatedSkein.mk o R r T₂ -
      ((r⁻¹ : Rˣ) : R) • StatedSkein.mk o R r T₃ = 0 :=
    (Submodule.Quotient.mk_eq_zero (statedSkeinSubmodule o R r)).2
      (Submodule.subset_span (Or.inr ⟨T₁, T₂, T₃, h, rfl⟩))
  exact sub_eq_zero.1 ((sub_sub _ _ _).symm.trans key)

/-- The skein relations of tangles at `q = r²` are among the relations of the stated skein
module. -/
theorem tangleSkeinSubmodule_le :
    TangleSkein.relSubmodule o (I.boundary S) ℤˣ R (r ^ 2) ≤ statedSkeinSubmodule o R r :=
  Submodule.span_mono fun _ hx => Or.inl (Or.inl (Or.inl hx))

/-- An element of the free module on the isotopy classes vanishes in the stated skein module
exactly when it lies in the submodule of relations. -/
theorem mkQ_eq_zero_iff (x : StatedTangle.Class I (I.boundary S) ℤˣ →₀ R) :
    (Submodule.Quotient.mk x : StatedSkein o R r) = 0 ↔ x ∈ statedSkeinSubmodule o R r :=
  Submodule.Quotient.mk_eq_zero _

omit [FiniteDimensional ℝ E] in
/-- A chart at a boundary point needs a boundary point: a surface without boundary has none. -/
theorem not_isOrientedHalfDisc_of_boundary_eq_empty (h : I.boundary S = ∅)
    (ψ : EuclideanHalfSpace 2 → S) : ¬IsOrientedHalfDisc o ψ := by
  rintro ⟨-, -, -, hb⟩
  have h0 : ψ 0 ∈ I.boundary S := (hb 0).2 rfl
  rw [h] at h0
  exact h0

/-- **Surfaces without boundary.**  If the surface has no boundary there are no boundary
relations: the relations of the stated skein module are the skein relations of tangles at
`q = r²`, so the stated skein module is the skein module of framed links. -/
theorem statedSkeinSubmodule_eq_of_boundary_eq_empty (h : I.boundary S = ∅) :
    statedSkeinSubmodule o R r = TangleSkein.relSubmodule o (I.boundary S) ℤˣ R (r ^ 2) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (tangleSkeinSubmodule_le o R r)
  rintro x (((hx | ⟨T, T', ⟨ψ, f, hψ, -⟩, -⟩) | ⟨T, T', hT, -⟩) | ⟨T₁, T₂, T₃, ⟨ψ, f, hψ, -⟩, -⟩)
  · exact Submodule.subset_span hx
  · exact absurd hψ (not_isOrientedHalfDisc_of_boundary_eq_empty o h ψ)
  · rcases hT with ⟨ψ, f, hψ, -⟩ | ⟨ψ, f, hψ, -⟩ <;>
      exact absurd hψ (not_isOrientedHalfDisc_of_boundary_eq_empty o h ψ)
  · exact absurd hψ (not_isOrientedHalfDisc_of_boundary_eq_empty o h ψ)

/-- For a surface without boundary the quotient map from the skein module of tangles onto the
stated skein module is injective, hence bijective. -/
theorem ofTangleSkein_injective_of_boundary_eq_empty (h : I.boundary S = ∅) :
    Function.Injective (StatedSkein.ofTangleSkein o R r) := by
  rw [← LinearMap.ker_eq_bot]
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  induction x using Submodule.Quotient.induction_on with | _ y =>
  have h1 : (Submodule.Quotient.mk y : StatedSkein o R r) = 0 := hx
  rw [Submodule.Quotient.mk_eq_zero, statedSkeinSubmodule_eq_of_boundary_eq_empty o R r h] at h1
  exact (Submodule.Quotient.mk_eq_zero _).2 h1

/-- The quotient map from the skein module of stated tangles sends the class of a stated tangle
to its class. -/
theorem ofTangleSkein_mk (T : StatedTangle I (I.boundary S) ℤˣ) :
    StatedSkein.ofTangleSkein o R r (TangleSkein.mk o (I.boundary S) ℤˣ R (r ^ 2) T) =
      StatedSkein.mk o R r T :=
  rfl

/-- The classes of the stated tangles span the stated skein module. -/
theorem span_range_mk : Submodule.span R (Set.range (StatedSkein.mk o R r)) = ⊤ := by
  refine eq_top_iff.2 (le_trans
    (RelatorAlgebra.span_range_mk_single (statedSkeinSubmodule o R r)).ge
    (Submodule.span_mono ?_))
  rintro _ ⟨q, rfl⟩
  induction q using Quot.ind with | _ T =>
  exact ⟨T, rfl⟩

/-- The quotient map from the skein module of stated tangles onto the stated skein module is
surjective: the stated skein module is a quotient of the module without boundary relations. -/
theorem ofTangleSkein_surjective : Function.Surjective (StatedSkein.ofTangleSkein o R r) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_range_mk o R r, Submodule.span_le]
  rintro _ ⟨T, rfl⟩
  exact ⟨_, ofTangleSkein_mk o R r T⟩

/-- **Other dimensions.**  If the dimension of `S` is not two, the thickening `S × ℝ` has no
oriented coordinate ball and `S` has no chart at a boundary point, so there is no relation at
all: the submodule of relations is zero. -/
theorem statedSkeinSubmodule_eq_bot_of_finrank_ne (h : Module.finrank ℝ E ≠ 2) :
    statedSkeinSubmodule o R r = ⊥ := by
  rw [statedSkeinSubmodule, Submodule.span_eq_bot]
  have hball : ∀ φ : EuclideanSpace ℝ (Fin 3) → S × ℝ,
      ¬IsOrientedBall (thickenedOrientation o) φ := by
    rintro φ ⟨-, hφ, -⟩
    obtain ⟨A, -, -⟩ := hφ 0
    have h1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ (E × ℝ) :=
      A.finrank_eq
    rw [finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_self] at h1
    omega
  have hdisc : ∀ ψ : EuclideanHalfSpace 2 → S, ¬IsOrientedHalfDisc o ψ := by
    rintro ψ ⟨-, hψ, -⟩
    obtain ⟨A, -, -⟩ := hψ 0
    have h1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Module.finrank ℝ E := A.finrank_eq
    rw [finrank_euclideanSpace_fin] at h1
    exact h h1.symm
  rintro x ((((⟨Tp, T0, Ti, ⟨φ, hφ, -⟩, -⟩ | ⟨T, T', ⟨φ, hφ, -⟩, -⟩) |
    ⟨T, T', ⟨ψ, f, hψ, -⟩, -⟩) | ⟨T, T', (⟨ψ, f, hψ, -⟩ | ⟨ψ, f, hψ, -⟩), -⟩) |
    ⟨T₁, T₂, T₃, ⟨ψ, f, hψ, -⟩, -⟩)
  · exact absurd hφ (hball φ)
  · exact absurd hφ (hball φ)
  all_goals exact absurd hψ (hdisc ψ)

/-- If the dimension of `S` is not two and the ring is not trivial, the class of a stated tangle
is not zero, the class of the empty tangle included: the stated skein module is then the free
module on the isotopy classes of stated tangles. -/
theorem mk_ne_zero_of_finrank_ne [Nontrivial R] (h : Module.finrank ℝ E ≠ 2)
    (T : StatedTangle I (I.boundary S) ℤˣ) : StatedSkein.mk o R r T ≠ 0 := by
  intro h0
  have h1 := (Submodule.Quotient.mk_eq_zero (statedSkeinSubmodule o R r)).1 h0
  rw [statedSkeinSubmodule_eq_bot_of_finrank_ne o R r h, Submodule.mem_bot] at h1
  exact one_ne_zero (Finsupp.single_eq_zero.1 h1)

/-- **A lower bound in dimension two.**  If the surface has no boundary, the ground ring is not
trivial and `q + q⁻¹ = 1` for `q = r²`, the class of a stated tangle is not zero in the stated
skein module: the linear form with the value `1` on every isotopy class vanishes on the skein
relation, since `1 = q + q⁻¹`, and on the trivial loop relation, since `q² + q⁻² = -1`. -/
theorem mk_ne_zero_of_boundary_eq_empty [Nontrivial R] (h : I.boundary S = ∅)
    (hr : ((r ^ 2 : Rˣ) : R) + (((r ^ 2)⁻¹ : Rˣ) : R) = 1)
    (T : StatedTangle I (I.boundary S) ℤˣ) : StatedSkein.mk o R r T ≠ 0 := by
  intro h0
  have h1 := (Submodule.Quotient.mk_eq_zero (statedSkeinSubmodule o R r)).1 h0
  rw [statedSkeinSubmodule_eq_of_boundary_eq_empty o R r h] at h1
  exact RelatorFunctional.mk_single_ne_zero
    (S := tangleSkeinRelators o (I.boundary S) ℤˣ R (r ^ 2)) (w := fun _ => (1 : R))
    (fun ρ hρ => StatedTangle.linearCombination_one o hr hρ) (x := Quot.mk _ T) one_ne_zero
    ((Submodule.Quotient.mk_eq_zero _).2 h1)

/-- **The plane.**  In the stated skein module of the complex plane, with any of its two
orientations, over the integers modulo `13` at `r = 2`, where `q = 4` and `q + q⁻¹ = 4 + 10 = 1`,
the class of a stated tangle is not zero: this module is not zero. -/
theorem mk_ne_zero_plane (b : Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ)))
    (T : StatedTangle 𝓘(ℝ, ℂ) ((𝓘(ℝ, ℂ)).boundary ℂ) ℤˣ) :
    StatedSkein.mk (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) b) (ZMod 13)
      (⟨2, 7, by decide, by decide⟩ : (ZMod 13)ˣ) T ≠ 0 := by
  have : Fact (1 < 13) := ⟨by norm_num⟩
  exact mk_ne_zero_of_boundary_eq_empty _ _ _ ModelWithCorners.Boundaryless.boundary_eq_empty
    (by decide) T

/-- **Closed components count.**  In the stated skein module of the complex plane, with either
orientation, over the integers modulo `2` at `r = 1`, where a trivial loop is worth
`-(q² + q⁻²) = 0`, the class of the cylinder over the unit circle is not the class of the empty
tangle, although neither tangle has an end: the linear form that singles out the tangles without
points is defined there. -/
theorem mk_cylinder_ne_mk_empty (b : Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ)))
    (T U : StatedTangle 𝓘(ℝ, ℂ) ((𝓘(ℝ, ℂ)).boundary ℂ) ℤˣ)
    (hT : T.1.1 = Metric.sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) (hU : U.1.1 = ∅) :
    StatedSkein.mk (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) b) (ZMod 2) 1 T ≠
      StatedSkein.mk (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) b) (ZMod 2) 1 U := by
  have hA : (((1 : (ZMod 2)ˣ) ^ 2 : (ZMod 2)ˣ) : ZMod 2) * (((1 : (ZMod 2)ˣ) ^ 2 : (ZMod 2)ˣ) :
      ZMod 2) + ((((1 : (ZMod 2)ˣ) ^ 2)⁻¹ : (ZMod 2)ˣ) : ZMod 2) *
      ((((1 : (ZMod 2)ˣ) ^ 2)⁻¹ : (ZMod 2)ˣ) : ZMod 2) = 0 := by decide
  intro h
  have h1 := (Submodule.Quotient.eq _).1 h
  rw [statedSkeinSubmodule_eq_of_boundary_eq_empty _ _ _
    ModelWithCorners.Boundaryless.boundary_eq_empty] at h1
  have hker : TangleSkein.relSubmodule (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) b)
      ((𝓘(ℝ, ℂ)).boundary ℂ) ℤˣ (ZMod 2) (1 ^ 2) ≤
      LinearMap.ker (Finsupp.linearCombination (ZMod 2)
        (StatedTangle.Class.emptyWeight (R := ZMod 2))) :=
    Submodule.span_le.2 fun x hx => linearCombination_emptyWeight _ hA x hx
  have h2 := hker h1
  have h3 : ((1 : ℂ), (0 : ℝ)) ∈ T.1.1 := by rw [hT]; simp
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h2
  have hs : ∀ q : StatedTangle.Class 𝓘(ℝ, ℂ) ((𝓘(ℝ, ℂ)).boundary ℂ) ℤˣ,
      Finsupp.linearCombination (ZMod 2) (StatedTangle.Class.emptyWeight (R := ZMod 2))
          (Finsupp.single q 1) = StatedTangle.Class.emptyWeight q :=
    fun q => (Finsupp.linearCombination_single (ZMod 2) 1 q).trans (one_mul _)
  exact zero_ne_one ((StatedTangle.emptyWeight_of_mem h3).symm.trans
    (((hs (Quot.mk _ T)).symm.trans (h2.trans (hs (Quot.mk _ U)))).trans
      (StatedTangle.emptyWeight_of_eq_empty hU)))

end Relations

/-! ### The framing relation: a ribbon making one full turn -/

section Twist

/-- **The framing relation, `-q³`.**  In the thickened plane, the ribbon along the round circle of
radius `2` at height `0` whose direction makes one full right-handed turn about the circle (its
cross-section at the angle `θ` is the segment of the points at the distance `2 - a cos θ` from
the axis and at the height `a sin θ`, for `|a| ≤ w`; each edge of the ribbon has linking number
`+1` with the circle) equals `-q³ = -r⁶` times the flat annulus between the circles of radii `1`
and `2`, for every narrow enough ribbon and over every ring: a positive kink may be removed at
the cost of the factor `-q³`.  With `q` and `q⁻¹` exchanged in the skein relation the factor
would be `-q⁻³`: this value fixes which smoothing of a crossing carries `q`.  The two tangles
have no ends. -/
theorem mk_twistedRibbon :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
      ∃ K O : StatedSurfaceTangle (𝓡 2) (EuclideanSpace ℝ (Fin 2)),
        K.1.1 = {p | ∃ θ a : ℝ, |a| ≤ w ∧
          p = (!₂[(2 - a * Real.cos θ) * Real.cos θ, (2 - a * Real.cos θ) * Real.sin θ],
            a * Real.sin θ)} ∧
        O.1.1 = {p | p.2 = 0 ∧ 1 ≤ p.1 0 * p.1 0 + p.1 1 * p.1 1 ∧
          p.1 0 * p.1 0 + p.1 1 * p.1 1 ≤ 4} ∧
        (∀ l, K.1.2 l = ∅) ∧ (∀ l, O.1.2 l = ∅) ∧
        ∀ (R : Type) [CommRing R] (r : Rˣ),
          StatedSkein.mk (Manifold.Orientation.euclidean 2) R r K =
            -((r : R) ^ 6 • StatedSkein.mk (Manifold.Orientation.euclidean 2) R r O) := by
  obtain ⟨ε, hε, H⟩ := RibbonCurl.exists_twist_relation
    ((𝓡 2).boundary (EuclideanSpace ℝ (Fin 2))) ℤˣ
  refine ⟨ε, hε, fun w hw hwε => ?_⟩
  obtain ⟨K, O, hK, hO, hKe, hOe, hrel⟩ := H w hw hwε
  refine ⟨K, O, ?_, ?_, fun l => congrFun hKe l, fun l => congrFun hOe l, fun R _ r => ?_⟩
  · rw [hK]
    ext p
    constructor
    · rintro ⟨x, ⟨θ, a, ha, rfl⟩, rfl⟩
      refine ⟨θ, a, ha, Prod.ext ?_ ?_⟩
      · ext j
        fin_cases j <;> simp [RibbonCurl.split] <;> ring
      · simp [RibbonCurl.split]
    · rintro ⟨θ, a, ha, rfl⟩
      refine ⟨_, ⟨θ, a, ha, rfl⟩, Prod.ext ?_ ?_⟩
      · ext j
        fin_cases j <;> simp [RibbonCurl.split] <;> ring
      · simp [RibbonCurl.split]
  · rw [hO]
    ext p
    constructor
    · rintro ⟨x, ⟨h2, h1, h4⟩, rfl⟩
      exact ⟨h2, by simpa [RibbonCurl.split] using h1, by simpa [RibbonCurl.split] using h4⟩
    · rintro ⟨h2, h1, h4⟩
      refine ⟨!₂[p.1 0, p.1 1, p.2], ⟨by simpa using h2, by simpa using h1, by simpa using h4⟩,
        Prod.ext ?_ (by simp [RibbonCurl.split])⟩
      ext j
      fin_cases j <;> simp [RibbonCurl.split]
  · have h := hrel (r ^ 2)
      (fun c => (Submodule.Quotient.mk (Finsupp.single c 1) :
        StatedSkein (Manifold.Orientation.euclidean 2) R r))
      (fun Tp T0 Ti h => mk_skeinTriple (Manifold.Orientation.euclidean 2) R r h)
      (fun T T' h => mk_trivialLoop (Manifold.Orientation.euclidean 2) R r h)
    have e : ((r ^ 2 : Rˣ) : R) ^ 3 = (r : R) ^ 6 := by
      rw [Units.val_pow_eq_pow_val, ← pow_mul]
    rw [e] at h
    exact h

end Twist

/-! ### The standard trivial arc of the half-plane -/

section HalfPlane

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The identity is an orientation-preserving chart of the half-plane at a boundary point. -/
theorem isOrientedHalfDisc_id : IsOrientedHalfDisc halfPlaneOrientation id :=
  ⟨contMDiff_id, fun x => Manifold.Orientation.preservesAt_id _ x, injOn_id _,
    fun x => Manifold.mem_boundary_euclideanHalfSpace_iff x⟩

/-- **A trivial arc.**  In the thickened half-plane the vertical ribbon over the arc of parabola
`4 x₀ = 1 - x₁²`, with the label `μ` on its higher end and the label `ν` on its lower end, is the
union of the empty tangle with a trivial arc: the chart is the identity and the heights are not
changed. -/
theorem isTrivialArcUnion_returnTangle (μ ν : ℤˣ) :
    StatedTangle.IsTrivialArcUnion halfPlaneOrientation μ ν (emptyHalfPlaneTangle ℤˣ)
      (returnTangle μ ν) := by
  refine ⟨id, id, isOrientedHalfDisc_id, ⟨contDiff_id, fun h => by simp⟩, disjoint_empty _,
    fun p hp => absurd hp (notMem_empty p), ?_, ?_⟩
  · rw [returnTangle_bands, Prod.map_id, image_id]
    exact (empty_union _).symm
  · funext l
    ext p
    rw [mem_returnTangle_ends, Prod.map_id, image_id, image_id]
    simp [addEnds, emptyHalfPlaneTangle]

/-- The bands of this arc are the standard trivial arc, and its state puts the label `μ` on the
upper end and the label `ν` on the lower end. -/
theorem returnTangle_eq (μ ν : ℤˣ) :
    (returnTangle μ ν).1.1 = returnArc ∧
      (returnTangle μ ν).1.2 = addEnds (fun _ => ∅) upperEnd lowerEnd μ ν := by
  refine ⟨returnTangle_bands μ ν, ?_⟩
  funext l
  ext p
  rw [mem_returnTangle_ends]
  simp [addEnds]

/-- The class of the trivial arc of the half-plane whose higher end has the state `+` and whose
lower end has the state `-` is `r⁻¹` times the class of the empty tangle. -/
theorem mk_returnTangle_pos_neg :
    StatedSkein.mk halfPlaneOrientation R r (returnTangle 1 (-1)) =
      ((r⁻¹ : Rˣ) : R) • StatedSkein.mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ) :=
  mk_trivialArc_pos_neg _ R r (isTrivialArcUnion_returnTangle 1 (-1))

/-- The classes of the trivial arcs of the half-plane both of whose ends have the same state are
zero. -/
theorem mk_returnTangle_same :
    StatedSkein.mk halfPlaneOrientation R r (returnTangle 1 1) = 0 ∧
      StatedSkein.mk halfPlaneOrientation R r (returnTangle (-1) (-1)) = 0 :=
  ⟨mk_trivialArc_pos_pos _ R r (isTrivialArcUnion_returnTangle 1 1),
    mk_trivialArc_neg_neg _ R r (isTrivialArcUnion_returnTangle (-1) (-1))⟩

/-- **The trivial arc relation on its picture.**  The trivial arc of the half-plane with the
state `+` on both ends is the standard trivial arc, which lies in the standard half-ball; its
ends are the upper end and the lower end; and it is a relation of the stated skein module. -/
theorem returnTangle_mem_statedSkeinSubmodule :
    (returnTangle (1 : ℤˣ) 1).1.1 = returnArc ∧ returnArc ⊆ standardHalfBall ∧
      (returnTangle (1 : ℤˣ) 1).1.2 = addEnds (fun _ => ∅) upperEnd lowerEnd 1 1 ∧
      Finsupp.single (Quot.mk _ (returnTangle (1 : ℤˣ) 1)) (1 : R) ∈
        statedSkeinSubmodule halfPlaneOrientation R r :=
  ⟨(returnTangle_eq 1 1).1, returnArc_subset_standardHalfBall, (returnTangle_eq 1 1).2,
    trivialArc_same_mem_statedSkeinSubmodule (Or.inl (isTrivialArcUnion_returnTangle 1 1))⟩

/-- **The chart and the heights of that relation.**  The relation of the standard trivial arc is
read through the identity chart, an orientation-preserving chart of the half-plane at a boundary
point, and the identity, a change of heights: with them the arc is a trivial arc at the boundary
added to the empty tangle, its higher end over the boundary point `(0, -1)`, and so a relation
of the stated skein module. -/
theorem returnTangle_mem_statedSkeinSubmodule_of_id :
    IsOrientedHalfDisc halfPlaneOrientation id ∧ IsHeightChange id ∧
      StatedTangle.IsTrivialArcUnion halfPlaneOrientation 1 1 (emptyHalfPlaneTangle ℤˣ)
        (returnTangle 1 1) ∧
      Finsupp.single (Quot.mk _ (returnTangle (1 : ℤˣ) 1)) (1 : R) ∈
        statedSkeinSubmodule halfPlaneOrientation R r :=
  ⟨isOrientedHalfDisc_id, isHeightChange_id, isTrivialArcUnion_returnTangle 1 1,
    trivialArc_same_mem_statedSkeinSubmodule (Or.inl (isTrivialArcUnion_returnTangle 1 1))⟩

/-- **On which side the higher end lies.**  In the half-plane `x₀ ≥ 0` with its standard
orientation the boundary runs in the direction of decreasing `x₁`.  Let `T'` be `T` together with
a trivial arc whose higher end has the state `+` and whose lower end has the state `-`, as in the
first boundary relation, read through any chart.  Then every new end point with the state `+`
lies over a boundary point with a smaller `x₁` than every new end point with the state `-`, and
above it: the higher end comes later in the direction of the boundary, and no chart can mirror
the picture. -/
theorem lt_of_isTrivialArcUnion_halfPlane
    {T T' : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2)}
    (h : StatedTangle.IsTrivialArcUnion halfPlaneOrientation 1 (-1) T T')
    {p q : EuclideanHalfSpace 2 × ℝ} (hp : p ∈ T'.1.2 1) (hpT : p ∉ T.1.2 1)
    (hq : q ∈ T'.1.2 (-1)) (hqT : q ∉ T.1.2 (-1)) :
    p.1.1 1 < q.1.1 1 ∧ q.2 < p.2 := by
  obtain ⟨ψ, f, hψ, hf, -, -, -, hE⟩ := h
  have hmono : StrictMono f := strictMono_of_deriv_pos hf.2
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  rw [hE] at hp hq
  obtain ⟨x, ⟨hx0, hx1, hxh⟩, rfl⟩ : p ∈ Prod.map ψ f '' upperEnd := by
    rcases hp with (hp | hp) | hp
    · exact absurd hp hpT
    · exact hp.1
    · exact absurd hp.2 hne
  obtain ⟨y, ⟨hy0, hy1, hyh⟩, rfl⟩ : q ∈ Prod.map ψ f '' lowerEnd := by
    rcases hq with (hq | hq) | hq
    · exact absurd hq hqT
    · exact absurd hq.2 hne.symm
    · exact hq.1
  rw [abs_le] at hxh hyh
  exact ⟨HalfPlaneBoundary.snd_lt_snd_of_isOrientedHalfDisc hψ hy0 hx0 (by rw [hx1, hy1]; norm_num),
    hmono (by linarith [hxh.1, hyh.2])⟩

/-- **On which side the higher end lies, for an exchange of states.**  In the half-plane, let
`T₁`, `T₂`, `T₃` be related by an exchange of states in which `T₁` has the state `-` on the higher
end and the state `+` on the lower end, as in the second boundary relation, read through any
chart.  Then every new end point of `T₁` with the state `-` lies over a boundary point with a
smaller `x₁` than every new end point with the state `+`, and above it. -/
theorem lt_of_isStateExchange_halfPlane
    {T₁ T₂ T₃ : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2)}
    (h : StatedTangle.IsStateExchange halfPlaneOrientation (-1) 1 T₁ T₂ T₃)
    {p q : EuclideanHalfSpace 2 × ℝ} (hp : p ∈ T₁.1.2 (-1)) (hpT : p ∉ T₃.1.2 (-1))
    (hq : q ∈ T₁.1.2 1) (hqT : q ∉ T₃.1.2 1) :
    p.1.1 1 < q.1.1 1 ∧ q.2 < p.2 := by
  obtain ⟨ψ, f, hψ, hf, -, -, -, -, -, hE, -⟩ := h
  have hmono : StrictMono f := strictMono_of_deriv_pos hf.2
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  rw [hE] at hp hq
  obtain ⟨x, ⟨hx0, hx1, hxh⟩, rfl⟩ : p ∈ Prod.map ψ f '' upperEnd := by
    rcases hp with (hp | hp) | hp
    · exact absurd hp hpT
    · exact hp.1
    · exact absurd hp.2 hne.symm
  obtain ⟨y, ⟨hy0, hy1, hyh⟩, rfl⟩ : q ∈ Prod.map ψ f '' lowerEnd := by
    rcases hq with (hq | hq) | hq
    · exact absurd hq hqT
    · exact absurd hq.2 hne
    · exact hq.1
  rw [abs_le] at hxh hyh
  exact ⟨HalfPlaneBoundary.snd_lt_snd_of_isOrientedHalfDisc hψ hy0 hx0 (by rw [hx1, hy1]; norm_num),
    hmono (by linarith [hxh.1, hyh.2])⟩

/-- **The first boundary relation of the half-plane, with its side.**  Let `T'` be `T` together
with a trivial arc of the half-plane whose higher end has the state `+` and whose lower end has
the state `-`, read through any chart.  Then the class of `T'` is `r⁻¹` times the class of `T`;
and every new end point with the state `+` lies above every new end point with the state `-`,
over a boundary point with a smaller `x₁`, that is later in the direction of the boundary. -/
theorem mk_trivialArc_pos_neg_halfPlane
    {T T' : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2)}
    (h : StatedTangle.IsTrivialArcUnion halfPlaneOrientation 1 (-1) T T') :
    StatedSkein.mk halfPlaneOrientation R r T' =
        ((r⁻¹ : Rˣ) : R) • StatedSkein.mk halfPlaneOrientation R r T ∧
      ∀ p ∈ T'.1.2 1, p ∉ T.1.2 1 → ∀ q ∈ T'.1.2 (-1), q ∉ T.1.2 (-1) →
        p.1.1 1 < q.1.1 1 ∧ q.2 < p.2 :=
  ⟨mk_trivialArc_pos_neg _ R r h, fun _ hp hpT _ hq hqT =>
    lt_of_isTrivialArcUnion_halfPlane h hp hpT hq hqT⟩

/-- **The second boundary relation of the half-plane, with its side.**  Let `T₁`, `T₂`, `T₃` be
stated tangles of the half-plane related by an exchange of states in which `T₁` has the state
`-` on the higher end and the state `+` on the lower end, read through any chart.  Then
`T₁ = r⁴ T₂ + r⁻¹ T₃` in the stated skein module; and every new end point of `T₁` with the state
`-` lies above every new end point with the state `+`, over a boundary point with a smaller
`x₁`, that is later in the direction of the boundary. -/
theorem mk_stateExchange_halfPlane
    {T₁ T₂ T₃ : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2)}
    (h : StatedTangle.IsStateExchange halfPlaneOrientation (-1) 1 T₁ T₂ T₃) :
    StatedSkein.mk halfPlaneOrientation R r T₁ =
        ((r ^ 4 : Rˣ) : R) • StatedSkein.mk halfPlaneOrientation R r T₂ +
          ((r⁻¹ : Rˣ) : R) • StatedSkein.mk halfPlaneOrientation R r T₃ ∧
      ∀ p ∈ T₁.1.2 (-1), p ∉ T₃.1.2 (-1) → ∀ q ∈ T₁.1.2 1, q ∉ T₃.1.2 1 →
        p.1.1 1 < q.1.1 1 ∧ q.2 < p.2 :=
  ⟨mk_stateExchange _ R r h, fun _ hp hpT _ hq hqT =>
    lt_of_isStateExchange_halfPlane h hp hpT hq hqT⟩

end HalfPlane

/-! ### An exchange of states in the half-plane -/

section Exchange

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The exchange loop has no point over the boundary of the half-plane. -/
theorem exchangeLoop_boundary (p : EuclideanHalfSpace 2 × ℝ) (hp : p ∈ (exchangeLoop ℤˣ).1.1) :
    p.1.1 0 ≠ 0 := by
  intro h0
  have h := ((mem_exchangeLoop_bands p).1 hp).1
  rw [h0, capProfile_of_le_neg (by norm_num), capProfile_of_le (by norm_num)] at h
  nlinarith [sq_nonneg (p.1.1 1)]

/-- **An exchange of states.**  In the thickened half-plane, the exchange arc with the label `μ`
on its higher end and the label `ν` on its lower end, the same arc with the two labels
exchanged, and the exchange loop are related by an exchange of states: the chart is the identity
and the heights are not changed. -/
theorem isStateExchange_exchangeArc (μ ν : ℤˣ) :
    StatedTangle.IsStateExchange halfPlaneOrientation μ ν (exchangeArc μ ν) (exchangeArc ν μ)
      (exchangeLoop ℤˣ) := by
  refine ⟨id, id, isOrientedHalfDisc_id, isHeightChange_id, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · rw [Prod.map_id, image_id, image_id]
    exact exchangeArc_bands_inter μ ν
  · rw [Prod.map_id, image_id, image_id]
    exact exchangeLoop_bands_inter
  · rw [Prod.map_id, image_id]
    exact exchangeArc_bands_diff μ ν
  · intro p hp hb
    exact absurd ((Manifold.mem_boundary_euclideanHalfSpace_iff p.1).1 hb)
      (exchangeLoop_boundary p hp)
  · funext l
    ext p
    rw [mem_exchangeArc_ends, Prod.map_id, image_id, image_id]
    simp [addEnds, exchangeLoop_ends]
  · funext l
    ext p
    rw [mem_exchangeArc_ends, Prod.map_id, image_id, image_id]
    simp [addEnds, exchangeLoop_ends]

/-- The exchange arc ends in the upper end and in the lower end; the exchange loop has no
ends. -/
theorem exchangeArc_ends (μ ν : ℤˣ) :
    (exchangeArc μ ν).1.2 = addEnds (exchangeLoop ℤˣ).1.2 upperEnd lowerEnd μ ν := by
  funext l
  ext p
  rw [mem_exchangeArc_ends]
  simp [addEnds, exchangeLoop_ends]

/-- The exchange arc contains the point at height `1` over the boundary point `(0, -1)`, which
the exchange loop does not contain: the three tangles of the exchange are not one tangle. -/
theorem start_mem_exchangeArc (μ ν : ℤˣ) :
    (hp 0 (-1) le_rfl, (1 : ℝ)) ∈ (exchangeArc μ ν).1.1 ∧
      (hp 0 (-1) le_rfl, (1 : ℝ)) ∉ (exchangeLoop ℤˣ).1.1 := by
  refine ⟨?_, fun h => exchangeLoop_boundary _ h (by simp)⟩
  have h := (exchangeArc_bands_inter μ ν).symm.subset
    (⟨start_mem_endStrands, ⟨fun k => by fin_cases k <;> norm_num, by norm_num, by norm_num⟩⟩ :
      (hp 0 (-1) le_rfl, (1 : ℝ)) ∈ endStrands ∩ standardHalfBall)
  exact h.1

/-- The state exchange relation for the exchange arc of the half-plane: its class with the
state `-` on the higher end and the state `+` on the lower end is `r⁴` times its class with the
two states exchanged plus `r⁻¹` times the class of the exchange loop. -/
theorem mk_exchangeArc :
    StatedSkein.mk halfPlaneOrientation R r (exchangeArc (-1) 1) =
      ((r ^ 4 : Rˣ) : R) • StatedSkein.mk halfPlaneOrientation R r (exchangeArc 1 (-1)) +
        ((r⁻¹ : Rˣ) : R) • StatedSkein.mk halfPlaneOrientation R r (exchangeLoop ℤˣ) :=
  mk_stateExchange _ R r (isStateExchange_exchangeArc (-1) 1)

/-- **The state exchange relation on its picture.**  Inside the standard half-ball the exchange
arc is the pair of standard strands and the exchange loop is the standard cap; and the exchange
arc with the state `-` on the higher end and the state `+` on the lower end, minus `r⁴` times the
exchange arc with the two states exchanged, minus `r⁻¹` times the exchange loop, is a relation of
the stated skein module. -/
theorem exchangeArc_mem_statedSkeinSubmodule :
    (exchangeArc (-1 : ℤˣ) 1).1.1 ∩ standardHalfBall = endStrands ∩ standardHalfBall ∧
      (exchangeLoop ℤˣ).1.1 ∩ standardHalfBall = endCap ∩ standardHalfBall ∧
      Finsupp.single (Quot.mk _ (exchangeArc (-1 : ℤˣ) 1)) (1 : R) -
          ((r ^ 4 : Rˣ) : R) • Finsupp.single (Quot.mk _ (exchangeArc (1 : ℤˣ) (-1))) 1 -
          ((r⁻¹ : Rˣ) : R) • Finsupp.single (Quot.mk _ (exchangeLoop ℤˣ)) 1 ∈
        statedSkeinSubmodule halfPlaneOrientation R r :=
  ⟨exchangeArc_bands_inter (-1) 1, exchangeLoop_bands_inter,
    stateExchange_mem_statedSkeinSubmodule (isStateExchange_exchangeArc (-1) 1)⟩

/-- The flat loop of the thickened half-plane is the union of the empty tangle with a trivial
loop: the ball is the coordinate ball `(u, v, w) ↦ ((exp u, v), w)`. -/
theorem isTrivialLoopUnion_flatLoop :
    StatedTangle.IsTrivialLoopUnion halfPlaneOrientation (emptyHalfPlaneTangle ℤˣ)
      (flatLoop ℤˣ) := by
  refine ⟨HalfPlaneBand.halfPlaneBall, HalfPlaneBand.isOrientedBall_halfPlaneBall,
    disjoint_empty _, ?_, rfl⟩
  rw [flatLoop_bands]
  exact (empty_union _).symm

/-- The exchange loop is isotopic to a trivial loop, so its class is `-(q² + q⁻²)` times the
class of the empty tangle, with `q = r²`. -/
theorem mk_exchangeLoop :
    StatedSkein.mk halfPlaneOrientation R r (exchangeLoop ℤˣ) =
      -((((r ^ 2 : Rˣ) : R) * ((r ^ 2 : Rˣ) : R) +
        (((r ^ 2)⁻¹ : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R)) •
          StatedSkein.mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ)) := by
  have h : StatedSkein.mk halfPlaneOrientation R r (exchangeLoop ℤˣ) =
      StatedSkein.mk halfPlaneOrientation R r (flatLoop ℤˣ) := by
    unfold StatedSkein.mk
    rw [class_exchangeLoop]
  rw [h]
  exact mk_trivialLoop _ R r isTrivialLoopUnion_flatLoop

/-- **The value of the trivial arc with the states `-` and `+`.**  The class of the trivial arc
of the half-plane whose higher end has the state `-` and whose lower end has the state `+` is
`-q^(-5/2) = -r⁻⁵` times the class of the empty tangle: the arc is isotopic to the exchange arc;
the state exchange relation, the value `q^(-1/2)` of the trivial arc with the states `+` and `-`
and the value `-(q² + q⁻²)` of the trivial loop give
`q² q^(-1/2) - q^(-1/2) (q² + q⁻²) = -q^(-5/2)`. -/
theorem mk_returnTangle_neg_pos :
    StatedSkein.mk halfPlaneOrientation R r (returnTangle (-1) 1) =
      -((((r ^ 5)⁻¹ : Rˣ) : R) •
        StatedSkein.mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ)) := by
  rw [← mk_eq_of_isotopic _ R r (isotopic_exchangeArc_returnTangle (-1) 1), mk_exchangeArc,
    mk_eq_of_isotopic _ R r (isotopic_exchangeArc_returnTangle 1 (-1)), mk_returnTangle_pos_neg,
    mk_exchangeLoop]
  have e1 : (((r ^ 5)⁻¹ : Rˣ) : R) = ((r⁻¹ : Rˣ) : R) ^ 5 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  have e2 : (((r ^ 2)⁻¹ : Rˣ) : R) = ((r⁻¹ : Rˣ) : R) ^ 2 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  rw [e1, e2, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, smul_smul, smul_neg, smul_smul,
    ← neg_smul, ← add_smul, ← neg_smul]
  congr 1
  ring

end Exchange

/-! ### A linear form on the stated skein module of the half-plane

Let `3 = 0` in the ring `R` and let `r` be a unit with `r² = -1`, as in the field with nine
elements `Skein.F9` with its unit `Skein.F9.i`.  Then `q = r² = -1`, and the stated skein module
of the half-plane carries the linear form that sends the class of a stated tangle to its end
weight (`Skein.StatedSkein.endWeightFunctional`): it has the value `1` on the empty tangle and
on a loop, and the value `r⁻¹ (ν - μ)` on an arc whose higher end has the state `μ` and whose
lower end has the state `ν`.  So the module is not zero, and the coefficients of the boundary
relations cannot be changed. -/

section EndWeight

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The half-plane is a Hausdorff space. -/
local instance : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- The end weights of the tangles of the tests: `1` for the empty tangle and for the exchange
loop, and `c₀ (ν - μ)` for the trivial arc and for the exchange arc with the label `μ` on the
higher and the label `ν` on the lower end. -/
theorem endWeight_tests (c₀ : R) (μ ν : ℤˣ) :
    (emptyHalfPlaneTangle ℤˣ).endWeight c₀ = 1 ∧ (exchangeLoop ℤˣ).endWeight c₀ = 1 ∧
      (returnTangle μ ν).endWeight c₀ = c₀ * (((ν : ℤ) : R) - ((μ : ℤ) : R)) ∧
      (exchangeArc μ ν).endWeight c₀ = c₀ * (((ν : ℤ) : R) - ((μ : ℤ) : R)) := by
  have h0 : (emptyHalfPlaneTangle ℤˣ).endWeight c₀ = 1 :=
    StatedTangle.endWeight_eq_one c₀ isPreconnected_boundary_halfPlane _ fun _ => rfl
  have h1 : (returnTangle μ ν).endWeight c₀ = c₀ * (((ν : ℤ) : R) - ((μ : ℤ) : R)) := by
    rw [(isTrivialArcUnion_returnTangle μ ν).endWeight_eq c₀ isPreconnected_boundary_halfPlane,
      h0, mul_one]
  exact ⟨h0, StatedTangle.endWeight_eq_one c₀ isPreconnected_boundary_halfPlane _ fun _ => rfl,
    h1, ((isotopic_exchangeArc_returnTangle μ ν).endWeight_eq c₀
      isPreconnected_boundary_halfPlane).trans h1⟩

variable {R r}

/-- **The stated skein module of the half-plane is not zero**: the class of the empty tangle is
not zero, when `3 = 0` and `r² = -1` in a non-trivial ring of coefficients. -/
theorem mk_empty_ne_zero_halfPlane [Nontrivial R] (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) :
    StatedSkein.mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ) ≠ 0 := by
  intro h0
  have h1 := congrArg (StatedSkein.endWeightFunctional halfPlaneOrientation
    isPreconnected_boundary_halfPlane r h3 hr) h0
  rw [StatedSkein.endWeightFunctional_mk, map_zero, (endWeight_tests R _ 1 1).1] at h1
  exact one_ne_zero h1

/-- The same over the field with nine elements `𝔽₃[i]`, for its unit `i`: there `3 = 0` and
`i² = -1`; the empty tangle of the half-plane has no bands and no ends, and its class in the
stated skein module is not zero. -/
theorem mk_empty_ne_zero_halfPlane_F9 :
    (3 : F9) = 0 ∧ ((F9.i : F9ˣ) : F9) ^ 2 = -1 ∧
      (emptyHalfPlaneTangle ℤˣ).1 = (∅, fun _ => ∅) ∧
      StatedSkein.mk halfPlaneOrientation F9 F9.i (emptyHalfPlaneTangle ℤˣ) ≠ 0 :=
  ⟨F9.three_eq_zero, F9.i_sq, rfl, mk_empty_ne_zero_halfPlane F9.three_eq_zero F9.i_sq⟩

/-- **The class of a stated tangle depends on its states.**  The trivial arcs of the half-plane
with the states `+`, `-` and with the states `+`, `+` on the higher and the lower end have the
same bands, and over `𝔽₃[i]` at `r = i` their classes are different: the first is `r⁻¹` times the
class of the empty tangle, which is not zero, and the second is zero. -/
theorem mk_returnTangle_pos_neg_ne_pos_pos_F9 :
    (returnTangle (1 : ℤˣ) (-1)).1.1 = (returnTangle (1 : ℤˣ) 1).1.1 ∧
      StatedSkein.mk halfPlaneOrientation F9 F9.i (returnTangle 1 (-1)) ≠
        StatedSkein.mk halfPlaneOrientation F9 F9.i (returnTangle 1 1) := by
  refine ⟨by rw [returnTangle_bands, returnTangle_bands], fun h => ?_⟩
  rw [mk_returnTangle_pos_neg, (mk_returnTangle_same F9 F9.i).1] at h
  exact mk_empty_ne_zero_halfPlane F9.three_eq_zero F9.i_sq
    ((Units.isUnit (F9.i⁻¹ : F9ˣ)).smul_eq_zero.1 h)

/-- The exchange loop, a loop in the thickened half-plane, has a non-zero class. -/
theorem mk_exchangeLoop_ne_zero [Nontrivial R] (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) :
    StatedSkein.mk halfPlaneOrientation R r (exchangeLoop ℤˣ) ≠ 0 := by
  intro h0
  have h1 := congrArg (StatedSkein.endWeightFunctional halfPlaneOrientation
    isPreconnected_boundary_halfPlane r h3 hr) h0
  rw [StatedSkein.endWeightFunctional_mk, map_zero, (endWeight_tests R _ 1 1).2.1] at h1
  exact one_ne_zero h1

/-- The exchange arc of the half-plane ends in the upper end and in the lower end, the exchange
loop has no ends, and the class of the exchange arc with the state `+` on the higher and the
state `-` on the lower end is not zero. -/
theorem mk_exchangeArc_pos_neg_ne_zero [Nontrivial R] (h3 : (3 : R) = 0)
    (hr : (r : R) ^ 2 = -1) :
    (exchangeArc (1 : ℤˣ) (-1)).1.2 = addEnds (exchangeLoop ℤˣ).1.2 upperEnd lowerEnd 1 (-1) ∧
      ((exchangeLoop ℤˣ).1.2 = fun _ => ∅) ∧
      StatedSkein.mk halfPlaneOrientation R r (exchangeArc (1 : ℤˣ) (-1)) ≠ 0 := by
  refine ⟨exchangeArc_ends 1 (-1), rfl, ?_⟩
  intro h0
  have h1 := congrArg (StatedSkein.endWeightFunctional halfPlaneOrientation
    isPreconnected_boundary_halfPlane r h3 hr) h0
  rw [StatedSkein.endWeightFunctional_mk, map_zero, (endWeight_tests R _ 1 (-1)).2.2.2] at h1
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1
  have hu : ((r⁻¹ : Rˣ) : R) * (r : R) = 1 := Units.inv_mul r
  have h10 : (1 : R) = 0 := by linear_combination (r : R) * h1 + 2 * hu + h3
  exact one_ne_zero h10

/-- A relation `x ∈ statedSkeinSubmodule` of the half-plane has end weight zero. -/
theorem linearCombination_eq_zero_of_mem (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1)
    {x : StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ℤˣ →₀ R}
    (hx : x ∈ statedSkeinSubmodule halfPlaneOrientation R r) :
    Finsupp.linearCombination R (StatedTangle.Class.endWeight
      isPreconnected_boundary_halfPlane ((r⁻¹ : Rˣ) : R)) x = 0 := by
  have h1 := StatedSkein.endWeightFunctional_mkQ halfPlaneOrientation
    isPreconnected_boundary_halfPlane r h3 hr x
  have h2 : ((statedSkeinSubmodule halfPlaneOrientation R r).mkQ x :
      StatedSkein halfPlaneOrientation R r) = 0 := (Submodule.Quotient.mk_eq_zero _).2 hx
  exact h1.symm.trans ((congrArg _ h2).trans (map_zero _))

/-- **The value of the trivial arc cannot be changed.**  In the stated skein module of the
half-plane, if the trivial arc whose higher end has the state `+` and whose lower end has the
state `-` is `c` times the empty tangle modulo the defining relations, then `c = r⁻¹`: the
coefficient `q^(-1/2)` of the trivial arc relation is the only possible one. -/
theorem returnTangle_pos_neg_coeff (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) (c : R)
    (h : Finsupp.single (Quot.mk _ (returnTangle (1 : ℤˣ) (-1))) (1 : R) -
        c • Finsupp.single (Quot.mk _ (emptyHalfPlaneTangle ℤˣ)) 1 ∈
      statedSkeinSubmodule halfPlaneOrientation R r) :
    c = ((r⁻¹ : Rˣ) : R) := by
  have h1 := (RelatorFunctional.linearCombination_pair _ (Quot.mk _ (emptyHalfPlaneTangle ℤˣ))
    (Quot.mk _ (returnTangle (1 : ℤˣ) (-1))) c).symm.trans
      (linearCombination_eq_zero_of_mem h3 hr h)
  have h2 := (endWeight_tests R ((r⁻¹ : Rˣ) : R) 1 (-1)).2.2.1
  have h0 := (endWeight_tests R ((r⁻¹ : Rˣ) : R) 1 (-1)).1
  change (returnTangle (1 : ℤˣ) (-1)).endWeight ((r⁻¹ : Rˣ) : R) -
    c * (emptyHalfPlaneTangle ℤˣ).endWeight ((r⁻¹ : Rˣ) : R) = 0 at h1
  rw [h2, h0] at h1
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1
  linear_combination -h1 - ((r⁻¹ : Rˣ) : R) * h3

/-- **The value of the trivial arc with the states `-` and `+`.**  If the trivial arc of the
half-plane whose higher end has the state `-` and whose lower end has the state `+` is `c` times
the empty tangle modulo the defining relations, then `c = -r⁻¹`, which is `-q^(-5/2)` here,
since `q² = 1`; it is not the value `r⁻¹` of the arc with the two states exchanged: the
relations tell the higher end from the lower one. -/
theorem returnTangle_neg_pos_coeff (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) (c : R)
    (h : Finsupp.single (Quot.mk _ (returnTangle (-1 : ℤˣ) 1)) (1 : R) -
        c • Finsupp.single (Quot.mk _ (emptyHalfPlaneTangle ℤˣ)) 1 ∈
      statedSkeinSubmodule halfPlaneOrientation R r) :
    c = -((r⁻¹ : Rˣ) : R) := by
  have h1 := (RelatorFunctional.linearCombination_pair _ (Quot.mk _ (emptyHalfPlaneTangle ℤˣ))
    (Quot.mk _ (returnTangle (-1 : ℤˣ) 1)) c).symm.trans
      (linearCombination_eq_zero_of_mem h3 hr h)
  have h2 := (endWeight_tests R ((r⁻¹ : Rˣ) : R) (-1) 1).2.2.1
  have h0 := (endWeight_tests R ((r⁻¹ : Rˣ) : R) 1 (-1)).1
  change (returnTangle (-1 : ℤˣ) 1).endWeight ((r⁻¹ : Rˣ) : R) -
    c * (emptyHalfPlaneTangle ℤˣ).endWeight ((r⁻¹ : Rˣ) : R) = 0 at h1
  rw [h2, h0] at h1
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1
  linear_combination -h1 + ((r⁻¹ : Rˣ) : R) * h3

/-- **The coefficients of the state exchange relation cannot be changed.**  In the stated skein
module of the half-plane, for the exchange arc `α₋₊` with the state `-` on the higher and the
state `+` on the lower end, the exchange arc `α₊₋` with the two states exchanged and the exchange
loop `γ`: if `α₋₊ - c α₊₋ - r⁻¹ γ` is a relation then `c = r⁴`, and if `α₋₊ - r⁴ α₊₋ - c γ` is a
relation then `c = r⁻¹`. -/
theorem exchangeArc_coeff (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) (c : R) :
    (Finsupp.single (Quot.mk _ (exchangeArc (-1 : ℤˣ) 1)) (1 : R) -
          c • Finsupp.single (Quot.mk _ (exchangeArc (1 : ℤˣ) (-1))) 1 -
          ((r⁻¹ : Rˣ) : R) • Finsupp.single (Quot.mk _ (exchangeLoop ℤˣ)) 1 ∈
        statedSkeinSubmodule halfPlaneOrientation R r → c = ((r ^ 4 : Rˣ) : R)) ∧
      (Finsupp.single (Quot.mk _ (exchangeArc (-1 : ℤˣ) 1)) (1 : R) -
          ((r ^ 4 : Rˣ) : R) • Finsupp.single (Quot.mk _ (exchangeArc (1 : ℤˣ) (-1))) 1 -
          c • Finsupp.single (Quot.mk _ (exchangeLoop ℤˣ)) 1 ∈
        statedSkeinSubmodule halfPlaneOrientation R r → c = ((r⁻¹ : Rˣ) : R)) := by
  have hr4 : ((r ^ 4 : Rˣ) : R) = 1 := by
    rw [Units.val_pow_eq_pow_val]
    linear_combination ((r : R) ^ 2 - 1) * hr
  have hu : ((r⁻¹ : Rˣ) : R) * (r : R) = 1 := Units.inv_mul r
  have ha := (endWeight_tests R ((r⁻¹ : Rˣ) : R) (-1) 1).2.2.2
  have hb := (endWeight_tests R ((r⁻¹ : Rˣ) : R) 1 (-1)).2.2.2
  have hl := (endWeight_tests R ((r⁻¹ : Rˣ) : R) 1 (-1)).2.1
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at ha hb
  constructor
  · intro h
    have h1 := (RelatorFunctional.linearCombination_triple _
      (Quot.mk _ (exchangeArc (-1 : ℤˣ) 1)) (Quot.mk _ (exchangeArc (1 : ℤˣ) (-1)))
      (Quot.mk _ (exchangeLoop ℤˣ)) c ((r⁻¹ : Rˣ) : R)).symm.trans
        (linearCombination_eq_zero_of_mem h3 hr h)
    change (exchangeArc (-1 : ℤˣ) 1).endWeight ((r⁻¹ : Rˣ) : R) -
      c * (exchangeArc (1 : ℤˣ) (-1)).endWeight ((r⁻¹ : Rˣ) : R) -
      ((r⁻¹ : Rˣ) : R) * (exchangeLoop ℤˣ).endWeight ((r⁻¹ : Rˣ) : R) = 0 at h1
    rw [ha, hb, hl, hr4] at *
    linear_combination (-(r : R)) * h1 + (1 + 2 * c) * hu + c * h3
  · intro h
    have h1 := (RelatorFunctional.linearCombination_triple _
      (Quot.mk _ (exchangeArc (-1 : ℤˣ) 1)) (Quot.mk _ (exchangeArc (1 : ℤˣ) (-1)))
      (Quot.mk _ (exchangeLoop ℤˣ)) ((r ^ 4 : Rˣ) : R) c).symm.trans
        (linearCombination_eq_zero_of_mem h3 hr h)
    change (exchangeArc (-1 : ℤˣ) 1).endWeight ((r⁻¹ : Rˣ) : R) -
      ((r ^ 4 : Rˣ) : R) * (exchangeArc (1 : ℤˣ) (-1)).endWeight ((r⁻¹ : Rˣ) : R) -
      c * (exchangeLoop ℤˣ).endWeight ((r⁻¹ : Rˣ) : R) = 0 at h1
    rw [ha, hb, hl, hr4] at h1
    linear_combination -h1 + ((r⁻¹ : Rˣ) : R) * h3

/-- The trivial arc of the half-plane with the state `+` on the higher and the state `-` on the
lower end is not a relation, whereas the arcs with two equal states are: the class of this arc
is not zero.  Its bands are the standard trivial arc, its higher end is the upper end and its
lower end is the lower end. -/
theorem returnTangle_pos_neg_notMem [Nontrivial R] (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) :
    (returnTangle (1 : ℤˣ) (-1)).1.1 = returnArc ∧
      (returnTangle (1 : ℤˣ) (-1)).1.2 = addEnds (fun _ => ∅) upperEnd lowerEnd 1 (-1) ∧
      Finsupp.single (Quot.mk _ (returnTangle (1 : ℤˣ) (-1))) (1 : R) ∉
        statedSkeinSubmodule halfPlaneOrientation R r := by
  refine ⟨(returnTangle_eq 1 (-1)).1, (returnTangle_eq 1 (-1)).2, ?_⟩
  intro h
  have h1 : Finsupp.single (Quot.mk _ (returnTangle (1 : ℤˣ) (-1))) (1 : R) -
      (0 : R) • Finsupp.single (Quot.mk _ (emptyHalfPlaneTangle ℤˣ)) 1 ∈
        statedSkeinSubmodule halfPlaneOrientation R r := by
    refine Submodule.sub_mem _ h ?_
    have h0 : (0 : R) • Finsupp.single (Quot.mk StatedTangle.IsotopicB (emptyHalfPlaneTangle ℤˣ))
        (1 : R) = 0 := zero_smul R _
    exact h0 ▸ Submodule.zero_mem _
  have h2 := returnTangle_pos_neg_coeff h3 hr 0 h1
  have hu : ((r⁻¹ : Rˣ) : R) * (r : R) = 1 := Units.inv_mul r
  rw [← h2, zero_mul] at hu
  exact zero_ne_one hu

end EndWeight

/-! ### A surface with two boundary edges

The half-plane without the origin is a disc without two points of its boundary: a surface with
two boundary edges, the half-lines `x₀ = 0`, `x₁ > 0` and `x₀ = 0`, `x₁ < 0`.  When `3 = 0` and
`r² = -1` in the ring of coefficients, two linear forms on its stated skein module
(`Skein.PuncturedHalfPlane.edgeWeight`) have the values `μ + ν` and `r⁻¹ (μ - ν)` on the arc
around the origin with the states `μ`, `ν`, which joins the two edges. -/

section TwoEdges

open PuncturedHalfPlane

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- **An arc that joins two boundary edges is not zero.**  In the stated skein module of the
half-plane without the origin, the class of the arc around the origin is not zero, whatever the
states `μ`, `ν` of its two ends, when `3 = 0` and `r² = -1` in a non-trivial ring of
coefficients.  A trivial arc, which returns to the boundary edge that it left, has the class
zero when its two states are equal. -/
theorem mk_cornerTangle_ne_zero [Nontrivial R] (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1)
    (μ ν : ℤˣ) :
    StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
      (cornerTangle μ ν) ≠ 0 := by
  intro h
  have h2 : (1 : R) = 0 := by
    rcases Int.units_eq_one_or μ with rfl | rfl <;> rcases Int.units_eq_one_or ν with rfl | rfl
    · have h1 := congrArg (edgeWeight (-1) h3 hr) h
      rw [edgeWeight_neg_one_mk_cornerTangle, map_zero] at h1
      simp only [Units.val_one, Int.cast_one] at h1
      linear_combination h3 - h1
    · have h1 := congrArg (edgeWeight 1 h3 hr) h
      rw [edgeWeight_one_mk_cornerTangle, map_zero, Units.mul_right_eq_zero] at h1
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1
      linear_combination h3 - h1
    · have h1 := congrArg (edgeWeight 1 h3 hr) h
      rw [edgeWeight_one_mk_cornerTangle, map_zero, Units.mul_right_eq_zero] at h1
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1
      linear_combination h3 + h1
    · have h1 := congrArg (edgeWeight (-1) h3 hr) h
      rw [edgeWeight_neg_one_mk_cornerTangle, map_zero] at h1
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1
      linear_combination h3 + h1
  exact one_ne_zero h2

/-- The states matter: the arc around the origin with the state `+` on both ends and the same
arc with the state `-` on both ends have different classes in the stated skein module of the
half-plane without the origin, when `3 = 0` and `r² = -1` in a non-trivial ring of
coefficients. -/
theorem mk_cornerTangle_pos_ne_neg [Nontrivial R] (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) :
    StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (cornerTangle (1 : ℤˣ) 1) ≠
      StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (cornerTangle (-1 : ℤˣ) (-1)) := by
  intro h
  have h1 := congrArg (edgeWeight (-1) h3 hr) h
  rw [edgeWeight_neg_one_mk_cornerTangle, edgeWeight_neg_one_mk_cornerTangle] at h1
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1
  have h2 : (1 : R) = 0 := by linear_combination h1 - h3
  exact one_ne_zero h2

/-- The same over the field with nine elements `𝔽₃[i]`, for its unit `i`: the four stated arcs
around the origin of the half-plane without the origin have non-zero classes. -/
theorem mk_cornerTangle_ne_zero_F9 (μ ν : ℤˣ) :
    StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
      (cornerTangle μ ν) ≠ 0 :=
  mk_cornerTangle_ne_zero F9.three_eq_zero F9.i_sq μ ν

end TwoEdges

/-! ### A surface with three boundary edges

The half-plane without the boundary points `(0, 0)` and `(0, 3)` is a disc without three points
of its boundary.  Its boundary edges are the half-line `x₁ < 0`, the segment `0 < x₁ < 3` and the
half-line `3 < x₁` of the boundary line.  The arc around `(0, 0)` joins the first edge to the
second, and the arc around `(0, 3)` joins the second edge to the third: each of them has one end
on the middle edge.  When `3 = 0` and `r² = -1`, so that `q = -1`, linear forms on the stated
skein module (`Skein.ThreeEdges.edgeWeight`) take opposite non-zero values on the two stacks of
these arcs. -/

section ThreeEdges

open ThreeEdges

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- **The order of the heights of two ends on a boundary edge matters.**  In the stated skein
module of the half-plane without the two boundary points `(0, 0)` and `(0, 3)`, the ideal
triangle, take the arc around `(0, 0)` and the arc around `(0, 3)`, with any states.  The
diagram with the first arc above the second and the diagram with the second arc above the first
differ only by the order of the heights of the two ends on the boundary edge between the two
points.  Their classes are different when `3 = 0` and `r² = -1` in a non-trivial ring of
coefficients, that is for `q = -1`. -/
theorem mk_stack_lowArc_highArc_ne [Nontrivial R] (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1)
    (μ₁ μ₂ ν₂ ν₃ : ℤˣ) :
    StatedSkein.mk (halfPlaneOrientation.restrictOpens ThreeEdges.surface) R r
        ((lowArc μ₁ μ₂).stack (highArc ν₂ ν₃)) ≠
      StatedSkein.mk (halfPlaneOrientation.restrictOpens ThreeEdges.surface) R r
        ((highArc ν₂ ν₃).stack (lowArc μ₁ μ₂)) :=
  ThreeEdges.mk_stack_lowArc_highArc_ne h3 hr μ₁ μ₂ ν₂ ν₃

/-- The stated tangle `T` of the half-plane without the boundary points `(0, 0)` and `(0, 3)` is
the rising arc around the boundary point `(0, c)`: the vertical ribbon of half-width `1/4` over
the arc of parabola `4 x₀ = (x₁ - c + 1) (c + 1 - x₁)`, which runs from `(0, c - 1)` to
`(0, c + 1)`, with its middle line at height `(x₁ - c + 1) / 2`.  Its end over `(0, c - 1)`, of
heights `[-1/4, 1/4]`, has the state `μ`, and its end over `(0, c + 1)`, of heights
`[3/4, 5/4]`, has the state `ν`. -/
def IsRisingArc (c : ℝ) (μ ν : ℤˣ) (T : StatedSurfaceTangle (𝓡∂ 2) ThreeEdges.surface) : Prop :=
  (∀ p : ThreeEdges.surface × ℝ, p ∈ T.1.1 ↔
    4 * (p.1 : EuclideanHalfSpace 2).val 0 =
        ((p.1 : EuclideanHalfSpace 2).val 1 - c + 1) *
          (c + 1 - (p.1 : EuclideanHalfSpace 2).val 1) ∧
      |p.2 - ((p.1 : EuclideanHalfSpace 2).val 1 - c + 1) / 2| ≤ 1 / 4) ∧
    ∀ (l : ℤˣ) (p : ThreeEdges.surface × ℝ), p ∈ T.1.2 l ↔
      ((p.1 : EuclideanHalfSpace 2).val 0 = 0 ∧ (p.1 : EuclideanHalfSpace 2).val 1 = c - 1 ∧
          |p.2| ≤ 1 / 4) ∧ μ = l ∨
        ((p.1 : EuclideanHalfSpace 2).val 0 = 0 ∧ (p.1 : EuclideanHalfSpace 2).val 1 = c + 1 ∧
          |p.2 - 1| ≤ 1 / 4) ∧ ν = l

/-- **The same on its picture, over the field with nine elements.**  The surface is the
half-plane without the boundary points `(0, 0)` and `(0, 3)`.  The first arc is the rising arc
around `(0, 0)`, from `(0, -1)` to `(0, 1)`, with the states `μ₁` and `μ₂` on its ends; the
second is the rising arc around `(0, 3)`, from `(0, 2)` to `(0, 4)`, with the states `ν₂` and
`ν₃` on its ends.  In `𝔽₃[i]` one has `3 = 0` and `i² = -1`; for `r = i`, where `q = -1`, the
two stacks of the two arcs have different classes. -/
theorem mk_stack_lowArc_highArc_ne_F9 (μ₁ μ₂ ν₂ ν₃ : ℤˣ) :
    (∀ x : EuclideanHalfSpace 2,
        x ∈ ThreeEdges.surface ↔ ¬(x.val 0 = 0 ∧ (x.val 1 = 0 ∨ x.val 1 = 3))) ∧
      IsRisingArc 0 μ₁ μ₂ (lowArc μ₁ μ₂) ∧ IsRisingArc 3 ν₂ ν₃ (highArc ν₂ ν₃) ∧
      (∀ x : F9, x + x + x = 0) ∧ ((F9.i : F9ˣ) : F9) ^ 2 = -1 ∧
      StatedSkein.mk (halfPlaneOrientation.restrictOpens ThreeEdges.surface) F9 F9.i
          ((lowArc μ₁ μ₂).stack (highArc ν₂ ν₃)) ≠
        StatedSkein.mk (halfPlaneOrientation.restrictOpens ThreeEdges.surface) F9 F9.i
          ((highArc ν₂ ν₃).stack (lowArc μ₁ μ₂)) := by
  refine ⟨mem_surface_iff_val, ⟨fun p => ?_, fun l p => ?_⟩, ⟨fun p => ?_, fun l p => ?_⟩,
    fun x => by linear_combination x * F9.three_eq_zero, F9.i_sq,
    ThreeEdges.mk_stack_lowArc_highArc_ne F9.three_eq_zero F9.i_sq μ₁ μ₂ ν₂ ν₃⟩
  · rw [mem_lowArc_bands, sub_zero, zero_add]
  · rw [mem_lowArc_ends, zero_sub, zero_add]
  · have e1 : (p.1 : EuclideanHalfSpace 2).val 1 - 3 + 1 =
        (p.1 : EuclideanHalfSpace 2).val 1 - 2 := by ring
    have e2 : (3 : ℝ) + 1 = 4 := by norm_num
    rw [mem_highArc_bands, e1, e2]
  · have e1 : (3 : ℝ) - 1 = 2 := by norm_num
    have e2 : (3 : ℝ) + 1 = 4 := by norm_num
    rw [mem_highArc_ends, e1, e2]

/-- **The two stacks of the two arcs, with the sets written out.**  The statement of
`mk_stack_lowArc_highArc_ne_F9` with the bands and the ends of the two arcs given by their
equations in the coordinates of the half-plane instead of `IsRisingArc`: the first arc stands
over the parabola from `(0, -1)` to `(0, 1)`, the second over the parabola from `(0, 2)` to
`(0, 4)`; each rises from the height `0` to the height `1`. -/
theorem mk_stack_lowArc_highArc_ne_F9_sets (μ₁ μ₂ ν₂ ν₃ : ℤˣ) :
    (∀ x : EuclideanHalfSpace 2,
        x ∈ ThreeEdges.surface ↔ ¬(x.val 0 = 0 ∧ (x.val 1 = 0 ∨ x.val 1 = 3))) ∧
      (∀ p : ThreeEdges.surface × ℝ, p ∈ (lowArc μ₁ μ₂).1.1 ↔
        4 * (p.1 : EuclideanHalfSpace 2).val 0 =
            ((p.1 : EuclideanHalfSpace 2).val 1 + 1) * (1 - (p.1 : EuclideanHalfSpace 2).val 1) ∧
          |p.2 - ((p.1 : EuclideanHalfSpace 2).val 1 + 1) / 2| ≤ 1 / 4) ∧
      (∀ (l : ℤˣ) (p : ThreeEdges.surface × ℝ), p ∈ (lowArc μ₁ μ₂).1.2 l ↔
        ((p.1 : EuclideanHalfSpace 2).val 0 = 0 ∧ (p.1 : EuclideanHalfSpace 2).val 1 = -1 ∧
            |p.2| ≤ 1 / 4) ∧ μ₁ = l ∨
          ((p.1 : EuclideanHalfSpace 2).val 0 = 0 ∧ (p.1 : EuclideanHalfSpace 2).val 1 = 1 ∧
            |p.2 - 1| ≤ 1 / 4) ∧ μ₂ = l) ∧
      (∀ p : ThreeEdges.surface × ℝ, p ∈ (highArc ν₂ ν₃).1.1 ↔
        4 * (p.1 : EuclideanHalfSpace 2).val 0 =
            ((p.1 : EuclideanHalfSpace 2).val 1 - 2) * (4 - (p.1 : EuclideanHalfSpace 2).val 1) ∧
          |p.2 - ((p.1 : EuclideanHalfSpace 2).val 1 - 2) / 2| ≤ 1 / 4) ∧
      (∀ (l : ℤˣ) (p : ThreeEdges.surface × ℝ), p ∈ (highArc ν₂ ν₃).1.2 l ↔
        ((p.1 : EuclideanHalfSpace 2).val 0 = 0 ∧ (p.1 : EuclideanHalfSpace 2).val 1 = 2 ∧
            |p.2| ≤ 1 / 4) ∧ ν₂ = l ∨
          ((p.1 : EuclideanHalfSpace 2).val 0 = 0 ∧ (p.1 : EuclideanHalfSpace 2).val 1 = 4 ∧
            |p.2 - 1| ≤ 1 / 4) ∧ ν₃ = l) ∧
      (∀ x : F9, x + x + x = 0) ∧ ((F9.i : F9ˣ) : F9) ^ 2 = -1 ∧
      StatedSkein.mk (halfPlaneOrientation.restrictOpens ThreeEdges.surface) F9 F9.i
          ((lowArc μ₁ μ₂).stack (highArc ν₂ ν₃)) ≠
        StatedSkein.mk (halfPlaneOrientation.restrictOpens ThreeEdges.surface) F9 F9.i
          ((highArc ν₂ ν₃).stack (lowArc μ₁ μ₂)) :=
  ⟨mem_surface_iff_val, mem_lowArc_bands μ₁ μ₂, fun l p => mem_lowArc_ends μ₁ μ₂ l p,
    mem_highArc_bands ν₂ ν₃, fun l p => mem_highArc_ends ν₂ ν₃ l p,
    fun x => by linear_combination x * F9.three_eq_zero, F9.i_sq,
    ThreeEdges.mk_stack_lowArc_highArc_ne F9.three_eq_zero F9.i_sq μ₁ μ₂ ν₂ ν₃⟩

end ThreeEdges

/-! ### The generic parameter

A homomorphism of rings of coefficients `f : R → R'` that sends the unit `r` to the unit `r'`,
applied to every coefficient, sends each defining relation at `r` to the relation of the same
kind at `r'` (`Skein.statedSkeinSubmodule_le_comap_mapRange`).  The evaluation of Laurent
polynomials at the unit `i` of `𝔽₃[i]` is such a homomorphism from `ℤ[T;T⁻¹]` with its unit `T`,
so the lower bounds of the last three sections hold over `ℤ[T;T⁻¹]` at `r = T`. -/

section GenericParameter

open LaurentPolynomial PuncturedHalfPlane ThreeEdges

/-- **Change of coefficients.**  A ring homomorphism `f : R → R'` that sends the unit `r` to the
unit `r'` induces an `f`-semilinear map from the stated skein module over `R` at `r` to the
stated skein module over `R'` at `r'` which sends the class of every stated tangle to the class
of the same stated tangle. -/
theorem exists_semilinearMap_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    (o : Manifold.Orientation I S) {R : Type*} [CommRing R] {R' : Type*} [CommRing R']
    (f : R →+* R') (r : Rˣ) (r' : R'ˣ) (hr : f (r : R) = (r' : R')) :
    ∃ φ : StatedSkein o R r →ₛₗ[f] StatedSkein o R' r',
      ∀ T : StatedSurfaceTangle I S, φ (StatedSkein.mk o R r T) = StatedSkein.mk o R' r' T :=
  ⟨StatedSkein.baseChange o f hr, StatedSkein.baseChange_mk o f hr⟩

/-- **The half-plane at the generic parameter.**  In the ring `ℤ[T;T⁻¹]` of Laurent polynomials
the unit `u = T` is not a root of unity, so that for `r = T` the parameter `q = T²` is different
from `q⁻¹`.  Over this ring, at `r = T`, the stated skein module of the half-plane is not zero:
the class of the empty tangle is not zero; the trivial arc with the states `+`, `-` on the
higher and the lower end and the trivial arc with the states `+`, `+` have different classes;
the trivial arc with the states `-`, `+` has a non-zero class; and the class of a loop is not
zero. -/
theorem mk_halfPlane_laurent (u : ℤ[T;T⁻¹]ˣ) (hu : (u : ℤ[T;T⁻¹]) = T 1) :
    (∀ n : ℤ, ((u ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T n ∧ ((T n : ℤ[T;T⁻¹]) = 1 ↔ n = 0)) ∧
      StatedSkein.mk halfPlaneOrientation ℤ[T;T⁻¹] u (emptyHalfPlaneTangle ℤˣ) ≠ 0 ∧
      StatedSkein.mk halfPlaneOrientation ℤ[T;T⁻¹] u (returnTangle 1 (-1)) ≠
        StatedSkein.mk halfPlaneOrientation ℤ[T;T⁻¹] u (returnTangle 1 1) ∧
      StatedSkein.mk halfPlaneOrientation ℤ[T;T⁻¹] u (returnTangle (-1) 1) ≠ 0 ∧
      StatedSkein.mk halfPlaneOrientation ℤ[T;T⁻¹] u (exchangeLoop ℤˣ) ≠ 0 := by
  obtain rfl : u = (isUnit_T 1).unit := Units.ext (hu.trans (IsUnit.unit_spec _).symm)
  have h0 := mk_empty_ne_zero_halfPlane (r := F9.i) F9.three_eq_zero F9.i_sq
  refine ⟨fun n => ⟨coe_unit_T_zpow n, T_eq_one_iff n⟩,
    StatedSkein.mk_ne_zero_of_map _ _ eval₂_unit_T_F9 h0,
    StatedSkein.mk_ne_of_map _ _ eval₂_unit_T_F9 mk_returnTangle_pos_neg_ne_pos_pos_F9.2,
    StatedSkein.mk_ne_zero_of_map _ _ eval₂_unit_T_F9 ?_,
    StatedSkein.mk_ne_zero_of_map _ _ eval₂_unit_T_F9
      (mk_exchangeLoop_ne_zero F9.three_eq_zero F9.i_sq)⟩
  rw [mk_returnTangle_neg_pos, neg_ne_zero]
  exact fun h => h0 ((Units.isUnit ((F9.i ^ 5)⁻¹ : F9ˣ)).smul_eq_zero.1 h)

/-- **Two and three boundary edges at the generic parameter.**  Over the ring `ℤ[T;T⁻¹]` of
Laurent polynomials, at its unit `u = T`: in the stated skein module of the half-plane without
the origin, the bigon, the class of the arc around the origin, which joins the two boundary
edges, is not zero for any states `μ`, `ν` of its ends; and in the stated skein module of the
half-plane without the boundary points `(0, 0)` and `(0, 3)`, the ideal triangle, the two stacks
of the arc around `(0, 0)` and the arc around `(0, 3)`, which differ only by the order of the
heights of the two ends on the middle boundary edge, have different classes. -/
theorem mk_cornerTangle_ne_zero_laurent (u : ℤ[T;T⁻¹]ˣ) (hu : (u : ℤ[T;T⁻¹]) = T 1)
    (μ ν μ₁ μ₂ ν₂ ν₃ : ℤˣ) :
    StatedSkein.mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) ℤ[T;T⁻¹] u
        (cornerTangle μ ν) ≠ 0 ∧
      StatedSkein.mk (halfPlaneOrientation.restrictOpens ThreeEdges.surface) ℤ[T;T⁻¹] u
          ((lowArc μ₁ μ₂).stack (highArc ν₂ ν₃)) ≠
        StatedSkein.mk (halfPlaneOrientation.restrictOpens ThreeEdges.surface) ℤ[T;T⁻¹] u
          ((highArc ν₂ ν₃).stack (lowArc μ₁ μ₂)) := by
  obtain rfl : u = (isUnit_T 1).unit := Units.ext (hu.trans (IsUnit.unit_spec _).symm)
  exact ⟨StatedSkein.mk_ne_zero_of_map _ _ eval₂_unit_T_F9 (mk_cornerTangle_ne_zero_F9 μ ν),
    StatedSkein.mk_ne_of_map _ _ eval₂_unit_T_F9
      (ThreeEdges.mk_stack_lowArc_highArc_ne F9.three_eq_zero F9.i_sq μ₁ μ₂ ν₂ ν₃)⟩

end GenericParameter

/-! ### The height exchange move

The strip `[0, 1] × ℝ` without the point `(1, 1/2)` of its right edge is again an ideal triangle:
its boundary edges are the left edge `x = 0` and the two parts `y < 1/2` and `y > 1/2` of the
right edge.  Two parallel arcs across it share the left edge only.  Exchanging the heights of
their two ends on the left edge, which are consecutive there, multiplies the class by
`q⁻¹ = r⁻²` when the two ends carry the same state, for every ring of coefficients and every
`r`: this is proved from the skein relation at a crossing of the two arcs and from the trivial
arc relation, which kills the smoothing with a cap at the left edge.  When the higher end of the
positively ordered diagram carries the state `+` and the lower end the state `-`, the exchange
multiplies the class by `q` instead.  When they carry the states `-` and `+`, the cap survives,
and the skein relation together with the state exchange relation gives the relation (20) of the
source between the two orders.  At `q² = 1` the three cases become one relation, with the
factor `q`. -/

section HeightExchange

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- Two parallel arcs of the strip without the point `(1, 1/2)`: the vertical ribbons over the
segments `y = 0` and `y = 1`, the first at the height `0` and the second at the height `1`.  On
the left edge the end of the first arc has the state `s₀` and the end of the second arc the
state `s₁`; on the right edge they have the states `μ₀` and `μ₁`. -/
def flatPair (s₀ s₁ μ₀ μ₁ : ℤˣ) :
    StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) BigonTriangle.surface :=
  BigonTriangle.pairTangle ![0, 1] Bigon.separated_flat₂ ![0, 1]
    (Bigon.endLabels ![s₀, s₁] ![μ₀, μ₁])

/-- The two arcs of `flatPair` after the exchange of the heights of their ends on the left edge:
the ribbon over the segment `y = 0` descends from the height `1` on the left edge to the height
`0` on the right edge, and the ribbon over the segment `y = 1` rises from the height `0` to the
height `1`.  The states are those of `flatPair`. -/
def twistPair (s₀ s₁ μ₀ μ₁ : ℤˣ) :
    StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) BigonTriangle.surface :=
  BigonTriangle.pairTangle ![1, 0] Bigon.separated_twist₂ ![0, 1]
    (Bigon.endLabels ![s₀, s₁] ![μ₀, μ₁])

/-- The right cap of the strip without the point `(1, 1/2)`: an arc that leaves the right edge
at `(1, -8)`, passes to the left of the removed point and returns to the right edge at `(1, 8)`;
its end over `(1, -8)` has the state `μ₀` and its end over `(1, 8)` the state `μ₁`. -/
noncomputable def rightCap (μ₀ μ₁ : ℤˣ) :
    StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) BigonTriangle.surface :=
  BigonTriangle.rightCapTangle fun b => bif b then μ₁ else μ₀

/-- **Height exchange, two ends with the same state** (Lemma 2.4, the first two identities of
(19)).  The surface is the strip `[0, 1] × ℝ` without the point `(1, 1/2)`.  The tangle
`flatPair` consists of the points over the level `y = 0` with heights in `[-1/4, 1/4]` and of
those over the level `y = 1` with heights in `[3/4, 5/4]`; in `twistPair` the heights over the
level `0` are those within `1/4` of `1 - x`, and over the level `1` those within `1/4` of `x`.
The two tangles differ by the heights of the two ends on the left edge; when these have the same
state `s`, the class of the first is `q⁻¹ = r⁻²` times the class of the second, for every ring
of coefficients. -/
theorem mk_flatPair (s μ₀ μ₁ : ℤˣ) :
    StatedSkein.mk BigonTriangle.orientation R r (flatPair s s μ₀ μ₁) =
        (((r ^ 2)⁻¹ : Rˣ) : R) •
          StatedSkein.mk BigonTriangle.orientation R r (twistPair s s μ₀ μ₁) ∧
      (∀ (a : Icc (0 : ℝ) 1) (b : ℝ),
        (a, b) ∈ BigonTriangle.surface ↔ ¬((a : ℝ) = 1 ∧ b = 1 / 2)) ∧
      ∀ (s₀ s₁ : ℤˣ) (a : Icc (0 : ℝ) 1) (b h : ℝ) (hz : (a, b) ∈ BigonTriangle.surface),
        (((⟨(a, b), hz⟩ : BigonTriangle.surface), h) ∈ (flatPair s₀ s₁ μ₀ μ₁).1.1 ↔
            b = 0 ∧ |h| ≤ 1 / 4 ∨ b = 1 ∧ |h - 1| ≤ 1 / 4) ∧
          (((⟨(a, b), hz⟩ : BigonTriangle.surface), h) ∈ (twistPair s₀ s₁ μ₀ μ₁).1.1 ↔
            b = 0 ∧ |h - (1 - a)| ≤ 1 / 4 ∨ b = 1 ∧ |h - a| ≤ 1 / 4) := by
  refine ⟨BigonTriangle.mk_pairTangle_flat_same R r s μ₀ μ₁ _ _, fun a b => ?_,
    fun s₀ s₁ a b h hz => ⟨?_, ?_⟩⟩
  · rw [BigonTriangle.mem_surface_iff, not_and]
  · rw [flatPair, BigonTriangle.mem_pairTangle_bands, Fin.exists_fin_two]
    simp
  · rw [twistPair, BigonTriangle.mem_pairTangle_bands, Fin.exists_fin_two]
    simp [sub_eq_add_neg]

/-- **Which of the two orders is the positive one.**  The map
`ψ (x₀, x₁) = (x₀ / (1 + x₀), (x₁ + 1) / 2)` is an orientation-preserving chart of the strip
without the point `(1, 1/2)` at its left edge.  It carries the higher end of the standard
pictures, over `(0, -1)`, to the end of `twistPair` at the level `0`, with the state `s₀`, and
the lower end, over `(0, 1)`, to the end of `twistPair` at the level `1`, with the state `s₁`:
on the left edge the two ends of `twistPair` are in positive order.  The two ends of `flatPair`
on the left edge are the same segments with the heights reversed by `h ↦ 1 - h`: they are in
negative order.  So, for two ends with the same state, the class of the positively ordered
diagram is `q = r²` times the class of the negatively ordered one. -/
theorem mk_twistPair (s₀ s₁ μ₀ μ₁ : ℤˣ) :
    ∃ ψ : EuclideanHalfSpace 2 → BigonTriangle.surface,
      IsOrientedHalfDisc BigonTriangle.orientation ψ ∧
        (∀ x, (((ψ x : BigonTriangle.surface) : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = x.1 0 / (1 + x.1 0) ∧
          ((ψ x : BigonTriangle.surface) : Icc (0 : ℝ) 1 × ℝ).2 = (x.1 1 + 1) / 2) ∧
        Prod.map ψ id '' upperEnd ⊆ (twistPair s₀ s₁ μ₀ μ₁).1.2 s₀ ∧
        Prod.map ψ id '' lowerEnd ⊆ (twistPair s₀ s₁ μ₀ μ₁).1.2 s₁ ∧
        Prod.map ψ (fun h : ℝ => 1 - h) '' upperEnd ⊆ (flatPair s₀ s₁ μ₀ μ₁).1.2 s₀ ∧
        Prod.map ψ (fun h : ℝ => 1 - h) '' lowerEnd ⊆ (flatPair s₀ s₁ μ₀ μ₁).1.2 s₁ ∧
        StatedSkein.mk BigonTriangle.orientation R r (twistPair s₀ s₀ μ₀ μ₁) =
          ((r ^ 2 : Rˣ) : R) •
            StatedSkein.mk BigonTriangle.orientation R r (flatPair s₀ s₀ μ₀ μ₁) := by
  have hfst : ∀ x : EuclideanHalfSpace 2,
      (((BigonTriangle.leftChart (1 / 2) (1 / 2) x : BigonTriangle.surface) :
        Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = x.1 0 / (1 + x.1 0) := fun x => by
    rw [BigonTriangle.coe_leftChart, Bigon.leftChart_fst_coe]
  have hsnd : ∀ x : EuclideanHalfSpace 2,
      ((BigonTriangle.leftChart (1 / 2) (1 / 2) x : BigonTriangle.surface) :
        Icc (0 : ℝ) 1 × ℝ).2 = (x.1 1 + 1) / 2 := fun x => by
    rw [BigonTriangle.coe_leftChart]
    show 1 / 2 * x.1 1 + 1 / 2 = _
    ring
  refine ⟨BigonTriangle.leftChart (1 / 2) (1 / 2),
    BigonTriangle.isOrientedHalfDisc_leftChart (by norm_num) _, fun x => ⟨hfst x, hsnd x⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, ⟨h0, h1, hh⟩, rfl⟩
    rw [twistPair, BigonTriangle.mem_pairTangle_ends, Fin.exists_fin_two]
    refine Or.inl (Or.inl ⟨rfl, ?_, ?_, ?_⟩)
    · rw [Prod.map_fst, hfst, h0, zero_div]
    · rw [Prod.map_fst, hsnd, h1]
      norm_num
    · simpa using hh
  · rintro _ ⟨p, ⟨h0, h1, hh⟩, rfl⟩
    rw [twistPair, BigonTriangle.mem_pairTangle_ends, Fin.exists_fin_two]
    refine Or.inr (Or.inl ⟨rfl, ?_, ?_, ?_⟩)
    · rw [Prod.map_fst, hfst, h0, zero_div]
    · rw [Prod.map_fst, hsnd, h1]
      norm_num
    · simpa using hh
  · rintro _ ⟨p, ⟨h0, h1, hh⟩, rfl⟩
    rw [flatPair, BigonTriangle.mem_pairTangle_ends, Fin.exists_fin_two]
    refine Or.inl (Or.inl ⟨rfl, ?_, ?_, ?_⟩)
    · rw [Prod.map_fst, hfst, h0, zero_div]
    · rw [Prod.map_fst, hsnd, h1]
      norm_num
    · show |(1 - p.2) - 0| ≤ 1 / 4
      rw [sub_zero, abs_sub_comm]
      exact hh
  · rintro _ ⟨p, ⟨h0, h1, hh⟩, rfl⟩
    rw [flatPair, BigonTriangle.mem_pairTangle_ends, Fin.exists_fin_two]
    refine Or.inr (Or.inl ⟨rfl, ?_, ?_, ?_⟩)
    · rw [Prod.map_fst, hfst, h0, zero_div]
    · rw [Prod.map_fst, hsnd, h1]
      norm_num
    · show |(1 - p.2) - 1| ≤ 1 / 4
      rw [sub_sub_cancel_left, abs_neg]
      exact hh
  · rw [(mk_flatPair R r s₀ μ₀ μ₁).1, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_smul]

/-- **Height exchange, two ends with the states `+` and `-`** (Lemma 2.4, the third identity of
(19)).  Let the left end at the level `0` have the state `+` and the left end at the level `1`
the state `-`, so that in the positively ordered diagram `twistPair` the higher end has the
state `+` and the lower end the state `-`.  Then the class of the negatively ordered diagram
`flatPair` is `q = r²` times the class of `twistPair`, for every ring of coefficients: the
factor is `q`, and not `q⁻¹` as for two ends with the same state. -/
theorem mk_flatPair_pos_neg (μ₀ μ₁ : ℤˣ) :
    StatedSkein.mk BigonTriangle.orientation R r (flatPair 1 (-1) μ₀ μ₁) =
      ((r ^ 2 : Rˣ) : R) •
        StatedSkein.mk BigonTriangle.orientation R r (twistPair 1 (-1) μ₀ μ₁) :=
  BigonTriangle.mk_pairTangle_flat_pos_neg R r ![μ₀, μ₁] ![0, 1] ![0, 1]

/-- **Height exchange, two ends with the states `-` and `+`** (Lemma 2.4, relation (20):
`q^(3/2) [negative order] - q^(-3/2) [positive order] = (q² - q⁻²) [cap]`).  Let the left end at
the level `0` have the state `-` and the left end at the level `1` the state `+`.  In the
positively ordered diagram `twistPair` the end with the state `-` is the higher one, and the
state exchange relation (13) holds for it: its class is `q² = r⁴` times the class of the same
diagram with the two states exchanged plus `q^(-1/2) = r⁻¹` times the class of the right cap.
With the negatively ordered diagram `flatPair`, `r³` times its class minus `r⁻³` times the class
of `twistPair` is `r⁴ - r⁻⁴` times the class of the right cap, for every ring of coefficients.
The right cap is the vertical ribbon, of heights within `1/4` of `y / 16`, over the arc
`x (320 - y²) = 256`, `|y| ≤ 8`, which joins the points `(1, -8)` and `(1, 8)` of the two right
edges; its ends there have the states `μ₀` and `μ₁`. -/
theorem mk_flatPair_neg_pos (μ₀ μ₁ : ℤˣ) :
    ((r ^ 3 : Rˣ) : R) • StatedSkein.mk BigonTriangle.orientation R r (flatPair (-1) 1 μ₀ μ₁) -
          (((r ^ 3)⁻¹ : Rˣ) : R) •
            StatedSkein.mk BigonTriangle.orientation R r (twistPair (-1) 1 μ₀ μ₁) =
        (((r ^ 4 : Rˣ) : R) - (((r ^ 4)⁻¹ : Rˣ) : R)) •
          StatedSkein.mk BigonTriangle.orientation R r (rightCap μ₀ μ₁) ∧
      StatedSkein.mk BigonTriangle.orientation R r (twistPair (-1) 1 μ₀ μ₁) =
        ((r ^ 4 : Rˣ) : R) •
            StatedSkein.mk BigonTriangle.orientation R r (twistPair 1 (-1) μ₀ μ₁) +
          ((r⁻¹ : Rˣ) : R) • StatedSkein.mk BigonTriangle.orientation R r (rightCap μ₀ μ₁) ∧
      ∀ (a : Icc (0 : ℝ) 1) (b h : ℝ) (hz : (a, b) ∈ BigonTriangle.surface),
        (((⟨(a, b), hz⟩ : BigonTriangle.surface), h) ∈ (rightCap μ₀ μ₁).1.1 ↔
            |b| ≤ 8 ∧ (a : ℝ) * (320 - b ^ 2) = 256 ∧ |h - b / 16| ≤ 1 / 4) ∧
          ∀ l : ℤˣ, ((⟨(a, b), hz⟩ : BigonTriangle.surface), h) ∈ (rightCap μ₀ μ₁).1.2 l ↔
            (a : ℝ) = 1 ∧ (b = -8 ∧ |h + 1 / 2| ≤ 1 / 4 ∧ μ₀ = l ∨
              b = 8 ∧ |h - 1 / 2| ≤ 1 / 4 ∧ μ₁ = l) := by
  have hcap : (fun b : Bool => bif b then (![μ₀, μ₁] : Fin 2 → ℤˣ) 1 else
      (![μ₀, μ₁] : Fin 2 → ℤˣ) 0) = fun b => bif b then μ₁ else μ₀ := by
    funext b
    cases b <;> rfl
  have h20 := BigonTriangle.mk_pairTangle_flat_neg_pos R r ![μ₀, μ₁] ![0, 1] ![0, 1]
  have h13 := BigonTriangle.mk_pairTangle_twist_neg_pos R r ![μ₀, μ₁] ![0, 1]
  rw [hcap] at h20 h13
  exact ⟨h20, h13, fun a b h hz =>
    ⟨BigonTriangle.mem_rightCapTangle_bands_iff _ _, fun l =>
      BigonTriangle.mem_rightCapTangle_ends_iff _ l _⟩⟩

/-- **The ends of the two diagrams, and the height exchange at `q = 1` and `q = -1`**
(Lemma 2.4 (b), relation (21)).  The ends of `flatPair` and of `twistPair` are the parts of
their ribbons over the two edges of the strip: over the left edge `x = 0` the end at the level
`y = 0` has the state `s₀` and the end at the level `y = 1` the state `s₁`, and over the right
edge `x = 1` they have the states `μ₀` and `μ₁`.  When `q² = r⁴ = 1`, for all states `s₀` and
`s₁` of the two left ends, the class of the negatively ordered diagram is `q = r²` times the
class of the positively ordered one: for two equal states this is the relation with the factor
`q⁻¹ = q`, for the states `+`, `-` it is the third identity of (19), and for the states `-`, `+`
the right-hand side of (20) vanishes and `q⁻³ = q`. -/
theorem mk_flatPair_of_pow_four (hr : (r : R) ^ 4 = 1) (s₀ s₁ μ₀ μ₁ : ℤˣ) :
    StatedSkein.mk BigonTriangle.orientation R r (flatPair s₀ s₁ μ₀ μ₁) =
        ((r ^ 2 : Rˣ) : R) •
          StatedSkein.mk BigonTriangle.orientation R r (twistPair s₀ s₁ μ₀ μ₁) ∧
      ∀ (a : Icc (0 : ℝ) 1) (b h : ℝ) (hz : (a, b) ∈ BigonTriangle.surface) (l : ℤˣ),
        (((⟨(a, b), hz⟩ : BigonTriangle.surface), h) ∈ (flatPair s₀ s₁ μ₀ μ₁).1.2 l ↔
            ((⟨(a, b), hz⟩ : BigonTriangle.surface), h) ∈ (flatPair s₀ s₁ μ₀ μ₁).1.1 ∧
              ((a : ℝ) = 0 ∧ (b = 0 ∧ s₀ = l ∨ b = 1 ∧ s₁ = l) ∨
                (a : ℝ) = 1 ∧ (b = 0 ∧ μ₀ = l ∨ b = 1 ∧ μ₁ = l))) ∧
          (((⟨(a, b), hz⟩ : BigonTriangle.surface), h) ∈ (twistPair s₀ s₁ μ₀ μ₁).1.2 l ↔
            ((⟨(a, b), hz⟩ : BigonTriangle.surface), h) ∈ (twistPair s₀ s₁ μ₀ μ₁).1.1 ∧
              ((a : ℝ) = 0 ∧ (b = 0 ∧ s₀ = l ∨ b = 1 ∧ s₁ = l) ∨
                (a : ℝ) = 1 ∧ (b = 0 ∧ μ₀ = l ∨ b = 1 ∧ μ₁ = l))) := by
  have h4 : r ^ 4 = 1 := Units.ext (by simpa using hr)
  have hq : (((r ^ 2)⁻¹ : Rˣ) : R) = ((r ^ 2 : Rˣ) : R) := by
    have h22 : r ^ 2 * r ^ 2 = 1 := by rw [← pow_add]; exact h4
    rw [inv_eq_of_mul_eq_one_right h22]
  refine ⟨?_, fun a b h hz l => ⟨?_, ?_⟩⟩
  · rcases Int.units_eq_one_or s₀ with rfl | rfl <;> rcases Int.units_eq_one_or s₁ with rfl | rfl
    · rw [(mk_flatPair R r 1 μ₀ μ₁).1, hq]
    · exact mk_flatPair_pos_neg R r μ₀ μ₁
    · have h20 := (mk_flatPair_neg_pos R r μ₀ μ₁).1
      rw [h4, inv_one, sub_self, zero_smul, sub_eq_zero] at h20
      have h8 : r ^ 2 * (r ^ 3 * r ^ 3) = 1 := by
        rw [← pow_add, ← pow_add, show 2 + (3 + 3) = 4 + 4 from rfl, pow_add, h4, one_mul]
      have h6 : (r ^ 3)⁻¹ * (r ^ 3)⁻¹ = r ^ 2 := by
        rw [← mul_inv]
        exact inv_eq_of_mul_eq_one_left h8
      calc StatedSkein.mk BigonTriangle.orientation R r (flatPair (-1) 1 μ₀ μ₁)
          = (((r ^ 3)⁻¹ : Rˣ) : R) • ((r ^ 3 : Rˣ) : R) •
              StatedSkein.mk BigonTriangle.orientation R r (flatPair (-1) 1 μ₀ μ₁) := by
            rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
        _ = (((r ^ 3)⁻¹ : Rˣ) : R) • (((r ^ 3)⁻¹ : Rˣ) : R) •
              StatedSkein.mk BigonTriangle.orientation R r (twistPair (-1) 1 μ₀ μ₁) := by
            rw [h20]
        _ = ((r ^ 2 : Rˣ) : R) •
              StatedSkein.mk BigonTriangle.orientation R r (twistPair (-1) 1 μ₀ μ₁) := by
            rw [smul_smul, ← Units.val_mul, h6]
    · rw [(mk_flatPair R r (-1) μ₀ μ₁).1, hq]
  · rw [flatPair, BigonTriangle.mem_pairTangle_ends_iff, Fin.exists_fin_two]
    refine and_congr_right fun hmem => ?_
    obtain ⟨j, hj, -⟩ := (BigonTriangle.mem_pairTangle_bands _ _ _ _).1 hmem
    have hb : b = 0 ∨ b = 1 := by
      fin_cases j
      · exact Or.inl hj
      · exact Or.inr hj
    simp [Bigon.endLabels]
    tauto
  · rw [twistPair, BigonTriangle.mem_pairTangle_ends_iff, Fin.exists_fin_two]
    refine and_congr_right fun hmem => ?_
    obtain ⟨j, hj, -⟩ := (BigonTriangle.mem_pairTangle_bands _ _ _ _).1 hmem
    have hb : b = 0 ∨ b = 1 := by
      fin_cases j
      · exact Or.inl hj
      · exact Or.inr hj
    simp [Bigon.endLabels]
    tauto

/-- **The diagrams of the height exchange move are not zero.**  Over a non-trivial ring with
`3 = 0`, at a unit `r` with `r² = -1`, where `q = -1`: the two parallel arcs with their left
ends in negative order, the same arcs with their left ends in positive order, and the cap on the
right side have non-zero classes, whatever the states of their ends, and the classes of the two
orders are different.  So the relations of the height exchange move are not relations between
zero classes, and the order of the heights of two ends on one boundary edge matters. -/
theorem mk_flatPair_ne_twistPair [Nontrivial R] (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1)
    (s₀ s₁ μ₀ μ₁ : ℤˣ) :
    StatedSkein.mk BigonTriangle.orientation R r (flatPair s₀ s₁ μ₀ μ₁) ≠ 0 ∧
      StatedSkein.mk BigonTriangle.orientation R r (twistPair s₀ s₁ μ₀ μ₁) ≠ 0 ∧
      StatedSkein.mk BigonTriangle.orientation R r (flatPair s₀ s₁ μ₀ μ₁) ≠
        StatedSkein.mk BigonTriangle.orientation R r (twistPair s₀ s₁ μ₀ μ₁) ∧
      StatedSkein.mk BigonTriangle.orientation R r (rightCap μ₀ μ₁) ≠ 0 :=
  ⟨BigonTriangle.mk_pairTangle_ne_zero h3 hr _ _ _,
    BigonTriangle.mk_pairTangle_ne_zero h3 hr _ _ _,
    BigonTriangle.mk_pairTangle_flat_ne_twist h3 hr _ _,
    BigonTriangle.mk_rightCapTangle_ne_zero h3 hr _⟩

/-- **The factor of the height exchange move is the only possible one.**  Over a field with
`3 = 0`, at a unit `r` with `r² = -1`: if the class of the two parallel arcs with their left
ends in negative order, both with the state `s`, is `c` times the class of the same arcs with
their left ends in positive order, then `c` is the factor `q⁻¹ = r⁻²` of the source. -/
theorem flatPair_coeff {K : Type*} [Field K] {r : Kˣ} (h3 : (3 : K) = 0)
    (hr : (r : K) ^ 2 = -1) (s μ₀ μ₁ : ℤˣ) (c : K)
    (h : StatedSkein.mk BigonTriangle.orientation K r (flatPair s s μ₀ μ₁) =
      c • StatedSkein.mk BigonTriangle.orientation K r (twistPair s s μ₀ μ₁)) :
    c = (((r ^ 2)⁻¹ : Kˣ) : K) := by
  rw [(mk_flatPair K r s μ₀ μ₁).1] at h
  by_contra hc
  have h0 : (c - (((r ^ 2)⁻¹ : Kˣ) : K)) •
      StatedSkein.mk BigonTriangle.orientation K r (twistPair s s μ₀ μ₁) = 0 := by
    rw [sub_smul, ← h, sub_self]
  exact (mk_flatPair_ne_twistPair K r h3 hr s s μ₀ μ₁).2.1
    ((IsUnit.mk0 _ (sub_ne_zero.2 hc)).smul_eq_zero.1 h0)

/-- **The height exchange move at the generic parameter.**  Over the ring `ℤ[T;T⁻¹]` of Laurent
polynomials, at its unit `u = T`, where `q = T²` is not a root of unity: the two parallel arcs
with their left ends in negative order, the same arcs with their left ends in positive order,
and the cap on the right side have non-zero classes, whatever the states of their ends, and the
classes of the two orders are different. -/
theorem mk_flatPair_ne_twistPair_laurent (u : (LaurentPolynomial ℤ)ˣ)
    (hu : (u : LaurentPolynomial ℤ) = LaurentPolynomial.T 1) (s₀ s₁ μ₀ μ₁ : ℤˣ) :
    StatedSkein.mk BigonTriangle.orientation (LaurentPolynomial ℤ) u
        (flatPair s₀ s₁ μ₀ μ₁) ≠ 0 ∧
      StatedSkein.mk BigonTriangle.orientation (LaurentPolynomial ℤ) u
        (twistPair s₀ s₁ μ₀ μ₁) ≠ 0 ∧
      StatedSkein.mk BigonTriangle.orientation (LaurentPolynomial ℤ) u
          (flatPair s₀ s₁ μ₀ μ₁) ≠
        StatedSkein.mk BigonTriangle.orientation (LaurentPolynomial ℤ) u
          (twistPair s₀ s₁ μ₀ μ₁) ∧
      StatedSkein.mk BigonTriangle.orientation (LaurentPolynomial ℤ) u (rightCap μ₀ μ₁) ≠ 0 := by
  obtain rfl : u = (LaurentPolynomial.isUnit_T 1).unit :=
    Units.ext (hu.trans (IsUnit.unit_spec _).symm)
  have h := mk_flatPair_ne_twistPair F9 F9.i F9.three_eq_zero F9.i_sq s₀ s₁ μ₀ μ₁
  exact ⟨StatedSkein.mk_ne_zero_of_map _ _ eval₂_unit_T_F9 h.1,
    StatedSkein.mk_ne_zero_of_map _ _ eval₂_unit_T_F9 h.2.1,
    StatedSkein.mk_ne_of_map _ _ eval₂_unit_T_F9 h.2.2.1,
    StatedSkein.mk_ne_zero_of_map _ _ eval₂_unit_T_F9 h.2.2.2⟩

end HeightExchange

/-! ### The trivial arc in negative order

The strip `[0, 1] × ℝ` is a bigon.  Its left edge `x = 0` runs in the direction of decreasing
`y`, so a trivial arc at the left edge whose ends are in positive order has its higher end below
its lower end in the picture.  The same arc with the heights reversed has its ends in negative
order, and relation (18) of the source (Lemma 2.3) gives its class: `-q³` times the class of the
positively ordered arc with the same states on its higher and on its lower end. -/

section ReflectedArc

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The trivial arc at the left edge of the strip `[0, 1] × ℝ` with its ends in positive order:
its higher end has the state `μ` and its lower end the state `ν`. -/
noncomputable def leftArc (μ ν : ℤˣ) :
    StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) :=
  Bigon.returnCapTangle fun b => bif b then ν else μ

/-- The trivial arc at the left edge of the strip `[0, 1] × ℝ` with its ends in negative order:
the arc `leftArc` with the heights reversed.  Its higher end has the state `μ` and its lower end
the state `ν`. -/
noncomputable def reflectedArc (μ ν : ℤˣ) :
    StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) :=
  Bigon.reflectedCapTangle fun b => bif b then μ else ν

/-- **The trivial arc of the strip in positive order** (Lemma 2.3, relation (17)).  The map
`ψ (x₀, x₁) = (x₀ / (1 + x₀), (x₁ + 1) / 2)` is an orientation-preserving chart of the strip
`[0, 1] × ℝ` at its left edge, and `leftArc μ ν` is the image of the standard trivial arc under
`ψ`, the heights being kept: its higher end, with the state `μ`, lies over the point `(0, 0)`
and its lower end, with the state `ν`, over the point `(0, 1)`.  Its class is `q^(-1/2) = r⁻¹`
for the states `+`, `-`, it is `-q^(-5/2) = -r⁻⁵` for the states `-`, `+`, and `0` for two equal
states, times the class of the empty tangle. -/
theorem mk_leftArc (μ ν : ℤˣ) :
    ∃ ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ,
      IsOrientedHalfDisc Bigon.orientation ψ ∧
        (∀ x, ((ψ x).1 : ℝ) = x.1 0 / (1 + x.1 0) ∧ (ψ x).2 = (x.1 1 + 1) / 2) ∧
        (leftArc μ ν).1.1 = Prod.map ψ id '' returnArc ∧
        (leftArc μ ν).1.2 =
          addEnds (fun _ => ∅) (Prod.map ψ id '' upperEnd) (Prod.map ψ id '' lowerEnd) μ ν ∧
        StatedSkein.mk Bigon.orientation R r (leftArc 1 (-1)) =
          ((r⁻¹ : Rˣ) : R) • StatedSkein.mk Bigon.orientation R r (StatedTangle.empty _ _ ℤˣ) ∧
        StatedSkein.mk Bigon.orientation R r (leftArc (-1) 1) =
          -((((r ^ 5)⁻¹ : Rˣ) : R) •
            StatedSkein.mk Bigon.orientation R r (StatedTangle.empty _ _ ℤˣ)) ∧
        StatedSkein.mk Bigon.orientation R r (leftArc μ μ) = 0 := by
  refine ⟨Bigon.leftChart (1 / 2) (1 / 2), Bigon.isOrientedHalfDisc_leftChart (by norm_num) _,
    fun x => ⟨Bigon.leftChart_fst_coe _ _ x, ?_⟩, Bigon.returnCapTangle_bands _,
    Bigon.returnCapTangle_ends _, ?_, ?_, ?_⟩
  · show 1 / 2 * x.1 1 + 1 / 2 = _
    ring
  · exact Bigon.mk_returnCapTangle_pos_neg R r _ rfl rfl
  · exact Bigon.mk_returnCapTangle_neg_pos R r _ rfl rfl
  · exact Bigon.mk_returnCapTangle_same R r _ rfl

/-- **The trivial arc in negative order** (Lemma 2.3, relation (18)).  With the chart `ψ` of the
left edge of the strip, `reflectedArc μ ν` is the image of the standard trivial arc under `ψ`
with the heights reversed by `h ↦ 1 - h`.  The image of the upper end of the standard picture
is now the lower of its two ends, over the point `(0, 0)`, with the state `ν`, and the image of
the lower end is the higher one, over the point `(0, 1)`, with the state `μ`: the higher end
comes first in the direction of the boundary, and the two ends are in negative order.  For all
states `μ` and `ν` its class is `-q³ = -r⁶` times the class of the positively ordered arc with
the same state `μ` on its higher end and the same state `ν` on its lower end. -/
theorem mk_reflectedArc (μ ν : ℤˣ) :
    ∃ ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ,
      IsOrientedHalfDisc Bigon.orientation ψ ∧
        (∀ x, ((ψ x).1 : ℝ) = x.1 0 / (1 + x.1 0) ∧ (ψ x).2 = (x.1 1 + 1) / 2) ∧
        (reflectedArc μ ν).1.1 = Prod.map ψ (fun h : ℝ => 1 - h) '' returnArc ∧
        (reflectedArc μ ν).1.2 =
          addEnds (fun _ => ∅) (Prod.map ψ (fun h : ℝ => 1 - h) '' upperEnd)
            (Prod.map ψ (fun h : ℝ => 1 - h) '' lowerEnd) ν μ ∧
        StatedSkein.mk Bigon.orientation R r (reflectedArc μ ν) =
          -(((r ^ 6 : Rˣ) : R) • StatedSkein.mk Bigon.orientation R r (leftArc μ ν)) := by
  refine ⟨Bigon.leftChart (1 / 2) (1 / 2), Bigon.isOrientedHalfDisc_leftChart (by norm_num) _,
    fun x => ⟨Bigon.leftChart_fst_coe _ _ x, ?_⟩, Bigon.reflectedCapTangle_bands _,
    Bigon.reflectedCapTangle_ends _, ?_⟩
  · show 1 / 2 * x.1 1 + 1 / 2 = _
    ring
  · have hsame : ∀ s : ℤˣ, StatedSkein.mk Bigon.orientation R r (reflectedArc s s) =
        -(((r ^ 6 : Rˣ) : R) • StatedSkein.mk Bigon.orientation R r (leftArc s s)) := fun s => by
      rw [reflectedArc, leftArc, Bigon.mk_reflectedCapTangle_same R r _ rfl,
        Bigon.mk_returnCapTangle_same R r _ rfl, smul_zero, neg_zero]
    have hpn : StatedSkein.mk Bigon.orientation R r (reflectedArc 1 (-1)) =
        -(((r ^ 6 : Rˣ) : R) • StatedSkein.mk Bigon.orientation R r (leftArc 1 (-1))) := by
      have e : r ^ 6 * r⁻¹ = r ^ 5 := by group
      rw [reflectedArc, leftArc, Bigon.mk_reflectedCapTangle_pos_neg R r _ rfl rfl,
        Bigon.mk_returnCapTangle_pos_neg R r _ rfl rfl, smul_smul, ← Units.val_mul, e]
    have hnp : StatedSkein.mk Bigon.orientation R r (reflectedArc (-1) 1) =
        -(((r ^ 6 : Rˣ) : R) • StatedSkein.mk Bigon.orientation R r (leftArc (-1) 1)) := by
      have e : r ^ 6 * (r ^ 5)⁻¹ = r := by group
      rw [reflectedArc, leftArc, Bigon.mk_reflectedCapTangle_neg_pos R r _ rfl rfl,
        Bigon.mk_returnCapTangle_neg_pos R r _ rfl rfl, smul_neg, neg_neg, smul_smul,
        ← Units.val_mul, e]
    rcases Int.units_eq_one_or μ with rfl | rfl <;> rcases Int.units_eq_one_or ν with rfl | rfl
    · exact hsame 1
    · exact hpn
    · exact hnp
    · exact hsame (-1)

/-- **The values of the trivial arc in negative order.**  The class of the arc `reflectedArc`
with the state `+` on its higher end and the state `-` on its lower end is `-q^(5/2) = -r⁵`
times the class of the empty tangle, and not `q^(-1/2) = r⁻¹` as for the positively ordered arc
with these states; with the state `-` on its higher end and the state `+` on its lower end its
class is `q^(1/2) = r` times the class of the empty tangle, and not `-q^(-5/2) = -r⁻⁵`; with the
same state on its two ends its class is `0`. -/
theorem mk_reflectedArc_pos_neg (μ : ℤˣ) :
    StatedSkein.mk Bigon.orientation R r (reflectedArc 1 (-1)) =
        -(((r ^ 5 : Rˣ) : R) •
          StatedSkein.mk Bigon.orientation R r (StatedTangle.empty _ _ ℤˣ)) ∧
      StatedSkein.mk Bigon.orientation R r (reflectedArc (-1) 1) =
        (r : R) • StatedSkein.mk Bigon.orientation R r (StatedTangle.empty _ _ ℤˣ) ∧
      StatedSkein.mk Bigon.orientation R r (reflectedArc μ μ) = 0 :=
  ⟨Bigon.mk_reflectedCapTangle_pos_neg R r _ rfl rfl,
    Bigon.mk_reflectedCapTangle_neg_pos R r _ rfl rfl,
    Bigon.mk_reflectedCapTangle_same R r _ rfl⟩

end ReflectedArc

/-! ### A lower bound with boundary at every parameter

The counit of the bigon is a linear form on its stated skein module with the value `1` on the
class of the empty tangle, over every ring and for every parameter.  So the empty tangle of the
bigon, and every family of parallel arcs with the same states at its two ends, spans a free
submodule of rank one; at a generic parameter this separates the two height orders of a trivial
arc. -/

section GenericLowerBound

open scoped LaurentPolynomial

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- **No torsion on the empty tangle of the bigon.**  Over every commutative ring and for every
parameter, a scalar multiple of the class of the empty tangle of the bigon vanishes only for the
scalar `0`: the bigon has a boundary, and its stated skein module contains a free module of rank
one at every parameter, not only where `q³ = -1`. -/
theorem smul_mk_empty_bigon_eq_zero_iff (c : R) :
    c • StatedSkein.mk Bigon.orientation R r (StatedTangle.empty _ _ ℤˣ) = 0 ↔ c = 0 := by
  constructor
  · intro h
    obtain ⟨ε, hε⟩ := Bigon.exists_counit R r
    have h1 := hε 0 Fin.elim0 Fin.elim0
    rw [Bigon.arcs, Bigon.arcs_zero] at h1
    have h2 := congrArg ε h
    rw [map_smul, h1, map_zero] at h2
    simpa using h2
  · rintro rfl
    rw [zero_smul]

/-- **No torsion on parallel arcs with equal states.**  Over every ring and for every parameter,
a scalar multiple of the class of `n` parallel arcs of the bigon, each with the same state at its
two ends, vanishes only for the scalar `0`. -/
theorem smul_mk_arcs_eq_zero_iff {n : ℕ} (η : Fin n → ℤˣ) (c : R) :
    c • StatedSkein.mk Bigon.orientation R r (Bigon.arcs.tangle 1 η η) = 0 ↔ c = 0 := by
  constructor
  · intro h
    obtain ⟨ε, hε⟩ := Bigon.exists_counit R r
    have h1 := hε n η η
    rw [Bigon.arcs, if_pos rfl] at h1
    have h2 := congrArg ε h
    rw [map_smul, h1, map_zero] at h2
    simpa using h2
  · rintro rfl
    rw [zero_smul]

/-- Parallel arcs whose states differ at the two ends of some arc are not in the class of the
arcs with equal states, over every ring with `1 ≠ 0`. -/
theorem mk_arcs_ne_of_ne [Nontrivial R] {n : ℕ} {η μ : Fin n → ℤˣ} (h : η ≠ μ) :
    StatedSkein.mk Bigon.orientation R r (Bigon.arcs.tangle 1 η η) ≠
      StatedSkein.mk Bigon.orientation R r (Bigon.arcs.tangle 1 η μ) := by
  intro e
  obtain ⟨ε, hε⟩ := Bigon.exists_counit R r
  have h1 := hε n η η
  have h2 := hε n η μ
  rw [Bigon.arcs] at h1 h2
  rw [if_pos rfl] at h1
  rw [if_neg h] at h2
  rw [e, h2] at h1
  exact zero_ne_one h1

/-- **The two height orders of a trivial arc differ at a generic parameter.**  Over the Laurent
polynomials `ℤ[T;T⁻¹]` with `r = T`, where `q³ + 1 = T⁶ + 1` is not zero:

* the class of the empty tangle of the bigon is not killed by `T⁶ + 1`;
* the trivial arc at the left edge in negative order, with the state `+` on its higher end and
  the state `-` on its lower end, is not `r⁻¹` times the empty tangle, the value of the arc in
  positive order with these states;
* with the state `-` on its higher end and `+` on its lower end it is not `-r⁻⁵` times the empty
  tangle, the value of the arc in positive order.

So the relation of a trivial arc holds in one height order only, and a definition imposing it in
both orders, which would make the empty tangle a torsion element, is excluded. -/
theorem mk_reflectedArc_ne_laurent (u : ℤ[T;T⁻¹]ˣ) (hu : (u : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) :
    ((LaurentPolynomial.T 6 + 1 : ℤ[T;T⁻¹]) •
        StatedSkein.mk Bigon.orientation ℤ[T;T⁻¹] u (StatedTangle.empty _ _ ℤˣ) ≠ 0) ∧
      StatedSkein.mk Bigon.orientation ℤ[T;T⁻¹] u (reflectedArc 1 (-1)) ≠
        ((u⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
          StatedSkein.mk Bigon.orientation ℤ[T;T⁻¹] u (StatedTangle.empty _ _ ℤˣ) ∧
      StatedSkein.mk Bigon.orientation ℤ[T;T⁻¹] u (reflectedArc (-1) 1) ≠
        -((((u ^ 5)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
          StatedSkein.mk Bigon.orientation ℤ[T;T⁻¹] u (StatedTangle.empty _ _ ℤˣ)) := by
  have hT : (LaurentPolynomial.T 6 + 1 : ℤ[T;T⁻¹]) ≠ 0 := by
    intro h
    have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h
    rw [map_add, map_one, map_zero, LaurentPolynomial.eval₂_T] at h1
    norm_num at h1
  have hu6 : (u : ℤ[T;T⁻¹]) ^ 6 = LaurentPolynomial.T 6 := by
    rw [hu, LaurentPolynomial.T_pow]; norm_num
  obtain ⟨h1, h2, -⟩ := mk_reflectedArc_pos_neg ℤ[T;T⁻¹] u 1
  refine ⟨fun h => hT ((smul_mk_empty_bigon_eq_zero_iff _ u _).1 h), fun h => hT ?_, fun h => hT ?_⟩
  · have h3 : (((u ^ 5 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) + ((u⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) •
        StatedSkein.mk Bigon.orientation ℤ[T;T⁻¹] u (StatedTangle.empty _ _ ℤˣ) = 0 := by
      rw [add_smul, ← h, h1, add_neg_cancel]
    have h4 := (smul_mk_empty_bigon_eq_zero_iff _ u _).1 h3
    have h5 : (u : ℤ[T;T⁻¹]) * (((u ^ 5 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) +
        ((u⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) = 0 := by rw [h4, mul_zero]
    rw [mul_add, Units.mul_inv, Units.val_pow_eq_pow_val, ← pow_succ', hu6] at h5
    exact h5
  · have h3 : ((u : ℤ[T;T⁻¹]) + (((u ^ 5)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) •
        StatedSkein.mk Bigon.orientation ℤ[T;T⁻¹] u (StatedTangle.empty _ _ ℤˣ) = 0 := by
      rw [add_smul, ← h2, h, neg_add_cancel]
    have h4 := (smul_mk_empty_bigon_eq_zero_iff _ u _).1 h3
    have h5 : ((u ^ 5 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        ((u : ℤ[T;T⁻¹]) + (((u ^ 5)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) = 0 := by rw [h4, mul_zero]
    rw [mul_add, Units.mul_inv, Units.val_pow_eq_pow_val, ← pow_succ, hu6] at h5
    exact h5

end GenericLowerBound

/-! ### The product by stacking

The product of the source places the first tangle above the second.  It is well defined on the
stated skein module: the defining relations are compatible with stacking.  On the strip without
a point of its right edge, the two products of two arcs are the two diagrams of the height
exchange move, so Lemma 2.4 gives the rule by which the two arcs commute; at `q = 1` they
commute for all states (Corollary 2.5). -/

section Stacking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)

/-- **The product by stacking is well defined.**  There is a bilinear product on the stated
skein module that sends the classes of two stated tangles `T₁` and `T₂` to the class of their
stack: `T₁` moved to the positive heights by `t ↦ exp t` together with `T₂` moved to the
negative heights by `t ↦ -exp (-t)`, each end keeping its state.  The product is associative,
and the class of the empty tangle is a unit for it. -/
theorem exists_mul_mk_stack :
    ∃ m : StatedSkein o R r →ₗ[R] StatedSkein o R r →ₗ[R] StatedSkein o R r,
      (∀ T₁ T₂ : StatedTangle I (I.boundary S) ℤˣ,
        (T₁.stack T₂).1.1 = Prod.map id Real.exp '' T₁.1.1 ∪
            Prod.map id (fun t : ℝ => -Real.exp (-t)) '' T₂.1.1 ∧
          (∀ l, (T₁.stack T₂).1.2 l = Prod.map id Real.exp '' T₁.1.2 l ∪
            Prod.map id (fun t : ℝ => -Real.exp (-t)) '' T₂.1.2 l) ∧
          m (StatedSkein.mk o R r T₁) (StatedSkein.mk o R r T₂) =
            StatedSkein.mk o R r (T₁.stack T₂)) ∧
        (∀ x y z, m (m x y) z = m x (m y z)) ∧
        ∀ x, m (StatedSkein.mk o R r (StatedTangle.empty I (I.boundary S) ℤˣ)) x = x ∧
          m x (StatedSkein.mk o R r (StatedTangle.empty I (I.boundary S) ℤˣ)) = x :=
  ⟨StatedSkein.mul o R r, fun T₁ T₂ => ⟨rfl, fun _ => rfl, StatedSkein.mk_mul_mk o R r T₁ T₂⟩,
    fun x y z => mul_assoc x y z, fun x => ⟨one_mul x, mul_one x⟩⟩

/-- **The class of the empty tangle is the unit.**  The stacking product of the stated skein
module, `Skein.StatedSkein.mul`, is induced by the stacking of isotopy classes: the product of
the images of the basis vectors of two classes is the image of the basis vector of their stack.
For this product the class of the empty tangle is a left and a right unit.  This fixes the
class of a tangle among its multiples by units of the ring: `c` times the class of the empty
tangle is a unit only if `c x = x` for all `x`. -/
theorem mk_empty_mul (x : StatedSkein o R r) :
    StatedSkein.mul o R r (StatedSkein.mk o R r (StatedTangle.empty I (I.boundary S) ℤˣ)) x =
        x ∧
      StatedSkein.mul o R r x (StatedSkein.mk o R r (StatedTangle.empty I (I.boundary S) ℤˣ)) =
        x :=
  ⟨one_mul x, mul_one x⟩

/-- **The classes of tangles multiply by stacking**: the product of the classes of two stated
tangles is the class of the first stacked above the second, with no factor. -/
theorem mul_mk_mk (T₁ T₂ : StatedTangle I (I.boundary S) ℤˣ) :
    StatedSkein.mul o R r (StatedSkein.mk o R r T₁) (StatedSkein.mk o R r T₂) =
      StatedSkein.mk o R r (T₁.stack T₂) :=
  StatedSkein.mk_mul_mk o R r T₁ T₂

/-- **The quotient map respects stacking.**  The map from the skein module of stated tangles
sends the class of the stack of two stated tangles to the product, in the stated skein module,
of the images of their classes. -/
theorem ofTangleSkein_mk_stack (T₁ T₂ : StatedTangle I (I.boundary S) ℤˣ) :
    StatedSkein.ofTangleSkein o R r
        (TangleSkein.mk o (I.boundary S) ℤˣ R (r ^ 2) (T₁.stack T₂)) =
      StatedSkein.mul o R r
        (StatedSkein.ofTangleSkein o R r (TangleSkein.mk o (I.boundary S) ℤˣ R (r ^ 2) T₁))
        (StatedSkein.ofTangleSkein o R r (TangleSkein.mk o (I.boundary S) ℤˣ R (r ^ 2) T₂)) :=
  (StatedSkein.mk_mul_mk o R r T₁ T₂).symm

/-- **The two stacks of two arcs with a common boundary edge.**  In the strip without the point
`(1, 1/2)`, the upper arc is the band over the level `y = 1` with heights in `[-1/4, 1/4]`, with
the state `η₁` on the left edge and `μ₁` on the right edge, and the lower arc is the band over
the level `y = 0` with the same heights and the states `η₀` and `μ₀`.  The class of the upper
arc stacked above the lower arc is the class of the diagram `flatPair`, in which the two left
ends are in negative order. -/
theorem mk_stack_upperArc_lowerArc (η₀ η₁ μ₀ μ₁ : ℤˣ) :
    StatedSkein.mk BigonTriangle.orientation R r
          ((BigonTriangle.upperArc η₁ μ₁).stack (BigonTriangle.lowerArc η₀ μ₀)) =
        StatedSkein.mk BigonTriangle.orientation R r (flatPair η₀ η₁ μ₀ μ₁) ∧
      ∀ (a : Icc (0 : ℝ) 1) (b h : ℝ) (hz : (a, b) ∈ BigonTriangle.surface) (l : ℤˣ),
        (((⟨(a, b), hz⟩ : BigonTriangle.surface), h) ∈ (BigonTriangle.upperArc η₁ μ₁).1.1 ↔
            b = 1 ∧ |h| ≤ 1 / 4) ∧
          (((⟨(a, b), hz⟩ : BigonTriangle.surface), h) ∈ (BigonTriangle.upperArc η₁ μ₁).1.2 l ↔
            b = 1 ∧ |h| ≤ 1 / 4 ∧ ((a : ℝ) = 0 ∧ η₁ = l ∨ (a : ℝ) = 1 ∧ μ₁ = l)) ∧
          (((⟨(a, b), hz⟩ : BigonTriangle.surface), h) ∈ (BigonTriangle.lowerArc η₀ μ₀).1.1 ↔
            b = 0 ∧ |h| ≤ 1 / 4) ∧
          (((⟨(a, b), hz⟩ : BigonTriangle.surface), h) ∈ (BigonTriangle.lowerArc η₀ μ₀).1.2 l ↔
            b = 0 ∧ |h| ≤ 1 / 4 ∧ ((a : ℝ) = 0 ∧ η₀ = l ∨ (a : ℝ) = 1 ∧ μ₀ = l)) := by
  refine ⟨?_, fun a b h hz l => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [← StatedSkein.mk_mul_mk]
    exact BigonTriangle.mk_upperArc_mul_mk_lowerArc_eq_mk R r η₀ η₁ μ₀ μ₁ ![0, 1]
  · exact BigonTriangle.mem_arcTangle_bands 1 _ _
  · rw [BigonTriangle.upperArc, BigonTriangle.mem_arcTangle_ends]
    constructor
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨h3, h4, Or.inl ⟨h2, h1⟩⟩
      · exact ⟨h3, h4, Or.inr ⟨h2, h1⟩⟩
    · rintro ⟨h3, h4, ⟨h2, h1⟩ | ⟨h2, h1⟩⟩
      · exact Or.inl ⟨h1, h2, h3, h4⟩
      · exact Or.inr ⟨h1, h2, h3, h4⟩
  · exact BigonTriangle.mem_arcTangle_bands 0 _ _
  · rw [BigonTriangle.lowerArc, BigonTriangle.mem_arcTangle_ends]
    constructor
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨h3, h4, Or.inl ⟨h2, h1⟩⟩
      · exact ⟨h3, h4, Or.inr ⟨h2, h1⟩⟩
    · rintro ⟨h3, h4, ⟨h2, h1⟩ | ⟨h2, h1⟩⟩
      · exact Or.inl ⟨h1, h2, h3, h4⟩
      · exact Or.inr ⟨h1, h2, h3, h4⟩

/-- **The two arcs commute at `q = 1`** (Corollary 2.5, for two arcs with a common boundary
edge).  The class of the lower arc stacked above the upper arc is the class of the diagram
`twistPair`, in which the two left ends are in positive order.  So the two stacks of the upper
and the lower arc are the two diagrams of the height exchange move, and when `r² = 1` in the
ring of coefficients they have the same class, for all states of the four ends. -/
theorem mk_stack_lowerArc_upperArc (η₀ η₁ μ₀ μ₁ : ℤˣ) :
    StatedSkein.mk BigonTriangle.orientation R r
          ((BigonTriangle.lowerArc η₀ μ₀).stack (BigonTriangle.upperArc η₁ μ₁)) =
        StatedSkein.mk BigonTriangle.orientation R r (twistPair η₀ η₁ μ₀ μ₁) ∧
      ((r : R) ^ 2 = 1 →
        StatedSkein.mk BigonTriangle.orientation R r
            ((BigonTriangle.upperArc η₁ μ₁).stack (BigonTriangle.lowerArc η₀ μ₀)) =
          StatedSkein.mk BigonTriangle.orientation R r
            ((BigonTriangle.lowerArc η₀ μ₀).stack (BigonTriangle.upperArc η₁ μ₁))) := by
  have h1 : StatedSkein.mk BigonTriangle.orientation R r
      ((BigonTriangle.lowerArc η₀ μ₀).stack (BigonTriangle.upperArc η₁ μ₁)) =
      StatedSkein.mk BigonTriangle.orientation R r (twistPair η₀ η₁ μ₀ μ₁) := by
    rw [← StatedSkein.mk_mul_mk]
    exact BigonTriangle.mk_lowerArc_mul_mk_upperArc_eq_mk R r η₀ η₁ μ₀ μ₁ ![0, 1]
  refine ⟨h1, fun hr => ?_⟩
  have hr4 : (r : R) ^ 4 = 1 := by
    have e : (r : R) ^ 4 = ((r : R) ^ 2) ^ 2 := by ring
    rw [e, hr, one_pow]
  have hq : ((r ^ 2 : Rˣ) : R) = 1 := by rw [Units.val_pow_eq_pow_val, hr]
  rw [(mk_stack_upperArc_lowerArc R r η₀ η₁ μ₀ μ₁).1, h1,
    (mk_flatPair_of_pow_four R r hr4 η₀ η₁ μ₀ μ₁).1, hq, one_smul]

end Stacking

/-! ### The map induced by a chart

An embedding of surfaces induces a linear map of stated skein modules, which sends the class of
a stated tangle to the class of its image.  For an injective orientation-preserving chart at a
boundary point this is a map from the stated skein module of the half-plane, and it carries the
value of the trivial arc with the states `-`, `+` to every surface. -/

section Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} (R : Type*) [CommRing R] (r : Rˣ)

/-- **The map induced by a chart.**  Let `ψ` be an injective orientation-preserving chart of an
oriented surface at a boundary point.  There is a linear map from the stated skein module of
the half-plane to the stated skein module of the surface that sends the class of every stated
tangle to the class of its image under `ψ`, the heights and the states being kept. -/
theorem exists_linearMap_of_chart {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ)
    (hinj : Function.Injective ψ) :
    ∃ F : StatedSkein halfPlaneOrientation R r →ₗ[R] StatedSkein o R r,
      ∀ T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2),
        ∃ T' : StatedTangle I (I.boundary S) ℤˣ,
          T'.1.1 = Prod.map ψ id '' T.1.1 ∧ (∀ l, T'.1.2 l = Prod.map ψ id '' T.1.2 l) ∧
            F (StatedSkein.mk halfPlaneOrientation R r T) = StatedSkein.mk o R r T' := by
  obtain ⟨F, hF⟩ := StatedSkein.exists_linearMap_mapEmbedding R r (hψ.isMarkedEmbedding hinj)
  exact ⟨F, fun T => ⟨T.mapEmbedding (hψ.isMarkedEmbedding hinj), rfl, fun _ => rfl, hF T⟩⟩

/-- **The trivial arc with the states `-` and `+` in a surface** (Lemma 2.3, relation (17)).
Let `ψ` be an injective orientation-preserving chart of an oriented surface at a boundary
point.  A stated tangle which is the image of the standard trivial arc under `ψ`, the heights
being kept, with the state `-` on its higher end and the state `+` on its lower end, has the
class `-q^(-5/2) = -r⁻⁵` times the class of the empty tangle, for every ring of coefficients. -/
theorem mk_image_returnArc_neg_pos {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ)
    (hinj : Function.Injective ψ) {T : StatedTangle I (I.boundary S) ℤˣ}
    (hb : T.1.1 = Prod.map ψ id '' returnArc)
    (he : T.1.2 = addEnds (fun _ => ∅) (Prod.map ψ id '' upperEnd) (Prod.map ψ id '' lowerEnd)
      (-1) 1) :
    StatedSkein.mk o R r T = -((((r ^ 5)⁻¹ : Rˣ) : R) •
      StatedSkein.mk o R r (StatedTangle.empty I (I.boundary S) ℤˣ)) :=
  StatedSkein.mk_image_returnArc_neg_pos R r hψ hinj hb he

/-- **The trivial arc with the states `-` and `+` next to any tangle** (Lemma 2.3, relation
(17), as a local relation).  In every oriented surface, if the stated tangle `T'` is the stated
tangle `T` together with a trivial arc at the boundary, its ends in positive order, whose higher
end has the state `-` and whose lower end has the state `+`, then the class of `T'` is
`-q^(-5/2) = -r⁻⁵` times the class of `T`.  This is not one of the defining relations; with
them it gives the four values of the trivial arc next to any tangle. -/
theorem mk_trivialArc_neg_pos {T T' : StatedTangle I (I.boundary S) ℤˣ}
    (h : StatedTangle.IsTrivialArcUnion o (-1) 1 T T') :
    StatedSkein.mk o R r T' = -((((r ^ 5)⁻¹ : Rˣ) : R) • StatedSkein.mk o R r T) :=
  StatedSkein.mk_trivialArc_neg_pos R r h

end Charts

/-! ### A closed boundary component

The closed annulus `[0, 1] × Circle` without the two points `(1, 1)` and `(1, -1)` of its outer
circle has three boundary components: the inner circle `{0} × Circle`, which is closed, and the
two open half circles of the outer circle.  On a closed boundary component each of two points
comes after the other one in the direction of the boundary.  So the height exchange move applies
to two consecutive ends with the same state on the inner circle from either side, and exchanging
their heights twice gives back the same diagram with the factor `q⁻²`: the class of two radial
arcs is annihilated by `q² - 1`. -/

section ClosedBoundary

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- Two radial arcs of the closed annulus `[0, 1] × Circle` without the points `(1, 1)` and
`(1, -1)`: the vertical ribbons over the radial segments of the angles `-π / 2` and `π / 2`, the
first at the height `1` and the second at the height `0`.  The two ends on the inner circle
`{0} × Circle`, a closed boundary component, have the state `s`; the two ends on the outer
circle lie on its two different half circles and have the states `μ₀` and `μ₁`. -/
noncomputable def radialArcs (s μ₀ μ₁ : ℤˣ) :
    StatedSurfaceTangle ((𝓡∂ 1).prod (𝓡 1)) PuncturedAnnulus.surface :=
  PuncturedAnnulus.radialPair s μ₀ μ₁ ![1, 0]

/-- The points of the angles `-π / 2` and `π / 2` of the circle are different. -/
theorem exp_neg_pi_div_two_ne : Circle.exp (-(Real.pi / 2)) ≠ Circle.exp (Real.pi / 2) := by
  intro h
  have hinj := Circle.exp_injOn_Icc (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (by linarith [Real.pi_pos])
  have := hinj ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ h
  linarith [Real.pi_pos]

/-- **A closed boundary component** (Remark 2.2).  The surface is the closed annulus
`[0, 1] × Circle` without the points `(1, 1)` and `(1, -1)`; its inner circle `{0} × Circle` is
a closed boundary component.  The tangle `radialArcs` consists of the points over the radial
segment of the angle `-π / 2` with heights in `[3/4, 5/4]` and of those over the radial segment
of the angle `π / 2` with heights in `[-1/4, 1/4]`; its ends are the parts of these two ribbons
over the two circles, with the state `s` on the inner circle and the states `μ₀` and `μ₁` on
the outer circle.  All points of the inner circle lie on one connected component of the
boundary.  The class of `radialArcs` is annihilated by `q² - 1 = r⁴ - 1`, for every ring of
coefficients. -/
theorem mk_radialArcs (s μ₀ μ₁ : ℤˣ) :
    ((r : R) ^ 4 - 1) •
        StatedSkein.mk PuncturedAnnulus.orientation R r (radialArcs s μ₀ μ₁) = 0 ∧
      (∀ (a : Icc (0 : ℝ) 1) (w : Circle),
        (a, w) ∈ PuncturedAnnulus.surface ↔ ¬((a : ℝ) = 1 ∧ (w = 1 ∨ w = -1))) ∧
      (∀ (w w' : Circle) (hz : (⊥, w) ∈ PuncturedAnnulus.surface)
        (hz' : (⊥, w') ∈ PuncturedAnnulus.surface),
        connectedComponentIn (((𝓡∂ 1).prod (𝓡 1)).boundary PuncturedAnnulus.surface)
            ⟨(⊥, w), hz⟩ =
          connectedComponentIn (((𝓡∂ 1).prod (𝓡 1)).boundary PuncturedAnnulus.surface)
            ⟨(⊥, w'), hz'⟩) ∧
      ∀ (a : Icc (0 : ℝ) 1) (w : Circle) (h : ℝ) (hz : (a, w) ∈ PuncturedAnnulus.surface)
        (l : ℤˣ),
        (((⟨(a, w), hz⟩ : PuncturedAnnulus.surface), h) ∈ (radialArcs s μ₀ μ₁).1.1 ↔
            w = Circle.exp (-(Real.pi / 2)) ∧ |h - 1| ≤ 1 / 4 ∨
              w = Circle.exp (Real.pi / 2) ∧ |h| ≤ 1 / 4) ∧
          (((⟨(a, w), hz⟩ : PuncturedAnnulus.surface), h) ∈ (radialArcs s μ₀ μ₁).1.2 l ↔
            ((⟨(a, w), hz⟩ : PuncturedAnnulus.surface), h) ∈ (radialArcs s μ₀ μ₁).1.1 ∧
              ((a : ℝ) = 0 ∧ s = l ∨ (a : ℝ) = 1 ∧
                (w = Circle.exp (-(Real.pi / 2)) ∧ μ₀ = l ∨
                  w = Circle.exp (Real.pi / 2) ∧ μ₁ = l))) := by
  have hb : ∀ (a : Icc (0 : ℝ) 1) (w : Circle) (h : ℝ) (hz : (a, w) ∈ PuncturedAnnulus.surface),
      (((⟨(a, w), hz⟩ : PuncturedAnnulus.surface), h) ∈ (radialArcs s μ₀ μ₁).1.1 ↔
        w = Circle.exp (-(Real.pi / 2)) ∧ |h - 1| ≤ 1 / 4 ∨
          w = Circle.exp (Real.pi / 2) ∧ |h| ≤ 1 / 4) := by
    intro a w h hz
    rw [radialArcs, PuncturedAnnulus.mem_radialPair_bands, Fin.exists_fin_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Circle.exp_neg, sub_self, zero_mul, add_zero,
      one_div, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
  refine ⟨?_, fun a w => ?_, fun w w' hz hz' =>
    PuncturedAnnulus.connectedComponentIn_eq_of_fst_eq_zero rfl rfl,
    fun a w h hz l => ⟨hb a w h hz, ?_⟩⟩
  · have key : StatedSkein.mk PuncturedAnnulus.orientation R r (radialArcs s μ₀ μ₁) =
        (((r ^ 2)⁻¹ : Rˣ) : R) • (((r ^ 2)⁻¹ : Rˣ) : R) •
          StatedSkein.mk PuncturedAnnulus.orientation R r (radialArcs s μ₀ μ₁) :=
      PuncturedAnnulus.mk_radialPair R r s μ₀ μ₁ ![1, 0]
    have hinv : (r : R) ^ 4 * (((r ^ 2)⁻¹ : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R) = 1 := by
      have h4 : (r : R) ^ 4 * (((r ^ 2)⁻¹ : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R) =
          (((r ^ 2 : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R)) *
            (((r ^ 2 : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R)) := by
        rw [Units.val_pow_eq_pow_val]
        ring
      rw [h4, Units.mul_inv, one_mul]
    have h1 : (r : R) ^ 4 • StatedSkein.mk PuncturedAnnulus.orientation R r (radialArcs s μ₀ μ₁) =
        StatedSkein.mk PuncturedAnnulus.orientation R r (radialArcs s μ₀ μ₁) := by
      conv_lhs => rw [key]
      rw [smul_smul, smul_smul, hinv, one_smul]
    rw [sub_smul, one_smul, h1, sub_self]
  · rw [PuncturedAnnulus.mem_surface_iff]
    simp only [not_and, not_or]
  · rw [hb, radialArcs, PuncturedAnnulus.mem_radialPair_ends, Fin.exists_fin_two]
    have hne : (Circle.exp (Real.pi / 2))⁻¹ ≠ Circle.exp (Real.pi / 2) := by
      rw [← Circle.exp_neg]
      exact exp_neg_pi_div_two_ne
    simp only [Icc.coe_eq_zero, Fin.isValue, Matrix.cons_val_zero, Circle.exp_neg, one_div,
      Icc.coe_eq_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
    constructor
    · rintro ((⟨rfl, h0, rfl, h3⟩ | ⟨rfl, h1, rfl, h3⟩) | (⟨rfl, h0, rfl, h3⟩ | ⟨rfl, h1, rfl, h3⟩))
      · exact ⟨Or.inl ⟨rfl, h3⟩, Or.inl ⟨h0, rfl⟩⟩
      · exact ⟨Or.inl ⟨rfl, h3⟩, Or.inr ⟨h1, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact ⟨Or.inr ⟨rfl, h3⟩, Or.inl ⟨h0, rfl⟩⟩
      · exact ⟨Or.inr ⟨rfl, h3⟩, Or.inr ⟨h1, Or.inr ⟨rfl, rfl⟩⟩⟩
    · rintro ⟨⟨rfl, h3⟩ | ⟨rfl, h3⟩, ⟨h0, rfl⟩ | ⟨h1, ⟨hw, rfl⟩ | ⟨hw, rfl⟩⟩⟩
      · exact Or.inl (Or.inl ⟨rfl, h0, rfl, h3⟩)
      · exact Or.inl (Or.inr ⟨rfl, h1, rfl, h3⟩)
      · exact absurd hw hne
      · exact Or.inr (Or.inl ⟨rfl, h0, rfl, h3⟩)
      · exact absurd hw.symm hne
      · exact Or.inr (Or.inr ⟨rfl, h1, rfl, h3⟩)

/-- **The class of the two radial arcs vanishes unless `q² = 1`.**  When `q² - 1 = r⁴ - 1` is
invertible in the ring of coefficients, the class of `radialArcs` in the stated skein module of
the annulus without the points `(1, 1)` and `(1, -1)` is zero. -/
theorem mk_radialArcs_eq_zero (hr : IsUnit ((r : R) ^ 4 - 1)) (s μ₀ μ₁ : ℤˣ) :
    StatedSkein.mk PuncturedAnnulus.orientation R r (radialArcs s μ₀ μ₁) = 0 := by
  have h := (mk_radialArcs R r s μ₀ μ₁).1
  obtain ⟨u, hu⟩ := hr
  rw [← hu] at h
  have h2 := congrArg (fun x => ((u⁻¹ : Rˣ) : R) • x) h
  simpa [smul_smul] using h2

end ClosedBoundary

/-! ### The quotient map from the skein module of tangles -/

section QuotientMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)

/-- The quotient map imposes the trivial arc relations: the image of the union `T'` of `T` with
a trivial arc whose higher end has the state `+` and whose lower end the state `-` is `r⁻¹` times
the image of `T`, and the image of `T'` is zero if both ends of the arc have the same state. -/
theorem ofTangleSkein_trivialArc {T T' : StatedTangle I (I.boundary S) ℤˣ} :
    (StatedTangle.IsTrivialArcUnion o 1 (-1) T T' →
      StatedSkein.ofTangleSkein o R r (TangleSkein.mk o (I.boundary S) ℤˣ R (r ^ 2) T') =
        ((r⁻¹ : Rˣ) : R) •
          StatedSkein.ofTangleSkein o R r (TangleSkein.mk o (I.boundary S) ℤˣ R (r ^ 2) T)) ∧
      (StatedTangle.IsTrivialArcUnion o 1 1 T T' ∨
          StatedTangle.IsTrivialArcUnion o (-1) (-1) T T' →
        StatedSkein.ofTangleSkein o R r (TangleSkein.mk o (I.boundary S) ℤˣ R (r ^ 2) T') = 0) :=
  ⟨fun h => mk_trivialArc_pos_neg o R r h,
    fun h => h.elim (mk_trivialArc_pos_pos o R r) (mk_trivialArc_neg_neg o R r)⟩

/-- The quotient map imposes the state exchange relation: the image of `T₁` is `r⁴` times the
image of `T₂` plus `r⁻¹` times the image of `T₃`. -/
theorem ofTangleSkein_stateExchange {T₁ T₂ T₃ : StatedTangle I (I.boundary S) ℤˣ}
    (h : StatedTangle.IsStateExchange o (-1) 1 T₁ T₂ T₃) :
    StatedSkein.ofTangleSkein o R r (TangleSkein.mk o (I.boundary S) ℤˣ R (r ^ 2) T₁) =
      ((r ^ 4 : Rˣ) : R) •
          StatedSkein.ofTangleSkein o R r (TangleSkein.mk o (I.boundary S) ℤˣ R (r ^ 2) T₂) +
        ((r⁻¹ : Rˣ) : R) •
          StatedSkein.ofTangleSkein o R r (TangleSkein.mk o (I.boundary S) ℤˣ R (r ^ 2) T₃) :=
  mk_stateExchange o R r h

/-- The kernel of the quotient map: the class of an element `y` of the free module on the
isotopy classes of stated tangles goes to zero exactly when `y` is a combination of the defining
relations of the stated skein module. -/
theorem ofTangleSkein_mk_eq_zero_iff (y : StatedTangle.Class I (I.boundary S) ℤˣ →₀ R) :
    StatedSkein.ofTangleSkein o R r (Submodule.Quotient.mk y) = 0 ↔
      y ∈ statedSkeinSubmodule o R r :=
  Submodule.Quotient.mk_eq_zero _

/-- In the half-plane the quotient map sends the trivial arc with the states `+` and `-` to
`r⁻¹` times the image of the empty tangle, and the trivial arc with the state `+` on both ends
to zero. -/
theorem ofTangleSkein_returnTangle :
    StatedSkein.ofTangleSkein halfPlaneOrientation R r
        (TangleSkein.mk halfPlaneOrientation _ ℤˣ R (r ^ 2) (returnTangle 1 (-1))) =
      ((r⁻¹ : Rˣ) : R) • StatedSkein.ofTangleSkein halfPlaneOrientation R r
        (TangleSkein.mk halfPlaneOrientation _ ℤˣ R (r ^ 2) (emptyHalfPlaneTangle ℤˣ)) ∧
      StatedSkein.ofTangleSkein halfPlaneOrientation R r
        (TangleSkein.mk halfPlaneOrientation _ ℤˣ R (r ^ 2) (returnTangle 1 1)) = 0 :=
  ⟨mk_returnTangle_pos_neg R r, (mk_returnTangle_same R r).1⟩

/-- If `q + q⁻¹ = 1` for `q = r²`, the skein module of tangles has a linear functional with the
value `1` on the class of every stated tangle, so that no stated tangle has the class zero
there. -/
theorem tangleSkein_mk_ne_zero [Nontrivial R]
    (h : ((r ^ 2 : Rˣ) : R) + (((r ^ 2)⁻¹ : Rˣ) : R) = 1)
    (T : StatedTangle I (I.boundary S) ℤˣ) :
    TangleSkein.mk o (I.boundary S) ℤˣ R (r ^ 2) T ≠ 0 := by
  have hab : ((r ^ 2 : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
  let G : (StatedTangle.Class I (I.boundary S) ℤˣ →₀ R) →ₗ[R] R :=
    Finsupp.linearCombination R fun _ => (1 : R)
  have hGs : ∀ c : StatedTangle.Class I (I.boundary S) ℤˣ, G (Finsupp.single c 1) = 1 :=
    fun c => by simp only [G, Finsupp.linearCombination_single, smul_eq_mul, mul_one]
  have key1 : ∀ c₁ c₂ c₃ : StatedTangle.Class I (I.boundary S) ℤˣ,
      G ((Finsupp.single c₁ 1 - ((r ^ 2 : Rˣ) : R) • Finsupp.single c₂ 1 -
        (((r ^ 2)⁻¹ : Rˣ) : R) • Finsupp.single c₃ 1 :
          StatedTangle.Class I (I.boundary S) ℤˣ →₀ R)) = 0 := by
    intro c₁ c₂ c₃
    rw [map_sub, map_sub, map_smul, map_smul, hGs, hGs, hGs, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one]
    linear_combination -h
  have key2 : ∀ c₁ c₂ : StatedTangle.Class I (I.boundary S) ℤˣ,
      G ((Finsupp.single c₁ 1 + (((r ^ 2 : Rˣ) : R) * ((r ^ 2 : Rˣ) : R) +
        (((r ^ 2)⁻¹ : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R)) • Finsupp.single c₂ 1 :
          StatedTangle.Class I (I.boundary S) ℤˣ →₀ R)) = 0 := by
    intro c₁ c₂
    rw [map_add, map_smul, hGs, hGs, smul_eq_mul, mul_one]
    linear_combination (((r ^ 2 : Rˣ) : R) + (((r ^ 2)⁻¹ : Rˣ) : R) + 1) * h - 2 * hab
  have hG : TangleSkein.relSubmodule o (I.boundary S) ℤˣ R (r ^ 2) ≤ LinearMap.ker G := by
    refine Submodule.span_le.2 ?_
    rintro x (⟨Tp, T0, Ti, -, rfl⟩ | ⟨T₁, T₂, -, rfl⟩)
    · exact key1 _ _ _
    · exact key2 _ _
  let F : TangleSkein o (I.boundary S) ℤˣ R (r ^ 2) →ₗ[R] R := Submodule.liftQ _ G hG
  have hF : F (TangleSkein.mk o (I.boundary S) ℤˣ R (r ^ 2) T) = 1 := hGs _
  intro h0
  have h0' : TangleSkein.mk o (I.boundary S) ℤˣ R (r ^ 2) T = 0 := h0
  rw [h0', map_zero] at hF
  exact zero_ne_one hF

/-- **A surface with boundary.**  For the half-plane the quotient map is not injective when
`q + q⁻¹ = 1` for `q = r²` in a non-trivial ring: the trivial arc with the state `+` on both
ends has a non-zero class in the skein module of tangles, and the quotient map sends it to
zero. -/
theorem not_injective_ofTangleSkein_halfPlane [Nontrivial R]
    (h : ((r ^ 2 : Rˣ) : R) + (((r ^ 2)⁻¹ : Rˣ) : R) = 1) :
    ¬Function.Injective (StatedSkein.ofTangleSkein halfPlaneOrientation R r) := fun hinj =>
  tangleSkein_mk_ne_zero halfPlaneOrientation R r h (returnTangle 1 1)
    (hinj (((ofTangleSkein_returnTangle R r).2).trans (map_zero _).symm))

/-- Over `ℤ/13` with `r = 2`, where `q = r² = 4` and `q + q⁻¹ = 1`, the quotient map from the
skein module of tangles of the half-plane onto its stated skein module is not injective. -/
theorem not_injective_ofTangleSkein_halfPlane_zmod :
    ¬Function.Injective (StatedSkein.ofTangleSkein halfPlaneOrientation (ZMod 13)
      (⟨2, 7, by decide, by decide⟩ : (ZMod 13)ˣ)) := by
  have : Fact (1 < 13) := ⟨by norm_num⟩
  exact not_injective_ofTangleSkein_halfPlane (ZMod 13) _ (by decide)

end QuotientMap

/-! ### The order of the heights

The changes of heights in the boundary relations have a positive derivative, and an isotopy of
stated tangles keeps the order of the heights of the ends over a boundary edge.  The reflection
`h ↦ 1 - h` reverses this order.  The image of the standard trivial arc of the half-plane under
it is again a stated tangle, with the same states on the same ends, and its class is another
one as soon as `q ≠ 1`.  A chart carries the half-plane to the left edge of the bigon, and the
counit of the bigon then gives a linear form on the stated skein module of the half-plane,
over every ring and for every parameter, with the value `1` on the empty tangle and the values
of relation (18) on the reflected arc. -/

section HeightOrder

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The image, under a map, of the state that has two ends only. -/
theorem image_addEnds_empty {M M' L : Type*} (Φ : M → M') (U V : Set M) (μ ν l : L) :
    Φ '' addEnds (fun _ => ∅) U V μ ν l = addEnds (fun _ => ∅) (Φ '' U) (Φ '' V) μ ν l := by
  ext p
  simp only [addEnds, mem_image, mem_union, mem_ofPred_eq, mem_empty_iff_false, false_or]
  constructor
  · rintro ⟨q, ⟨hq, hl⟩ | ⟨hq, hl⟩, rfl⟩
    · exact Or.inl ⟨⟨q, hq, rfl⟩, hl⟩
    · exact Or.inr ⟨⟨q, hq, rfl⟩, hl⟩
  · rintro (⟨⟨q, hq, rfl⟩, hl⟩ | ⟨⟨q, hq, rfl⟩, hl⟩)
    · exact ⟨q, Or.inl ⟨hq, hl⟩, rfl⟩
    · exact ⟨q, Or.inr ⟨hq, hl⟩, rfl⟩

/-- **A linear form on the stated skein module of the half-plane, at every parameter.**  Over
every commutative ring and for every parameter there is a linear form on the stated skein
module of the half-plane with the value `1` on the class of the empty tangle.  On the standard
trivial arc with its heights reversed by `h ↦ 1 - h`, whose ends are in negative order, it has
the values of relation (18) of the source: `q^(1/2) = r` when the higher end has the state `-`
and the lower end the state `+`, `-q^(5/2) = -r⁵` when the higher end has the state `+` and the
lower end the state `-`, and `0` for two equal states.  The first label of
`reflectedReturnTangle` is the state of the lower end. -/
theorem exists_linearForm_halfPlane :
    ∃ φ : StatedSkein halfPlaneOrientation R r →ₗ[R] R,
      φ (StatedSkein.mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ)) = 1 ∧
        φ (StatedSkein.mk halfPlaneOrientation R r (reflectedReturnTangle 1 (-1))) = (r : R) ∧
        φ (StatedSkein.mk halfPlaneOrientation R r (reflectedReturnTangle (-1) 1)) =
          -(r : R) ^ 5 ∧
        ∀ μ : ℤˣ,
          φ (StatedSkein.mk halfPlaneOrientation R r (reflectedReturnTangle μ μ)) = 0 := by
  obtain ⟨F, hF⟩ := exists_linearMap_of_chart (o := Bigon.orientation) R r
    (Bigon.isOrientedHalfDisc_leftChart (a := 1 / 2) (by norm_num) (1 / 2))
    (Bigon.injective_leftChart (by norm_num) _)
  obtain ⟨ε, hε⟩ := Bigon.exists_counit R r
  have hε0 : ε (StatedSkein.mk Bigon.orientation R r (StatedTangle.empty _ _ ℤˣ)) = 1 := by
    have h1 := hε 0 Fin.elim0 Fin.elim0
    rwa [Bigon.arcs, Bigon.arcs_zero, if_pos rfl] at h1
  have hrefl : ∀ μ ν : ℤˣ, F (StatedSkein.mk halfPlaneOrientation R r
      (reflectedReturnTangle μ ν)) = StatedSkein.mk Bigon.orientation R r (reflectedArc ν μ) := by
    intro μ ν
    obtain ⟨T, hb, he, hT⟩ := hF (reflectedReturnTangle μ ν)
    have e : T = reflectedArc ν μ := by
      refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
      · rw [hb, reflectedReturnTangle_bands, (returnTangle_eq μ ν).1, image_image]
        exact (Bigon.reflectedCapTangle_bands _).symm
      · rw [he, reflectedReturnTangle_ends, (returnTangle_eq μ ν).2, image_image,
          image_addEnds_empty]
        exact (congrFun (Bigon.reflectedCapTangle_ends fun b => bif b then ν else μ) l).symm
    rw [hT, e]
  obtain ⟨h1, h2, -⟩ := mk_reflectedArc_pos_neg R r 1
  refine ⟨ε ∘ₗ F, ?_, ?_, ?_, fun μ => ?_⟩
  · obtain ⟨T, hb, he, hT⟩ := hF (emptyHalfPlaneTangle ℤˣ)
    have e : T = StatedTangle.empty _ _ ℤˣ :=
      Subtype.ext (Prod.ext (hb.trans (image_empty _))
        (funext fun l => (he l).trans (image_empty _)))
    rw [LinearMap.comp_apply, hT, e, hε0]
  · rw [LinearMap.comp_apply, hrefl, h2, map_smul, hε0, smul_eq_mul, mul_one]
  · rw [LinearMap.comp_apply, hrefl, h1, map_neg, map_smul, hε0, smul_eq_mul, mul_one,
      Units.val_pow_eq_pow_val]
  · rw [LinearMap.comp_apply, hrefl, (mk_reflectedArc_pos_neg R r μ).2.2, map_zero]

/-- **No torsion on the empty tangle of the half-plane.**  Over every commutative ring and for
every parameter, a scalar multiple of the class of the empty tangle of the half-plane, a disc
without one boundary point, vanishes only for the scalar `0`. -/
theorem smul_mk_empty_halfPlane_eq_zero_iff (c : R) :
    c • StatedSkein.mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ) = 0 ↔ c = 0 := by
  constructor
  · intro h
    obtain ⟨φ, hφ, -⟩ := exists_linearForm_halfPlane R r
    have h1 := congrArg φ h
    rwa [map_smul, hφ, map_zero, smul_eq_mul, mul_one] at h1
  · rintro rfl
    rw [zero_smul]

/-- **The class of a stated tangle depends on the order of the heights of its ends.**  The
stated tangle `reflectedReturnTangle 1 (-1)` of the half-plane is the image of the standard
trivial arc, with the state `+` on its higher end and the state `-` on its lower end, under the
reflection `h ↦ 1 - h` of the heights, each end keeping its state: the end with the state `+`
is now the lower one, and the two ends are in negative order.  Over every ring in which
`q = r² ≠ 1` its class is not the class of the standard trivial arc: the linear form of
`exists_linearForm_halfPlane` has the value `q^(1/2)` on the first and `q^(-1/2)` on the
second. -/
theorem mk_reflectedReturnTangle_ne (hr : (r : R) ^ 2 ≠ 1) :
    (reflectedReturnTangle (1 : ℤˣ) (-1)).1.1 =
        Prod.map id (fun h : ℝ => 1 - h) '' (returnTangle (1 : ℤˣ) (-1)).1.1 ∧
      (∀ l, (reflectedReturnTangle (1 : ℤˣ) (-1)).1.2 l =
        Prod.map id (fun h : ℝ => 1 - h) '' (returnTangle (1 : ℤˣ) (-1)).1.2 l) ∧
      StatedSkein.mk halfPlaneOrientation R r (reflectedReturnTangle 1 (-1)) ≠
        StatedSkein.mk halfPlaneOrientation R r (returnTangle 1 (-1)) := by
  refine ⟨reflectedReturnTangle_bands _ _, reflectedReturnTangle_ends _ _, fun h => hr ?_⟩
  obtain ⟨φ, hφ, h1, -⟩ := exists_linearForm_halfPlane R r
  have h2 := congrArg φ h
  rw [h1, mk_returnTangle_pos_neg, map_smul, hφ, smul_eq_mul, mul_one] at h2
  rw [sq]
  nth_rewrite 2 [h2]
  exact Units.mul_inv r

end HeightOrder

/-! ### Disjoint unions and embeddings

The stated skein module of a disjoint union of two surfaces is the tensor product of their stated
skein modules, the isomorphism (14) of the source, and an embedding of surfaces that keeps the
boundary components apart induces a linear map of stated skein modules. -/

section DisjointUnion

open scoped TensorProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]
  [Nonempty S₁] [Nonempty S₂]

/-- **The stated skein module of a disjoint union is the tensor product** (the natural
isomorphism (14)).  For two non-empty oriented surfaces, every pair of a stated tangle of the
first and a stated tangle of the second has a union, a stated tangle of the disjoint union with
each end keeping its state; and exactly one linear equivalence from the tensor product of the
two stated skein modules to the stated skein module of the disjoint union sends the tensor
product of the classes of two stated tangles to the class of their union. -/
theorem existsUnique_linearEquiv_sum (o₁ : Manifold.Orientation I S₁)
    (o₂ : Manifold.Orientation I S₂) (R : Type*) [CommRing R] (r : Rˣ) :
    (∀ (T₁ : StatedSurfaceTangle I S₁) (T₂ : StatedSurfaceTangle I S₂),
      ∃ T : StatedSurfaceTangle I (S₁ ⊕ S₂),
        T.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1 ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1 ∧
        ∀ l, T.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l) ∧
    ∃! e : (StatedSkein o₁ R r ⊗[R] StatedSkein o₂ R r) ≃ₗ[R] StatedSkein (o₁.sum o₂) R r,
      ∀ (T₁ : StatedSurfaceTangle I S₁) (T₂ : StatedSurfaceTangle I S₂)
        (T : StatedSurfaceTangle I (S₁ ⊕ S₂)),
        T.1.1 = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.1 ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.1 →
        (∀ l, T.1.2 l = Prod.map Sum.inl (id : ℝ → ℝ) '' T₁.1.2 l ∪
          Prod.map Sum.inr (id : ℝ → ℝ) '' T₂.1.2 l) →
        e (StatedSkein.mk o₁ R r T₁ ⊗ₜ[R] StatedSkein.mk o₂ R r T₂) =
          StatedSkein.mk (o₁.sum o₂) R r T :=
  ⟨fun T₁ T₂ => StatedTangle.exists_sum_union_boundary o₁ o₂ T₁ T₂,
    StatedSkein.existsUnique_linearEquiv_sum o₁ o₂ R r⟩

end DisjointUnion

section Embeddings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']

/-- **The map induced by an embedding of surfaces.**  Let `j` be a smooth injective
orientation-preserving map of oriented surfaces which sends boundary points to boundary points
and two boundary components to two boundary components.  There is a linear map of stated skein
modules that sends the class of every stated tangle to the class of its image under `j`, the
heights and the states being kept. -/
theorem exists_linearMap_of_embedding (o : Manifold.Orientation I S)
    (o' : Manifold.Orientation I' S') (R : Type*) [CommRing R] (r : Rˣ) {j : S → S'}
    (hj : ContMDiff I I' ∞ j) (hinj : Function.Injective j) (ho : o.Preserves o' j)
    (hb : ∀ x ∈ I.boundary S, j x ∈ I'.boundary S')
    (hc : ∀ x ∈ I.boundary S, ∀ y ∈ I.boundary S,
      connectedComponentIn (I'.boundary S') (j x) = connectedComponentIn (I'.boundary S') (j y) →
        connectedComponentIn (I.boundary S) x = connectedComponentIn (I.boundary S) y) :
    ∃ F : StatedSkein o R r →ₗ[R] StatedSkein o' R r,
      ∀ T : StatedSurfaceTangle I S, ∃ T' : StatedSurfaceTangle I' S',
        T'.1.1 = Prod.map j id '' T.1.1 ∧ (∀ l, T'.1.2 l = Prod.map j id '' T.1.2 l) ∧
          F (StatedSkein.mk o R r T) = StatedSkein.mk o' R r T' := by
  have h : IsMarkedEmbedding o o' (I.boundary S) (I'.boundary S') j := ⟨hj, hinj, ho, hb, hb, hc⟩
  obtain ⟨F, hF⟩ := StatedSkein.exists_linearMap_mapEmbedding R r h
  exact ⟨F, fun T => ⟨T.mapEmbedding h, rfl, fun _ => rfl, hF T⟩⟩

/-- **The map induced by an embedding is determined by the images of the tangles.**  For `j` as
in `exists_linearMap_of_embedding` there is exactly one linear map of stated skein modules that
sends the class of every stated tangle to the class of its image under `j`, the heights and the
states being kept: the classes of the stated tangles span the module. -/
theorem existsUnique_linearMap_of_embedding (o : Manifold.Orientation I S)
    (o' : Manifold.Orientation I' S') (R : Type*) [CommRing R] (r : Rˣ) {j : S → S'}
    (hj : ContMDiff I I' ∞ j) (hinj : Function.Injective j) (ho : o.Preserves o' j)
    (hb : ∀ x ∈ I.boundary S, j x ∈ I'.boundary S')
    (hc : ∀ x ∈ I.boundary S, ∀ y ∈ I.boundary S,
      connectedComponentIn (I'.boundary S') (j x) = connectedComponentIn (I'.boundary S') (j y) →
        connectedComponentIn (I.boundary S) x = connectedComponentIn (I.boundary S) y) :
    ∃! F : StatedSkein o R r →ₗ[R] StatedSkein o' R r,
      ∀ T : StatedSurfaceTangle I S, ∃ T' : StatedSurfaceTangle I' S',
        T'.1.1 = Prod.map j id '' T.1.1 ∧ (∀ l, T'.1.2 l = Prod.map j id '' T.1.2 l) ∧
          F (StatedSkein.mk o R r T) = StatedSkein.mk o' R r T' := by
  have h : IsMarkedEmbedding o o' (I.boundary S) (I'.boundary S') j := ⟨hj, hinj, ho, hb, hb, hc⟩
  obtain ⟨F, hF⟩ := StatedSkein.exists_linearMap_mapEmbedding R r h
  refine ⟨F, fun T => ⟨T.mapEmbedding h, rfl, fun _ => rfl, hF T⟩, fun G hG => ?_⟩
  refine StatedSkein.linearMap_ext o R r fun T => ?_
  obtain ⟨T', h1, h2, h3⟩ := hG T
  have hT : T' = T.mapEmbedding h := Subtype.ext (Prod.ext h1 (funext h2))
  rw [h3, hF T, hT]

end Embeddings

/-! ### The height exchange move in a chart of any surface

Lemma 2.4 of the source, next to any tangle: two strands with consecutive ends in negative order,
in the box of a chart of any oriented surface at a boundary point, are expressed through the
standard strands with ends in positive order and the cap, by the relations (19), (20) and
(21). -/

section HeightExchangeChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The pictures of the height exchange move, in coordinates.  `endStrandsNeg` is the union of
the vertical ribbon of half-width `1/4` over the half-line `x₁ = 1`, whose middle line is at
height `smoothTransition (1 - x₀)` (height `1` over the boundary, height `0` where `x₀ ≥ 1`), and
the ribbon at height `0` over the half-line `x₁ = -1`; its higher end `turnEndUpper 1` is the
segment of heights `[3/4, 5/4]` over the boundary point `(0, 1)`, and its lower end
`turnEndLower 1` the segment of heights `[-1/4, 1/4]` over the boundary point `(0, -1)`. -/
theorem endStrandsNeg_eq :
    endStrandsNeg = {p : EuclideanHalfSpace 2 × ℝ |
        p.1.1 1 = 1 ∧ |p.2 - Real.smoothTransition (1 - p.1.1 0)| ≤ 1 / 4} ∪
          {p | p.1.1 1 = -1 ∧ |p.2| ≤ 1 / 4} ∧
      turnEndUpper 1 = {p : EuclideanHalfSpace 2 × ℝ |
        p.1.1 0 = 0 ∧ p.1.1 1 = 1 ∧ |p.2 - 1| ≤ 1 / 4} ∧
      turnEndLower 1 = {p : EuclideanHalfSpace 2 × ℝ |
        p.1.1 0 = 0 ∧ p.1.1 1 = -1 ∧ |p.2| ≤ 1 / 4} :=
  ⟨rfl, rfl, rfl⟩

/-- The stated tangle `T` has, in the box of a chart, two strands whose ends are consecutive and
in negative order.  That is: `ψ` is an orientation-preserving chart of the oriented surface at a
boundary point and `f` a smooth change of heights with positive derivative; inside the image
under `ψ × f` of the standard half-ball, `T` is the image of the two strands `endStrandsNeg`,
whose higher end `turnEndUpper 1` stands over the boundary point `(0, 1)` and whose lower end
`turnEndLower 1` over `(0, -1)`, while the boundary runs in the direction of decreasing `x₁`; no
end of `T` outside the box, on the same boundary component, lies at a height between these two
ends; and the state of `T` is the state `s`, which lies outside the box, together with some
states of the two ends. -/
def IsNegativePair (o : Manifold.Orientation I S) (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ)
    (T : StatedSurfaceTangle I S) (s : ℤˣ → Set (S × ℝ)) : Prop :=
  IsOrientedHalfDisc o ψ ∧ IsHeightChange f ∧
    T.1.1 ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (endStrandsNeg ∩ standardHalfBall) ∧
    NoEndBetween I (T.1.1 \ Prod.map ψ f '' standardHalfBall) (ψ 0)
      (Prod.map ψ f '' turnEndLower 1) (Prod.map ψ f '' turnEndUpper 1) ∧
    (∃ μ ν : ℤˣ, T.1.2 =
      addEnds s (Prod.map ψ f '' turnEndUpper 1) (Prod.map ψ f '' turnEndLower 1) μ ν) ∧
    ∀ l, Disjoint (s l) (Prod.map ψ f '' standardHalfBall)

/-- The stated tangle `P` is the stated tangle `T` outside the box of the chart `ψ × f` and the
image of the two standard strands `endStrands` inside it, whose ends are in positive order: the
higher end `upperEnd` stands over the boundary point `(0, -1)` and the lower end `lowerEnd` over
`(0, 1)`.  Its state is `s` together with the state `μ` on the higher and `ν` on the lower
end. -/
def IsPositivePair (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (T : StatedSurfaceTangle I S)
    (s : ℤˣ → Set (S × ℝ)) (μ ν : ℤˣ) (P : StatedSurfaceTangle I S) : Prop :=
  P.1.1 = T.1.1 \ Prod.map ψ f '' standardHalfBall ∪
      Prod.map ψ f '' (endStrands ∩ standardHalfBall) ∧
    P.1.2 = addEnds s (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν

/-- The stated tangle `T'` has the bands of the stated tangle `T`, and its state is `s` together
with the state `μ` on the image under `ψ × f` of the end `turnEndUpper 1`, over the boundary
point `(0, 1)`, and the state `ν` on the image of the end `turnEndLower 1`, over `(0, -1)`.
When `T` is a negative pair these are its higher and its lower end in the box. -/
def HasNegativeStates (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (T : StatedSurfaceTangle I S)
    (s : ℤˣ → Set (S × ℝ)) (μ ν : ℤˣ) (T' : StatedSurfaceTangle I S) : Prop :=
  T'.1.1 = T.1.1 ∧
    T'.1.2 = addEnds s (Prod.map ψ f '' turnEndUpper 1) (Prod.map ψ f '' turnEndLower 1) μ ν

/-- The stated tangle `C` is the stated tangle `T` outside the box of the chart `ψ × f` and the
image of the standard cap `endCap` inside it, which does not meet the boundary; its state is
`s`. -/
def IsCapFilling (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (T : StatedSurfaceTangle I S)
    (s : ℤˣ → Set (S × ℝ)) (C : StatedSurfaceTangle I S) : Prop :=
  C.1.1 = T.1.1 \ Prod.map ψ f '' standardHalfBall ∪
      Prod.map ψ f '' (endCap ∩ standardHalfBall) ∧
    C.1.2 = s

/-- **The height exchange move in a chart of any surface** (Lemma 2.4 (a), relations (19) and
(20)).  Let the stated tangle `T` have, in the box of a chart of an oriented surface at a
boundary point, two strands whose ends are consecutive and in negative order, and let `s` be
the state of its other ends.  Then there are stated tangles `P μ ν`, which are `T` outside the
box and two standard strands with ends in positive order inside it, with the state `μ` on the
higher and `ν` on the lower end, such that the stated tangle with the bands of `T` and the
states `μ` on its higher and `ν` on its lower end has the class, with `q = r²`: `q⁻¹ [P μ μ]`
for equal states, `q [P + -]` for the states `(-, +)`, and `(q⁻¹ - q³) [P + -] + q [P - +]` for
the states `(+, -)`. -/
theorem mk_heightExchange_of_chart [T2Space S] (o : Manifold.Orientation I S) (R : Type*)
    [CommRing R] (r : Rˣ) {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
    {T : StatedSurfaceTangle I S} {s : ℤˣ → Set (S × ℝ)} (h : IsNegativePair o ψ f T s) :
    ∃ P : ℤˣ → ℤˣ → StatedSurfaceTangle I S,
      (∀ μ ν, IsPositivePair ψ f T s μ ν (P μ ν)) ∧
      ∀ T' : StatedSurfaceTangle I S,
        (∀ μ, HasNegativeStates ψ f T s μ μ T' →
          StatedSkein.mk o R r T' =
            (((r ^ 2)⁻¹ : Rˣ) : R) • StatedSkein.mk o R r (P μ μ)) ∧
        (HasNegativeStates ψ f T s (-1) 1 T' →
          StatedSkein.mk o R r T' = ((r ^ 2 : Rˣ) : R) • StatedSkein.mk o R r (P 1 (-1))) ∧
        (HasNegativeStates ψ f T s 1 (-1) T' →
          StatedSkein.mk o R r T' =
            ((((r ^ 2)⁻¹ : Rˣ) : R) - ((r ^ 6 : Rˣ) : R)) • StatedSkein.mk o R r (P 1 (-1)) +
              ((r ^ 2 : Rˣ) : R) • StatedSkein.mk o R r (P (-1) 1)) := by
  obtain ⟨hψ, hf, hT, hno, hs, hsout⟩ := h
  obtain ⟨P, hPset, hPst, hP⟩ :=
    StatedSkein.exists_endStrands_of_endStrandsNeg o R r hψ hf hT hno hs hsout
  refine ⟨P, fun μ ν => ⟨hPset μ ν, hPst μ ν⟩, fun T' => ⟨fun μ hμ => ?_, fun h' => ?_,
    fun h' => ?_⟩⟩
  · rcases Int.units_eq_one_or μ with rfl | rfl
    · exact (hP T' hμ.1).1 hμ.2
    · exact (hP T' hμ.1).2.1 hμ.2
  · exact (hP T' h'.1).2.2.1 h'.2
  · exact (hP T' h'.1).2.2.2 h'.2

/-- The algebra of relation (20): from the state exchange `B = x⁴ A + y C` and the height
exchange `T = (y² - x⁶) A + x² B`, with `x y = 1`, one gets `x³ T - y³ B = (x⁴ - y⁴) C`. -/
theorem heightExchange_cap_aux {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] (x y : R) (hxy : x * y = 1) (A B C T : M) (hB : B = x ^ 4 • A + y • C)
    (hT : T = (y ^ 2 - x ^ 6) • A + x ^ 2 • B) :
    x ^ 3 • T - y ^ 3 • B = (x ^ 4 - y ^ 4) • C := by
  subst hT
  subst hB
  have e : x ^ 3 • ((y ^ 2 - x ^ 6) • A + x ^ 2 • (x ^ 4 • A + y • C)) -
      y ^ 3 • (x ^ 4 • A + y • C) =
      (x ^ 3 * y ^ 2 - x ^ 4 * y ^ 3) • A + (x ^ 5 * y - y ^ 4) • C := by
    module
  have h1 : x ^ 3 * y ^ 2 - x ^ 4 * y ^ 3 = 0 := by
    calc x ^ 3 * y ^ 2 - x ^ 4 * y ^ 3 = x * (x * y) ^ 2 - x * (x * y) ^ 3 := by ring
      _ = 0 := by rw [hxy]; ring
  have h2 : x ^ 5 * y - y ^ 4 = x ^ 4 - y ^ 4 := by
    calc x ^ 5 * y - y ^ 4 = x ^ 4 * (x * y) - y ^ 4 := by ring
      _ = x ^ 4 - y ^ 4 := by rw [hxy]; ring
  rw [e, h1, h2, zero_smul, zero_add]

/-- **Relation (20) in a chart of any surface** (Lemma 2.4 (a)).  Let the stated tangle `T` have,
in the box of a chart, two strands whose ends are consecutive and in negative order, and let `s`
be the state of its other ends.  Then there are the standard strands `P μ ν` with ends in
positive order and a stated tangle `C`, which is the standard cap in the box and `T` outside,
with the state `s`, such that `[P - +] = q² [P + -] + q^(-1/2) [C]` and, for the stated tangle
`T'` with the bands of `T` whose higher end, over the boundary point `(0, 1)`, has the state `+`
and whose lower end, over `(0, -1)`, has the state `-`,
`q^(3/2) [T'] - q^(-3/2) [P - +] = (q² - q⁻²) [C]`, with `q^(1/2) = r`; the strands `P - +`
have the same states as `T'` over the same boundary points. -/
theorem mk_heightExchange_cap_of_chart [T2Space S] (o : Manifold.Orientation I S) (R : Type*)
    [CommRing R] (r : Rˣ) {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
    {T : StatedSurfaceTangle I S} {s : ℤˣ → Set (S × ℝ)} (h : IsNegativePair o ψ f T s) :
    ∃ (P : ℤˣ → ℤˣ → StatedSurfaceTangle I S) (C : StatedSurfaceTangle I S),
      (∀ μ ν, IsPositivePair ψ f T s μ ν (P μ ν)) ∧ IsCapFilling ψ f T s C ∧
      StatedSkein.mk o R r (P (-1) 1) = ((r ^ 4 : Rˣ) : R) • StatedSkein.mk o R r (P 1 (-1)) +
        ((r⁻¹ : Rˣ) : R) • StatedSkein.mk o R r C ∧
      ∀ T' : StatedSurfaceTangle I S, HasNegativeStates ψ f T s 1 (-1) T' →
        ((r ^ 3 : Rˣ) : R) • StatedSkein.mk o R r T' -
            (((r ^ 3)⁻¹ : Rˣ) : R) • StatedSkein.mk o R r (P (-1) 1) =
          (((r ^ 4 : Rˣ) : R) - (((r ^ 4)⁻¹ : Rˣ) : R)) • StatedSkein.mk o R r C := by
  obtain ⟨hψ, hf, hT, hno, hs, hsout⟩ := h
  obtain ⟨P, hPset, hPst, hP⟩ :=
    StatedSkein.exists_endStrands_of_endStrandsNeg o R r hψ hf hT hno hs hsout
  have hin : ∀ Q : Set (EuclideanHalfSpace 2 × ℝ),
      (T.1.1 \ Prod.map ψ f '' standardHalfBall ∪ Prod.map ψ f '' (Q ∩ standardHalfBall)) ∩
        Prod.map ψ f '' standardHalfBall = Prod.map ψ f '' (Q ∩ standardHalfBall) := by
    intro Q
    rw [union_inter_distrib_right, sdiff_inter_self, empty_union]
    exact inter_eq_left.2 (image_mono inter_subset_right)
  have hout : ∀ Q : Set (EuclideanHalfSpace 2 × ℝ),
      (T.1.1 \ Prod.map ψ f '' standardHalfBall ∪ Prod.map ψ f '' (Q ∩ standardHalfBall)) \
        Prod.map ψ f '' standardHalfBall = T.1.1 \ Prod.map ψ f '' standardHalfBall := by
    intro Q
    rw [union_sdiff_distrib, sdiff_sdiff, union_self,
      sdiff_eq_empty.2 (image_mono inter_subset_right), union_empty]
  have hno' : NoEndBetween I (T.1.1 \ Prod.map ψ f '' standardHalfBall) (ψ 0)
      (Prod.map ψ f '' lowerEnd) (Prod.map ψ f '' upperEnd) := by
    intro p hp hpb hpc q hq q' hq'
    obtain ⟨⟨y, h⟩, ⟨-, -, hh⟩, rfl⟩ := hq
    obtain ⟨⟨y', h'⟩, ⟨-, -, hh'⟩, rfl⟩ := hq'
    exact hno p hp hpb hpc (Prod.map ψ f (HalfPlaneBoundary.bpt (-1), h))
      (mem_image_of_mem _ ⟨HalfPlaneBoundary.bpt_val_zero (-1),
        HalfPlaneBoundary.bpt_val_one (-1), hh⟩)
      (Prod.map ψ f (HalfPlaneBoundary.bpt 1, h'))
      (mem_image_of_mem _ ⟨HalfPlaneBoundary.bpt_val_zero 1,
        HalfPlaneBoundary.bpt_val_one 1, hh'⟩)
  obtain ⟨C, hC1, hC2⟩ := StatedTangle.exists_endCap_of_endStrands hψ hf
    (T := P 1 1) (by rw [hPset]; exact hin _) ⟨1, 1, hPst 1 1⟩ hsout
  have hCset : C.1.1 = T.1.1 \ Prod.map ψ f '' standardHalfBall ∪
      Prod.map ψ f '' (endCap ∩ standardHalfBall) := by
    rw [hC1, hPset, hout]
  have hSX : StatedTangle.IsStateExchange o (-1) 1 (P (-1) 1) (P 1 (-1)) C := by
    refine ⟨ψ, f, hψ, hf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hPset]; exact hin _
    · rw [hCset]; exact hin _
    · rw [hPset, hCset, hout, hout]
    · rw [hPset, hPset]
    · intro p hp hpb hpc q hq q' hq'
      rw [hCset] at hp
      rcases hp with hp | ⟨⟨y, h⟩, ⟨⟨hy, -⟩, -⟩, rfl⟩
      · exact hno' p hp hpb hpc q hq q' hq'
      · exfalso
        have h0 : y.1 0 = 0 := (hψ.2.2.2 y).1 hpb
        rw [h0, Real.smoothTransition.one_of_one_le (by norm_num)] at hy
        nlinarith [mul_self_nonneg (y.1 1)]
    · rw [hPst, hC2]
    · rw [hPst, hC2]
  have hrel := StatedSkein.mk_stateExchange (R := R) (r := r) hSX
  refine ⟨P, C, fun μ ν => ⟨hPset μ ν, hPst μ ν⟩, ⟨hCset, hC2⟩, hrel, fun T' hT' => ?_⟩
  have h4 := (hP T' hT'.1).2.2.2 hT'.2
  have hxy : (r : R) * ((r⁻¹ : Rˣ) : R) = 1 := r.mul_inv
  have e2 : ((r ^ 2 : Rˣ) : R) = (r : R) ^ 2 := Units.val_pow_eq_pow_val r 2
  have e2' : (((r ^ 2)⁻¹ : Rˣ) : R) = ((r⁻¹ : Rˣ) : R) ^ 2 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  have e3 : ((r ^ 3 : Rˣ) : R) = (r : R) ^ 3 := Units.val_pow_eq_pow_val r 3
  have e3' : (((r ^ 3)⁻¹ : Rˣ) : R) = ((r⁻¹ : Rˣ) : R) ^ 3 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  have e4 : ((r ^ 4 : Rˣ) : R) = (r : R) ^ 4 := Units.val_pow_eq_pow_val r 4
  have e4' : (((r ^ 4)⁻¹ : Rˣ) : R) = ((r⁻¹ : Rˣ) : R) ^ 4 := by
    rw [← inv_pow, Units.val_pow_eq_pow_val]
  have e6 : ((r ^ 6 : Rˣ) : R) = (r : R) ^ 6 := Units.val_pow_eq_pow_val r 6
  rw [e4] at hrel
  rw [e2, e2', e6] at h4
  rw [e3, e3', e4, e4']
  exact heightExchange_cap_aux _ _ hxy _ _ _ _ hrel h4

/-- **The height exchange move when `q² = 1`, in a chart of any surface** (Lemma 2.4 (b),
relation (21)).  Let the stated tangle `T` have, in the box of a chart, two strands whose ends
are consecutive and in negative order, and let `r⁴ = 1`, that is `q = 1` or `q = -1` when the
ring is a domain.  Then for all states `μ`, `ν` the stated tangle with the bands of `T`, with
the state `μ` over the boundary point `(0, 1)` and `ν` over `(0, -1)`, is `q` times the standard
strands with the same states over the same boundary points, whose ends are in positive order. -/
theorem mk_heightExchange_of_chart_of_pow_four [T2Space S] (o : Manifold.Orientation I S)
    (R : Type*) [CommRing R] (r : Rˣ) (hr : (r : R) ^ 4 = 1) {ψ : EuclideanHalfSpace 2 → S}
    {f : ℝ → ℝ} {T : StatedSurfaceTangle I S} {s : ℤˣ → Set (S × ℝ)}
    (h : IsNegativePair o ψ f T s) :
    ∃ P : ℤˣ → ℤˣ → StatedSurfaceTangle I S,
      (∀ μ ν, IsPositivePair ψ f T s μ ν (P μ ν)) ∧
      ∀ (μ ν : ℤˣ) (T' : StatedSurfaceTangle I S), HasNegativeStates ψ f T s μ ν T' →
        StatedSkein.mk o R r T' = ((r ^ 2 : Rˣ) : R) • StatedSkein.mk o R r (P ν μ) := by
  obtain ⟨P, hP, hmk⟩ := mk_heightExchange_of_chart o R r h
  have h4 : r ^ 4 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hr)
  have hinv : (r ^ 2)⁻¹ = r ^ 2 := inv_eq_of_mul_eq_one_left (by rw [← pow_add]; exact h4)
  have h6 : r ^ 6 = r ^ 2 := by
    calc r ^ 6 = r ^ 4 * r ^ 2 := by rw [← pow_add]
      _ = r ^ 2 := by rw [h4, one_mul]
  refine ⟨P, hP, fun μ ν T' hT' => ?_⟩
  obtain ⟨heq, hmp, hpm⟩ := hmk T'
  rcases Int.units_eq_one_or μ with rfl | rfl <;> rcases Int.units_eq_one_or ν with rfl | rfl
  · rw [heq 1 hT', hinv]
  · rw [hpm hT', hinv, h6, sub_self, zero_smul, zero_add]
  · rw [hmp hT']
  · rw [heq (-1) hT', hinv]

end HeightExchangeChart

/-! ### The algebra of the bigon

The stated skein algebra of the bigon is `O_{q²}(SL(2))` (Theorem 3.4 of Costantino and Lê), over
every ring and for every parameter.  So the classes of its single arcs obey the rules of the
quantum matrix entries, with the class of the empty tangle as the unit; the algebra is
commutative when `q² = 1` (Corollary 2.5 on the bigon, where an exchange of two arcs exchanges
the heights on both edges), and it is not commutative at a generic parameter. -/

section BigonAlgebra

open QuantumGroup
open scoped LaurentPolynomial

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- At `q = 1` the algebra `O_q(SL(2))` is commutative: its four generators commute, and they
generate the algebra. -/
theorem oqSL2_mul_comm_of_eq_one {q : Rˣ} (hq : q = 1) (x y : OqSL2 R q) : x * y = y * x := by
  subst hq
  have hgen : ∀ g : OqSL2 R (1 : Rˣ), (g = OqSL2.a ∨ g = OqSL2.b ∨ g = OqSL2.c ∨ g = OqSL2.d) →
      ∀ z : OqSL2 R (1 : Rˣ), g * z = z * g := by
    intro g hg z
    induction z using OqSL2.induction_on with
    | algebraMap s => exact (Algebra.commutes s g).symm
    | a =>
      rcases hg with rfl | rfl | rfl | rfl
      · rfl
      · simpa using OqSL2.b_mul_a (R := R) (q := 1)
      · simpa using OqSL2.c_mul_a (R := R) (q := 1)
      · have h1 := OqSL2.d_mul_a (R := R) (q := 1)
        have h2 := OqSL2.a_mul_d (R := R) (q := 1)
        simp only [inv_one, one_smul] at h1 h2
        rw [h1, h2]
    | b =>
      rcases hg with rfl | rfl | rfl | rfl
      · simpa using (OqSL2.b_mul_a (R := R) (q := 1)).symm
      · rfl
      · exact (OqSL2.b_mul_c (R := R) (q := 1)).symm
      · simpa using OqSL2.d_mul_b (R := R) (q := 1)
    | c =>
      rcases hg with rfl | rfl | rfl | rfl
      · simpa using (OqSL2.c_mul_a (R := R) (q := 1)).symm
      · exact OqSL2.b_mul_c (R := R) (q := 1)
      · rfl
      · simpa using OqSL2.d_mul_c (R := R) (q := 1)
    | d =>
      rcases hg with rfl | rfl | rfl | rfl
      · have h1 := OqSL2.d_mul_a (R := R) (q := 1)
        have h2 := OqSL2.a_mul_d (R := R) (q := 1)
        simp only [inv_one, one_smul] at h1 h2
        rw [h1, h2]
      · simpa using (OqSL2.d_mul_b (R := R) (q := 1)).symm
      · simpa using (OqSL2.d_mul_c (R := R) (q := 1)).symm
      · rfl
    | add z w hz hw => rw [mul_add, add_mul, hz, hw]
    | mul z w hz hw => rw [← mul_assoc, hz, mul_assoc, hw, mul_assoc]
  induction x using OqSL2.induction_on with
  | algebraMap s => exact Algebra.commutes s y
  | a => exact hgen _ (Or.inl rfl) y
  | b => exact hgen _ (Or.inr (Or.inl rfl)) y
  | c => exact hgen _ (Or.inr (Or.inr (Or.inl rfl))) y
  | d => exact hgen _ (Or.inr (Or.inr (Or.inr rfl))) y
  | add z w hz hw => rw [add_mul, mul_add, hz, hw]
  | mul z w hz hw => rw [mul_assoc, hw, ← mul_assoc, hz, mul_assoc]

/-- **The stated skein algebra of the bigon is commutative when `q² = 1`** (Corollary 2.5 on the
bigon, for all elements).  Over every commutative ring, if `r ^ 4 = 1` then any two elements of
the stated skein module of the bigon commute for the stacking product.  On the bigon an exchange
of two arcs exchanges their heights on both edges, so the factor `q` of the height exchange
enters twice, and `q² = 1` suffices. -/
theorem mul_comm_bigon_of_pow_four (hr : r ^ 4 = 1) (x y : StatedSkein Bigon.orientation R r) :
    StatedSkein.mul Bigon.orientation R r x y = StatedSkein.mul Bigon.orientation R r y x := by
  obtain ⟨φ, -⟩ := Bigon.exists_algEquiv_oqSL2 R r
  apply φ.injective
  exact (map_mul φ x y).trans ((oqSL2_mul_comm_of_eq_one R hr _ _).trans (map_mul φ y x).symm)

/-- **The stated skein module of the bigon is free** (Theorem 2.8 on the bigon), over every
commutative ring and for every parameter, and not of rank one: the classes of the empty tangle
and of the arc with the state `+` at both ends are linearly independent. -/
theorem free_bigon :
    Module.Free R (StatedSkein Bigon.orientation R r) ∧
      ∀ c₀ c₁ : R, c₀ • StatedSkein.mk Bigon.orientation R r (StatedTangle.empty _ _ ℤˣ) +
          c₁ • StatedSkein.mk Bigon.orientation R r (Bigon.arcs.tangle 1 ![1] ![1]) = 0 →
        c₀ = 0 ∧ c₁ = 0 := by
  obtain ⟨φ, ha, -⟩ := Bigon.exists_algEquiv_oqSL2 R r
  simp only [Bigon.arcs] at ha
  refine ⟨Module.Free.of_basis ((OqSL2.monomialBasis R (r ^ 4)).map φ.symm.toLinearEquiv),
    fun c₀ c₁ h => ?_⟩
  have h1 : φ (StatedSkein.mk Bigon.orientation R r (StatedTangle.empty _ _ ℤˣ)) = 1 := map_one φ
  have h2 := congrArg φ h
  rw [map_add, map_smul, map_smul, ha, h1, map_zero] at h2
  have h3 : (1 : OqSL2 R (r ^ 4)) = OqSL2.monomial R (r ^ 4) (Sum.inl (0, 0, 0)) := by
    simp [OqSL2.monomial, OqSL2.monA]
  have h4 : (OqSL2.a : OqSL2 R (r ^ 4)) = OqSL2.monomial R (r ^ 4) (Sum.inl (0, 1, 0)) := by
    simp [OqSL2.monomial, OqSL2.monA]
  rw [h3, h4] at h2
  have h5 := linearIndependent_iff.mp (OqSL2.linearIndependent_monomial (R := R) (q := r ^ 4))
    (Finsupp.single (Sum.inl (0, 0, 0)) c₀ + Finsupp.single (Sum.inl (0, 1, 0)) c₁)
    (by rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single]; exact h2)
  have h6 := DFunLike.congr_fun h5 (Sum.inl (0, 0, 0))
  have h7 := DFunLike.congr_fun h5 (Sum.inl (0, 1, 0))
  simp at h6 h7
  exact ⟨h6, h7⟩

/-- **The commutation rule of two arcs of the bigon**, over every ring and for every parameter.
Write `α(η, μ)` for the class of the arc of the bigon with the state `η` on the left edge and
`μ` on the right edge, and `q = r²`.  For the stacking product,
`α(+,-) α(+,+) = q² α(+,+) α(+,-)`: the arc with the states `+`, `-` stacked above the arc with
the states `+`, `+` is `r⁴` times the product in the other order; and a scalar multiple of
`α(+,+) α(+,-)` vanishes only for the scalar `0`. -/
theorem mk_arc_mul_mk_arc_bigon :
    StatedSkein.mul Bigon.orientation R r
          (StatedSkein.mk Bigon.orientation R r (Bigon.arcs.tangle 1 ![1] ![-1]))
          (StatedSkein.mk Bigon.orientation R r (Bigon.arcs.tangle 1 ![1] ![1])) =
        (r : R) ^ 4 • StatedSkein.mul Bigon.orientation R r
          (StatedSkein.mk Bigon.orientation R r (Bigon.arcs.tangle 1 ![1] ![1]))
          (StatedSkein.mk Bigon.orientation R r (Bigon.arcs.tangle 1 ![1] ![-1])) ∧
      ∀ c : R, c • StatedSkein.mul Bigon.orientation R r
          (StatedSkein.mk Bigon.orientation R r (Bigon.arcs.tangle 1 ![1] ![1]))
          (StatedSkein.mk Bigon.orientation R r (Bigon.arcs.tangle 1 ![1] ![-1])) = 0 ↔ c = 0 := by
  obtain ⟨φ, ha, hb, -⟩ := Bigon.exists_algEquiv_oqSL2 R r
  simp only [Bigon.arcs] at ha hb
  have e1 : ∀ x y : StatedSkein Bigon.orientation R r,
      StatedSkein.mul Bigon.orientation R r x y = x * y := fun _ _ => rfl
  simp only [e1]
  refine ⟨?_, fun c => ⟨fun h => ?_, ?_⟩⟩
  · apply φ.injective
    rw [map_mul, map_smul, map_mul, ha, hb, OqSL2.b_mul_a, Units.smul_def,
      Units.val_pow_eq_pow_val]
  · have h2 := congrArg φ h
    rw [map_smul, map_mul, ha, hb, map_zero] at h2
    have h3 : (OqSL2.a * OqSL2.b : OqSL2 R (r ^ 4)) =
        OqSL2.monomial R (r ^ 4) (Sum.inl (0, 1, 1)) := by
      simp [OqSL2.monomial, OqSL2.monA]
    rw [h3] at h2
    have h4 := linearIndependent_iff.mp (OqSL2.linearIndependent_monomial (R := R) (q := r ^ 4))
      (Finsupp.single (Sum.inl (0, 1, 1)) c) (by rw [Finsupp.linearCombination_single]; exact h2)
    exact Finsupp.single_eq_zero.mp h4
  · rintro rfl
    rw [zero_smul]

/-- **The quantum determinant of the bigon**, over every ring and for every parameter: with
`α(η, μ)` the class of the arc with the state `η` on the left edge and `μ` on the right edge and
`q = r²`, the stacking product satisfies `α(+,+) α(-,-) = [∅] + q⁻² α(+,-) α(-,+)`.  The class of
the empty tangle enters as the unit, with no factor: this fixes the class of a tangle among its
multiples by a scalar. -/
theorem mk_arc_mul_mk_arc_bigon_det :
    StatedSkein.mul Bigon.orientation R r
        (StatedSkein.mk Bigon.orientation R r (Bigon.arcs.tangle 1 ![1] ![1]))
        (StatedSkein.mk Bigon.orientation R r (Bigon.arcs.tangle 1 ![-1] ![-1])) =
      StatedSkein.mk Bigon.orientation R r (StatedTangle.empty _ _ ℤˣ) +
        (((r ^ 4)⁻¹ : Rˣ) : R) • StatedSkein.mul Bigon.orientation R r
          (StatedSkein.mk Bigon.orientation R r (Bigon.arcs.tangle 1 ![1] ![-1]))
          (StatedSkein.mk Bigon.orientation R r (Bigon.arcs.tangle 1 ![-1] ![1])) := by
  obtain ⟨φ, ha, hb, hc, hd⟩ := Bigon.exists_algEquiv_oqSL2 R r
  simp only [Bigon.arcs] at ha hb hc hd
  have e1 : ∀ x y : StatedSkein Bigon.orientation R r,
      StatedSkein.mul Bigon.orientation R r x y = x * y := fun _ _ => rfl
  have h1 : φ (StatedSkein.mk Bigon.orientation R r (StatedTangle.empty _ _ ℤˣ)) = 1 := map_one φ
  simp only [e1]
  apply φ.injective
  rw [map_add, map_smul, map_mul, map_mul, ha, hb, hc, hd, h1, OqSL2.a_mul_d,
    OqSL2.b_mul_c, Units.smul_def]

/-- In the Laurent polynomials over the integers, `T ^ n - 1` is not zero for `n ≠ 0`. -/
theorem laurent_T_sub_one_ne_zero {n : ℤ} (hn : n ≠ 0) :
    (LaurentPolynomial.T n - 1 : ℤ[T;T⁻¹]) ≠ 0 := by
  intro h
  have h2 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff 0) (sub_eq_zero.mp h)
  rw [← LaurentPolynomial.T_zero] at h2
  simp only [LaurentPolynomial.T_apply, if_neg hn, if_true] at h2
  exact zero_ne_one h2

/-- **The algebra of the bigon is not commutative at a generic parameter.**  Over the Laurent
polynomials `ℤ[T;T⁻¹]` with `r = T`, the product of the arc with the states `+`, `-` and the arc
with the states `+`, `+` is not the product in the other order. -/
theorem mk_arc_mul_mk_arc_bigon_ne_laurent (u : ℤ[T;T⁻¹]ˣ)
    (hu : (u : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) :
    StatedSkein.mul Bigon.orientation ℤ[T;T⁻¹] u
        (StatedSkein.mk Bigon.orientation ℤ[T;T⁻¹] u (Bigon.arcs.tangle 1 ![1] ![-1]))
        (StatedSkein.mk Bigon.orientation ℤ[T;T⁻¹] u (Bigon.arcs.tangle 1 ![1] ![1])) ≠
      StatedSkein.mul Bigon.orientation ℤ[T;T⁻¹] u
        (StatedSkein.mk Bigon.orientation ℤ[T;T⁻¹] u (Bigon.arcs.tangle 1 ![1] ![1]))
        (StatedSkein.mk Bigon.orientation ℤ[T;T⁻¹] u (Bigon.arcs.tangle 1 ![1] ![-1])) := by
  obtain ⟨h1, h3⟩ := mk_arc_mul_mk_arc_bigon ℤ[T;T⁻¹] u
  have hu4 : (u : ℤ[T;T⁻¹]) ^ 4 = LaurentPolynomial.T 4 := by
    rw [hu, LaurentPolynomial.T_pow]; norm_num
  refine fun h => laurent_T_sub_one_ne_zero (n := 4) (by norm_num) ((h3 _).1 ?_)
  rw [sub_smul, one_smul, ← hu4, ← h1, h, sub_self]

/-- **The mirrored commutation rule fails at a generic parameter.**  Over the Laurent
polynomials `ℤ[T;T⁻¹]` with `r = T`, the product of the arc with the states `+`, `-` and the arc
with the states `+`, `+` is not `r⁻⁴` times the product in the other order, as it would be for
the mirrored height order on the boundary or the mirrored skein relation. -/
theorem mk_arc_mul_mk_arc_bigon_ne_inv_laurent (u : ℤ[T;T⁻¹]ˣ)
    (hu : (u : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) :
    StatedSkein.mul Bigon.orientation ℤ[T;T⁻¹] u
        (StatedSkein.mk Bigon.orientation ℤ[T;T⁻¹] u (Bigon.arcs.tangle 1 ![1] ![-1]))
        (StatedSkein.mk Bigon.orientation ℤ[T;T⁻¹] u (Bigon.arcs.tangle 1 ![1] ![1])) ≠
      (((u ^ 4)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • StatedSkein.mul Bigon.orientation ℤ[T;T⁻¹] u
        (StatedSkein.mk Bigon.orientation ℤ[T;T⁻¹] u (Bigon.arcs.tangle 1 ![1] ![1]))
        (StatedSkein.mk Bigon.orientation ℤ[T;T⁻¹] u (Bigon.arcs.tangle 1 ![1] ![-1])) := by
  obtain ⟨h1, h3⟩ := mk_arc_mul_mk_arc_bigon ℤ[T;T⁻¹] u
  have hu4 : (u : ℤ[T;T⁻¹]) ^ 4 = LaurentPolynomial.T 4 := by
    rw [hu, LaurentPolynomial.T_pow]; norm_num
  refine fun h => laurent_T_sub_one_ne_zero (n := 8) (by norm_num) ((h3 _).1 ?_)
  have h4 : (LaurentPolynomial.T 8 : ℤ[T;T⁻¹]) = (u : ℤ[T;T⁻¹]) ^ 4 * (u : ℤ[T;T⁻¹]) ^ 4 := by
    rw [hu4, ← LaurentPolynomial.T_add]; norm_num
  have h5 : ((u : ℤ[T;T⁻¹]) ^ 4) • StatedSkein.mul Bigon.orientation ℤ[T;T⁻¹] u
        (StatedSkein.mk Bigon.orientation ℤ[T;T⁻¹] u (Bigon.arcs.tangle 1 ![1] ![-1]))
        (StatedSkein.mk Bigon.orientation ℤ[T;T⁻¹] u (Bigon.arcs.tangle 1 ![1] ![1])) =
      StatedSkein.mul Bigon.orientation ℤ[T;T⁻¹] u
        (StatedSkein.mk Bigon.orientation ℤ[T;T⁻¹] u (Bigon.arcs.tangle 1 ![1] ![1]))
        (StatedSkein.mk Bigon.orientation ℤ[T;T⁻¹] u (Bigon.arcs.tangle 1 ![1] ![-1])) := by
    rw [h, smul_smul, ← Units.val_pow_eq_pow_val, Units.mul_inv, one_smul]
  rw [sub_smul, one_smul, h4, mul_smul, ← h1, h5, sub_self]

end BigonAlgebra

/-! ### An arc whose ends are not consecutive

The trivial arc relation is imposed only on an arc whose two ends are consecutive in the order
of the heights on their boundary component.  The far arc of the half-plane stands over the
boundary points `(0, 4)` and `(0, 6)`, outside the standard half-disc, with its ends at the
heights `3/2` and `1/2`: its lower end lies between the two ends of the standard trivial arc.
The far arc together with the standard trivial arc satisfies every condition of the trivial arc
relation except this one, and it is not a trivial arc union for any chart and any change of
heights.  Modulo the defining relations it is not `q^(-1/2)` times the far arc: when `3 = 0` and
`r² = -1`, so that `q = -1`, the only possible factor is `-r⁻¹ = q⁻¹ q^(-1/2)`, the value that
the height exchange of two ends with equal states gives (Lemma 2.4 of the source, relation
(19)). -/

section Interleaved

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- The half-plane is a Hausdorff space. -/
local instance : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- **The far arc.**  The far arc of the half-plane is the ribbon of half-width `1/8` over the
parabola `4 x₀ = 1 - (x₁ - 5)²` with middle line at height `(7 - x₁) / 2`; its ends are the
vertical segments of heights `[11/8, 13/8]` over the boundary point `(0, 4)`, with the first
state, and of heights `[3/8, 5/8]` over the boundary point `(0, 6)`, with the second state.
With the state `+` on the higher and the state `-` on the lower end its class is not zero, when
`3 = 0` and `r² = -1` in a non-trivial ring of coefficients. -/
theorem mk_farReturnTangle_ne_zero [Nontrivial R] (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) :
    (farReturnTangle (1 : ℤˣ) (-1)).1.1 =
        {p | 4 * p.1.1 0 = 1 - (p.1.1 1 - 5) ^ 2 ∧ |p.2 - (7 - p.1.1 1) / 2| ≤ 1 / 8} ∧
      (∀ l p, p ∈ (farReturnTangle (1 : ℤˣ) (-1)).1.2 l ↔
        (p.1.1 0 = 0 ∧ p.1.1 1 = 4 ∧ |p.2 - 3 / 2| ≤ 1 / 8) ∧ 1 = l ∨
          (p.1.1 0 = 0 ∧ p.1.1 1 = 6 ∧ |p.2 - 1 / 2| ≤ 1 / 8) ∧ -1 = l) ∧
      StatedSkein.mk halfPlaneOrientation R r (farReturnTangle (1 : ℤˣ) (-1)) ≠ 0 := by
  refine ⟨farReturnTangle_bands 1 (-1), fun l p => mem_farReturnTangle_ends 1 (-1) l p,
    fun h0 => ?_⟩
  have h1 := congrArg (StatedSkein.endWeightFunctional halfPlaneOrientation
    isPreconnected_boundary_halfPlane r h3 hr) h0
  rw [StatedSkein.endWeightFunctional_mk, map_zero, farReturnTangle_endWeight] at h1
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1
  have hu : ((r⁻¹ : Rˣ) : R) * (r : R) = 1 := Units.inv_mul r
  have h10 : (1 : R) = 0 := by linear_combination (r : R) * h1 + 2 * hu + h3
  exact one_ne_zero h10

/-- **The trivial arc relation needs consecutive ends.**  In the stated skein module of the
half-plane, if the far arc together with the standard trivial arc, both with the state `+` on
the higher and the state `-` on the lower end, is `c` times the far arc modulo the defining
relations, then `c = -r⁻¹`, when `3 = 0` and `r² = -1`: not the value `r⁻¹` of a trivial arc
whose ends are consecutive. -/
theorem interleavedTangle_coeff (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) (c : R)
    (h : Finsupp.single (Quot.mk _ (interleavedTangle (1 : ℤˣ) (-1) 1 (-1))) (1 : R) -
        c • Finsupp.single (Quot.mk _ (farReturnTangle (1 : ℤˣ) (-1))) 1 ∈
      statedSkeinSubmodule halfPlaneOrientation R r) :
    c = -((r⁻¹ : Rˣ) : R) := by
  have h1 := (RelatorFunctional.linearCombination_pair _ (Quot.mk _ (farReturnTangle (1 : ℤˣ) (-1)))
    (Quot.mk _ (interleavedTangle (1 : ℤˣ) (-1) 1 (-1))) c).symm.trans
      (linearCombination_eq_zero_of_mem h3 hr h)
  change (interleavedTangle (1 : ℤˣ) (-1) 1 (-1)).endWeight ((r⁻¹ : Rˣ) : R) -
    c * (farReturnTangle (1 : ℤˣ) (-1)).endWeight ((r⁻¹ : Rˣ) : R) = 0 at h1
  rw [interleavedTangle_endWeight, farReturnTangle_endWeight] at h1
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1
  have hu : ((r⁻¹ : Rˣ) : R) * (r : R) = 1 := Units.inv_mul r
  linear_combination (-(r : R)) * h1 - (4 * ((r⁻¹ : Rˣ) : R) - 2 * c) * hu +
    (c - ((r⁻¹ : Rˣ) : R)) * h3

/-- The far arc together with the standard trivial arc is not the union of the far arc with a
trivial arc, for any chart and any change of heights. -/
theorem not_isTrivialArcUnion_interleavedTangle :
    ¬StatedTangle.IsTrivialArcUnion halfPlaneOrientation (1 : ℤˣ) (-1)
      (farReturnTangle (1 : ℤˣ) (-1)) (interleavedTangle (1 : ℤˣ) (-1) 1 (-1)) := by
  intro h
  have h1 := h.endWeight_eq (1 : ZMod 3) isPreconnected_boundary_halfPlane
  rw [interleavedTangle_endWeight, farReturnTangle_endWeight] at h1
  revert h1
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  decide

/-- **An arc with a foreign end between its two ends does not have the value of the trivial
arc.**  The far arc together with the standard trivial arc, with the state `+` on the upper and
the state `-` on the lower end, is a stated tangle of the half-plane.  The far arc does not meet
the standard half-ball, but one of its ends lies, in height, between the lower and the upper
end: the two ends of the standard arc are not consecutive, and the pair is not a trivial arc
union.  Over the field with nine elements, at `r = i`, the class of the two arcs together is not
`r⁻¹` times the class of the far arc. -/
theorem mk_interleavedTangle_ne_F9 :
    (interleavedTangle (1 : ℤˣ) (-1) 1 (-1)).1.1 =
        (farReturnTangle (1 : ℤˣ) (-1)).1.1 ∪ returnArc ∧
      (interleavedTangle (1 : ℤˣ) (-1) 1 (-1)).1.2 =
        addEnds (farReturnTangle (1 : ℤˣ) (-1)).1.2 upperEnd lowerEnd 1 (-1) ∧
      Disjoint standardHalfBall (farReturnTangle (1 : ℤˣ) (-1)).1.1 ∧
      ¬NoEndBetween (𝓡∂ 2) (farReturnTangle (1 : ℤˣ) (-1)).1.1 0 lowerEnd upperEnd ∧
      ¬StatedTangle.IsTrivialArcUnion halfPlaneOrientation (1 : ℤˣ) (-1)
        (farReturnTangle (1 : ℤˣ) (-1)) (interleavedTangle (1 : ℤˣ) (-1) 1 (-1)) ∧
      StatedSkein.mk halfPlaneOrientation F9 F9.i (interleavedTangle (1 : ℤˣ) (-1) 1 (-1)) ≠
        ((F9.i⁻¹ : F9ˣ) : F9) •
          StatedSkein.mk halfPlaneOrientation F9 F9.i (farReturnTangle (1 : ℤˣ) (-1)) := by
  refine ⟨interleavedTangle_bands 1 (-1) 1 (-1), ?_, ?_, ?_,
    not_isTrivialArcUnion_interleavedTangle, fun h => ?_⟩
  · funext l
    ext p
    rw [mem_interleavedTangle_ends]
    exact or_assoc.symm
  · refine Set.disjoint_left.2 fun p hp hF => ?_
    have h4 := four_le_of_mem_farReturnTangle (1 : ℤˣ) (-1) hF
    have h3 := hp.1 1
    rw [abs_le] at h3
    linarith [h3.2]
  · have hmem : (hp 0 6 le_rfl, (1 / 2 : ℝ)) ∈ (farReturnTangle (1 : ℤˣ) (-1)).1.1 := by
      rw [farReturnTangle_bands]
      constructor <;> norm_num
    refine not_noEndBetween (q := (hp 0 1 le_rfl, 0)) (q' := (hp 0 (-1) le_rfl, 1)) hmem ?_ ?_
      ?_ ?_ ?_ ?_
    · exact (Manifold.mem_boundary_euclideanHalfSpace_iff _).2 (by norm_num)
    · rw [isPreconnected_boundary_halfPlane.connectedComponentIn
          ((Manifold.mem_boundary_euclideanHalfSpace_iff _).2 (by norm_num)),
        isPreconnected_boundary_halfPlane.connectedComponentIn
          ((Manifold.mem_boundary_euclideanHalfSpace_iff _).2 rfl)]
    · refine ⟨by norm_num, by norm_num, by norm_num⟩
    · refine ⟨by norm_num, by norm_num, by norm_num⟩
    · norm_num
    · norm_num
  · have hc := interleavedTangle_coeff F9.three_eq_zero F9.i_sq _ ((Submodule.Quotient.eq _).1 h)
    have hu : ((F9.i⁻¹ : F9ˣ) : F9) * (F9.i : F9) = 1 := Units.inv_mul _
    have h10 : (1 : F9) = 0 := by
      linear_combination (-(F9.i : F9)) * hc + 2 * hu + F9.three_eq_zero
    exact one_ne_zero h10

end Interleaved

/-! ### An exchange of states at ends that are not consecutive

The state exchange relation is imposed only at two ends that are consecutive in the order of
the heights on their boundary component.  The exchange arc of the half-plane has its ends at
the heights `1` and `0`, and the lower end of the far arc, at the height `1/2`, stands between
them.  The exchange arc next to the far arc, the same with the two states of the exchange arc
exchanged, and the exchange loop next to the far arc satisfy every condition of an exchange of
states except this one, and they are not an exchange of states for any chart and any change of
heights.  Modulo the defining relations they do not satisfy the state exchange relation: when
`3 = 0` and `r² = -1` the only possible coefficient of the loop is `-r⁻¹`, not `r⁻¹`. -/

section InterleavedExchange

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- The half-plane is a Hausdorff space. -/
local instance : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- **The state exchange relation needs consecutive ends.**  In the stated skein module of the
half-plane let `α₋₊` be the exchange arc next to the far arc, with the state `-` on the higher
and the state `+` on the lower end of the exchange arc, `α₊₋` the same with these two states
exchanged, and `γ` the exchange loop next to the far arc; the far arc has the state `+` on its
higher and the state `-` on its lower end, which stands between the two ends of the exchange
arc.  If `α₋₊ - r⁴ α₊₋ - c γ` is a relation, then `c = -r⁻¹`, when `3 = 0` and `r² = -1`: not the
coefficient `r⁻¹` of an exchange of states at consecutive ends. -/
theorem exchangeFarTangle_coeff (h3 : (3 : R) = 0) (hr : (r : R) ^ 2 = -1) (c : R)
    (h : Finsupp.single (Quot.mk _ (exchangeFarTangle (-1 : ℤˣ) 1 1 (-1))) (1 : R) -
        ((r ^ 4 : Rˣ) : R) •
          Finsupp.single (Quot.mk _ (exchangeFarTangle (1 : ℤˣ) (-1) 1 (-1))) 1 -
        c • Finsupp.single (Quot.mk _ (loopFarTangle (1 : ℤˣ) (-1))) 1 ∈
      statedSkeinSubmodule halfPlaneOrientation R r) :
    c = -((r⁻¹ : Rˣ) : R) := by
  have hr4 : ((r ^ 4 : Rˣ) : R) = 1 := by
    rw [Units.val_pow_eq_pow_val]
    linear_combination ((r : R) ^ 2 - 1) * hr
  have hu : ((r⁻¹ : Rˣ) : R) * (r : R) = 1 := Units.inv_mul r
  have h1 := (RelatorFunctional.linearCombination_triple _
    (Quot.mk _ (exchangeFarTangle (-1 : ℤˣ) 1 1 (-1)))
    (Quot.mk _ (exchangeFarTangle (1 : ℤˣ) (-1) 1 (-1)))
    (Quot.mk _ (loopFarTangle (1 : ℤˣ) (-1))) ((r ^ 4 : Rˣ) : R) c).symm.trans
      (linearCombination_eq_zero_of_mem h3 hr h)
  change (exchangeFarTangle (-1 : ℤˣ) 1 1 (-1)).endWeight ((r⁻¹ : Rˣ) : R) -
    ((r ^ 4 : Rˣ) : R) * (exchangeFarTangle (1 : ℤˣ) (-1) 1 (-1)).endWeight ((r⁻¹ : Rˣ) : R) -
    c * (loopFarTangle (1 : ℤˣ) (-1)).endWeight ((r⁻¹ : Rˣ) : R) = 0 at h1
  rw [exchangeFarTangle_endWeight, exchangeFarTangle_endWeight, loopFarTangle_endWeight,
    hr4] at h1
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1
  linear_combination (2 * (r : R)) * h1 -
    2 * (8 * ((r⁻¹ : Rˣ) : R) + 2 * c) * hu - (5 * ((r⁻¹ : Rˣ) : R) + c) * h3

/-- **An exchange of states across a foreign end is not a relation.**  The exchange arc next to
the far arc, with the state `-` on the higher and the state `+` on the lower end of the exchange
arc, the same with these two states exchanged, and the exchange loop next to the far arc are not
related by an exchange of states, for any chart and any change of heights; and over the field
with nine elements, at `r = i`, the first minus `r⁴` times the second minus `r⁻¹` times the third
is not a relation of the stated skein module. -/
theorem not_isStateExchange_exchangeFarTangle :
    ¬StatedTangle.IsStateExchange halfPlaneOrientation (-1 : ℤˣ) 1
        (exchangeFarTangle (-1 : ℤˣ) 1 1 (-1)) (exchangeFarTangle (1 : ℤˣ) (-1) 1 (-1))
        (loopFarTangle (1 : ℤˣ) (-1)) ∧
      Finsupp.single (Quot.mk _ (exchangeFarTangle (-1 : ℤˣ) 1 1 (-1))) (1 : F9) -
          ((F9.i ^ 4 : F9ˣ) : F9) •
            Finsupp.single (Quot.mk _ (exchangeFarTangle (1 : ℤˣ) (-1) 1 (-1))) 1 -
          ((F9.i⁻¹ : F9ˣ) : F9) • Finsupp.single (Quot.mk _ (loopFarTangle (1 : ℤˣ) (-1))) 1 ∉
        statedSkeinSubmodule halfPlaneOrientation F9 F9.i := by
  refine ⟨fun h => ?_, fun hmem => ?_⟩
  · have h1 := h.endWeight_eq (1 : ZMod 3) (by decide) isPreconnected_boundary_halfPlane
    rw [exchangeFarTangle_endWeight, exchangeFarTangle_endWeight, loopFarTangle_endWeight] at h1
    revert h1
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    decide
  · have hc := exchangeFarTangle_coeff F9.three_eq_zero F9.i_sq _ hmem
    have hu : ((F9.i⁻¹ : F9ˣ) : F9) * (F9.i : F9) = 1 := Units.inv_mul _
    have h10 : (1 : F9) = 0 := by
      linear_combination (-(F9.i : F9)) * hc + 2 * hu + F9.three_eq_zero
    exact one_ne_zero h10

/-- **The state exchange relation does not hold across a foreign end.**  For all states, inside
the standard half-ball the exchange arc next to the far arc is the pair of standard strands and
the exchange loop next to the far arc is the standard cap; outside it the two coincide; the
exchange of the two states of the exchange arc does not change the bands; and the ends of the
first are those of the second together with the upper and the lower end, with the two states of
the exchange arc.  But an end of the far arc lies, in height, between the lower and the upper
end: the two ends are not consecutive.  Over the field with nine elements, at `r = i`, with
the states `-`, `+` on the exchange arc and `+`, `-` on the far arc, the classes of the three
tangles do not satisfy the state exchange relation. -/
theorem mk_exchangeFarTangle_ne_F9 :
    (∀ μ ν μ' ν' : ℤˣ,
      (exchangeFarTangle μ ν μ' ν').1.1 ∩ standardHalfBall = endStrands ∩ standardHalfBall ∧
      (loopFarTangle μ' ν').1.1 ∩ standardHalfBall = endCap ∩ standardHalfBall ∧
      (exchangeFarTangle μ ν μ' ν').1.1 \ standardHalfBall =
        (loopFarTangle μ' ν').1.1 \ standardHalfBall ∧
      (exchangeFarTangle ν μ μ' ν').1.1 = (exchangeFarTangle μ ν μ' ν').1.1 ∧
      (exchangeFarTangle μ ν μ' ν').1.2 =
        addEnds (loopFarTangle μ' ν').1.2 upperEnd lowerEnd μ ν ∧
      ¬NoEndBetween (𝓡∂ 2) (loopFarTangle μ' ν').1.1 0 lowerEnd upperEnd) ∧
      StatedSkein.mk halfPlaneOrientation F9 F9.i (exchangeFarTangle (-1 : ℤˣ) 1 1 (-1)) ≠
        ((F9.i ^ 4 : F9ˣ) : F9) •
            StatedSkein.mk halfPlaneOrientation F9 F9.i (exchangeFarTangle (1 : ℤˣ) (-1) 1 (-1)) +
          ((F9.i⁻¹ : F9ˣ) : F9) •
            StatedSkein.mk halfPlaneOrientation F9 F9.i (loopFarTangle (1 : ℤˣ) (-1)) := by
  refine ⟨fun μ ν μ' ν' => ⟨exchangeFarTangle_bands_inter μ ν μ' ν',
    loopFarTangle_bands_inter μ' ν', exchangeFarTangle_bands_diff μ ν μ' ν', rfl, ?_, ?_⟩,
    fun h => ?_⟩
  · funext l
    ext p
    rw [mem_exchangeFarTangle_ends]
    exact or_assoc.symm
  · have hmem : (hp 0 6 le_rfl, (1 / 2 : ℝ)) ∈ (loopFarTangle μ' ν').1.1 := by
      refine Or.inl ?_
      rw [farReturnTangle_bands]
      constructor <;> norm_num
    refine not_noEndBetween (q := (hp 0 1 le_rfl, 0)) (q' := (hp 0 (-1) le_rfl, 1)) hmem ?_ ?_
      ?_ ?_ ?_ ?_
    · exact (Manifold.mem_boundary_euclideanHalfSpace_iff _).2 (by norm_num)
    · rw [isPreconnected_boundary_halfPlane.connectedComponentIn
          ((Manifold.mem_boundary_euclideanHalfSpace_iff _).2 (by norm_num)),
        isPreconnected_boundary_halfPlane.connectedComponentIn
          ((Manifold.mem_boundary_euclideanHalfSpace_iff _).2 rfl)]
    · refine ⟨by norm_num, by norm_num, by norm_num⟩
    · refine ⟨by norm_num, by norm_num, by norm_num⟩
    · norm_num
    · norm_num
  · have h1 := congrArg (StatedSkein.endWeightFunctional halfPlaneOrientation
      isPreconnected_boundary_halfPlane F9.i F9.three_eq_zero F9.i_sq) h
    rw [map_add, map_smul, map_smul, StatedSkein.endWeightFunctional_mk,
      StatedSkein.endWeightFunctional_mk, StatedSkein.endWeightFunctional_mk,
      exchangeFarTangle_endWeight, exchangeFarTangle_endWeight, loopFarTangle_endWeight] at h1
    simp only [smul_eq_mul, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1
    have hr4 : ((F9.i ^ 4 : F9ˣ) : F9) = 1 := by
      rw [Units.val_pow_eq_pow_val]
      linear_combination ((F9.i : F9) ^ 2 - 1) * F9.i_sq
    have hu : ((F9.i⁻¹ : F9ˣ) : F9) * (F9.i : F9) = 1 := Units.inv_mul _
    have h10 : (1 : F9) = 0 := by
      linear_combination ((F9.i : F9) ^ 2) * h1 -
        (4 * (F9.i : F9) ^ 2 * ((F9.i⁻¹ : F9ˣ) : F9) ^ 2) * hr4 -
        (3 * (F9.i : F9) ^ 2 * ((F9.i⁻¹ : F9ˣ) : F9) ^ 2) * F9.three_eq_zero -
        (((F9.i⁻¹ : F9ˣ) : F9) * (F9.i : F9) + 1) * hu
    exact one_ne_zero h10

end InterleavedExchange

/-! ### A trivial arc is added beside the tangle -/

/-- **A trivial arc is not drawn over a component.**  The ribbon of the standard trivial arc
contains an annulus, a loop without ends; the standard trivial arc is not the union of this loop
with a trivial arc, for any chart and any change of heights.  Otherwise a loop, whose value is
`-(q² + q⁻²)`, would have been erased together with the arc: the value `r⁻¹` of the arc is
relative to the empty tangle. -/
theorem not_isTrivialArcUnion_loopInReturnArc :
    (loopInReturnArc ℤˣ).1.1.Nonempty ∧
      (loopInReturnArc ℤˣ).1.1 ⊆ (returnTangle (1 : ℤˣ) (-1)).1.1 ∧
      ¬StatedTangle.IsTrivialArcUnion halfPlaneOrientation (1 : ℤˣ) (-1) (loopInReturnArc ℤˣ)
        (returnTangle 1 (-1)) ∧
      ∀ (R : Type) [CommRing R] (r : Rˣ),
        StatedSkein.mk halfPlaneOrientation R r (returnTangle 1 (-1)) =
          ((r⁻¹ : Rˣ) : R) • StatedSkein.mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ) := by
  refine ⟨loopInReturnArc_nonempty _, loopInReturnArc_subset _ 1 (-1), ?_,
    fun R _ r => mk_returnTangle_pos_neg R r⟩
  rintro ⟨ψ, f, ⟨hψ, -, -, -⟩, hf, hd, -, hB, -⟩
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have hsub : Prod.map ψ f '' returnArc ⊆ Prod.map ψ f '' standardHalfBall :=
    image_mono returnArc_subset_standardHalfBall
  have hc : IsCompact returnArc := by
    rw [← (returnTangle_eq (1 : ℤˣ) (-1)).1, returnTangle, arcTangle_bands]
    exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (isTangleParam_returnArc.1.2.1 0).continuousOn
  have hA : IsClosed (Prod.map ψ f '' returnArc) :=
    (hc.image (hψ.continuous.prodMap hf.1.continuous)).isClosed
  obtain ⟨x, -, hxT, hxA⟩ := isPreconnected_closed_iff.1
    (isPreconnected_returnTangle_bands (1 : ℤˣ) (-1)) _ _
    (isCompact_loopInReturnArc_bands ℤˣ).isClosed hA hB.subset
    (by
      obtain ⟨x, hx⟩ := loopInReturnArc_nonempty ℤˣ
      exact ⟨x, loopInReturnArc_subset _ 1 (-1) hx, hx⟩)
    ⟨_, hB.ge (Or.inr (mem_image_of_mem _ start_mem_returnArc)),
      mem_image_of_mem _ start_mem_returnArc⟩
  exact disjoint_left.1 hd (hsub hxA) hxT

/-- **A trivial arc is not linked with the tangle.**  A loop around the standard trivial arc
meets neither the arc nor the boundary; the two together are not the union of the loop with a
trivial arc, for any chart and any change of heights, since along the arc, closed up in the
boundary, a function which vanishes only on the loop winds around `0`.  The relation gives the
value `r⁻¹` to the arc by itself. -/
theorem not_isTrivialArcUnion_meridianLoop :
    Disjoint (meridianLoop ℤˣ).1.1 (returnTangle (1 : ℤˣ) (-1)).1.1 ∧
      ¬StatedTangle.IsTrivialArcUnion halfPlaneOrientation (1 : ℤˣ) (-1) (meridianLoop ℤˣ)
        (meridianArcTangle 1 (-1)) ∧
      ∀ (R : Type) [CommRing R] (r : Rˣ),
        StatedSkein.mk halfPlaneOrientation R r (returnTangle 1 (-1)) =
          ((r⁻¹ : Rˣ) : R) • StatedSkein.mk halfPlaneOrientation R r (emptyHalfPlaneTangle ℤˣ) := by
  have hdis := disjoint_meridianLoop (L := ℤˣ) (1 : ℤˣ) (-1)
  refine ⟨hdis, ?_, fun R _ r => mk_returnTangle_pos_neg R r⟩
  rintro ⟨ψ, f, ⟨hψ, -, hinj, hbd⟩, hf, hd, -, hB, -⟩
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  set P := Prod.map ψ f with hP
  have hPc : Continuous P := hψ.continuous.prodMap hf.1.continuous
  have hsub : P '' returnArc ⊆ P '' standardHalfBall :=
    image_mono returnArc_subset_standardHalfBall
  have harc : (returnTangle (1 : ℤˣ) (-1)).1.1 ⊆ P '' returnArc := fun x hx =>
    (hB.subset (Or.inr hx)).resolve_left fun hxT => disjoint_left.1 hdis hxT hx
  -- the continuous logarithm on the half-ball
  set co : EuclideanSpace ℝ (Fin 3) → EuclideanHalfSpace 2 × ℝ := fun q =>
    (HalfPlaneBand.pt (max 0 (min 3 (q 0))) (max (-3) (min 3 (q 1))), max (-3) (min 3 (q 2)))
    with hco
  have hcoc : Continuous co :=
    ((𝓡∂ 2).continuous_symm.comp (by fun_prop)).prodMk (by fun_prop)
  have hcom : ∀ q, co q ∈ standardHalfBall := fun q => by
    refine ⟨fun k => ?_, le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    fin_cases k
    · simp only [hco]
      rw [abs_le]
      simp [HalfPlaneBand.pt_val_zero]
    · simp only [hco]
      rw [abs_le]
      simp [HalfPlaneBand.pt_val_one]
  set g : EuclideanSpace ℝ (Fin 3) → ℂ := fun q => meridianFunction (P (co q)) with hg
  have hgc : Continuous g := continuous_meridianFunction.comp (hPc.comp hcoc)
  have hg0 : ∀ q, g q ≠ 0 := fun q =>
    meridianFunction_ne_zero (L := ℤˣ)
      (disjoint_left.1 hd (mem_image_of_mem _ (hcom q)))
  obtain ⟨l, ⟨-, hl⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨g, hgc⟩ (a₀ := 0) (Complex.exp_log (hg0 0)) hg0
  have hlexp : ∀ q, Complex.exp (l q) = g q := fun q => congrFun hl q
  -- on the boundary it is the principal logarithm up to a constant
  set bp : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun a => !₂[0, a.1, a.2] with hbp
  have hbpc : Continuous bp := by fun_prop
  have hre : ∀ a, 0 < (g (bp a)).re := fun a => by
    refine re_meridianFunction_pos ?_
    have h0 : (co (bp a)).1.1 0 = 0 := by simp [hco, hbp, HalfPlaneBand.pt_val_zero]
    have := (Manifold.mem_boundary_euclideanHalfSpace_iff _).1 ((hbd (co (bp a)).1).2 h0)
    rw [hP, Prod.map_fst, this]
    norm_num
  have hconst : ∀ a b,
      l (bp a) - Complex.log (g (bp a)) = l (bp b) - Complex.log (g (bp b)) := by
    have hc : Continuous fun a => l (bp a) - Complex.log (g (bp a)) :=
      (l.continuous.comp hbpc).sub ((hgc.comp hbpc).clog fun a => Or.inl (hre a))
    have hk : ∀ a, ∃ k : ℤ,
        l (bp a) - Complex.log (g (bp a)) = k * (2 * Real.pi * Complex.I) := fun a => by
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
        ((hlexp (bp a)).trans (Complex.exp_log (hg0 (bp a))).symm)
      exact ⟨k, by rw [hk]; ring⟩
    intro a b
    obtain ⟨j, hj⟩ := hk a
    obtain ⟨k, hk'⟩ := hk b
    suffices j = k by rw [hj, hk', this]
    by_contra hne
    have key : ∀ m n : ℤ, m < n → ∀ x y, l (bp x) - Complex.log (g (bp x)) =
        m * (2 * Real.pi * Complex.I) → l (bp y) - Complex.log (g (bp y)) =
        n * (2 * Real.pi * Complex.I) → False := by
      intro m n hmn x y hx hy
      set F := fun a => (l (bp a) - Complex.log (g (bp a))).im / (2 * Real.pi) with hF
      have hFx : F x = m := by
        simp only [hF, hx]
        simp [Real.pi_ne_zero]
      have hFy : F y = n := by
        simp only [hF, hy]
        simp [Real.pi_ne_zero]
      have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
      obtain ⟨z, hz⟩ := intermediate_value_univ x y ((Complex.continuous_im.comp hc).div_const _)
        (show (m : ℝ) + 1 / 2 ∈ Icc (F x) (F y) by
          rw [hFx, hFy]; exact ⟨by linarith, by linarith⟩)
      obtain ⟨i, hi⟩ := hk z
      have : (i : ℝ) = m + 1 / 2 := by
        rw [← hz]
        simp [hi, Real.pi_ne_zero]
      have h2 : ((2 * (i - m) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_inj.1 h2
      omega
    rcases lt_or_gt_of_ne hne with h | h
    exacts [key _ _ h a b hj hk', key _ _ h b a hk' hj]
  -- pull the middle line of the arc back into the half-ball
  have hcomp : IsCompact standardHalfBall := by
    have : standardHalfBall = co '' {q | ∀ k, |q k| ≤ 3} := by
      ext x
      constructor
      · intro hx
        have hx0 := x.1.2
        have h0 := abs_le.1 (hx.1 0)
        have h1 := abs_le.1 (hx.1 1)
        refine ⟨!₂[x.1.1 0, x.1.1 1, x.2], fun k => ?_, ?_⟩
        · fin_cases k
          exacts [hx.1 0, hx.1 1, abs_le.2 hx.2]
        · refine Prod.ext (halfPlane_ext ?_ ?_) ?_
          · simp [hco, HalfPlaneBand.pt_val_zero, hx0, h0.2]
          · simp [hco, HalfPlaneBand.pt_val_one, h1.1, h1.2]
          · simp [hco, hx.2.1, hx.2.2]
      · rintro ⟨q, -, rfl⟩
        exact hcom q
    rw [this]
    refine (Metric.isCompact_of_isClosed_isBounded ?_ ?_).image hcoc
    · simp only [ofPred_forall]
      exact isClosed_iInter fun k => isClosed_le (by fun_prop) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 9)).subset
        fun q hq => ?_
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      have a0 := abs_le.1 (hq 0)
      have a1 := abs_le.1 (hq 1)
      have a2 := abs_le.1 (hq 2)
      exact ⟨by norm_num, by nlinarith⟩
  have : CompactSpace standardHalfBall := isCompact_iff_compactSpace.1 hcomp
  have hPinj : InjOn P standardHalfBall := fun x hx y hy e => by
    rw [hP, Prod.ext_iff, Prod.map_fst, Prod.map_fst, Prod.map_snd, Prod.map_snd] at e
    exact Prod.ext (hinj hx.1 hy.1 e.1) ((IsHeightChange.strictMono hf).injective e.2)
  set eqv : standardHalfBall ≃ P '' standardHalfBall :=
    (Set.BijOn.equiv P (hPinj.bijOn_image)) with heqv
  have heqc : Continuous eqv := (hPc.comp continuous_subtype_val).subtype_mk _
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, returnLine t ∈ P '' standardHalfBall := fun t ht =>
    hsub (harc (returnLine_mem 1 (-1) ht))
  set hom := heqc.homeoOfEquivCompactToT2
  set σ : Icc (0 : ℝ) 1 → EuclideanHalfSpace 2 × ℝ :=
    fun t => (hom.symm ⟨returnLine t, hline t t.2⟩).1 with hσ
  have hσc : Continuous σ := continuous_subtype_val.comp
    (hom.symm.continuous.comp ((continuous_returnLine.comp continuous_subtype_val).subtype_mk _))
  have hσP : ∀ t, P (σ t) = returnLine t := fun t =>
    congrArg Subtype.val (hom.apply_symm_apply ⟨returnLine t, hline t t.2⟩)
  have hσm : ∀ t, σ t ∈ standardHalfBall := fun t => Subtype.coe_prop _
  set q : Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 3) :=
    fun t => !₂[(σ t).1.1 0, (σ t).1.1 1, (σ t).2] with hq
  have hqc : Continuous q := by fun_prop
  have hgq : ∀ t, g (q t) = meridianFunction (returnLine t) := fun t => by
    have hx := hσm t
    have hx0 := (σ t).1.2
    have h0 := abs_le.1 (hx.1 0)
    have h1 := abs_le.1 (hx.1 1)
    have e : co (q t) = σ t := by
      refine Prod.ext (halfPlane_ext ?_ ?_) ?_
      · simp [hco, hq, HalfPlaneBand.pt_val_zero, hx0, h0.2]
      · simp [hco, hq, HalfPlaneBand.pt_val_one, h1.1, h1.2]
      · simp [hco, hq, hx.2.1, hx.2.2]
    simp only [hg]
    rw [e, hσP]
  have hends : ∀ t : Icc (0 : ℝ) 1, (t : ℝ) = 0 ∨ (t : ℝ) = 1 →
      bp ((σ t).1.1 1, (σ t).2) = q t := fun t ht => by
    have hb : (P (σ t)).1 ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
      rw [hσP, Manifold.mem_boundary_euclideanHalfSpace_iff]
      rcases ht with ht | ht <;> simp [returnLine, ht, HalfPlaneBand.pt_val_zero]
    have h0 : (σ t).1.1 0 = 0 := (hbd (σ t).1).1 hb
    simp [hbp, hq, h0]
  set i0 : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  set i1 : Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  set K := l (q i0) - Complex.log (g (q i0)) with hK
  have hKexp : Complex.exp K = 1 := by
    rw [hK, Complex.exp_sub, hlexp, Complex.exp_log (hg0 _), div_self (hg0 _)]
  refine not_exists_log_meridianFunction ⟨fun t => l (q (projIcc 0 1 zero_le_one t)) - K,
    ((l.continuous.comp (hqc.comp continuous_projIcc)).sub continuous_const).continuousOn,
    fun t ht => ?_, ?_, ?_⟩
  · rw [Complex.exp_sub, hKexp, div_one, hlexp, hgq, projIcc_of_mem _ ht]
  · show l (q (projIcc (0 : ℝ) 1 zero_le_one 0)) - K = _
    rw [show projIcc (0 : ℝ) 1 zero_le_one 0 = i0 from projIcc_left _, hK, hgq]
    simp [i0]
  · show l (q (projIcc (0 : ℝ) 1 zero_le_one 1)) - K = _
    rw [show projIcc (0 : ℝ) 1 zero_le_one 1 = i1 from projIcc_right _]
    have h := hconst ((σ i0).1.1 1, (σ i0).2) ((σ i1).1.1 1, (σ i1).2)
    rw [hends i0 (Or.inl rfl), hends i1 (Or.inr rfl), ← hK] at h
    rw [h, hgq, sub_sub_cancel]

/-! ### An exchange of states changes nothing else -/

/-- If the third tangle is the exchange loop together with a further non-empty closed set `U`
which meets neither the exchange loop nor the exchange arc, the exchange arc and the third tangle
are not related by an exchange of states. -/
theorem not_isStateExchange_of_extra (T₂ T₃ : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2))
    (U : Set (EuclideanHalfSpace 2 × ℝ)) (hT₃ : T₃.1.1 = (exchangeLoop ℤˣ).1.1 ∪ U)
    (hU : IsClosed U) (hne : U.Nonempty)
    (hd : Disjoint U ((exchangeArc (-1 : ℤˣ) 1).1.1 ∪ (exchangeLoop ℤˣ).1.1)) :
    ¬StatedTangle.IsStateExchange halfPlaneOrientation (-1 : ℤˣ) 1 (exchangeArc (-1) 1) T₂
      T₃ := by
  rintro ⟨ψ, f, ⟨hψ, -, -, -⟩, hf, -, hC, hout, -⟩
  have hLc : IsClosed (exchangeLoop ℤˣ).1.1 := isClosed_exchangeLoop_bands
  have hUB : U ⊆ Prod.map ψ f '' standardHalfBall := fun x hx => by
    by_contra hxB
    exact disjoint_left.1 hd hx
      (Or.inl (hout.ge ⟨hT₃.ge (Or.inr hx), hxB⟩).1)
  have hpre : IsPreconnected (Prod.map ψ f '' (endCap ∩ standardHalfBall)) := by
    refine IsPreconnected.image ?_ _ (hψ.continuous.prodMap hf.1.continuous).continuousOn
    have e : (exchangeLoop ℤˣ).1.1 ∩ standardHalfBall = endCap ∩ standardHalfBall :=
      exchangeLoop_bands_inter
    rw [← e]
    exact isPreconnected_exchangeLoop_inter_box
  obtain ⟨x, hx⟩ := hne
  have hCU : Prod.map ψ f '' (endCap ∩ standardHalfBall) ⊆ U := by
    intro y hy
    rcases hT₃.subset (hC.ge hy).1 with hyL | hyU
    · obtain ⟨z, -, hzL, hzU⟩ := isPreconnected_closed_iff.1 hpre _ _ hLc hU
        (fun z hz => hT₃.subset (hC.ge hz).1) ⟨y, hy, hyL⟩
        ⟨x, hC.le ⟨hT₃.ge (Or.inr hx), hUB hx⟩, hx⟩
      exact absurd (Or.inr hzL) (disjoint_left.1 hd hzU)
    · exact hyU
  have hap := apex_mem_endCap
  set p : EuclideanHalfSpace 2 × ℝ := (hp (3 / 2) 0 (by norm_num), 0) with hpdef
  have hbox : p ∈ standardHalfBall :=
    ⟨fun k => by fin_cases k <;> norm_num [hpdef], by norm_num [hpdef], by norm_num [hpdef]⟩
  have hpL : p ∈ (exchangeLoop ℤˣ).1.1 :=
    ((exchangeLoop_bands_inter (L := ℤˣ)).symm.subset ⟨hap, hbox⟩).1
  by_cases hpB : p ∈ Prod.map ψ f '' standardHalfBall
  · exact disjoint_left.1 hd (hCU (hC.le ⟨hT₃.ge (Or.inl hpL), hpB⟩)) (Or.inr hpL)
  · have hpA := (hout.ge ⟨hT₃.ge (Or.inl hpL), hpB⟩).1
    have h := ((exchangeArc_bands_inter (-1 : ℤˣ) 1).subset ⟨hpA, hbox⟩).1
    rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> norm_num [hpdef] at h1

/-- **An exchange of states changes only the labels and the piece in the half-ball.**  The
exchange arc, the exchange arc with the labels exchanged and the exchange loop are related by an
exchange of states, but not if the exchange loop is given a further loop, outside the standard
half-ball or inside it: that loop would be erased by the relation, whose third tangle is the
exchange loop alone. -/
theorem not_isStateExchange_extraLoop :
    ¬StatedTangle.IsStateExchange halfPlaneOrientation (-1 : ℤˣ) 1 (exchangeArc (-1) 1)
        (exchangeArc 1 (-1)) (loopWithHighLoop ℤˣ) ∧
      ¬StatedTangle.IsStateExchange halfPlaneOrientation (-1 : ℤˣ) 1 (exchangeArc (-1) 1)
        (exchangeArc 1 (-1)) (loopWithRibbonLoop ℤˣ) ∧
      ∀ (R : Type) [CommRing R] (r : Rˣ),
        StatedSkein.mk halfPlaneOrientation R r (exchangeArc (-1) 1) =
          ((r ^ 4 : Rˣ) : R) • StatedSkein.mk halfPlaneOrientation R r (exchangeArc 1 (-1)) +
            ((r⁻¹ : Rˣ) : R) • StatedSkein.mk halfPlaneOrientation R r (exchangeLoop ℤˣ) := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  exact ⟨not_isStateExchange_of_extra _ _ (highLoop ℤˣ).1.1 loopWithHighLoop_bands
      isClosed_highLoop_bands highLoop_nonempty (disjoint_highLoop _ _),
    not_isStateExchange_of_extra _ _ (loopInReturnArc ℤˣ).1.1 loopWithRibbonLoop_bands
      (isCompact_loopInReturnArc_bands ℤˣ).isClosed (loopInReturnArc_nonempty _)
      (disjoint_loopInReturnArc _ _), fun R _ r => mk_exchangeArc R r⟩

/-- **An exchange of states does not change the bands.**  The standard trivial arc has the same
ends as the exchange arc but other bands; it is not the second tangle of an exchange of states
whose first tangle is the exchange arc: the second term of the relation is the exchange arc
with the labels exchanged. -/
theorem not_isStateExchange_other_bands :
    ¬StatedTangle.IsStateExchange halfPlaneOrientation (-1 : ℤˣ) 1 (exchangeArc (-1) 1)
      (returnTangle 1 (-1)) (exchangeLoop ℤˣ) ∧
      ∀ (R : Type) [CommRing R] (r : Rˣ),
        StatedSkein.mk halfPlaneOrientation R r (exchangeArc (-1) 1) =
          ((r ^ 4 : Rˣ) : R) • StatedSkein.mk halfPlaneOrientation R r (exchangeArc 1 (-1)) +
            ((r⁻¹ : Rˣ) : R) • StatedSkein.mk halfPlaneOrientation R r (exchangeLoop ℤˣ) := by
  refine ⟨?_, fun R _ r => mk_exchangeArc R r⟩
  rintro ⟨ψ, f, -, -, -, -, -, h, -⟩
  exact exchangeArc_bands_ne_returnTangle_bands _ _ _ _ h.symm

end Skein.StatedSanity
