/-
Tests for the grading of the stated skein module along a boundary edge and for the leading term
of an element along a boundary edge.
-/
import Canon.Skein.LeadingTerm
import Canon.Lemmas.LinearAlgebra.LeadingPart
import Canon.Lemmas.Skein.EdgeStateSum
import Canon.Lemmas.Skein.PuncturedStateSum

/-!
# Tests for the leading term along a boundary edge

* The degree: for every parametrisation of a stated tangle by bands, the number of its ends on
  a boundary edge with a given state is the number of the ends of the parametrisation there
  with this state, and the degree is the sum of the states of the ends on the edge; the empty
  tangle has degree `0`, the degree of a stack is the sum of the degrees, isotopic tangles have
  the same degree.
* The grading: the class of a stated tangle lies in the part of its degree; the parts span the
  stated skein module and their sum is direct; the product of the parts of degrees `k` and `k'`
  lies in the part of degree `k + k'`, and the unit has degree `0`; a non-zero class of a stated
  tangle lies in the part of no other degree.
* The leading term: every non-zero element has exactly one leading term and zero has none; the
  leading term of a non-zero element is not zero, is homogeneous, and differs from the element
  by terms of smaller degree; it is the value at the element of the projection to the part of
  the largest degree at which the element has a non-zero part; the leading term of a
  homogeneous element is the element; the leading term is the same for the element and for its
  leading term.
* Expansions: for an expression of `x` as a combination of classes of stated tangles, the sum
  of the terms of the largest degree is the leading term of `x` when it is not zero; it is not
  zero when the classes are linearly independent and the coefficients are not zero, as for the
  expansion of `x` in a basis of classes of stated diagrams.
* Scalars and products: the leading term of `c • x` is `c • lt(x)` and the leading term of
  `x * y` is `lt(x) * lt(y)`, when these are not zero.
* The half-plane without the origin has two boundary edges, the half-lines `x₁ > 0` and
  `x₁ < 0`.  The arc around the origin with the states `μ`, `ν` has degree `ν` along the first
  and `μ` along the second.  Over the field with nine elements: the leading term of the sum of
  the arcs with the states `+ +` and `- -` is the arc with the states `+ +`, along both edges;
  the leading term of the sum of the arcs with the states `+ -` and `- +` is the second arc
  along the edge `x₁ > 0` and the first arc along the edge `x₁ < 0`; the sum of the arcs with
  the states `+ +` and `- +` is its own leading term along the edge `x₁ > 0`, and its leading
  term along the edge `x₁ < 0` is the first arc.
-/

namespace Skein.LeadingTermSanity

open scoped Manifold ContDiff Topology

open Set StatedSkein PuncturedHalfPlane

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-! ### The degree along a boundary edge -/

section Degree

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

omit [FiniteDimensional ℝ E] in
/-- **The ends on a boundary edge are counted on any parametrisation.**  For every
parametrisation of the stated tangle `T` by bands, with the label `σ j false` on the end
`t = 0` and the label `σ j true` on the end `t = 1` of the `j`-th band, the number of the ends
of `T` on the boundary edge `b` with the state `l` is the number of the ends of the bands with
the label `l` that lie over points of `b`. -/
theorem numEndsOn_eq_card (T : StatedSurfaceTangle I S) (h : IsTangleParam I (I.boundary S) c a)
    {σ : Fin m → Bool → ℤˣ} (he : T.1.2 = bandEnds a σ)
    (b : ConnectedComponents (I.boundary S)) (l : ℤˣ) :
    T.numEndsOn b l = Nat.card {e : Fin m × Bool // σ e.1 e.2 = l ∧
      (a e.1 (bif e.2 then 1 else 0, 0)).1 ∈
        Subtype.val '' (ConnectedComponents.mk ⁻¹' {b})} :=
  T.card_connectedComponents_ends h he l _

omit [FiniteDimensional ℝ E] in
/-- The degree of a stated tangle along a boundary edge is its state sum over the points of the
edge. -/
theorem edgeDegree_eq_stateSum (T : StatedSurfaceTangle I S)
    (b : ConnectedComponents (I.boundary S)) :
    T.edgeDegree b = T.stateSum (Subtype.val '' (ConnectedComponents.mk ⁻¹' {b})) :=
  StatedTangle.card_sub_card_eq_stateSum T _

open Classical in
omit [FiniteDimensional ℝ E] in
/-- **The degree is the sum of the states of the ends on the edge.**  For every parametrisation
of the stated tangle `T` by bands, with the state `σ j false` on the end `t = 0` and the state
`σ j true` on the end `t = 1` of the `j`-th band, the degree of `T` along the boundary edge `b`
is the sum of the states, as integers `1` and `-1`, of the ends that lie over points of `b`. -/
theorem edgeDegree_eq_sum (T : StatedSurfaceTangle I S) (h : IsTangleParam I (I.boundary S) c a)
    {σ : Fin m → Bool → ℤˣ} (he : T.1.2 = bandEnds a σ)
    (b : ConnectedComponents (I.boundary S)) :
    T.edgeDegree b = ∑ j : Fin m,
      ((if (a j (0, 0)).1 ∈ Subtype.val '' (ConnectedComponents.mk ⁻¹' {b}) then
          ((σ j false : ℤˣ) : ℤ) else 0) +
        (if (a j (1, 0)).1 ∈ Subtype.val '' (ConnectedComponents.mk ⁻¹' {b}) then
          ((σ j true : ℤˣ) : ℤ) else 0)) := by
  rw [edgeDegree_eq_stateSum, T.stateSum_eq h he]
  unfold paramStateSum
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, add_comm]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The empty tangle has the degree `0` along every boundary edge. -/
theorem edgeDegree_empty (b : ConnectedComponents (I.boundary S)) :
    (StatedTangle.empty I (I.boundary S) ℤˣ).edgeDegree b = 0 := by
  rw [edgeDegree_eq_stateSum, StatedTangle.stateSum_empty]

omit [FiniteDimensional ℝ E] in
/-- **The degree is additive.**  The degree of a stack of two stated tangles along a boundary
edge is the sum of their degrees. -/
theorem edgeDegree_stack (T₁ T₂ : StatedSurfaceTangle I S)
    (b : ConnectedComponents (I.boundary S)) :
    (T₁.stack T₂).edgeDegree b = T₁.edgeDegree b + T₂.edgeDegree b := by
  rw [edgeDegree_eq_stateSum, edgeDegree_eq_stateSum, edgeDegree_eq_stateSum,
    StatedTangle.stateSum_stack]

omit [FiniteDimensional ℝ E] in
/-- **The degree is an isotopy invariant.**  Two isotopic stated tangles have the same degree
along every boundary edge. -/
theorem edgeDegree_eq_of_isotopicB {T T' : StatedSurfaceTangle I S} (h : T.IsotopicB T')
    (b : ConnectedComponents (I.boundary S)) : T.edgeDegree b = T'.edgeDegree b := by
  rw [edgeDegree_eq_stateSum, edgeDegree_eq_stateSum,
    h.stateSum_eq (connectedComponentIn_subset_image_val b)]

end Degree

/-! ### The grading -/

section Grading

variable (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)
  (b : ConnectedComponents (I.boundary S))

/-- The part of degree `m` along a boundary edge is spanned by the classes of the stated tangles
whose state sum over the points of the edge is `m`. -/
theorem edgeGradedPiece_eq_stateSumPiece (m : ℤ) :
    edgeGradedPiece o R r b m =
      stateSumPiece o R r (Subtype.val '' (ConnectedComponents.mk ⁻¹' {b})) m := by
  simp only [edgeGradedPiece, stateSumPiece, edgeDegree_eq_stateSum]

omit [T2Space S] in
/-- The class of a stated tangle lies in the part of its degree. -/
theorem mk_mem_edgeGradedPiece (T : StatedSurfaceTangle I S) :
    mk o R r T ∈ edgeGradedPiece o R r b (T.edgeDegree b) :=
  Submodule.subset_span ⟨T, rfl, rfl⟩

/-- The projection to the part of degree `k` along a boundary edge fixes this part. -/
theorem stateSumProj_of_mem_edgeGradedPiece (k : ℤ) :
    ∀ y ∈ edgeGradedPiece o R r b k,
      stateSumProj o R r _ (connectedComponentIn_subset_image_val b) k y = y := fun y hy =>
  stateSumProj_of_mem o R r _ _ k y (edgeGradedPiece_eq_stateSumPiece o R r b k ▸ hy)

/-- The projection to the part of degree `k` along a boundary edge kills the parts of the other
degrees. -/
theorem stateSumProj_of_mem_edgeGradedPiece_of_ne (k m : ℤ) (hmk : m ≠ k) :
    ∀ y ∈ edgeGradedPiece o R r b m,
      stateSumProj o R r _ (connectedComponentIn_subset_image_val b) k y = 0 := fun y hy =>
  stateSumProj_of_mem_of_ne o R r _ _ k m hmk y (edgeGradedPiece_eq_stateSumPiece o R r b m ▸ hy)

/-- Every element of the stated skein module is a sum of elements of the parts of the grading
along a boundary edge. -/
theorem mem_iSup_edgeGradedPiece (x : StatedSkein o R r) :
    x ∈ ⨆ m, edgeGradedPiece o R r b m := by
  have h := mem_iSup_stateSumPiece o R r (Subtype.val '' (ConnectedComponents.mk ⁻¹' {b})) x
  simp only [← edgeGradedPiece_eq_stateSumPiece] at h
  exact h

/-- **The parts of the grading along a boundary edge span the stated skein module.** -/
theorem iSup_edgeGradedPiece : ⨆ m, edgeGradedPiece o R r b m = ⊤ :=
  eq_top_iff.2 fun x _ => mem_iSup_edgeGradedPiece o R r b x

/-- **The sum of the parts of the grading along a boundary edge is direct.** -/
theorem iSupIndep_edgeGradedPiece : iSupIndep (edgeGradedPiece o R r b) :=
  Submodule.iSupIndep_of_proj _
    (stateSumProj o R r _ (connectedComponentIn_subset_image_val b))
    (stateSumProj_of_mem_edgeGradedPiece o R r b)
    (stateSumProj_of_mem_edgeGradedPiece_of_ne o R r b)

/-- **The stated skein module is graded along a boundary edge**: it is the direct sum of the
parts `G_{b,m}` spanned by the classes of the stated tangles of degree `m` along the edge. -/
theorem isInternal_edgeGradedPiece : DirectSum.IsInternal (edgeGradedPiece o R r b) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_edgeGradedPiece o R r b)
    (iSup_edgeGradedPiece o R r b)

/-- **The grading along a boundary edge is a grading of the algebra**: the product of an
element of degree `k` and an element of degree `k'` has degree `k + k'`. -/
theorem mul_mem_edgeGradedPiece (k k' : ℤ) :
    ∀ u ∈ edgeGradedPiece o R r b k, ∀ v ∈ edgeGradedPiece o R r b k',
      u * v ∈ edgeGradedPiece o R r b (k + k') := by
  intro u hu v hv
  rw [edgeGradedPiece_eq_stateSumPiece] at hu hv ⊢
  exact mul_mem_stateSumPiece o R r _ k k' u hu v hv

/-- The unit of the stated skein algebra has the degree `0` along every boundary edge. -/
theorem one_mem_edgeGradedPiece : (1 : StatedSkein o R r) ∈ edgeGradedPiece o R r b 0 := by
  have h := mk_mem_edgeGradedPiece o R r b (StatedTangle.empty I (I.boundary S) ℤˣ)
  rw [edgeDegree_empty] at h
  exact h

/-- An element that lies in the parts of two different degrees along a boundary edge is zero. -/
theorem eq_zero_of_mem_edgeGradedPiece {k m : ℤ} (hkm : m ≠ k) {x : StatedSkein o R r}
    (hk : x ∈ edgeGradedPiece o R r b k) (hm : x ∈ edgeGradedPiece o R r b m) : x = 0 :=
  (stateSumProj_of_mem_edgeGradedPiece o R r b k x hk).symm.trans
    (stateSumProj_of_mem_edgeGradedPiece_of_ne o R r b k m hkm x hm)

/-- A non-zero class of a stated tangle lies in the part of no other degree than the degree of
the tangle. -/
theorem mk_notMem_edgeGradedPiece {T : StatedSurfaceTangle I S} (hT : mk o R r T ≠ 0) {m : ℤ}
    (hm : m ≠ T.edgeDegree b) : mk o R r T ∉ edgeGradedPiece o R r b m := fun h =>
  hT (eq_zero_of_mem_edgeGradedPiece o R r b hm (mk_mem_edgeGradedPiece o R r b T) h)

end Grading

/-! ### The leading term -/

section LeadingTerm

variable (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)
  (b : ConnectedComponents (I.boundary S))

/-- **An element has at most one leading term along a boundary edge.** -/
theorem isLeadingTerm_unique {x y y' : StatedSkein o R r} (h : IsLeadingTerm o R r b x y)
    (h' : IsLeadingTerm o R r b x y') : y = y' :=
  Submodule.IsLeadingPart.unique (edgeGradedPiece o R r b)
    (stateSumProj o R r _ (connectedComponentIn_subset_image_val b))
    (stateSumProj_of_mem_edgeGradedPiece o R r b)
    (stateSumProj_of_mem_edgeGradedPiece_of_ne o R r b) h h'

/-- **Every non-zero element of the stated skein module has exactly one leading term along a
boundary edge.** -/
theorem existsUnique_isLeadingTerm {x : StatedSkein o R r} (hx : x ≠ 0) :
    ∃! y, IsLeadingTerm o R r b x y :=
  Submodule.existsUnique_isLeadingPart (edgeGradedPiece o R r b)
    (stateSumProj o R r _ (connectedComponentIn_subset_image_val b))
    (stateSumProj_of_mem_edgeGradedPiece o R r b)
    (stateSumProj_of_mem_edgeGradedPiece_of_ne o R r b) (mem_iSup_edgeGradedPiece o R r b) hx

/-- Zero has no leading term. -/
theorem not_isLeadingTerm_zero (y : StatedSkein o R r) : ¬ IsLeadingTerm o R r b 0 y :=
  Submodule.not_isLeadingPart_zero (edgeGradedPiece o R r b)
    (stateSumProj o R r _ (connectedComponentIn_subset_image_val b))
    (stateSumProj_of_mem_edgeGradedPiece o R r b)
    (stateSumProj_of_mem_edgeGradedPiece_of_ne o R r b) y

omit [T2Space S] in
/-- Zero is not a leading term. -/
theorem not_isLeadingTerm_zero_right (x : StatedSkein o R r) : ¬ IsLeadingTerm o R r b x 0 :=
  fun h => h.1 rfl

/-- **The leading term is the element with the defining property.**  If `y` is not zero, lies
in the part of some degree `k` and `x - y` is a sum of elements of the parts of degrees smaller
than `k`, then `y` is the leading term of `x`. -/
theorem leadingTerm_eq_of_isLeadingTerm {x y : StatedSkein o R r}
    (h : IsLeadingTerm o R r b x y) : leadingTerm o R r b x = y := by
  have hu : ∃! y', IsLeadingTerm o R r b x y' :=
    ⟨y, h, fun y' hy' => isLeadingTerm_unique o R r b hy' h⟩
  rw [leadingTerm, dif_pos hu]
  exact isLeadingTerm_unique o R r b hu.choose_spec.1 h

/-- **The leading term of a non-zero element has the defining property**: it is not zero, it
lies in the part of some degree `k`, and it differs from the element by a sum of elements of
the parts of degrees smaller than `k`. -/
theorem isLeadingTerm_leadingTerm {x : StatedSkein o R r} (hx : x ≠ 0) :
    IsLeadingTerm o R r b x (leadingTerm o R r b x) := by
  obtain ⟨y, hy, -⟩ := existsUnique_isLeadingTerm o R r b hx
  rw [leadingTerm_eq_of_isLeadingTerm o R r b hy]
  exact hy

/-- For a non-zero element, an element is its leading term exactly when it has the defining
property. -/
theorem leadingTerm_eq_iff {x : StatedSkein o R r} (hx : x ≠ 0) (y : StatedSkein o R r) :
    leadingTerm o R r b x = y ↔ IsLeadingTerm o R r b x y :=
  ⟨fun h => h ▸ isLeadingTerm_leadingTerm o R r b hx, leadingTerm_eq_of_isLeadingTerm o R r b⟩

/-- **The leading term of zero is zero.** -/
theorem leadingTerm_zero : leadingTerm o R r b (0 : StatedSkein o R r) = 0 := by
  rw [leadingTerm, dif_neg]
  rintro ⟨y, hy, -⟩
  exact not_isLeadingTerm_zero o R r b y hy

/-- **The leading term of a non-zero element is not zero.** -/
theorem leadingTerm_ne_zero {x : StatedSkein o R r} (hx : x ≠ 0) :
    leadingTerm o R r b x ≠ 0 :=
  (isLeadingTerm_leadingTerm o R r b hx).1

/-- The leading term of an element is zero exactly when the element is zero. -/
theorem leadingTerm_eq_zero_iff (x : StatedSkein o R r) : leadingTerm o R r b x = 0 ↔ x = 0 :=
  ⟨fun h => by_contra fun hx => leadingTerm_ne_zero o R r b hx h,
    fun h => h ▸ leadingTerm_zero o R r b⟩

/-- **The leading term is homogeneous and the rest has smaller degree.**  For a non-zero `x`
there is a degree `k` such that the leading term of `x` lies in the part of degree `k` and
`x` minus its leading term is a sum of elements of the parts of degrees smaller than `k`. -/
theorem exists_leadingTerm_mem {x : StatedSkein o R r} (hx : x ≠ 0) :
    ∃ k : ℤ, leadingTerm o R r b x ∈ edgeGradedPiece o R r b k ∧
      x - leadingTerm o R r b x ∈ ⨆ m : {m : ℤ // m < k}, edgeGradedPiece o R r b m :=
  (isLeadingTerm_leadingTerm o R r b hx).2

/-- **The leading term is the part of the largest degree.**  For a non-zero `x` there is a
degree `k` such that the leading term of `x` along the boundary edge `b` is the value at `x` of
the projection to the part of degree `k`, the linear map that fixes the part of degree `k` and
kills the parts of the other degrees, and the projections to the parts of larger degrees vanish
at `x`. -/
theorem exists_leadingTerm_eq_proj {x : StatedSkein o R r} (hx : x ≠ 0) :
    ∃ k : ℤ, stateSumProj o R r _ (connectedComponentIn_subset_image_val b) k x =
        leadingTerm o R r b x ∧
      ∀ j : ℤ, k < j → stateSumProj o R r _ (connectedComponentIn_subset_image_val b) j x = 0 :=
  ((Submodule.isLeadingPart_iff_proj (edgeGradedPiece o R r b)
    (stateSumProj o R r _ (connectedComponentIn_subset_image_val b))
    (stateSumProj_of_mem_edgeGradedPiece o R r b)
    (stateSumProj_of_mem_edgeGradedPiece_of_ne o R r b) (mem_iSup_edgeGradedPiece o R r b)).1
    (isLeadingTerm_leadingTerm o R r b hx)).2

/-- **The leading term of a homogeneous element is the element.** -/
theorem leadingTerm_of_mem_edgeGradedPiece {k : ℤ} {y : StatedSkein o R r}
    (hy : y ∈ edgeGradedPiece o R r b k) : leadingTerm o R r b y = y := by
  by_cases h0 : y = 0
  · rw [h0, leadingTerm_zero]
  · exact leadingTerm_eq_of_isLeadingTerm o R r b (Submodule.isLeadingPart_self _ hy h0)

/-- The leading term of the class of a stated tangle is this class. -/
theorem leadingTerm_mk (T : StatedSurfaceTangle I S) :
    leadingTerm o R r b (mk o R r T) = mk o R r T :=
  leadingTerm_of_mem_edgeGradedPiece o R r b (mk_mem_edgeGradedPiece o R r b T)

/-- The leading term of the unit is the unit. -/
theorem leadingTerm_one : leadingTerm o R r b (1 : StatedSkein o R r) = 1 :=
  leadingTerm_of_mem_edgeGradedPiece o R r b (one_mem_edgeGradedPiece o R r b)

/-- **Terms of smaller degree do not change the leading term.**  The leading term of the sum
of a non-zero element `y` of degree `k` and a sum `z` of elements of degrees smaller than `k`
is `y`. -/
theorem leadingTerm_add {k : ℤ} {y z : StatedSkein o R r}
    (hy : y ∈ edgeGradedPiece o R r b k) (h0 : y ≠ 0)
    (hz : z ∈ ⨆ m : {m : ℤ // m < k}, edgeGradedPiece o R r b m) :
    leadingTerm o R r b (y + z) = y :=
  leadingTerm_eq_of_isLeadingTerm o R r b (Submodule.isLeadingPart_add _ hy h0 hz)

/-- **The leading term of a leading term.**  The leading term of `x` is its own leading
term. -/
theorem leadingTerm_leadingTerm (x : StatedSkein o R r) :
    leadingTerm o R r b (leadingTerm o R r b x) = leadingTerm o R r b x := by
  by_cases hx : x = 0
  · rw [hx, leadingTerm_zero, leadingTerm_zero]
  · obtain ⟨k, hk, -⟩ := exists_leadingTerm_mem o R r b hx
    exact leadingTerm_of_mem_edgeGradedPiece o R r b hk

/-- **The leading term of an expansion.**  Let `x = ∑ c_j D_j` be a combination of classes
`D_j` of stated tangles whose degrees along the boundary edge `b` are at most `k`.  If the sum
of the terms `c_j D_j` with `D_j` of degree `k` is not zero, it is the leading term of `x`
along `b`. -/
theorem leadingTerm_sum {α : Type*} (s : Finset α) (c : α → R) (D : α → StatedSurfaceTangle I S)
    (k : ℤ) (hk : ∀ j ∈ s, (D j).edgeDegree b ≤ k)
    (hne : ∑ j ∈ s with (D j).edgeDegree b = k, c j • mk o R r (D j) ≠ 0) :
    leadingTerm o R r b (∑ j ∈ s, c j • mk o R r (D j)) =
      ∑ j ∈ s with (D j).edgeDegree b = k, c j • mk o R r (D j) :=
  leadingTerm_eq_of_isLeadingTerm o R r b
    (Submodule.isLeadingPart_sum _ s (fun j => c j • mk o R r (D j))
      (fun j => (D j).edgeDegree b) k
      (fun j _ => Submodule.smul_mem _ _ (mk_mem_edgeGradedPiece o R r b (D j))) hk hne)

/-- **The leading term of an expansion in linearly independent classes**, such as distinct
elements of a basis of the stated skein module made of classes of stated diagrams.  Let
`x = ∑ c_j D_j` be a combination, with non-zero coefficients, of linearly independent classes
`D_j` of stated tangles, and let `k` be the largest of the degrees of the `D_j` along the
boundary edge `b`.  Then the leading term of `x` along `b` is the sum of the terms `c_j D_j`
with `D_j` of degree `k`. -/
theorem leadingTerm_sum_of_linearIndependent {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (c : α → R) (D : α → StatedSurfaceTangle I S)
    (hli : LinearIndependent R fun j : s => mk o R r (D j)) (hc : ∀ j ∈ s, c j ≠ 0) :
    leadingTerm o R r b (∑ j ∈ s, c j • mk o R r (D j)) =
      ∑ j ∈ s with (D j).edgeDegree b = s.sup' hs fun j => (D j).edgeDegree b,
        c j • mk o R r (D j) := by
  classical
  refine leadingTerm_sum o R r b s c D _ (fun j hj =>
    Finset.le_sup' (fun j => (D j).edgeDegree b) hj) fun h0 => ?_
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_mem_eq_sup' hs fun j => (D j).edgeDegree b
  have h1 : ∑ j ∈ s.attach, (if (D j).edgeDegree b = s.sup' hs fun j => (D j).edgeDegree b
      then c j else 0) • mk o R r (D j) = 0 := by
    rw [Finset.sum_attach s fun j => (if (D j).edgeDegree b =
      s.sup' hs fun j => (D j).edgeDegree b then c j else 0) • mk o R r (D j), ← h0,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rfl
    · rw [zero_smul]
  have h2 := linearIndependent_iff'.1 hli s.attach _ h1 ⟨j₀, hj₀⟩ (Finset.mem_attach _ _)
  rw [if_pos hmax.symm] at h2
  exact hc j₀ hj₀ h2

/-- **Scalars.**  The leading term of `c • x` is `c` times the leading term of `x`, when this
is not zero. -/
theorem leadingTerm_smul (c : R) {x : StatedSkein o R r}
    (hc : c • leadingTerm o R r b x ≠ 0) :
    leadingTerm o R r b (c • x) = c • leadingTerm o R r b x := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [leadingTerm_zero, smul_zero] at hc
    exact hc rfl
  exact leadingTerm_eq_of_isLeadingTerm o R r b
    (Submodule.IsLeadingPart.smul _ (isLeadingTerm_leadingTerm o R r b hx) c hc)

/-- **The leading term is multiplicative.**  The leading term of a product `x * y` in the
stated skein algebra is the product of the leading terms of `x` and of `y`, when this product
is not zero. -/
theorem leadingTerm_mul {x y : StatedSkein o R r}
    (h : leadingTerm o R r b x * leadingTerm o R r b y ≠ 0) :
    leadingTerm o R r b (x * y) = leadingTerm o R r b x * leadingTerm o R r b y := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [leadingTerm_zero, zero_mul] at h
    exact h rfl
  have hy : y ≠ 0 := by
    rintro rfl
    rw [leadingTerm_zero, mul_zero] at h
    exact h rfl
  exact leadingTerm_eq_of_isLeadingTerm o R r b
    (Submodule.IsLeadingPart.mul _ (mul_mem_edgeGradedPiece o R r b)
      (isLeadingTerm_leadingTerm o R r b hx) (isLeadingTerm_leadingTerm o R r b hy) h)

end LeadingTerm

/-! ### The half-plane without the origin -/

section Punctured

/-- The half-plane is a Hausdorff space. -/
local instance : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- **The degrees of the arcs around the origin.**  In the half-plane without the origin, the
arc around the origin with the state `μ` at its end on the half-line `x₁ < 0` and the state `ν`
at its end on the half-line `x₁ > 0` has the degree `ν` along the boundary edge `x₁ > 0` and
the degree `μ` along the boundary edge `x₁ < 0`; the edge is given by one of its points `p`. -/
theorem edgeDegree_cornerTangle (μ ν : ℤˣ) (p : ↥((𝓡∂ 2).boundary puncturedHalfPlane)) :
    (cornerTangle μ ν).edgeDegree (ConnectedComponents.mk p) =
      if 0 < ((p : puncturedHalfPlane) : EuclideanHalfSpace 2).val 1 then ((ν : ℤˣ) : ℤ)
      else ((μ : ℤˣ) : ℤ) := by
  rw [edgeDegree_eq_stateSum, stateSum_cornerTangle_edge]

/-- **The ends of the arcs around the origin.**  The arc around the origin with the states
`μ`, `ν` has exactly one end on each boundary edge of the half-plane without the origin: the
number of its ends with the state `l` on the edge `x₁ > 0` is `1` if `ν = l` and `0` otherwise,
and on the edge `x₁ < 0` it is `1` if `μ = l` and `0` otherwise. -/
theorem numEndsOn_cornerTangle (μ ν l : ℤˣ) (p : ↥((𝓡∂ 2).boundary puncturedHalfPlane)) :
    (cornerTangle μ ν).numEndsOn (ConnectedComponents.mk p) l =
      if (if 0 < ((p : puncturedHalfPlane) : EuclideanHalfSpace 2).val 1 then ν else μ) = l
      then 1 else 0 := by
  rw [numEndsOn_eq_card (cornerTangle μ ν) isTangleParam_cornerArc
    (σ := fun _ b => bif b then ν else μ) rfl]
  have hmem : ∀ e : Fin 1 × Bool,
      (verticalBand curve (fun t => t) (1 / 4) (bif e.2 then 1 else 0, 0)).1 ∈
          Subtype.val '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk p}) ↔
        (e.2 = true ↔ 0 < ((p : puncturedHalfPlane) : EuclideanHalfSpace 2).val 1) := by
    rintro ⟨j, _ | _⟩
    · change curve 0 ∈ _ ↔ _
      rw [curve_zero_mem_edge_iff]
      simp
    · change curve 1 ∈ _ ↔ _
      rw [curve_one_mem_edge_iff]
      simp
  by_cases hp : 0 < ((p : puncturedHalfPlane) : EuclideanHalfSpace 2).val 1
  · rw [if_pos hp]
    by_cases hl : ν = l
    · rw [if_pos hl, Nat.card_eq_one_iff_unique]
      refine ⟨⟨?_⟩, ⟨⟨(0, true), hl, (hmem (0, true)).2 ⟨fun _ => hp, fun _ => rfl⟩⟩⟩⟩
      rintro ⟨e, -, he⟩ ⟨e', -, he'⟩
      exact Subtype.ext (Prod.ext (Subsingleton.elim _ _)
        ((((hmem e).1 he).2 hp).trans (((hmem e').1 he').2 hp).symm))
    · rw [if_neg hl, Nat.card_eq_zero]
      refine Or.inl ⟨?_⟩
      rintro ⟨e, he1, he2⟩
      rw [((hmem e).1 he2).2 hp] at he1
      exact hl he1
  · rw [if_neg hp]
    have hfalse : ∀ e : Fin 1 × Bool,
        (verticalBand curve (fun t => t) (1 / 4) (bif e.2 then 1 else 0, 0)).1 ∈
          Subtype.val '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk p}) →
        e.2 = false := fun e he => by
      cases h : e.2
      · rfl
      · exact absurd (((hmem e).1 he).1 h) hp
    by_cases hl : μ = l
    · rw [if_pos hl, Nat.card_eq_one_iff_unique]
      refine ⟨⟨?_⟩, ⟨⟨(0, false), hl, (hmem (0, false)).2
        ⟨fun h => absurd h (by decide), fun h => absurd h hp⟩⟩⟩⟩
      rintro ⟨e, -, he⟩ ⟨e', -, he'⟩
      exact Subtype.ext (Prod.ext (Subsingleton.elim _ _)
        ((hfalse e he).trans (hfalse e' he').symm))
    · rw [if_neg hl, Nat.card_eq_zero]
      refine Or.inl ⟨?_⟩
      rintro ⟨e, he1, he2⟩
      rw [hfalse e he2] at he1
      exact hl he1

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The class of the arc around the origin with the states `μ`, `ν` lies in the part of degree
`ν` along the boundary edge `x₁ > 0` and in the part of degree `μ` along the boundary edge
`x₁ < 0`. -/
theorem mk_cornerTangle_mem_edgeGradedPiece (μ ν : ℤˣ)
    (p : ↥((𝓡∂ 2).boundary puncturedHalfPlane)) :
    mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r (cornerTangle μ ν) ∈
      edgeGradedPiece (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
        (ConnectedComponents.mk p)
        (if 0 < ((p : puncturedHalfPlane) : EuclideanHalfSpace 2).val 1 then ((ν : ℤˣ) : ℤ)
          else ((μ : ℤˣ) : ℤ)) := by
  have h := mk_mem_edgeGradedPiece (halfPlaneOrientation.restrictOpens puncturedHalfPlane) R r
    (ConnectedComponents.mk p) (cornerTangle μ ν)
  rw [edgeDegree_cornerTangle] at h
  exact h

/-- **The grading separates the arcs.**  Over the field with nine elements `𝔽₃[i]`, for its
unit `i`, the class of the arc around the origin with the states `+ +` lies in the part of
degree `1` along each boundary edge of the half-plane without the origin and not in the part of
degree `-1`. -/
theorem mk_cornerTangle_one_mem_and_notMem
    (p : ↥((𝓡∂ 2).boundary puncturedHalfPlane)) :
    mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i (cornerTangle 1 1) ∈
        edgeGradedPiece (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
          (ConnectedComponents.mk p) 1 ∧
      mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i (cornerTangle 1 1) ∉
        edgeGradedPiece (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
          (ConnectedComponents.mk p) (-1) := by
  have h := mk_cornerTangle_mem_edgeGradedPiece F9 F9.i 1 1 p
  rw [ite_self, Units.val_one] at h
  refine ⟨h, mk_notMem_edgeGradedPiece _ F9 F9.i _
    (mk_cornerTangle_ne_zero F9.three_eq_zero F9.i_sq 1 1) ?_⟩
  rw [edgeDegree_cornerTangle, ite_self, Units.val_one]
  norm_num

/-- **The leading term of the sum of the arcs with the states `+ +` and `- -`.**  Over the
field with nine elements `𝔽₃[i]`, for its unit `i`, along each of the two boundary edges
of the half-plane without the origin the leading term of the sum of the classes of the arcs
around the origin with the states `+ +` and `- -` is the class of the arc with the states
`+ +`: it is neither the sum nor the class of the other arc. -/
theorem leadingTerm_cornerTangle_same
    (p : ↥((𝓡∂ 2).boundary puncturedHalfPlane)) :
    leadingTerm (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
        (ConnectedComponents.mk p)
        (mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i (cornerTangle 1 1) +
          mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
            (cornerTangle (-1) (-1))) =
      mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i (cornerTangle 1 1) ∧
    mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i (cornerTangle 1 1) ≠
      mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i (cornerTangle 1 1) +
        mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
          (cornerTangle (-1) (-1)) ∧
    mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i (cornerTangle 1 1) ≠
      mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
        (cornerTangle (-1) (-1)) := by
  have h1 := mk_cornerTangle_mem_edgeGradedPiece F9 F9.i 1 1 p
  have h2 := mk_cornerTangle_mem_edgeGradedPiece F9 F9.i (-1) (-1) p
  rw [ite_self, Units.val_one] at h1
  rw [ite_self, Units.val_neg, Units.val_one] at h2
  have hne := mk_cornerTangle_ne_zero F9.three_eq_zero F9.i_sq 1 1
  have hne' := mk_cornerTangle_ne_zero F9.three_eq_zero F9.i_sq (-1) (-1)
  refine ⟨leadingTerm_add _ F9 F9.i _ h1 hne
    (Submodule.mem_iSup_of_mem (⟨-1, by norm_num⟩ : {m : ℤ // m < 1}) h2), fun h => ?_,
    fun h => ?_⟩
  · exact hne' (left_eq_add.1 h)
  · rw [← h] at h2
    exact hne (eq_zero_of_mem_edgeGradedPiece _ F9 F9.i _ (by norm_num) h1 h2)

/-- **The leading term depends on the boundary edge.**  Over the field with nine elements
`𝔽₃[i]`, for its unit `i`, the leading term of the sum of the classes of the arcs around the
origin with the states `+ -` and `- +` is the class of the arc with the states `- +` along the
boundary edge `x₁ > 0` of the half-plane without the origin, and the class of the arc with the
states `+ -` along the boundary edge `x₁ < 0`; these two classes are different. -/
theorem leadingTerm_cornerTangle_mixed
    (p : ↥((𝓡∂ 2).boundary puncturedHalfPlane)) :
    leadingTerm (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
        (ConnectedComponents.mk p)
        (mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
            (cornerTangle 1 (-1)) +
          mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
            (cornerTangle (-1) 1)) =
      (if 0 < ((p : puncturedHalfPlane) : EuclideanHalfSpace 2).val 1 then
        mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i (cornerTangle (-1) 1)
      else
        mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
          (cornerTangle 1 (-1))) ∧
    mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i (cornerTangle (-1) 1) ≠
      mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i (cornerTangle 1 (-1)) := by
  have h1 := mk_cornerTangle_mem_edgeGradedPiece F9 F9.i 1 (-1) p
  have h2 := mk_cornerTangle_mem_edgeGradedPiece F9 F9.i (-1) 1 p
  have hne := mk_cornerTangle_ne_zero F9.three_eq_zero F9.i_sq 1 (-1)
  have hne' := mk_cornerTangle_ne_zero F9.three_eq_zero F9.i_sq (-1) 1
  by_cases hp : 0 < ((p : puncturedHalfPlane) : EuclideanHalfSpace 2).val 1
  · rw [if_pos hp, Units.val_neg, Units.val_one] at h1
    rw [if_pos hp, Units.val_one] at h2
    refine ⟨?_, fun h => ?_⟩
    · rw [if_pos hp]
      have hc := leadingTerm_add _ F9 F9.i _ h2 hne'
        (Submodule.mem_iSup_of_mem (⟨-1, by norm_num⟩ : {m : ℤ // m < 1}) h1)
      have hs : mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
            (cornerTangle 1 (-1)) +
          mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
            (cornerTangle (-1) 1) =
          mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
            (cornerTangle (-1) 1) +
          mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
            (cornerTangle 1 (-1)) := add_comm _ _
      exact hs ▸ hc
    · rw [h] at h2
      exact hne (eq_zero_of_mem_edgeGradedPiece _ F9 F9.i _ (by norm_num) h2 h1)
  · rw [if_neg hp, Units.val_one] at h1
    rw [if_neg hp, Units.val_neg, Units.val_one] at h2
    refine ⟨?_, fun h => ?_⟩
    · rw [if_neg hp]
      exact leadingTerm_add _ F9 F9.i _ h1 hne
        (Submodule.mem_iSup_of_mem (⟨-1, by norm_num⟩ : {m : ℤ // m < 1}) h2)
    · rw [h] at h2
      exact hne (eq_zero_of_mem_edgeGradedPiece _ F9 F9.i _ (by norm_num) h1 h2)

/-- **Terms of the same degree stay together.**  Over the field with nine elements `𝔽₃[i]`, for its
unit `i`, the sum of the classes of the arcs around the origin with the states `+ +`
and `- +` is its own leading term along the boundary edge `x₁ > 0` of the half-plane without
the origin, where both arcs have the degree `1`, and it is not zero and is neither of the two
classes; along the boundary edge `x₁ < 0` its leading term is the class of the arc with the
states `+ +`. -/
theorem leadingTerm_cornerTangle_upper
    (p : ↥((𝓡∂ 2).boundary puncturedHalfPlane)) :
    leadingTerm (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
        (ConnectedComponents.mk p)
        (mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i (cornerTangle 1 1) +
          mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
            (cornerTangle (-1) 1)) =
      (if 0 < ((p : puncturedHalfPlane) : EuclideanHalfSpace 2).val 1 then
        mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i (cornerTangle 1 1) +
          mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i (cornerTangle (-1) 1)
      else
        mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i (cornerTangle 1 1)) ∧
    mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i (cornerTangle 1 1) +
      mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i (cornerTangle (-1) 1) ≠
        0 ∧
    mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i (cornerTangle 1 1) +
      mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i (cornerTangle (-1) 1) ≠
        mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i (cornerTangle 1 1) ∧
    mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i (cornerTangle 1 1) +
      mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i (cornerTangle (-1) 1) ≠
        mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
          (cornerTangle (-1) 1) := by
  have h1 := mk_cornerTangle_mem_edgeGradedPiece F9 F9.i 1 1 p
  have h2 := mk_cornerTangle_mem_edgeGradedPiece F9 F9.i (-1) 1 p
  have hne := mk_cornerTangle_ne_zero F9.three_eq_zero F9.i_sq 1 1
  have hne' := mk_cornerTangle_ne_zero F9.three_eq_zero F9.i_sq (-1) 1
  refine ⟨?_, mk_cornerTangle_add_ne_zero F9.three_eq_zero F9.i_sq, fun h => hne' (add_eq_left.1 h),
    fun h => hne (add_eq_right.1 h)⟩
  rw [ite_self, Units.val_one] at h1
  by_cases hp : 0 < ((p : puncturedHalfPlane) : EuclideanHalfSpace 2).val 1
  · rw [if_pos hp, Units.val_one] at h2
    rw [if_pos hp]
    exact leadingTerm_of_mem_edgeGradedPiece _ F9 F9.i _ (add_mem h1 h2)
  · rw [if_neg hp, Units.val_neg, Units.val_one] at h2
    rw [if_neg hp]
    exact leadingTerm_add _ F9 F9.i _ h1 hne
      (Submodule.mem_iSup_of_mem (⟨-1, by norm_num⟩ : {m : ℤ // m < 1}) h2)

/-- **An instance over the field with nine elements.**  Over the field `𝔽₃[i]`, for its unit
`i`, along the boundary edge of the half-plane without the origin through the end point
`(0, 1)` of the arc around the origin, the leading term of the sum of the classes of the arcs
with the states `+ +` and `- -` is the class of the arc with the states `+ +`, which is not
zero. -/
theorem leadingTerm_cornerTangle_F9 :
    leadingTerm (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
        (ConnectedComponents.mk ⟨curve 1, curve_mem_boundary.2⟩)
        (mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
            (cornerTangle 1 1) +
          mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i
            (cornerTangle (-1) (-1))) =
      mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i (cornerTangle 1 1) ∧
    mk (halfPlaneOrientation.restrictOpens puncturedHalfPlane) F9 F9.i (cornerTangle 1 1) ≠
      0 :=
  ⟨(leadingTerm_cornerTangle_same _).1,
    mk_cornerTangle_ne_zero F9.three_eq_zero F9.i_sq 1 1⟩

end Punctured

end Skein.LeadingTermSanity
