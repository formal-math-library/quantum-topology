/-
Tests for the double of a manifold.
-/
import Canon.Lemmas.TopManifold.Double
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Manifold.Double.Sanity
import Canon.TopManifold.Double

/-!
# Tests for `TopManifold.IsDouble`

The gluing, without orientations, is linked with `Manifold.IsGluedDouble`, the double of a
manifold with corners in Mathlib's sense, and its first properties are checked: the two copies
meet exactly in the image of the boundary, their interiors are disjoint and open in the double,
the double of a compact space is compact, and the double is unique up to a homeomorphism
matching the inclusions.  The quotient of the disjoint union of two copies by the identification
of the boundary points is a double, so every manifold with boundary has one, and the double of a
compact manifold with boundary is a closed manifold; the circle is the double of the interval.

The example is Euclidean space `ℝⁿ` as the double of the closed half-space `x₀ ≥ 0`, the second
copy being embedded by the reflection `x₀ ↦ -x₀`.  Every `R`-orientation `ν` of `ℝⁿ` is the
orientation of the double for the restriction `μ` of `ν` to the open half-space, because the
reflection reverses `ν`.  The signs are tested over rings with `-1 ≠ 1`: the two copies cannot be
exchanged, `-ν` is not the orientation of the double of `μ`, and no pair of orientations is
respected by both inclusions.  In general, exchanging the copies reverses the orientation of the
double, reversing `μ` reverses the orientation of the double, and each of `μ` and `ν` determines
the other on the interiors of the two copies; for a manifold with boundary the orientation of the
double is determined everywhere.  A space without boundary points, for instance a
closed manifold, has the disjoint union of two copies with opposite orientations as its double.
Over a ring whose only unit is `1`, such as `ℤ/2`, every manifold has exactly one orientation, so
every double of a manifold with boundary is a double with orientations; this gives a compact
example with boundary, the circle as the double of the interval.
-/

namespace TopManifold

open AlgebraicTopology DoubleModels Set Topology
open scoped Manifold

section Glued

variable {n : ℕ} [NeZero n] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {j₁ j₂ : M → N}

/-- **Link** with `Manifold.IsGluedDouble`, the double of a manifold with corners in Mathlib's
sense: for a space with an atlas of charts in the closed half-space the two notions agree. -/
theorem isGluedDouble_iff_manifold_isGluedDouble [ChartedSpace (EuclideanHalfSpace n) M] :
    IsGluedDouble n j₁ j₂ ↔ Manifold.IsGluedDouble (𝓡∂ n) j₁ j₂ := by
  unfold IsGluedDouble Manifold.IsGluedDouble
  rw [boundary_eq_modelBoundary]

/-- **Property.**  The two copies play symmetric roles. -/
theorem isGluedDouble_symm (h : IsGluedDouble n j₁ j₂) : IsGluedDouble n j₂ j₁ := by
  refine ⟨h.2.1, h.1, by rw [union_comm]; exact h.2.2.1, fun x y => ?_⟩
  rw [eq_comm, h.2.2.2 y x]
  constructor
  · rintro ⟨rfl, hy⟩
    exact ⟨rfl, hy⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨rfl, hx⟩

/-- **Property.**  The two inclusions agree on the boundary. -/
theorem isGluedDouble_eq_of_mem_boundary (h : IsGluedDouble n j₁ j₂) {x : M}
    (hx : x ∈ boundary n M) : j₁ x = j₂ x :=
  (h.2.2.2 x x).2 ⟨rfl, hx⟩

/-- **Property** (the source's statement).  Inside the double the images of the two copies meet
exactly in the image of the boundary. -/
theorem isGluedDouble_range_inter_range (h : IsGluedDouble n j₁ j₂) :
    range j₁ ∩ range j₂ = j₁ '' boundary n M := by
  ext p
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    exact ⟨x, ((h.2.2.2 x y).1 hy.symm).2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨mem_range_self x, x, (isGluedDouble_eq_of_mem_boundary h hx).symm⟩

/-- **Property.**  The images of the interiors of the two copies are disjoint. -/
theorem isGluedDouble_disjoint_image_compl_boundary (h : IsGluedDouble n j₁ j₂) :
    Disjoint (j₁ '' (boundary n M)ᶜ) (j₂ '' (boundary n M)ᶜ) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, -, hy⟩
  exact hx ((h.2.2.2 x y).1 hy.symm).2

/-- **Property** (the source's statement).  The double of a compact space is compact. -/
theorem isGluedDouble_compactSpace [CompactSpace M] (h : IsGluedDouble n j₁ j₂) :
    CompactSpace N := by
  refine ⟨?_⟩
  rw [← h.2.2.1]
  exact (isCompact_range h.1.continuous).union (isCompact_range h.2.1.continuous)

/-- **Property.**  The double is unique: two doubles of `M` are homeomorphic by a homeomorphism
which matches the inclusions of the two copies. -/
theorem isGluedDouble_exists_homeomorph (h : IsGluedDouble n j₁ j₂) {N' : Type*}
    [TopologicalSpace N'] {k₁ k₂ : M → N'} (h' : IsGluedDouble n k₁ k₂) :
    ∃ e : N ≃ₜ N', e ∘ j₁ = k₁ ∧ e ∘ j₂ = k₂ :=
  GluedCopies.exists_homeomorph h.1 h.2.1 h.2.2.1 h.2.2.2 h'.1 h'.2.1 h'.2.2.1 h'.2.2.2

/-- **Property.**  A space with a double has a closed boundary, as every manifold with boundary
does: the boundary is the set of the points of the first copy that lie in the second copy. -/
theorem isGluedDouble_isClosed_boundary (h : IsGluedDouble n j₁ j₂) :
    IsClosed (boundary n M) := by
  have heq : boundary n M = j₁ ⁻¹' range j₂ := by
    ext x
    constructor
    · exact fun hx => ⟨x, (isGluedDouble_eq_of_mem_boundary h hx).symm⟩
    · rintro ⟨y, hy⟩
      exact ((h.2.2.2 x y).1 hy.symm).2
  rw [heq]
  exact h.2.1.isClosed_range.preimage h.1.continuous

/-- **Property** (the source's construction).  For a space `M` with closed boundary, as every
manifold with boundary is, the quotient of the disjoint union `M ⊕ M` by the identification of
the two copies of each boundary point, with the two inclusions of `M`, is a double of `M`. -/
theorem isGluedDouble_quotient (hB : IsClosed (boundary n M)) :
    IsGluedDouble n (fun x : M => Quotient.mk (GluedCopies.setoid (boundary n M)) (Sum.inl x))
      (fun x : M => Quotient.mk (GluedCopies.setoid (boundary n M)) (Sum.inr x)) :=
  GluedCopies.isGlued_quotient hB

/-- **Property** (existence).  Every manifold with boundary has a double. -/
theorem exists_isGluedDouble.{u} {M : Type u} [TopologicalSpace M]
    (hM : IsTopologicalManifold n M) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (j₁ j₂ : M → N), IsGluedDouble n j₁ j₂ :=
  ⟨_, _, _, _, isGluedDouble_quotient
    (isClosed_boundary_of_forall_exists_chart hM.exists_halfSpace_chart)⟩

/-- **Property** (the source's statement).  The double of a compact manifold with boundary is a
closed manifold. -/
theorem isClosedManifold_of_isGluedDouble [CompactSpace M] (hM : IsTopologicalManifold n M)
    (h : IsGluedDouble n j₁ j₂) : IsClosedManifold n N :=
  isClosedManifold_of_glued hM h.1 h.2.1 h.2.2.1 h.2.2.2

/-- **Property.**  The double of a compact manifold with boundary has no boundary. -/
theorem boundary_eq_empty_of_isGluedDouble [CompactSpace M] (hM : IsTopologicalManifold n M)
    (h : IsGluedDouble n j₁ j₂) : boundary n N = ∅ :=
  (isClosedManifold_of_isGluedDouble hM h).boundary_eq_empty

/-- **Example** (compact).  The circle is the double of the interval `[0,1]`: the upper half
circle `t ↦ exp (i π t)` and the lower half circle `t ↦ exp (-i π t)` are two copies of the
interval which meet in the images of its two end points. -/
theorem isGluedDouble_Icc_circle :
    IsGluedDouble 1 (fun t : Icc (0 : ℝ) 1 => Circle.exp (Real.pi * t))
      (fun t : Icc (0 : ℝ) 1 => Circle.exp (-(Real.pi * t))) :=
  isGluedDouble_iff_manifold_isGluedDouble.2 Manifold.IsDoubleSanity.isGluedDouble_Icc_circle

/-- **Example** (compact).  Every double of the interval `[0,1]` is a closed manifold of
dimension one; so the circle is one, as it should be. -/
theorem isClosedManifold_of_isGluedDouble_Icc {N : Type*} [TopologicalSpace N]
    {j₁ j₂ : Icc (0 : ℝ) 1 → N} (h : IsGluedDouble 1 j₁ j₂) : IsClosedManifold 1 N :=
  isClosedManifold_of_isGluedDouble isTopologicalManifold_unitInterval h

/-- **Example.**  Euclidean space is the double of the closed half-space `x₀ ≥ 0`: the two copies
are the half-space and its mirror image, which meet in the hyperplane `x₀ = 0`. -/
theorem isGluedDouble_halfSpace (n : ℕ) [NeZero n] :
    IsGluedDouble n (fun x : EuclideanHalfSpace n => (x.1 : EuclideanSpace ℝ (Fin n)))
      (fun x : EuclideanHalfSpace n => reflect n x.1) := by
  refine ⟨isClosedEmbedding_halfSpace_val n, isClosedEmbedding_halfSpace_reflect n,
    range_halfSpace_val_union_range_reflect n, fun x y => ?_⟩
  rw [mem_boundary_halfSpace_iff]
  exact halfSpace_val_eq_reflect_iff n x y

/-- **Property.**  The interior of the first copy is the complement of the second copy. -/
theorem isGluedDouble_range_comp_val (h : IsGluedDouble n j₁ j₂) :
    range (j₁ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)) = (range j₂)ᶜ := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩ ⟨y, hy⟩
    exact x.2 ((h.2.2.2 x.1 y).1 hy.symm).2
  · intro hp
    have hp' : p ∈ range j₁ ∪ range j₂ := h.2.2.1 ▸ mem_univ p
    rcases hp' with ⟨x, rfl⟩ | hp'
    · exact ⟨⟨x, fun hx => hp ⟨x, (isGluedDouble_eq_of_mem_boundary h hx).symm⟩⟩, rfl⟩
    · exact absurd hp' hp

/-- **Property.**  The interior of the first copy is an open subspace of the double, so the
comparison of orientations on it is a comparison on an open set. -/
theorem isGluedDouble_isOpenEmbedding_comp_val (h : IsGluedDouble n j₁ j₂) :
    IsOpenEmbedding (j₁ ∘ (Subtype.val : ↥(boundary n M)ᶜ → M)) := by
  refine ⟨h.1.isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
  rw [isGluedDouble_range_comp_val h]
  exact h.2.1.isClosed_range.isOpen_compl

end Glued

section Orientation

universe u v

variable {R : Type v} [CommRing R] {n : ℕ} [NeZero n] {M N : Type u} [TopologicalSpace M]
  [TopologicalSpace N] {μ μ' : ROrientation R n ↥(boundary n M)ᶜ} {ν ν' : ROrientation R n N}
  {j₁ j₂ : M → N}

/-- **Property.**  Exchanging the two copies reverses the orientation of the double. -/
theorem isDouble_swap (h : IsDouble μ ν j₁ j₂)
    (hν : ∀ p, (ν'.toFun p).val = -(ν.toFun p).val) : IsDouble μ ν' j₂ j₁ := by
  refine ⟨isGluedDouble_symm h.isGluedDouble, fun x => ?_, fun x => ?_⟩
  · rw [hν, ← h.map_right x]
  · rw [hν, neg_neg, ← h.map_left x]

/-- **Property.**  Reversing the orientation of `M` reverses the orientation of the double. -/
theorem isDouble_neg (h : IsDouble μ ν j₁ j₂)
    (hμ : ∀ x, (μ'.toFun x).val = -(μ.toFun x).val)
    (hν : ∀ p, (ν'.toFun p).val = -(ν.toFun p).val) : IsDouble μ' ν' j₁ j₂ := by
  refine ⟨h.isGluedDouble, fun x => ?_, fun x => ?_⟩
  · rw [hμ, map_neg, h.map_left, hν]
  · rw [hμ, map_neg, h.map_right, hν]

/-- **Property.**  Over a ring with `-1 = 1`, for instance `ℤ/2`, the sign is immaterial and the
two copies can be exchanged. -/
theorem isDouble_symm_of_neg_one_eq_one (h1 : (-1 : R) = 1) (h : IsDouble μ ν j₁ j₂) :
    IsDouble μ ν j₂ j₁ := by
  have hneg : ∀ (p : N) (z : homologyAlong R ({p} : Set N) n), -z = z := by
    intro p z
    rw [← neg_one_smul R z, h1, one_smul]
  refine ⟨isGluedDouble_symm h.isGluedDouble, fun x => ?_, fun x => ?_⟩
  · exact (h.map_right x).trans (hneg _ _)
  · exact (h.map_left x).trans (hneg _ _).symm

/-- **Property.**  The orientation of the double is determined on the interior of the first
copy. -/
theorem isDouble_val_eq_left (h : IsDouble μ ν j₁ j₂) (h' : IsDouble μ ν' j₁ j₂)
    (x : ↥(boundary n M)ᶜ) : (ν.toFun (j₁ x)).val = (ν'.toFun (j₁ x)).val := by
  rw [← h.map_left x, ← h'.map_left x]

/-- **Property.**  The orientation of the double is determined on the interior of the second
copy. -/
theorem isDouble_val_eq_right (h : IsDouble μ ν j₁ j₂) (h' : IsDouble μ ν' j₁ j₂)
    (x : ↥(boundary n M)ᶜ) : (ν.toFun (j₂ x)).val = (ν'.toFun (j₂ x)).val :=
  neg_injective ((h.map_right x).symm.trans (h'.map_right x))

/-- **Property.**  The orientation of the double determines the orientation of `M`: it is the
restriction to the interior of the first copy. -/
theorem isDouble_val_eq [T1Space N] (h : IsDouble μ ν j₁ j₂) (h' : IsDouble μ' ν j₁ j₂)
    (x : ↥(boundary n M)ᶜ) : (μ.toFun x).val = (μ'.toFun x).val :=
  homologyAlong.map_injective _ (isGluedDouble_isOpenEmbedding_comp_val h.isGluedDouble) x n
    ((h.map_left x).trans (h'.map_left x).symm)

/-- **Property** (the source's statement).  In a double with orientations the two copies meet
exactly in the image of the boundary. -/
theorem isDouble_range_inter_range (h : IsDouble μ ν j₁ j₂) :
    range j₁ ∩ range j₂ = j₁ '' boundary n M :=
  isGluedDouble_range_inter_range h.isGluedDouble

/-- **Property** (the source's statement).  The double of a compact space is compact: the two
copies cover it. -/
theorem isDouble_compactSpace [CompactSpace M] (h : IsDouble μ ν j₁ j₂) : CompactSpace N :=
  isGluedDouble_compactSpace h.isGluedDouble

/-- **Property** (the source's statement).  The double of a compact manifold with boundary is a
closed manifold. -/
theorem isClosedManifold_of_isDouble [CompactSpace M] (hM : IsTopologicalManifold n M)
    (h : IsDouble μ ν j₁ j₂) : IsClosedManifold n N :=
  isClosedManifold_of_isGluedDouble hM h.isGluedDouble

/-- **Example** (no boundary).  The double of a space without boundary points, for instance of a
closed manifold, is the disjoint union of two copies. -/
theorem isGluedDouble_sum (hbd : boundary n M = ∅) :
    IsGluedDouble n (Sum.inl : M → M ⊕ M) Sum.inr := by
  refine ⟨IsClosedEmbedding.inl, IsClosedEmbedding.inr, range_inl_union_range_inr, fun x y => ?_⟩
  rw [hbd]
  simp

/-- **Example** (no boundary).  For a Hausdorff space `M` without boundary points, for instance a
closed manifold, with an `R`-orientation `μ`, the double is the disjoint union of two copies
with the orientation `μ` on the first copy and `-μ` on the second copy. -/
theorem exists_isDouble_sum [T2Space M] (hbd : boundary n M = ∅)
    (μ : ROrientation R n ↥(boundary n M)ᶜ) :
    ∃ ν : ROrientation R n (M ⊕ M), IsDouble μ ν Sum.inl Sum.inr := by
  obtain ⟨μ', hμ'⟩ := μ.exists_neg
  have hg := isGluedDouble_sum hbd
  obtain ⟨ν, h1, h2⟩ := ROrientation.exists_sum_of_boundary_eq_empty hbd μ μ'
    (hg.1.continuous.comp continuous_subtype_val) (hg.1.injective.comp Subtype.val_injective)
    (hg.2.1.continuous.comp continuous_subtype_val) (hg.2.1.injective.comp Subtype.val_injective)
  refine ⟨ν, hg, h1, fun x => ?_⟩
  have h := h2 x
  rw [hμ' x, map_neg] at h
  rw [← h, neg_neg]

end Orientation

section Unique

universe v

variable {R : Type v} [CommRing R] {n : ℕ} [NeZero n] {M N : Type} [TopologicalSpace M]
  [TopologicalSpace N] {μ : ROrientation R n ↥(boundary n M)ᶜ} {ν ν' : ROrientation R n N}
  {j₁ j₂ : M → N}

/-- **Property** (uniqueness).  The orientation of the double of a manifold with boundary is
determined by the orientation of the manifold and the two inclusions, at the points of the common
boundary as well: the interiors of the two copies are dense in the double. -/
theorem isDouble_orientation_unique (hM : IsTopologicalManifold n M) (h : IsDouble μ ν j₁ j₂)
    (h' : IsDouble μ ν' j₁ j₂) (p : N) : (ν.toFun p).val = (ν'.toFun p).val := by
  have : T2Space M := hM.t2Space
  exact ROrientation.val_eq_of_glued hM.exists_halfSpace_chart h.isGluedDouble.1
    h.isGluedDouble.2.1 h.isGluedDouble.2.2.1 h.isGluedDouble.2.2.2 ν ν'
    (fun x hx => isDouble_val_eq_left h h' ⟨x, hx⟩)
    (fun x hx => isDouble_val_eq_right h h' ⟨x, hx⟩) p

end Unique

section UniqueUnit

universe v

variable {R : Type v} [CommRing R] [Subsingleton Rˣ] {n : ℕ} [NeZero n] {M N : Type}
  [TopologicalSpace M] [TopologicalSpace N] {j₁ j₂ : M → N}

/-- **Property.**  Over a ring whose only unit is `1`, for instance over `ℤ/2`, a manifold has
only one orientation and orientations impose nothing: for a manifold with boundary `M`, the
space `N` with any orientation is the double of `M` with any orientation as soon as it is two
copies of `M` glued along the boundary. -/
theorem isDouble_iff_isGluedDouble_of_subsingleton_units (hM : IsTopologicalManifold n M)
    (μ : ROrientation R n ↥(boundary n M)ᶜ) (ν : ROrientation R n N) :
    IsDouble μ ν j₁ j₂ ↔ IsGluedDouble n j₁ j₂ := by
  refine ⟨fun h => h.isGluedDouble, fun h => ?_⟩
  have : T2Space M := hM.t2Space
  have hμν := ROrientation.map_eq_of_glued hM.exists_halfSpace_chart h.1 h.2.1 h.2.2.1 h.2.2.2
    (h.1.continuous.comp continuous_subtype_val) (h.1.injective.comp Subtype.val_injective)
    (h.2.1.continuous.comp continuous_subtype_val) (h.2.1.injective.comp Subtype.val_injective)
    μ ν
  exact ⟨h, hμν.1, hμν.2⟩

/-- **Example** (the source's statement, over `ℤ/2` and the like).  Over a ring whose only unit
is `1`, every double of a manifold with boundary `M` carries orientations: the interior of `M`
has an `R`-orientation `μ`, the double has an `R`-orientation `ν`, and the double with `ν` is the
double of `M` with `μ`. -/
theorem exists_isDouble_of_subsingleton_units (R : Type v) [CommRing R] [Subsingleton Rˣ]
    (hM : IsTopologicalManifold n M) (h : IsGluedDouble n j₁ j₂) :
    ∃ (μ : ROrientation R n ↥(boundary n M)ᶜ) (ν : ROrientation R n N), IsDouble μ ν j₁ j₂ := by
  have : T2Space M := hM.t2Space
  obtain ⟨⟨μ⟩, ⟨ν⟩⟩ := nonempty_rOrientation_of_glued (R := R) hM.exists_halfSpace_chart h.1
    h.2.1 h.2.2.1 h.2.2.2
  exact ⟨μ, ν, (isDouble_iff_isGluedDouble_of_subsingleton_units hM μ ν).2 h⟩

/-- **Example** (a compact manifold with boundary).  The circle, with its `ℤ/2`-orientation, is
the double of the interval `[0,1]`, whose interior carries its `ℤ/2`-orientation: the two copies
are the upper and the lower half circle. -/
theorem exists_isDouble_Icc_circle :
    ∃ (μ : ROrientation (ZMod 2) 1 ↥(boundary 1 (Icc (0 : ℝ) 1))ᶜ)
      (ν : ROrientation (ZMod 2) 1 Circle),
      IsDouble μ ν (fun t : Icc (0 : ℝ) 1 => Circle.exp (Real.pi * t))
        (fun t : Icc (0 : ℝ) 1 => Circle.exp (-(Real.pi * t))) :=
  have : Subsingleton (ZMod 2)ˣ := ⟨by decide⟩
  exists_isDouble_of_subsingleton_units (ZMod 2) isTopologicalManifold_unitInterval
    isGluedDouble_Icc_circle

end UniqueUnit

section HalfSpace

variable (R : Type) [CommRing R] (n : ℕ) [NeZero n]

/-- **Example.**  Euclidean space with any `R`-orientation `ν` is the double of the closed
half-space `x₀ ≥ 0`, whose interior, the open half-space, carries the restriction of `ν`: the
first copy is the half-space itself and the second copy is its mirror image, embedded by the
reflection, which reverses `ν`. -/
theorem exists_isDouble_halfSpace_of_rOrientation
    (ν : ROrientation R n (EuclideanSpace ℝ (Fin n))) :
    ∃ μ : ROrientation R n ↥(boundary n (EuclideanHalfSpace n))ᶜ,
      IsDouble μ ν (fun x : EuclideanHalfSpace n => (x.1 : EuclideanSpace ℝ (Fin n)))
        (fun x : EuclideanHalfSpace n => reflect n x.1) := by
  obtain ⟨μ, hμ⟩ := ROrientation.exists_map_eq _ (isOpenEmbedding_interior_halfSpace (n := n)) ν
  refine ⟨μ, isGluedDouble_halfSpace n, hμ, fun x => ?_⟩
  exact map_reflect_comp_halfSpace ν x (μ.toFun x).val
    ((isGluedDouble_halfSpace n).1.continuous.comp continuous_subtype_val)
    ((isGluedDouble_halfSpace n).1.injective.comp Subtype.val_injective)
    ((isGluedDouble_halfSpace n).2.1.continuous.comp continuous_subtype_val)
    ((isGluedDouble_halfSpace n).2.1.injective.comp Subtype.val_injective) (hμ x)

/-- **Example.**  Euclidean space is the double of the closed half-space, with orientations, over
every ring of coefficients. -/
theorem exists_isDouble_halfSpace :
    ∃ (μ : ROrientation R n ↥(boundary n (EuclideanHalfSpace n))ᶜ)
      (ν : ROrientation R n (EuclideanSpace ℝ (Fin n))),
      IsDouble μ ν (fun x : EuclideanHalfSpace n => (x.1 : EuclideanSpace ℝ (Fin n)))
        (fun x : EuclideanHalfSpace n => reflect n x.1) := by
  obtain ⟨ν⟩ := ROrientation.nonempty_euclideanSpace R n
  obtain ⟨μ, hμ⟩ := exists_isDouble_halfSpace_of_rOrientation R n ν
  exact ⟨μ, ν, hμ⟩

variable {R n}

/-- **Non-example.**  Over a ring with `-1 ≠ 1` the two inclusions cannot both respect a pair of
orientations: if the inclusion of the open half-space carries `μ` to `ν`, the reflected inclusion
does not.  So the sign on the second copy cannot be left out. -/
theorem not_map_reflect_comp_halfSpace_eq (h2 : (-1 : R) ≠ 1)
    (μ : ROrientation R n ↥(boundary n (EuclideanHalfSpace n))ᶜ)
    (ν : ROrientation R n (EuclideanSpace ℝ (Fin n)))
    (h : IsDouble μ ν (fun x : EuclideanHalfSpace n => (x.1 : EuclideanSpace ℝ (Fin n)))
      (fun x : EuclideanHalfSpace n => reflect n x.1))
    (x : ↥(boundary n (EuclideanHalfSpace n))ᶜ) :
    (homologyAlong.map R ((fun x : EuclideanHalfSpace n => reflect n x.1) ∘ Subtype.val)
      (h.isGluedDouble.2.1.continuous.comp continuous_subtype_val)
      (h.isGluedDouble.2.1.injective.comp Subtype.val_injective) x n).hom (μ.toFun x).val ≠
        (ν.toFun (reflect n x.1.1)).val := by
  intro h'
  exact ROrientation.val_ne_neg_val h2 ν _ (h'.symm.trans (h.map_right x))

/-- **Non-example.**  Over a ring with `-1 ≠ 1` the two copies cannot be exchanged: Euclidean
space with the orientation `ν` is not the double of the half-space with the orientation `μ` when
the mirror image is taken as the first copy. -/
theorem not_isDouble_halfSpace_swap (h2 : (-1 : R) ≠ 1)
    (μ : ROrientation R n ↥(boundary n (EuclideanHalfSpace n))ᶜ)
    (ν : ROrientation R n (EuclideanSpace ℝ (Fin n)))
    (h : IsDouble μ ν (fun x : EuclideanHalfSpace n => (x.1 : EuclideanSpace ℝ (Fin n)))
      (fun x : EuclideanHalfSpace n => reflect n x.1)) :
    ¬ IsDouble μ ν (fun x : EuclideanHalfSpace n => reflect n x.1)
      (fun x : EuclideanHalfSpace n => (x.1 : EuclideanSpace ℝ (Fin n))) := by
  intro h'
  obtain ⟨x⟩ := nonempty_interior_halfSpace (n := n)
  exact ROrientation.val_ne_neg_val h2 ν _ ((h.map_left x).symm.trans (h'.map_right x))

/-- **Non-example.**  Over a ring with `-1 ≠ 1` the reversed orientation `-ν` of Euclidean space
is not the orientation of the double of the half-space with the orientation `μ`. -/
theorem not_isDouble_halfSpace_neg (h2 : (-1 : R) ≠ 1)
    (μ : ROrientation R n ↥(boundary n (EuclideanHalfSpace n))ᶜ)
    (ν ν' : ROrientation R n (EuclideanSpace ℝ (Fin n)))
    (h : IsDouble μ ν (fun x : EuclideanHalfSpace n => (x.1 : EuclideanSpace ℝ (Fin n)))
      (fun x : EuclideanHalfSpace n => reflect n x.1))
    (hν : ∀ p, (ν'.toFun p).val = -(ν.toFun p).val) :
    ¬ IsDouble μ ν' (fun x : EuclideanHalfSpace n => (x.1 : EuclideanSpace ℝ (Fin n)))
      (fun x : EuclideanHalfSpace n => reflect n x.1) := by
  intro h'
  obtain ⟨x⟩ := nonempty_interior_halfSpace (n := n)
  exact ROrientation.val_ne_neg_val h2 ν _ ((isDouble_val_eq_left h h' x).trans (hν _))

/-- **Non-example.**  The closed half-space is not its own double: the identity taken twice
identifies the interior points of the two copies as well. -/
theorem not_isGluedDouble_id :
    ¬ IsGluedDouble n (id : EuclideanHalfSpace n → EuclideanHalfSpace n) id := by
  intro h
  obtain ⟨x⟩ := nonempty_interior_halfSpace (n := n)
  exact x.2 ((h.2.2.2 x.1 x.1).1 rfl).2

end HalfSpace

end TopManifold
