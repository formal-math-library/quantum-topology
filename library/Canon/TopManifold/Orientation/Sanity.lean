/-
Tests for orientations of a manifold.
-/
import Canon.TopManifold.Orientation
import Canon.TopManifold.ROrientation.Sanity
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Lemmas.TopManifold.KleinBottle
import Canon.Lemmas.SingularHomology.ChartBall
import Canon.Lemmas.Links3.Manifold.LocalCycleClass

/-!
# Tests for `TopManifold.Orientation`

The interior of `M` is the subspace `↥(manifoldInterior n M)`.

* In a positive dimension the interior is the complement of the boundary
  (`manifoldInterior_eq_compl_boundary`), and it is all of `M` exactly when the boundary is
  empty (`manifoldInterior_eq_univ_iff`); in dimension `0` it is all of `M`
  (`manifoldInterior_zero`), as it is for every space covered by charts
  (`manifoldInterior_eq_univ_of_forall_exists_chart`).  For a manifold with boundary in Mathlib's
  sense it is Mathlib's interior (`manifoldInterior_eq_modelInterior`), and the interior of the
  closed half-space is the open half-space (`manifoldInterior_halfSpace`).
* Two orientations are equal exactly when they agree at every point (`orientation_eq_iff`).
* **An orientation is a `ℤ`-orientation of the interior**, and conversely
  (`exists_rOrientation_of_orientation`, `exists_orientation_of_rOrientation`): on a Hausdorff
  interior with charts, the condition on the balls of charts is local consistency on open
  neighbourhoods.  In a positive dimension, orientable means that the complement of the boundary
  has a `ℤ`-orientation (`nonempty_orientation_iff_nonempty_rOrientation_compl_boundary`).  When
  `M` has no boundary the orientations of `M` are the `ℤ`-orientations of `M` itself
  (`exists_rOrientation_of_manifoldInterior_eq_univ`,
  `exists_orientation_of_manifoldInterior_eq_univ`,
  `nonempty_orientation_iff_nonempty_rOrientation`).
* The negative of an orientation is an orientation, different from it
  (`exists_orientation_neg`, `orientation_neg_ne`); on a connected interior an orientation is
  determined by its value at one point (`orientation_eq_of_val_eq`), and an orientable space
  with connected interior has exactly two orientations (`natCard_orientation`).
* On a smooth manifold without boundary, of dimension `n ≠ 0`, the orientations are the orientations
  `Manifold.Orientation` of the tangent spaces (`exists_bijective_tangentOrientation`).
* Changing the sign of an orientation at a single point gives a family of generators which is no
  orientation (`not_exists_orientation_flip`).
* Euclidean space `ℝⁿ` is orientable and has exactly two orientations, in every dimension
  (`nonempty_orientation_euclideanSpace`, `natCard_orientation_euclideanSpace`); the closed
  half-space, a manifold with boundary, is orientable through its interior
  (`nonempty_orientation_halfSpace`), as is every space whose interior embeds as an open subset of
  `ℝⁿ` (`nonempty_orientation_of_isOpenEmbedding`).
* The Klein bottle, a closed surface, is not orientable (`isEmpty_orientation_kleinBottle`), and
  neither is a one-point space in a positive dimension (`isEmpty_orientation_punit`).
* In dimension `0` the point `ℝ⁰` has two orientations (`natCard_orientation_euclideanSpace`),
  a space with an orientation is discrete (`isOpen_singleton_of_orientation_zero`), and the real
  line has none (`isEmpty_orientation_zero_real`).
-/

namespace TopManifold

open AlgebraicTopology Set Metric Topology
open scoped Manifold

section Interior

variable {n : ℕ} {M : Type} [TopologicalSpace M]

/-- **Value.**  In a positive dimension the interior is the complement of the boundary. -/
theorem manifoldInterior_eq_compl_boundary [NeZero n] :
    manifoldInterior n M = (boundary n M)ᶜ :=
  Set.ext fun _ => ⟨fun h => h, fun h _ => h⟩

/-- **Value.**  In dimension `0` the interior is the whole space. -/
theorem manifoldInterior_zero : manifoldInterior 0 M = univ :=
  eq_univ_of_forall fun _ => (NeZero.ne (0 : ℕ) rfl).elim

/-- **Property.**  In a positive dimension the interior is the whole space exactly when the
boundary is empty. -/
theorem manifoldInterior_eq_univ_iff [NeZero n] :
    manifoldInterior n M = univ ↔ boundary n M = ∅ := by
  rw [manifoldInterior_eq_compl_boundary, compl_univ_iff]

/-- **Property.**  A space in which every point has a neighbourhood homeomorphic to an open
subset of `ℝⁿ`, a manifold without boundary, is its own interior. -/
theorem manifoldInterior_eq_univ_of_forall_exists_chart
    (hchart : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source) :
    manifoldInterior n M = univ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact manifoldInterior_zero
  · have : NeZero n := ⟨hn.ne'⟩
    exact manifoldInterior_eq_univ_iff.2 (boundary_eq_empty_of_forall_exists_chart hchart)

/-- **Property (link with Mathlib).**  For a manifold with boundary in Mathlib's sense, charted
over the closed half-space, the interior is Mathlib's. -/
theorem manifoldInterior_eq_modelInterior [NeZero n] [ChartedSpace (EuclideanHalfSpace n) M] :
    manifoldInterior n M = (𝓡∂ n).interior M := by
  rw [manifoldInterior_eq_compl_boundary, boundary_eq_modelBoundary,
    ModelWithCorners.compl_boundary]

/-- **Value.**  The interior of the closed half-space is the open half-space. -/
theorem manifoldInterior_halfSpace [NeZero n] :
    manifoldInterior n (EuclideanHalfSpace n) = {x | 0 < x.1 0} := by
  rw [manifoldInterior_eq_compl_boundary, boundary_halfSpace]
  ext x
  exact ⟨fun h => lt_of_le_of_ne x.2 (Ne.symm h), fun h => ne_of_gt h⟩

end Interior

section General

variable {n : ℕ} {M : Type} [TopologicalSpace M]

/-- **Property.**  Two orientations are equal exactly when they agree at every point of the
interior. -/
theorem orientation_eq_iff (o o' : Orientation n M) :
    o = o' ↔ ∀ x, (o.toFun x).val = (o'.toFun x).val := by
  constructor
  · rintro rfl x
    rfl
  · intro h
    rcases o with ⟨f, hf⟩
    rcases o' with ⟨g, hg⟩
    have hfg : f = g := funext fun x => localOrientation_eq_of_val_eq (h x)
    subst hfg
    rfl

/-- The classes of an orientation form a locally consistent family on the interior: the parts of
the charts over the balls are open neighbourhoods. -/
theorem isLocallyConsistent_orientation (o : Orientation n M) :
    IsLocallyConsistent ℤ n fun x => (o.toFun x).val := by
  intro x
  obtain ⟨e, hx, het, r, hr, μB, -, hμB⟩ := o.locally_consistent x
  exact ⟨e.symm '' ball (e x) r,
    e.isOpen_image_symm_of_subset_target isOpen_ball (het ▸ subset_univ _),
    ⟨e x, mem_ball_self hr, e.left_inv hx⟩, μB, hμB⟩

/-- Every point of the interior of a space with an orientation lies in the domain of a chart of
the interior. -/
theorem exists_chart_of_orientation (o : Orientation n M) (x : ↥(manifoldInterior n M)) :
    ∃ e : OpenPartialHomeomorph ↥(manifoldInterior n M) (EuclideanSpace ℝ (Fin n)),
      x ∈ e.source := by
  obtain ⟨e, hx, -⟩ := o.locally_consistent x
  exact ⟨e, hx⟩

/-- **Property (an orientation is a `ℤ`-orientation).**  The local orientations of an orientation
of `M` form a `ℤ`-orientation of the interior of `M`. -/
theorem exists_rOrientation_of_orientation (o : Orientation n M) :
    ∃ ρ : ROrientation ℤ n ↥(manifoldInterior n M), ∀ x, (ρ.toFun x).val = (o.toFun x).val :=
  exists_rOrientation_of_isLocallyConsistent _ (fun x => (o.toFun x).span_eq_top)
    (isLocallyConsistent_orientation o)

/-- **Property.**  On a Hausdorff interior with charts, a locally consistent family of generators
is an orientation: on a small ball of a chart onto `ℝⁿ` the family is carried by a generator. -/
theorem exists_orientation_of_isLocallyConsistent [T2Space ↥(manifoldInterior n M)]
    (hchart : ∀ x : ↥(manifoldInterior n M),
      ∃ e : OpenPartialHomeomorph ↥(manifoldInterior n M) (EuclideanSpace ℝ (Fin n)),
        x ∈ e.source)
    (μ : ∀ x : ↥(manifoldInterior n M), homologyAlong ℤ ({x} : Set ↥(manifoldInterior n M)) n)
    (hgen : ∀ x, Submodule.span ℤ {μ x} = ⊤) (hμ : IsLocallyConsistent ℤ n μ) :
    ∃ o : Orientation n M, ∀ x, (o.toFun x).val = μ x := by
  refine ⟨⟨fun x => ⟨μ x, hgen x⟩, fun x => ?_⟩, fun x => rfl⟩
  obtain ⟨e₀, hx₀⟩ := hchart x
  obtain ⟨e, hx, het⟩ := exists_chart_target_eq_univ e₀ hx₀
  obtain ⟨r, hr, μB, hB, hμB⟩ :=
    homologyAlong.exists_ball_of_isLocallyConsistent ℤ hμ hgen e hx
  exact ⟨e, hx, het, r, hr, μB, hB, hμB⟩

/-- **Property (a `ℤ`-orientation is an orientation).**  On a Hausdorff interior with charts, the
generators of a `ℤ`-orientation of the interior of `M` form an orientation of `M`. -/
theorem exists_orientation_of_rOrientation [T2Space ↥(manifoldInterior n M)]
    (hchart : ∀ x : ↥(manifoldInterior n M),
      ∃ e : OpenPartialHomeomorph ↥(manifoldInterior n M) (EuclideanSpace ℝ (Fin n)),
        x ∈ e.source)
    (ρ : ROrientation ℤ n ↥(manifoldInterior n M)) :
    ∃ o : Orientation n M, ∀ x, (o.toFun x).val = (ρ.toFun x).val :=
  exists_orientation_of_isLocallyConsistent hchart _ (fun x => (ρ.toFun x).span_eq_top)
    (isLocallyConsistent_val ρ)

/-- **Property (orientable means that the complement of the boundary is `ℤ`-orientable).**  In a
positive dimension, a Hausdorff space in which the complement of the boundary is covered by
charts is orientable exactly when the complement of its boundary has a `ℤ`-orientation. -/
theorem nonempty_orientation_iff_nonempty_rOrientation_compl_boundary [NeZero n] [T2Space M]
    (hchart : ∀ x : ↥(boundary n M)ᶜ,
      ∃ e : OpenPartialHomeomorph ↥(boundary n M)ᶜ (EuclideanSpace ℝ (Fin n)), x ∈ e.source) :
    Nonempty (Orientation n M) ↔ Nonempty (ROrientation ℤ n ↥(boundary n M)ᶜ) := by
  have key : ∀ s : Set M, s = manifoldInterior n M →
      (∀ x : ↥s, ∃ e : OpenPartialHomeomorph ↥s (EuclideanSpace ℝ (Fin n)), x ∈ e.source) →
      (Nonempty (Orientation n M) ↔ Nonempty (ROrientation ℤ n ↥s)) := by
    rintro s rfl hs
    constructor
    · rintro ⟨o⟩
      obtain ⟨ρ, -⟩ := exists_rOrientation_of_orientation o
      exact ⟨ρ⟩
    · rintro ⟨ρ⟩
      obtain ⟨o, -⟩ := exists_orientation_of_rOrientation hs ρ
      exact ⟨o⟩
  exact key _ manifoldInterior_eq_compl_boundary.symm hchart

/-- **Property.**  The negative of an orientation is an orientation. -/
theorem exists_orientation_neg (o : Orientation n M) :
    ∃ o' : Orientation n M, ∀ x, (o'.toFun x).val = -(o.toFun x).val := by
  refine ⟨⟨fun x => ⟨-(o.toFun x).val, ?_⟩, fun x => ?_⟩, fun x => rfl⟩
  · rw [← Set.neg_singleton, Submodule.span_neg]
    exact (o.toFun x).span_eq_top
  · obtain ⟨e, hx, het, r, hr, μB, hB, hμB⟩ := o.locally_consistent x
    refine ⟨e, hx, het, r, hr, -μB, ?_, fun y hy => ?_⟩
    · rw [← Set.neg_singleton, Submodule.span_neg]
      exact hB
    · rw [map_neg, hμB y hy]

/-- **Property.**  An orientation differs from its negative. -/
theorem orientation_neg_ne [T1Space M] (o o' : Orientation n M) (x₀ : ↥(manifoldInterior n M))
    (h : (o'.toFun x₀).val = -(o.toFun x₀).val) : o' ≠ o := by
  rintro rfl
  obtain ⟨e, he⟩ := exists_chart_of_orientation o' x₀
  exact neg_localOrientation_int_ne e he (o'.toFun x₀) h.symm

/-- **Property.**  When the interior is connected, two orientations which agree at one point are
equal. -/
theorem orientation_eq_of_val_eq [T2Space M] [PreconnectedSpace ↥(manifoldInterior n M)]
    (o o' : Orientation n M) {x₀ : ↥(manifoldInterior n M)}
    (h : (o.toFun x₀).val = (o'.toFun x₀).val) : o = o' :=
  (orientation_eq_iff o o').2 fun x =>
    (isLocallyConsistent_orientation o).eq_of_eq (exists_chart_of_orientation o)
      (isLocallyConsistent_orientation o') h x

/-- **Value.**  An orientable space with connected interior has exactly two orientations. -/
theorem natCard_orientation [T2Space M] [ConnectedSpace ↥(manifoldInterior n M)]
    (h : Nonempty (Orientation n M)) : Nat.card (Orientation n M) = 2 := by
  obtain ⟨o⟩ := h
  obtain ⟨x₀⟩ := (inferInstance : Nonempty ↥(manifoldInterior n M))
  obtain ⟨e, he⟩ := exists_chart_of_orientation o x₀
  rw [← natCard_localOrientation_int e he]
  refine Nat.card_congr (Equiv.ofBijective (fun o => o.toFun x₀)
    ⟨fun o₁ o₂ h12 => ?_, fun μ₀ => ?_⟩)
  · exact orientation_eq_of_val_eq o₁ o₂ (congrArg LocalOrientation.val h12)
  · rcases localOrientation_int_eq_or_eq_neg e he (o.toFun x₀) μ₀ with h1 | h1
    · exact ⟨o, localOrientation_eq_of_val_eq h1.symm⟩
    · obtain ⟨o', ho'⟩ := exists_orientation_neg o
      exact ⟨o', localOrientation_eq_of_val_eq ((ho' x₀).trans h1.symm)⟩

/-- **Non-example.**  On a connected interior with two distinct points, the family obtained from
an orientation by changing the sign at one point only is a family of generators, but not an
orientation: it is not locally consistent. -/
theorem not_exists_orientation_flip [T2Space M] [PreconnectedSpace ↥(manifoldInterior n M)]
    (o : Orientation n M) {x₀ x₁ : ↥(manifoldInterior n M)} (h01 : x₁ ≠ x₀) :
    ¬ ∃ o' : Orientation n M, (o'.toFun x₀).val = -(o.toFun x₀).val ∧
      ∀ y, y ≠ x₀ → (o'.toFun y).val = (o.toFun y).val := by
  rintro ⟨o', h0, h1⟩
  exact orientation_neg_ne o o' x₀ h0 (orientation_eq_of_val_eq o' o (h1 x₁ h01))

/-- **Example (open pieces of `ℝⁿ`).**  A space whose interior has an open embedding into `ℝⁿ` is
orientable: the interior inherits a `ℤ`-orientation of `ℝⁿ`. -/
theorem nonempty_orientation_of_isOpenEmbedding
    (g : ↥(manifoldInterior n M) → EuclideanSpace ℝ (Fin n)) (hg : IsOpenEmbedding g) :
    Nonempty (Orientation n M) := by
  have : T2Space ↥(manifoldInterior n M) := hg.isEmbedding.t2Space
  obtain ⟨ν⟩ := nonempty_rOrientation_euclideanSpace ℤ n
  obtain ⟨ρ, -⟩ := ROrientation.exists_map_eq g hg ν
  have hchart : ∀ x : ↥(manifoldInterior n M),
      ∃ e : OpenPartialHomeomorph ↥(manifoldInterior n M) (EuclideanSpace ℝ (Fin n)),
        x ∈ e.source :=
    fun x =>
      haveI : Nonempty ↥(manifoldInterior n M) := ⟨x⟩
      ⟨hg.toOpenPartialHomeomorph g, mem_univ x⟩
  obtain ⟨o, -⟩ := exists_orientation_of_rOrientation hchart ρ
  exact ⟨o⟩

end General

section Boundaryless

variable {n : ℕ} {M : Type} [TopologicalSpace M]

/-- **Without boundary: an orientation is a `ℤ`-orientation of `M`.**  When `M` has no boundary,
so that its interior is all of `M`, the local orientations of an orientation of `M`, carried
from the interior to `M` by the inclusion, form a `ℤ`-orientation of `M`. -/
theorem exists_rOrientation_of_manifoldInterior_eq_univ [T1Space M]
    (hint : manifoldInterior n M = univ) (o : Orientation n M) :
    ∃ ρ : ROrientation ℤ n M, ∀ x : ↥(manifoldInterior n M),
      (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x n).hom
        (o.toFun x).val = (ρ.toFun x).val := by
  have hopen : IsOpen (manifoldInterior n M) := hint ▸ isOpen_univ
  have hemb : IsOpenEmbedding (Subtype.val : ↥(manifoldInterior n M) → M) :=
    hopen.isOpenEmbedding_subtypeVal
  have hmem : ∀ x : M, x ∈ manifoldInterior n M := fun x => by
    rw [hint]
    exact mem_univ x
  obtain ⟨ρ, hρ⟩ := exists_rOrientation_of_isLocallyConsistent (R := ℤ) (n := n) (M := M)
    (fun x => (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective
      (⟨x, hmem x⟩ : ↥(manifoldInterior n M)) n).hom (o.toFun ⟨x, hmem x⟩).val)
    (fun x => (span_singleton_apply_eq_top_iff _
      (homologyAlong.bijective_map ℤ Subtype.val hemb ⟨x, hmem x⟩ n) _).2
      (o.toFun ⟨x, hmem x⟩).span_eq_top)
    ((isLocallyConsistent_orientation o).of_map_eq_of_surjective Subtype.val hemb
      (fun x => ⟨⟨x, hmem x⟩, rfl⟩) fun _ => rfl)
  exact ⟨ρ, fun x => (hρ x).symm⟩

/-- **Without boundary: a `ℤ`-orientation is an orientation.**  When the regular Hausdorff space
`M` is covered by charts, so that it has no boundary, the generators of a `ℤ`-orientation of
`M` come from an orientation of `M`, under the inclusion of the interior. -/
theorem exists_orientation_of_manifoldInterior_eq_univ [T3Space M]
    (hchart : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    (ρ : ROrientation ℤ n M) :
    ∃ o : Orientation n M, ∀ x : ↥(manifoldInterior n M),
      (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x n).hom
        (o.toFun x).val = (ρ.toFun x).val := by
  have hopen : IsOpen (manifoldInterior n M) :=
    manifoldInterior_eq_univ_of_forall_exists_chart hchart ▸ isOpen_univ
  have hemb : IsOpenEmbedding (Subtype.val : ↥(manifoldInterior n M) → M) :=
    hopen.isOpenEmbedding_subtypeVal
  obtain ⟨ρ', hρ'⟩ := ROrientation.exists_map_eq Subtype.val hemb ρ
  have hchart' : ∀ x : ↥(manifoldInterior n M),
      ∃ e : OpenPartialHomeomorph ↥(manifoldInterior n M) (EuclideanSpace ℝ (Fin n)),
        x ∈ e.source :=
    fun x => by
      obtain ⟨e, he⟩ := hchart x
      have : Nonempty ↥(manifoldInterior n M) := ⟨x⟩
      exact ⟨(hemb.toOpenPartialHomeomorph Subtype.val).trans e, ⟨mem_univ x, he⟩⟩
  obtain ⟨o, ho⟩ := exists_orientation_of_rOrientation hchart' ρ'
  exact ⟨o, fun x => (congrArg _ (ho x)).trans (hρ' x)⟩

/-- **Without boundary: orientable means `ℤ`-orientable.**  A regular Hausdorff space covered by
charts, a manifold without boundary, is orientable exactly when it has a `ℤ`-orientation. -/
theorem nonempty_orientation_iff_nonempty_rOrientation [T3Space M]
    (hchart : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source) :
    Nonempty (Orientation n M) ↔ Nonempty (ROrientation ℤ n M) := by
  constructor
  · rintro ⟨o⟩
    obtain ⟨ρ, -⟩ := exists_rOrientation_of_manifoldInterior_eq_univ
      (manifoldInterior_eq_univ_of_forall_exists_chart hchart) o
    exact ⟨ρ⟩
  · rintro ⟨ρ⟩
    obtain ⟨o, -⟩ := exists_orientation_of_manifoldInterior_eq_univ hchart ρ
    exact ⟨o⟩

end Boundaryless

section Examples

/-- Euclidean space `ℝⁿ` is its own interior. -/
theorem manifoldInterior_euclideanSpace (n : ℕ) :
    manifoldInterior n (EuclideanSpace ℝ (Fin n)) = univ :=
  manifoldInterior_eq_univ_of_forall_exists_chart fun x =>
    ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩

/-- **Example.**  Euclidean space `ℝⁿ` is orientable, in every dimension `n`. -/
theorem nonempty_orientation_euclideanSpace (n : ℕ) :
    Nonempty (Orientation n (EuclideanSpace ℝ (Fin n))) := by
  have hopen : IsOpen (manifoldInterior n (EuclideanSpace ℝ (Fin n))) :=
    manifoldInterior_euclideanSpace n ▸ isOpen_univ
  exact nonempty_orientation_of_isOpenEmbedding Subtype.val hopen.isOpenEmbedding_subtypeVal

/-- **Value.**  Euclidean space `ℝⁿ` has exactly two orientations, in every dimension `n`; for
`n = 0` these are the two orientations of a point. -/
theorem natCard_orientation_euclideanSpace (n : ℕ) :
    Nat.card (Orientation n (EuclideanSpace ℝ (Fin n))) = 2 := by
  have hconn : IsConnected (manifoldInterior n (EuclideanSpace ℝ (Fin n))) :=
    manifoldInterior_euclideanSpace n ▸ isConnected_univ
  have : ConnectedSpace ↥(manifoldInterior n (EuclideanSpace ℝ (Fin n))) :=
    Subtype.connectedSpace hconn
  exact natCard_orientation (nonempty_orientation_euclideanSpace n)

/-- **Example (a manifold with boundary).**  The closed half-space is orientable: its interior
is the open half-space, an open subset of `ℝⁿ`. -/
theorem nonempty_orientation_halfSpace (n : ℕ) [NeZero n] :
    Nonempty (Orientation n (EuclideanHalfSpace n)) := by
  have key : ∀ s : Set (EuclideanHalfSpace n), s = (boundary n (EuclideanHalfSpace n))ᶜ →
      IsOpenEmbedding ((fun x : EuclideanHalfSpace n => (x.1 : EuclideanSpace ℝ (Fin n))) ∘
        (Subtype.val : ↥s → EuclideanHalfSpace n)) := by
    rintro s rfl
    exact isOpenEmbedding_interior_halfSpace
  exact nonempty_orientation_of_isOpenEmbedding _ (key _ manifoldInterior_eq_compl_boundary)

/-- **Non-example (a closed surface).**  The Klein bottle, the quotient of `S¹ × ℝ` by the
identifications `(z, t) ∼ (z⁻¹, t + 1)`, is a compact surface without boundary, and it is not
orientable. -/
theorem isEmpty_orientation_kleinBottle :
    CompactSpace (MappingTorusB (Homeomorph.inv Circle)) ∧
      IsTopologicalManifold 2 (MappingTorusB (Homeomorph.inv Circle)) ∧
      boundary 2 (MappingTorusB (Homeomorph.inv Circle)) = ∅ ∧
      IsEmpty (Orientation 2 (MappingTorusB (Homeomorph.inv Circle))) := by
  refine ⟨inferInstance, isTopologicalManifold_kleinBottle,
    boundary_eq_empty_of_forall_exists_chart exists_chart_kleinBottle, ?_⟩
  rw [← not_nonempty_iff, nonempty_orientation_iff_nonempty_rOrientation exists_chart_kleinBottle,
    not_nonempty_iff]
  exact isEmpty_rOrientation_kleinBottle

/-- **Non-example.**  A one-point space is not orientable in a positive dimension: the point is
not a boundary point, and no neighbourhood of it is homeomorphic to `ℝⁿ`. -/
theorem isEmpty_orientation_punit (n : ℕ) [NeZero n] : IsEmpty (Orientation n PUnit.{1}) := by
  refine ⟨fun o => ?_⟩
  have hne : (EuclideanSpace.single (0 : Fin n) (1 : ℝ) : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    intro h
    have h1 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin n) => (v : Fin n → ℝ)) h) 0
    simp at h1
  -- the point is not a boundary point: the half-space has no isolated point
  have hpt : PUnit.unit ∈ manifoldInterior n PUnit.{1} := by
    rw [manifoldInterior_eq_compl_boundary]
    rintro ⟨Φ, hΦ, -⟩
    have htarget : Φ.target = {Φ PUnit.unit} := by
      ext p
      constructor
      · intro hp
        rw [← Φ.right_inv hp]
        rfl
      · rintro rfl
        exact Φ.map_source hΦ
    have hopen : IsOpen ({Φ PUnit.unit} : Set (EuclideanHalfSpace n)) := htarget ▸ Φ.open_target
    obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.1 hopen
    have hmem : (Φ PUnit.unit).1 ∈ U := by
      have : Φ PUnit.unit ∈ Subtype.val ⁻¹' U := by
        rw [hUeq]
        rfl
      exact this
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU _ hmem
    set q : EuclideanSpace ℝ (Fin n) :=
      (Φ PUnit.unit).1 + EuclideanSpace.single (0 : Fin n) (ε / 2) with hq
    have hq0 : 0 ≤ q 0 := by
      have h0 : 0 ≤ (Φ PUnit.unit).1 0 := (Φ PUnit.unit).2
      simp only [hq, PiLp.add_apply, PiLp.single_apply, if_true]
      linarith
    have hqU : q ∈ U := hball (by
      rw [mem_ball, hq, dist_self_add_left, PiLp.norm_single, Real.norm_eq_abs,
        abs_of_pos (half_pos hε)]
      exact half_lt_self hε)
    have hqeq : (⟨q, hq0⟩ : EuclideanHalfSpace n) ∈ ({Φ PUnit.unit} : Set _) := by
      rw [← hUeq]
      exact hqU
    have h2 : q = (Φ PUnit.unit).1 := congrArg Subtype.val hqeq
    have h3 : EuclideanSpace.single (0 : Fin n) (ε / 2) = 0 := by
      rw [hq] at h2
      exact add_eq_left.1 h2
    have h4 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin n) => (v : Fin n → ℝ)) h3) 0
    simp at h4
    linarith
  -- no chart of a one-point space is onto `ℝⁿ`
  obtain ⟨e, -, het, -⟩ := o.locally_consistent ⟨PUnit.unit, hpt⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ e.target := het ▸ mem_univ _
  have h1 : EuclideanSpace.single (0 : Fin n) (1 : ℝ) ∈ e.target := het ▸ mem_univ _
  exact hne (e.symm.injOn h1 h0 (Subsingleton.elim _ _))

/-- **Property (dimension `0`).**  A space with an orientation in dimension `0` is discrete:
every point has a neighbourhood homeomorphic to the one-point space `ℝ⁰`. -/
theorem isOpen_singleton_of_orientation_zero {M : Type} [TopologicalSpace M]
    (o : Orientation 0 M) (x : M) : IsOpen ({x} : Set M) := by
  have hx : x ∈ manifoldInterior 0 M := by
    rw [manifoldInterior_zero]
    exact mem_univ x
  have hopen : IsOpen (manifoldInterior 0 M) := by
    rw [manifoldInterior_zero]
    exact isOpen_univ
  obtain ⟨e, he, -⟩ := o.locally_consistent ⟨x, hx⟩
  have hsource : e.source = {⟨x, hx⟩} := by
    ext y
    constructor
    · intro hy
      exact e.injOn hy he (Subsingleton.elim _ _)
    · rintro rfl
      exact he
  have himage : ({x} : Set M) = Subtype.val '' e.source := by
    rw [hsource, image_singleton]
  rw [himage]
  exact hopen.isOpenMap_subtype_val _ e.open_source

/-- **Non-example (dimension `0`).**  The real line has no orientation in dimension `0`: it is
not discrete. -/
theorem isEmpty_orientation_zero_real : IsEmpty (Orientation 0 ℝ) := by
  refine ⟨fun o => ?_⟩
  have h := isOpen_singleton_of_orientation_zero o (0 : ℝ)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h 0 rfl
  have hmem : ε / 2 ∈ ({0} : Set ℝ) := hball (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  have h0 : ε / 2 = 0 := hmem
  linarith

end Examples

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold I 1 M] [BoundarylessManifold I M] {n : ℕ}

/-- **Property (link with `Manifold.Orientation`).**  The orientations of a smooth manifold without
boundary, of dimension `n ≠ 0`, are the orientations of its tangent spaces.  To an orientation `o`
of the tangent spaces belongs the orientation whose class at every point is that of the chains
which represent `o` there, simplices of a chart around the point with positive frames, and every
orientation belongs to exactly one `o`. -/
theorem exists_bijective_tangentOrientation (hn : Module.finrank ℝ E = n) (h0 : n ≠ 0) :
    ∃ Φ : Manifold.Orientation I M → Orientation n M, Function.Bijective Φ ∧
      ∀ o (x : ↥(manifoldInterior n M)), ∃ z : singularChain M n, Manifold.IsLocalCycleAt o z x ∧
        relChainClass {(x : M)}ᶜ n z = (homologyAlong.map ℤ Subtype.val continuous_subtype_val
          Subtype.val_injective x n).hom ((Φ o).toFun x).val := by
  subst hn
  exact ⟨SharedLemmasB.UnderlyingManifold.topOrientation h0,
    SharedLemmasB.UnderlyingManifold.bijective_topOrientation h0, fun o x =>
      Published3.exists_isLocalCycleAt_of_hasSimplexClass
        (SharedLemmasB.UnderlyingManifold.hasSimplexClass_topOrientation h0 o x)⟩

end Smooth

end TopManifold
