import Canon.Lemmas.MarkedSurface.HalfPlaneDiscs
import Canon.Lemmas.Topology.SumComponent
import Canon.Skein.GeneralizedMarkedSurfaceEssentialPLink
import Canon.Skein.GeneralizedMarkedSurfacePLink.Sanity
import Canon.Skein.MarkedSurfaceContractibleArc

/-!
# Tests for `Skein.PointedSurface.IsEssentialPLink`

* Properties: an essential `P`-link is a `P`-link; a `P`-link with empty source is essential;
  the condition depends on the surface only through its marked points, and a `P`-link which is
  essential stays essential when marked points are added off the link.
* Arcs: a `P`-arc with two different ends is essential, in every generalized marked surface,
  because the boundary circle of a disc is not an arc. So a component which is not essential is
  a `P`-knot or a `P`-arc with both ends at one marked point, as the source says.
* Link with `Skein.MarkedSurface.IsContractibleArc`: a contractible arc of a marked surface is
  never an essential `P`-link.
* Examples in the closed half-plane: the half circle from `south` to `north`; the round circle
  about `(2, 0)` when its centre is marked, since every disc bounded by this circle contains the
  centre; the half circle and the boundary segment together, a link whose two components bound
  no disc although their union is the boundary circle of a half disc without marked point in its
  interior; the empty `P`-link.
* Non-examples: the circle about `(1, 0)` from the origin to the origin, a `P`-arc with both ends
  at the marked point which bounds a disc whose interior contains no marked point, the marked
  point being on the disc; a round circle which bounds a disc without marked point in its
  interior, a trivial knot; two round circles, the first bounding such a disc and the second
  going around the marked point; a constant map, which is not a `P`-link.
-/

namespace Skein.PointedSurface.EssentialPLinkSanity

open Manifold Set Metric
open scoped Manifold ContDiff Real

section Properties

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {C : Type*} [TopologicalSpace C] [T2Space C] [CompactSpace C]
  [ChartedSpace H C] [IsManifold J ∞ C] {α : C → F}

/-- An essential `P`-link is a `P`-link. -/
theorem isPLink_of_isEssentialPLink {S : PointedSurface F}
    (h : S.IsEssentialPLink J α) : S.IsPLink J α :=
  h.1

/-- A `P`-link whose source is empty is essential: it has no component. -/
theorem isEssentialPLink_of_isEmpty [IsEmpty C] {S : PointedSurface F}
    (h : S.IsPLink J α) : S.IsEssentialPLink J α :=
  ⟨h, fun c => isEmptyElim c⟩

/-- Being an essential `P`-link depends on the generalized marked surface only through its set of
marked points, and not on the orientation. -/
theorem isEssentialPLink_iff_of_marked_eq {S S' : PointedSurface F}
    (h : S.marked = S'.marked) : S.IsEssentialPLink J α ↔ S'.IsEssentialPLink J α := by
  unfold IsEssentialPLink
  rw [h, PLinkSanity.isPLink_iff_of_marked_eq h]

/-- **More marked points.** A `P`-link which is essential stays essential when marked points are
added, as long as it is still a `P`-link: a disc whose interior avoids the larger set of marked
points avoids the smaller one. -/
theorem isEssentialPLink_of_marked_subset {S S' : PointedSurface F}
    (hsub : S.marked ⊆ S'.marked) (h : S.IsEssentialPLink J α) (h' : S'.IsPLink J α) :
    S'.IsEssentialPLink J α :=
  ⟨h', fun c ⟨e, he, hc, hint⟩ => h.2 c ⟨e, he, hc, fun z hz hm => hint z hz (hsub hm)⟩⟩

/-- **Arcs with two different ends are essential.** In every generalized marked surface, a
`P`-arc whose two ends are different points is an essential `P`-link: it is injective, and the
boundary circle of a disc is not an arc. So a `P`-arc which is not essential has both ends at
one marked point. -/
theorem isEssentialPLink_arc_of_ne {S : PointedSurface F} {α : Icc (0 : ℝ) 1 → F}
    (h : S.IsPLink (𝓡∂ 1) α) (hne : α ⊥ ≠ α ⊤) : S.IsEssentialPLink (𝓡∂ 1) α := by
  have hb : ∀ t : Icc (0 : ℝ) 1, α t ∈ S.marked ↔ t = ⊥ ∨ t = ⊤ := fun t => by
    have h1 := PLinkSanity.preimage_marked_eq_boundary h
    rw [boundary_Icc] at h1
    exact Set.ext_iff.1 h1 t
  have hint : ∀ t : Icc (0 : ℝ) 1, α t ∉ S.marked → t ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1) :=
    fun t ht => by
      rw [← (𝓡∂ 1).compl_boundary]
      exact fun hbd => ht (h.2.2.2.2.2 t hbd)
  have hinj : Function.Injective α := by
    intro s t hst
    by_cases hs : α s ∈ S.marked
    · have ht : α t ∈ S.marked := hst ▸ hs
      rcases (hb s).1 hs with rfl | rfl <;> rcases (hb t).1 ht with rfl | rfl
      · rfl
      · exact absurd hst hne
      · exact absurd hst.symm hne
      · rfl
    · have ht : α t ∉ S.marked := hst ▸ hs
      exact PLinkSanity.injOn_interior_of_isPLink h (hint s hs) (hint t ht) hst
  refine ⟨h, fun c => ?_⟩
  rintro ⟨e, he, hcirc, -⟩
  rw [PreconnectedSpace.connectedComponent_eq_univ c] at hcirc
  exact Topology.image_unit_circle_ne_image_of_injOn isCompact_univ
    h.2.1.continuous.continuousOn hinj.injOn continuous_subtype_val.continuousOn
    Subtype.val_injective.injOn he.continuous he.injective hcirc

/-- **Link with `Skein.MarkedSurface.IsContractibleArc`.** When the marked points lie on the
boundary, a contractible arc of the marked surface is not an essential `P`-link: the disc which
it cuts out has no marked point in its interior. -/
theorem not_isEssentialPLink_of_isContractibleArc [ConnectedSpace C] {B : Set F}
    {S' : MarkedSurface F B} (S : PointedSurface F) (hB : (S.marked : Set F) = B)
    (h : S'.IsContractibleArc J α) : ¬ S.IsEssentialPLink J α := fun hl => by
  obtain ⟨-, ⟨c, hc⟩, -, p, -, hp, e, he, hcirc, hdisc⟩ := h
  refine hl.2 c ⟨e, he, ?_, fun z hz hm => ?_⟩
  · rw [PreconnectedSpace.connectedComponent_eq_univ c, image_univ, hcirc]
  · have hm' : e z ∈ B := by
      rw [← hB]
      exact Finset.mem_coe.2 hm
    have h1 : α c ∈ e '' {z | ‖(z : ℂ)‖ = 1} := hcirc ▸ mem_range_self c
    obtain ⟨w, hw, hwc⟩ := h1
    have h2 : e z = e w := by rw [hdisc z hm', hwc, hp c hc]
    rw [he.injective h2] at hz
    exact absurd hw hz.ne

end Properties

section HalfPlane

open Manifold.HalfPlane PLinkSanity

attribute [local instance] HalfPlane.t2Space HalfPlane.secondCountableTopology

/-- **Example.** In the closed half-plane with the marked points `south` and `north`, the half
circle from `south` to `north` is an essential `P`-link. -/
theorem isEssentialPLink_semicircle (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {south, north}) :
    S.IsEssentialPLink (𝓡∂ 1) semicircle :=
  isEssentialPLink_arc_of_ne (isPLink_semicircle S h) (by
    rw [semicircle_bot, semicircle_top]
    exact south_ne_north)

/-- **Non-example.** In the closed half-plane with the origin as its marked point, the circle of
radius one about `(1, 0)` run once from the origin to the origin is a `P`-link which is not
essential: this `P`-arc bounds the disc of radius one about `(1, 0)`, and the marked point is on
the boundary circle of that disc, not in its interior. -/
theorem not_isEssentialPLink_tangentArc (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {origin}) :
    S.IsPLink (𝓡∂ 1) tangentArc ∧ ¬ S.IsEssentialPLink (𝓡∂ 1) tangentArc := by
  refine ⟨isPLink_tangentArc S h, fun hl => ?_⟩
  refine hl.2 ⊥ ⟨disc 1 le_rfl, isEmbedding_disc 1 le_rfl, ?_, fun z hz hm => ?_⟩
  · rw [PreconnectedSpace.connectedComponent_eq_univ, image_univ, image_disc_sphere_one]
  · rw [mem_marked_iff h, mem_singleton_iff] at hm
    exact disc_one_ne_origin hz hm

/-- **Non-example.** A round circle which bounds a disc without marked point in its interior, a
trivial knot, is not an essential `P`-link. -/
theorem not_isEssentialPLink_roundCircle (S : PointedSurface (EuclideanHalfSpace 2))
    {a : ℝ} (ha : 1 ≤ a)
    (h : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ < 1 → disc a ha z ∉ S.marked) :
    ¬ S.IsEssentialPLink (𝓡 1) (roundCircle a ha) := fun hl =>
  hl.2 1 ⟨disc a ha, isEmbedding_disc a ha, by
    rw [PreconnectedSpace.connectedComponent_eq_univ, image_univ, image_disc_sphere], h⟩

/-- **Non-example.** When the origin is the only marked point, the round circle about `(2, 0)`
is not an essential `P`-link. -/
theorem not_isEssentialPLink_roundCircle_origin
    (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {origin}) :
    ¬ S.IsEssentialPLink (𝓡 1) (roundCircle 2 one_le_two) :=
  not_isEssentialPLink_roundCircle S one_le_two fun z _ hm => by
    rw [mem_marked_iff h, mem_singleton_iff] at hm
    have h1 := (val_disc_zero_mem_Icc 2 one_le_two z).1
    rw [hm, val_origin_zero] at h1
    norm_num at h1

/-- **Example.** When its centre is the marked point, the round circle about `(2, 0)` is an
essential `P`-link: every disc bounded by this circle contains the centre in its interior. -/
theorem isEssentialPLink_roundCircle_center
    (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {center 2 one_le_two}) :
    S.IsEssentialPLink (𝓡 1) (roundCircle 2 one_le_two) := by
  refine ⟨isPLink_roundCircle_center S h, fun c => ?_⟩
  rintro ⟨e, he, hcirc, hint⟩
  rw [PreconnectedSpace.connectedComponent_eq_univ, image_univ] at hcirc
  obtain ⟨z, hz, hzc⟩ :=
    exists_eq_center_of_image_sphere_eq 2 one_le_two he.continuous he.injective hcirc
  exact hint z hz ((mem_marked_iff h _).2 hzc)

/-- **Example: the condition is on each component.** In the closed half-plane with the marked
points `south` and `north`, the half circle and the boundary segment together are an essential
`P`-link: neither of the two arcs bounds a disc, although their union is the boundary circle of
the half disc, which has no marked point in its interior. -/
theorem isEssentialPLink_sumElim_semicircle_boundarySegment
    (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {south, north}) :
    S.IsEssentialPLink (𝓡∂ 1) (Sum.elim semicircle boundarySegment) := by
  refine ⟨isPLink_sumElim_semicircle_boundarySegment S h, ?_⟩
  rintro (t | t) ⟨e, he, hcirc, -⟩
  · rw [connectedComponent_sumInl, image_image,
      PreconnectedSpace.connectedComponent_eq_univ] at hcirc
    exact Topology.image_unit_circle_ne_image_of_injOn isCompact_univ
      contMDiff_semicircle.continuous.continuousOn injective_semicircle.injOn
      continuous_subtype_val.continuousOn Subtype.val_injective.injOn he.continuous he.injective
      hcirc
  · rw [connectedComponent_sumInr, image_image,
      PreconnectedSpace.connectedComponent_eq_univ] at hcirc
    exact Topology.image_unit_circle_ne_image_of_injOn isCompact_univ
      contMDiff_boundarySegment.continuous.continuousOn injective_boundarySegment.injOn
      continuous_subtype_val.continuousOn Subtype.val_injective.injOn he.continuous he.injective
      hcirc

/-- **Non-example: one component suffices.** In the closed half-plane with the marked point
`(5, 0)`, the round circles about `(2, 0)` and about `(5, 0)` together are not an essential
`P`-link: the first circle bounds a disc without marked point, although the second circle, which
goes around the marked point, bounds no such disc. -/
theorem not_isEssentialPLink_sumElim_roundCircle
    (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {center 5 (by norm_num)}) :
    ¬ S.IsEssentialPLink (𝓡 1)
      (Sum.elim (roundCircle 2 one_le_two) (roundCircle 5 (by norm_num))) := fun hl => by
  refine hl.2 (Sum.inl 1) ⟨disc 2 one_le_two, isEmbedding_disc 2 one_le_two, ?_,
    fun z _ hm => ?_⟩
  · rw [connectedComponent_sumInl, image_image, PreconnectedSpace.connectedComponent_eq_univ,
      image_univ, image_disc_sphere]
    rfl
  · rw [mem_marked_iff h, mem_singleton_iff] at hm
    have h1 := (val_disc_zero_mem_Icc 2 one_le_two z).2
    have h2 := (val_disc_zero_mem_Icc 5 (by norm_num) ⟨0, by simp⟩).1
    rw [hm] at h1
    change 5 - 1 ≤ (center 5 (by norm_num)).val 0 at h2
    linarith

/-- **Non-example.** A constant map of the interval is not an essential `P`-link: it is not a
`P`-link. -/
theorem not_isEssentialPLink_const (S : PointedSurface (EuclideanHalfSpace 2)) :
    ¬ S.IsEssentialPLink (𝓡∂ 1) (fun _ : Icc (0 : ℝ) 1 => origin) := fun hl =>
  not_isPLink_const S origin hl.1

end HalfPlane

section Empty

attribute [local instance] HalfPlane.t2Space HalfPlane.secondCountableTopology
  ChartedSpace.empty

/-- **Example.** The empty `P`-link is essential, as the source lays down. -/
theorem isEssentialPLink_empty (S : PointedSurface (EuclideanHalfSpace 2)) :
    S.IsEssentialPLink (𝓡 1) (fun e : Empty => (e.elim : EuclideanHalfSpace 2)) :=
  isEssentialPLink_of_isEmpty (PLinkSanity.isPLink_empty S)

end Empty

end Skein.PointedSurface.EssentialPLinkSanity
