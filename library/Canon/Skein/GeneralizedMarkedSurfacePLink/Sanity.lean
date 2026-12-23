import Canon.Lemmas.MarkedSurface.HalfPlanePLink
import Canon.Skein.GeneralizedMarkedSurfacePLink
import Canon.Skein.MarkedSurfaceCurve.Sanity

/-!
# Tests for `Skein.PointedSurface.IsPLink`

* Properties: a `P`-link is continuous and injective on the interior of its source; the points
  of the source sent into `P` are exactly the boundary points; the condition depends on the
  surface only through its set of marked points. Since the source is compact, the embedding
  condition on the interior holds as soon as the map is injective there: a `P`-link is an
  immersion which is injective on the interior, sends the interior off `P` and the boundary
  into `P`.
* Link with `Skein.MarkedSurface.IsCurve`: when the marked points lie on the boundary and the
  source is connected, the `P`-links are the curves which are injective on the interior of
  their source.
* Examples in the closed half-plane: the half circle from `south` to `north`, a `P`-arc; the
  circle about `(1, 0)` run once from the origin to the origin, a `P`-arc whose two ends are at
  the same marked point; the round circle about `(2, 0)`, a `P`-knot, also when its centre, an
  interior point of the half-plane, is marked; the half circle and the boundary segment
  together, a `P`-link with two components; the empty `P`-link.
* Non-examples: a round circle run twice, which is not injective; the half circle when an end
  is not marked; the boundary segment when the origin in its middle is marked; the half circle
  taken twice; a map of a point.
-/

namespace Skein.PointedSurface.PLinkSanity

open Manifold Set
open scoped Manifold ContDiff Real

section Properties

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {C : Type*} [TopologicalSpace C] [T2Space C] [CompactSpace C]
  [ChartedSpace H C] [IsManifold J ∞ C] {α : C → F}

/-- A `P`-link is a continuous map. -/
theorem continuous_of_isPLink {S : PointedSurface F} (h : S.IsPLink J α) :
    Continuous α :=
  h.2.1.continuous

/-- A `P`-link is injective on the interior of its source. -/
theorem injOn_interior_of_isPLink {S : PointedSurface F} (h : S.IsPLink J α) :
    InjOn α (J.interior C) := fun c hc c' hc' hcc' =>
  congrArg Subtype.val (h.2.2.2.1.injective (a₁ := ⟨c, hc⟩) (a₂ := ⟨c', hc'⟩) hcc')

/-- The points of the source of a `P`-link which are sent into `P` are exactly its boundary
points. -/
theorem preimage_marked_eq_boundary {S : PointedSurface F} (h : S.IsPLink J α) :
    α ⁻¹' (S.marked : Set F) = J.boundary C := by
  ext c
  refine ⟨fun hc => ?_, fun hc => h.2.2.2.2.2 c hc⟩
  by_contra hb
  rw [← J.compl_interior, mem_compl_iff, not_not] at hb
  exact h.2.2.2.2.1 c hb hc

/-- **Injectivity suffices.** The source being compact, a map is a `P`-link exactly when it is
an immersion of a one-dimensional manifold which is injective on the interior of its source,
sends the interior off `P` and sends the boundary into `P`: its restriction to the interior is
then an embedding. -/
theorem isPLink_iff_injOn (S : PointedSurface F) :
    S.IsPLink J α ↔ Module.finrank ℝ E = 1 ∧ ContMDiff J (𝓡∂ 2) ∞ α ∧
      (∀ c, Function.Injective (mfderiv J (𝓡∂ 2) α c)) ∧ InjOn α (J.interior C) ∧
      (∀ c ∈ J.interior C, α c ∉ S.marked) ∧ ∀ c ∈ J.boundary C, α c ∈ S.marked := by
  refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, injOn_interior_of_isPLink h, h.2.2.2.2⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩⟩
  refine Topology.isEmbedding_restrict_of_injOn h.2.1.continuous h.2.2.2.1 fun c hc u hu hcu => ?_
  have hc' : c ∈ J.boundary C := by rwa [← J.compl_interior]
  exact h.2.2.2.2.1 u hu (hcu ▸ h.2.2.2.2.2 c hc')

/-- Being a `P`-link depends on the generalized marked surface only through its set of marked
points, and not on the orientation. -/
theorem isPLink_iff_of_marked_eq {S S' : PointedSurface F} (h : S.marked = S'.marked) :
    S.IsPLink J α ↔ S'.IsPLink J α := by
  unfold IsPLink
  rw [h]

/-- **Link with `Skein.MarkedSurface.IsCurve`.** When the marked points lie on the boundary and
the source is connected, the `P`-links are the curves of the marked surface which are injective
on the interior of their source. -/
theorem isPLink_iff_isCurve_and_injOn [ConnectedSpace C] {B : Set F} (S' : MarkedSurface F B)
    (S : PointedSurface F) (hB : (S.marked : Set F) = B) :
    S.IsPLink J α ↔ S'.IsCurve J α ∧ InjOn α (J.interior C) := by
  have key : ∀ p : F, p ∈ S.marked ↔ p ∈ B := fun p => by rw [← hB]; exact Finset.mem_coe.symm
  rw [isPLink_iff_injOn]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨h1, h2, h3, fun c hc => (key _).1 (h6 c hc), fun c hc hm => h5 c hc ((key _).2 hm)⟩,
      h4⟩
  · rintro ⟨⟨h1, h2, h3, h6, h5⟩, h4⟩
    exact ⟨h1, h2, h3, h4, fun c hc hm => h5 c hc ((key _).1 hm), fun c hc => (key _).2 (h6 c hc)⟩

/-- A constant map of a non-empty source is not a `P`-link: its differential is zero. -/
theorem not_isPLink_const [Nonempty C] (S : PointedSurface F) (q : F) :
    ¬ S.IsPLink J (fun _ : C => q) := by
  intro h
  obtain ⟨c⟩ := (inferInstance : Nonempty C)
  have hE : Nontrivial E := by
    by_contra hE
    rw [not_nontrivial_iff_subsingleton] at hE
    have h0 := Module.finrank_zero_of_subsingleton (R := ℝ) (M := E)
    have h1 := h.1
    omega
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hinj := h.2.2.1 c
  rw [mfderiv_const] at hinj
  exact hv (hinj (a₁ := v) (a₂ := (0 : E)) rfl)

end Properties

section HalfPlane

open Manifold.HalfPlane

attribute [local instance] HalfPlane.t2Space HalfPlane.secondCountableTopology

/-- Membership in the marked points of a generalized marked surface with a given set of marked
points. -/
theorem mem_marked_iff {S : PointedSurface (EuclideanHalfSpace 2)}
    {B : Set (EuclideanHalfSpace 2)} (h : (S.marked : Set (EuclideanHalfSpace 2)) = B)
    (p : EuclideanHalfSpace 2) : p ∈ S.marked ↔ p ∈ B := by
  rw [← h]
  exact Finset.mem_coe.symm

/-- **Example.** In the closed half-plane with the marked points `south` and `north`, the half
circle from `south` to `north` is a `P`-link, a `P`-arc. -/
theorem isPLink_semicircle (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {south, north}) :
    S.IsPLink (𝓡∂ 1) semicircle := by
  rw [isPLink_iff_injOn]
  refine ⟨by simp, contMDiff_semicircle, injective_mfderiv_semicircle,
    injective_semicircle.injOn, fun t ht hm => ?_, fun t ht => ?_⟩
  · obtain ⟨ht0, ht1⟩ := (mem_interior_Icc_iff t).1 ht
    rcases (mem_marked_iff h _).1 hm with h1 | h1
    · rw [← semicircle_bot] at h1
      rw [injective_semicircle h1] at ht0
      exact lt_irrefl _ ht0
    · rw [mem_singleton_iff, ← semicircle_top] at h1
      rw [injective_semicircle h1] at ht1
      exact lt_irrefl _ ht1
  · rw [boundary_Icc] at ht
    rw [mem_marked_iff h]
    rcases ht with rfl | rfl
    · rw [semicircle_bot]
      exact mem_insert _ _
    · rw [semicircle_top]
      exact mem_insert_of_mem _ rfl

/-- **Non-example.** When `south` alone is marked, the half circle is not a `P`-link: its end
`north` is not marked. -/
theorem not_isPLink_semicircle_of_north_notMem
    (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {south}) :
    ¬ S.IsPLink (𝓡∂ 1) semicircle := fun hl => by
  have h1 := hl.2.2.2.2.2 ⊤ (by rw [boundary_Icc]; exact mem_insert_of_mem _ rfl)
  rw [semicircle_top, mem_marked_iff h, mem_singleton_iff] at h1
  exact south_ne_north h1.symm

/-- **Example.** In the closed half-plane with the origin as its marked point, the circle of
radius one about `(1, 0)` run once from the origin to the origin is a `P`-link: a `P`-arc whose
two ends are at the same marked point. It is not injective, only injective away from its
ends. -/
theorem isPLink_tangentArc (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {origin}) :
    S.IsPLink (𝓡∂ 1) tangentArc := by
  rw [isPLink_iff_injOn]
  refine ⟨by simp, contMDiff_tangentArc, injective_mfderiv_tangentArc,
    fun s hs t ht hst => ?_, fun t ht hm => ?_, fun t ht => ?_⟩
  · exact injOn_tangentArc ((mem_interior_Icc_iff s).1 hs) ((mem_interior_Icc_iff t).1 ht) hst
  · obtain ⟨ht0, ht1⟩ := (mem_interior_Icc_iff t).1 ht
    rw [mem_marked_iff h, mem_singleton_iff, tangentArc_eq_origin_iff] at hm
    rcases hm with rfl | rfl
    · exact lt_irrefl _ ht0
    · exact lt_irrefl _ ht1
  · rw [boundary_Icc] at ht
    rw [mem_marked_iff h, mem_singleton_iff, tangentArc_eq_origin_iff]
    exact ht

/-- **Example.** The round circle of radius one about `(2, 0)` is a `P`-link, a `P`-knot, when
its centre is the marked point: a marked point may lie in the interior of the surface. -/
theorem isPLink_roundCircle_center (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {center 2 one_le_two}) :
    S.IsPLink (𝓡 1) (roundCircle 2 one_le_two) := by
  rw [isPLink_iff_injOn]
  refine ⟨by simp, contMDiff_roundCircle 2 one_le_two, injective_mfderiv_roundCircle 2 one_le_two,
    (injective_roundCircle 2 one_le_two).injOn, fun z _ hm => ?_, fun z hz => ?_⟩
  · rw [mem_marked_iff h, mem_singleton_iff] at hm
    exact roundCircle_ne_center 2 one_le_two z hm
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hz
    exact hz.elim

/-- **Non-example.** A round circle run twice is not a `P`-link, whatever the marked points are:
it is not injective. -/
theorem not_isPLink_doubleCircle (S : PointedSurface (EuclideanHalfSpace 2)) :
    ¬ S.IsPLink (𝓡 1) (doubleCircle 2 one_le_two) := fun h => by
  have h1 := injOn_interior_of_isPLink h
  rw [ModelWithCorners.interior_eq_univ, injOn_univ] at h1
  exact not_injective_doubleCircle 2 one_le_two h1

/-- **Non-example.** When the origin, a point in the middle of the boundary segment, is marked,
the boundary segment is not a `P`-link. -/
theorem not_isPLink_boundarySegment_of_origin_mem
    (S : PointedSurface (EuclideanHalfSpace 2)) (h : origin ∈ S.marked) :
    ¬ S.IsPLink (𝓡∂ 1) boundarySegment := fun hl =>
  hl.2.2.2.2.1 ⟨1 / 2, by norm_num, by norm_num⟩
    ((mem_interior_Icc_iff _).2 ⟨by norm_num, by norm_num⟩) (by rw [boundarySegment_half]; exact h)

/-- **Non-example.** A map of a point is not a `P`-link: the source of a `P`-link has dimension
one. -/
theorem not_isPLink_point (S : PointedSurface (EuclideanHalfSpace 2)) :
    ¬ S.IsPLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) (fun _ : EuclideanSpace ℝ (Fin 0) => origin) :=
  not_isPLink_const S origin

/-- **Example.** In the closed half-plane with the marked points `south` and `north`, the half
circle and the boundary segment from `south` to `north` together are a `P`-link with two
components: they meet only at their ends. -/
theorem isPLink_sumElim_semicircle_boundarySegment
    (S : PointedSurface (EuclideanHalfSpace 2))
    (h : (S.marked : Set (EuclideanHalfSpace 2)) = {south, north}) :
    S.IsPLink (𝓡∂ 1) (Sum.elim semicircle boundarySegment) := by
  have hsm : ContMDiff (𝓡∂ 1) (𝓡∂ 2) ∞ (Sum.elim semicircle boundarySegment) :=
    contMDiff_semicircle.sumElim contMDiff_boundarySegment
  have hint : ∀ t : Icc (0 : ℝ) 1, (0 : ℝ) < t → (t : ℝ) < 1 →
      boundarySegment t ∉ ({south, north} : Set (EuclideanHalfSpace 2)) :=
    boundarySegment_notMem_pair
  rw [isPLink_iff_injOn]
  refine ⟨by simp, hsm, ?_, ?_, ?_, ?_⟩
  · rintro (t | t)
    · exact injective_mfderiv_sumElim_inl t ((hsm _).mdifferentiableAt (by simp))
        (injective_mfderiv_semicircle t)
    · exact injective_mfderiv_sumElim_inr t ((hsm _).mdifferentiableAt (by simp))
        (injective_mfderiv_boundarySegment t)
  · rw [ModelWithCorners.interior_disjointUnion]
    rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) hst
    · rw [injective_semicircle hst]
    · obtain ⟨hs0, hs1⟩ := (mem_interior_Icc_iff s).1 hs
      have hst' : semicircle s = boundarySegment t := hst
      exact absurd (hst' ▸ boundarySegment_mem_boundary t) (semicircle_notMem_boundary s hs0 hs1)
    · obtain ⟨ht0, ht1⟩ := (mem_interior_Icc_iff t).1 ht
      have hst' : boundarySegment s = semicircle t := hst
      exact absurd (hst' ▸ boundarySegment_mem_boundary s) (semicircle_notMem_boundary t ht0 ht1)
    · rw [injective_boundarySegment hst]
  · rw [ModelWithCorners.interior_disjointUnion]
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) hm
    · exact (isPLink_semicircle S h).2.2.2.2.1 t ht hm
    · obtain ⟨ht0, ht1⟩ := (mem_interior_Icc_iff t).1 ht
      exact hint t ht0 ht1 ((mem_marked_iff h _).1 hm)
  · rw [ModelWithCorners.boundary_disjointUnion]
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact (isPLink_semicircle S h).2.2.2.2.2 t ht
    · rw [boundary_Icc] at ht
      rw [mem_marked_iff h]
      rcases ht with rfl | rfl
      · change boundarySegment ⊥ ∈ _
        rw [boundarySegment_bot]
        exact mem_insert _ _
      · change boundarySegment ⊤ ∈ _
        rw [boundarySegment_top]
        exact mem_insert_of_mem _ rfl

/-- **Non-example.** The half circle taken twice is not a `P`-link: the two components have the
same interior points. -/
theorem not_isPLink_sumElim_semicircle_semicircle
    (S : PointedSurface (EuclideanHalfSpace 2)) :
    ¬ S.IsPLink (𝓡∂ 1) (Sum.elim semicircle semicircle) := fun h => by
  have hmid : (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1) ∈
      (𝓡∂ 1).interior (Icc (0 : ℝ) 1) :=
    (mem_interior_Icc_iff _).2 ⟨by norm_num, by norm_num⟩
  have h1 := injOn_interior_of_isPLink h
  rw [ModelWithCorners.interior_disjointUnion] at h1
  have h2 := h1 (Or.inl ⟨_, hmid, rfl⟩) (Or.inr ⟨_, hmid, rfl⟩) rfl
  exact Sum.inl_ne_inr h2

end HalfPlane

section Empty

attribute [local instance] HalfPlane.t2Space HalfPlane.secondCountableTopology
  ChartedSpace.empty

/-- **Example.** The map of the empty manifold is a `P`-link: the empty `P`-link. -/
theorem isPLink_empty (S : PointedSurface (EuclideanHalfSpace 2)) :
    S.IsPLink (𝓡 1) (fun e : Empty => (e.elim : EuclideanHalfSpace 2)) := by
  rw [isPLink_iff_injOn]
  exact ⟨by simp, fun e => e.elim, fun e => e.elim, fun e => e.elim, fun e => e.elim,
    fun e => e.elim⟩

end Empty

end Skein.PointedSurface.PLinkSanity
