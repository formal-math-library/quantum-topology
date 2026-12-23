/-
Tests for gluing two boundary edges of an oriented surface.
-/
import Canon.Surface.EdgeGluing
import Canon.Surface.PuncturedBordered.Sanity
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Manifold.HalfSpaceInverse
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Surface.HalfPlanesGluing
import Canon.Lemmas.Surface.IntervalCircle
import Canon.Lemmas.Surface.PuncturedBorderedSum
import Canon.Manifold.Orientation.ModelChange
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Tests for `Surface.IsEdgeGluing`

The example is the plane, glued from two closed half-planes along their boundary lines: two
ideal monogons, which form a punctured bordered surface, glued along their edges give the sphere
minus a point.  The gluing is compatible with the orientations exactly when the two half-planes
carry the same orientation and the plane carries that orientation too; the plane may be charted
over the half-plane, so that both surfaces have the same model.  The identity of a surface is
not an edge gluing, neither is a map that lays two half-planes on top of each other, and an edge
is never glued to itself.

In general the projection of an edge gluing is onto and never injective; its fibres are single
points off the two edges and pairs of points, one on each edge, along them; the two edges are
disjoint closed connected subsets of the boundary and their common image is a closed arc; the
glued surface is the quotient of the surface by the identification, and it is determined up to
homeomorphism by that identification; off the arc it is the surface minus the two edges.  The
notion is symmetric in the two edges, it determines the orientation on either side from the
other one, it fails when one orientation is reversed, and it is carried along
orientation-preserving diffeomorphisms on both sides, also when they change the model.

The surface that is glued is a punctured bordered surface.  For a surface charted over the
half-plane this is `Surface.IsPuncturedBordered` for its own charts and its own orientation, and
an edge gluing is then what the sources describe: two different boundary edges of a punctured
bordered surface and a smooth, orientation-preserving quotient map that identifies the one with
the other and nothing else.  The surface is Hausdorff and not compact, and the two edges are not
compact: the boundary circles of a compact surface are never glued by an edge gluing, and neither
are the two end points of a closed interval, which the wrapping map onto the circle identifies.

For Hausdorff surfaces modelled on the half-plane, as in the sources, the arc along which the
two edges are glued lies in the interior of the glued surface, the boundary of the glued surface
is the image of the rest of the boundary, and every boundary edge that is not glued is carried
onto a boundary edge of the glued surface.  If the glued surface is Hausdorff too, the
projection is a closed map, the arc is a homeomorphic copy of either edge, and the
identification of the two edges that the projection determines is a homeomorphism between them.
-/

namespace Surface.EdgeGluingSanity

universe u

open scoped Manifold ContDiff
open Set Module

section General

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*}
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} {S₀ : Type u} [TopologicalSpace S₀]
  [ChartedSpace H₀ S₀] [IsManifold I₀ ∞ S₀]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]
  {o₀ : Manifold.Orientation I₀ S₀} {o : Manifold.Orientation I S} {a b : Set S₀} {pr : S₀ → S}

/-- The projection of an edge gluing is onto: every point of the glued surface comes from the
surface that is glued. -/
theorem surjective_of_isEdgeGluing (h : IsEdgeGluing o₀ o a b pr) : Function.Surjective pr :=
  h.2.2.2.2.2.1.surjective

/-- The projection of an edge gluing is continuous. -/
theorem continuous_of_isEdgeGluing (h : IsEdgeGluing o₀ o a b pr) : Continuous pr :=
  h.2.2.2.2.2.1.continuous

/-- The two glued edges are nonempty and connected. -/
theorem isConnected_of_isEdgeGluing (h : IsEdgeGluing o₀ o a b pr) :
    IsConnected a ∧ IsConnected b := by
  obtain ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, -⟩ := h
  exact ⟨isConnected_connectedComponentIn_iff.2 hx, isConnected_connectedComponentIn_iff.2 hy⟩

/-- The two glued edges lie on the boundary of the surface. -/
theorem subset_boundary_of_isEdgeGluing (h : IsEdgeGluing o₀ o a b pr) :
    a ⊆ I₀.boundary S₀ ∧ b ⊆ I₀.boundary S₀ := by
  obtain ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, -⟩ := h
  exact ⟨connectedComponentIn_subset _ _, connectedComponentIn_subset _ _⟩

/-- The two glued edges have no point in common. -/
theorem disjoint_of_isEdgeGluing (h : IsEdgeGluing o₀ o a b pr) : Disjoint a b := by
  obtain ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hne, -⟩ := h
  rw [Set.disjoint_left]
  intro z hza hzb
  exact hne ((connectedComponentIn_eq hza).trans (connectedComponentIn_eq hzb).symm)

/-- An edge is never glued to itself. -/
theorem not_isEdgeGluing_self : ¬ IsEdgeGluing o₀ o a a pr := fun h => by
  obtain ⟨x, hx⟩ := (isConnected_of_isEdgeGluing h).1.nonempty
  exact Set.disjoint_left.1 (disjoint_of_isEdgeGluing h) hx hx

/-- The roles of the two glued edges can be exchanged. -/
theorem isEdgeGluing_comm : IsEdgeGluing o₀ o a b pr ↔ IsEdgeGluing o₀ o b a pr := by
  have key : ∀ {a b : Set S₀}, IsEdgeGluing o₀ o a b pr → IsEdgeGluing o₀ o b a pr := by
    rintro a b ⟨ha, hb, hne, hs, ho, hq, him, hia, hib, hfib, hpb⟩
    refine ⟨hb, ha, hne.symm, hs, ho, hq, him.symm, hib, hia, fun x y hxy => ?_, hpb⟩
    rcases hfib x y hxy with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  exact ⟨key, key⟩

/-- Every point of the first edge is glued to exactly one point of the second edge, so that the
projection defines a bijection between the two edges. -/
theorem existsUnique_mem_of_isEdgeGluing (h : IsEdgeGluing o₀ o a b pr) {x : S₀} (hx : x ∈ a) :
    ∃! y, y ∈ b ∧ pr y = pr x := by
  obtain ⟨-, -, -, -, -, -, him, -, hib, -⟩ := h
  have : pr x ∈ pr '' b := him ▸ mem_image_of_mem pr hx
  obtain ⟨y, hy, hyx⟩ := this
  exact ⟨y, ⟨hy, hyx⟩, fun z hz => hib hz.1 hy (hz.2.trans hyx.symm)⟩

/-- Two different points with the same image are boundary points: nothing is identified in the
interior of the surface. -/
theorem mem_boundary_of_isEdgeGluing (h : IsEdgeGluing o₀ o a b pr) {x y : S₀}
    (hxy : pr x = pr y) (hne : x ≠ y) : x ∈ I₀.boundary S₀ ∧ y ∈ I₀.boundary S₀ := by
  obtain ⟨ha, hb⟩ := subset_boundary_of_isEdgeGluing h
  rcases h.2.2.2.2.2.2.2.2.2.1 x y hxy with h' | h' | h'
  · exact absurd h' hne
  · exact ⟨ha h'.1, hb h'.2⟩
  · exact ⟨hb h'.1, ha h'.2⟩

/-- The projection is injective away from the two glued edges. -/
theorem injOn_compl_of_isEdgeGluing (h : IsEdgeGluing o₀ o a b pr) : InjOn pr (a ∪ b)ᶜ := by
  intro x hx y hy hxy
  rcases h.2.2.2.2.2.2.2.2.2.1 x y hxy with h | h | h
  · exact h
  · exact absurd (Or.inl h.1) hx
  · exact absurd (Or.inr h.1) hx

/-- The fibre of the projection through a point of the first edge consists of exactly two
points: that point and one point of the second edge. -/
theorem preimage_eq_pair_of_isEdgeGluing (h : IsEdgeGluing o₀ o a b pr) {x : S₀} (hx : x ∈ a) :
    ∃ y ∈ b, y ≠ x ∧ pr ⁻¹' {pr x} = {x, y} := by
  obtain ⟨y, ⟨hy, hyx⟩, -⟩ := existsUnique_mem_of_isEdgeGluing h hx
  have hdis := disjoint_of_isEdgeGluing h
  refine ⟨y, hy, fun hyx' => Set.disjoint_left.1 hdis hx (hyx' ▸ hy), ?_⟩
  ext z
  simp only [mem_preimage, mem_singleton_iff, mem_insert_iff]
  constructor
  · intro hz
    rcases h.2.2.2.2.2.2.2.2.2.1 z x hz with h' | h' | h'
    · exact Or.inl h'
    · exact absurd h'.2 (Set.disjoint_left.1 hdis hx)
    · exact Or.inr (h.2.2.2.2.2.2.2.2.1 h'.1 hy (hz.trans hyx.symm))
  · rintro (rfl | rfl)
    · rfl
    · exact hyx

/-- The fibre of the projection through a point off the two edges is that point alone. -/
theorem preimage_eq_singleton_of_isEdgeGluing (h : IsEdgeGluing o₀ o a b pr) {x : S₀}
    (hx : x ∉ a ∪ b) : pr ⁻¹' {pr x} = {x} := by
  ext z
  simp only [mem_preimage, mem_singleton_iff]
  constructor
  · intro hz
    rcases h.2.2.2.2.2.2.2.2.2.1 z x hz with h' | h' | h'
    · exact h'
    · exact absurd (Or.inr h'.2) hx
    · exact absurd (Or.inl h'.2) hx
  · rintro rfl; rfl

/-- The projection of an edge gluing is never injective: something is glued. -/
theorem not_injective_of_isEdgeGluing (h : IsEdgeGluing o₀ o a b pr) :
    ¬ Function.Injective pr := by
  intro hinj
  obtain ⟨x, hx⟩ := (isConnected_of_isEdgeGluing h).1.nonempty
  obtain ⟨y, ⟨hy, hyx⟩, -⟩ := existsUnique_mem_of_isEdgeGluing h hx
  exact Set.disjoint_left.1 (disjoint_of_isEdgeGluing h) hx (hinj hyx ▸ hy)

/-- The identity map of a surface is not an edge gluing, whatever the orientations and the two
edges are. -/
theorem not_isEdgeGluing_id (o₁ o₂ : Manifold.Orientation I₀ S₀) (a b : Set S₀) :
    ¬ IsEdgeGluing o₁ o₂ a b id := fun h =>
  not_injective_of_isEdgeGluing h Function.injective_id

/-- The two glued edges are closed in the surface, and the arc along which they are glued is
closed in the glued surface. -/
theorem isClosed_of_isEdgeGluing (h : IsEdgeGluing o₀ o a b pr) :
    IsClosed a ∧ IsClosed b ∧ IsClosed (pr '' a) := by
  have hcl : IsClosed (I₀.boundary S₀) := I₀.isClosed_boundary (n := ∞) (by simp)
  have hq := h.2.2.2.2.2.1
  have him := h.2.2.2.2.2.2.1
  have hfib := h.2.2.2.2.2.2.2.2.2.1
  obtain ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, -⟩ := h
  have ha := HalfPlanes.isClosed_connectedComponentIn hcl x
  have hb := HalfPlanes.isClosed_connectedComponentIn hcl y
  refine ⟨ha, hb, ?_⟩
  rw [← hq.isClosed_preimage]
  have hpre : pr ⁻¹' (pr '' connectedComponentIn (I₀.boundary S₀) x) =
      connectedComponentIn (I₀.boundary S₀) x ∪ connectedComponentIn (I₀.boundary S₀) y := by
    ext z
    constructor
    · rintro ⟨z', hz', hzz'⟩
      rcases hfib z' z hzz' with h' | h' | h'
      · exact Or.inl (h' ▸ hz')
      · exact Or.inr h'.2
      · exact Or.inl h'.2
    · rintro (hz | hz)
      · exact ⟨z, hz, rfl⟩
      · rw [mem_preimage, him]
        exact ⟨z, hz, rfl⟩
  rw [hpre]
  exact ha.union hb

/-- An edge gluing is a map between manifolds of the same dimension, even when the two model
spaces are different. -/
theorem finrank_eq_of_isEdgeGluing (h : IsEdgeGluing o₀ o a b pr) :
    finrank ℝ E₀ = finrank ℝ E := by
  obtain ⟨x, -⟩ := (isConnected_of_isEdgeGluing h).1.nonempty
  obtain ⟨A, -, -⟩ := h.2.2.2.2.1 x
  exact A.finrank_eq

/-- The projection of an edge gluing sends interior points of the surface to interior points of
the glued surface. -/
theorem mapsTo_interior_of_isEdgeGluing (h : IsEdgeGluing o₀ o a b pr) :
    MapsTo pr (I₀.interior S₀) (I.interior S) := by
  intro x hx
  have hd : MDifferentiableAt I₀ I pr x := h.2.2.2.1.mdifferentiableAt (by simp)
  obtain ⟨A, hA, -⟩ := h.2.2.2.2.1 x
  refine hd.isInteriorPoint_of_surjective_mfderiv (fun v => ?_) hx
  exact ⟨A.symm v, by rw [← hA, A.apply_symm_apply]⟩

/-- Away from the two glued edges the projection is an open embedding, and its image is the
complement of the arc along which the edges are glued: the glued surface minus that arc is the
surface minus the two edges. -/
theorem isOpenEmbedding_restrict_of_isEdgeGluing (h : IsEdgeGluing o₀ o a b pr) :
    Topology.IsOpenEmbedding ((a ∪ b)ᶜ.domRestrict pr) ∧ pr '' (a ∪ b)ᶜ = (pr '' a)ᶜ := by
  have hq := h.2.2.2.2.2.1
  have him := h.2.2.2.2.2.2.1
  have hfib := h.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hacl, hbcl, -⟩ := isClosed_of_isEdgeGluing h
  have hU : IsOpen (a ∪ b)ᶜ := (hacl.union hbcl).isOpen_compl
  have hsat : ∀ W : Set S₀, W ⊆ (a ∪ b)ᶜ → pr ⁻¹' (pr '' W) = W := by
    intro W hW
    refine Subset.antisymm ?_ (subset_preimage_image pr W)
    rintro z ⟨z', hz', hzz'⟩
    rcases hfib z' z hzz' with h' | h' | h'
    · exact h' ▸ hz'
    · exact absurd (Or.inl h'.1) (hW hz')
    · exact absurd (Or.inr h'.1) (hW hz')
  constructor
  · refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hq.continuous.comp continuous_subtype_val) ?_ ?_
    · intro x y hxy
      exact Subtype.ext (injOn_compl_of_isEdgeGluing h x.2 y.2 hxy)
    · intro V hV
      have hV' : IsOpen (Subtype.val '' V : Set S₀) := hU.isOpenMap_subtype_val V hV
      have himg : (a ∪ b)ᶜ.domRestrict pr '' V = pr '' (Subtype.val '' V) := by
        rw [← image_comp]
        rfl
      rw [himg, ← hq.isOpen_preimage, hsat _ (by rintro _ ⟨z, -, rfl⟩; exact z.2)]
      exact hV'
  · ext s
    constructor
    · rintro ⟨z, hz, rfl⟩ ⟨z', hz', hzz'⟩
      rcases hfib z' z hzz' with h' | h' | h'
      · exact hz (Or.inl (h' ▸ hz'))
      · exact hz (Or.inr h'.2)
      · exact hz (Or.inl h'.2)
    · intro hs
      obtain ⟨z, rfl⟩ := hq.surjective s
      refine ⟨z, ?_, rfl⟩
      rintro (hz | hz)
      · exact hs ⟨z, hz, rfl⟩
      · exact hs (him ▸ ⟨z, hz, rfl⟩)

/-- The orientation of the glued surface is determined by the orientation of the surface that
is glued. -/
theorem eq_of_isEdgeGluing_of_isEdgeGluing {o' : Manifold.Orientation I S} {a' b' : Set S₀}
    (h : IsEdgeGluing o₀ o a b pr) (h' : IsEdgeGluing o₀ o' a' b' pr) : o = o' := by
  refine Manifold.Orientation.ext fun y => ?_
  obtain ⟨x, rfl⟩ := surjective_of_isEdgeGluing h y
  obtain ⟨A, hA, hAo⟩ := h.2.2.2.2.1 x
  obtain ⟨A', hA', hA'o⟩ := h'.2.2.2.2.1 x
  have hAA' : A = A' := LinearEquiv.ext fun v => (hA v).trans (hA' v).symm
  subst hAA'
  exact hAo.symm.trans hA'o

/-- The orientation of the surface that is glued is determined by the orientation of the glued
surface. -/
theorem eq_left_of_isEdgeGluing_of_isEdgeGluing {o₁ : Manifold.Orientation I₀ S₀}
    {a' b' : Set S₀} (h : IsEdgeGluing o₀ o a b pr) (h' : IsEdgeGluing o₁ o a' b' pr) :
    o₀ = o₁ := by
  refine Manifold.Orientation.ext fun x => ?_
  obtain ⟨A, hA, hAo⟩ := h.2.2.2.2.1 x
  obtain ⟨A', hA', hA'o⟩ := h'.2.2.2.2.1 x
  have hAA' : A = A' := LinearEquiv.ext fun v => (hA v).trans (hA' v).symm
  subst hAA'
  exact (_root_.Orientation.congr A).injective (hAo.trans hA'o.symm)

/-- An edge gluing is compatible with the orientations: it is no longer one when the orientation
of the glued surface is reversed. -/
theorem not_isEdgeGluing_neg (h : IsEdgeGluing o₀ o a b pr) : ¬ IsEdgeGluing o₀ (-o) a b pr := by
  intro h'
  obtain ⟨x, -⟩ := (isConnected_of_isEdgeGluing h).1.nonempty
  exact (h.2.2.2.2.1 x).not_neg (h'.2.2.2.2.1 x)

/-- Reversing both orientations keeps an edge gluing. -/
theorem isEdgeGluing_neg_neg_iff :
    IsEdgeGluing (-o₀) (-o) a b pr ↔ IsEdgeGluing o₀ o a b pr := by
  constructor
  · rintro ⟨ha, hb, hne, hs, ho, hq, him, hia, hib, hfib, S', tS', cS', mS', o', e, hpb, he⟩
    refine ⟨ha, hb, hne, hs, Manifold.Orientation.preserves_neg_neg_iff.1 ho, hq, him, hia, hib,
      hfib, S', tS', cS', mS', -o', e, PuncturedBorderedSanity.isPuncturedBordered_neg hpb, ?_⟩
    exact Manifold.Orientation.preserves_neg_neg_iff.1 (by rwa [Manifold.Orientation.neg_neg])
  · rintro ⟨ha, hb, hne, hs, ho, hq, him, hia, hib, hfib, S', tS', cS', mS', o', e, hpb, he⟩
    exact ⟨ha, hb, hne, hs, Manifold.Orientation.preserves_neg_neg_iff.2 ho, hq, him, hia, hib,
      hfib, S', tS', cS', mS', -o', e, PuncturedBorderedSanity.isPuncturedBordered_neg hpb,
      Manifold.Orientation.preserves_neg_neg_iff.2 he⟩

/-- The surface whose edges are glued is a punctured bordered surface, so it is not compact:
the two boundary circles of a closed annulus, or of any compact surface, are not glued by an edge
gluing. -/
theorem not_isEdgeGluing_of_compactSpace [CompactSpace S₀] : ¬ IsEdgeGluing o₀ o a b pr := by
  rintro ⟨-, -, -, -, -, -, -, -, -, -, S', tS', cS', mS', o', e, hpb, -⟩
  have : CompactSpace S' := e.toHomeomorph.compactSpace
  exact PuncturedBorderedSanity.not_isPuncturedBordered_of_compactSpace hpb

section Transfer

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S']
  [ChartedSpace H' S'] [IsManifold I' ∞ S']

/-- An edge gluing followed by an orientation-preserving diffeomorphism of the glued surface,
onto a manifold that may be modelled on another space, is an edge gluing. -/
theorem isEdgeGluing_diffeomorph_comp (h : IsEdgeGluing o₀ o a b pr)
    {o' : Manifold.Orientation I' S'} (Φ : S ≃ₘ^∞⟮I, I'⟯ S') (hΦ : o.Preserves o' Φ) :
    IsEdgeGluing o₀ o' a b (Φ ∘ pr) := by
  obtain ⟨ha, hb, hne, hs, ho, hq, him, hia, hib, hfib, hpb⟩ := h
  refine ⟨ha, hb, hne, Φ.contMDiff.comp hs, fun x => ?_, Φ.toHomeomorph.isQuotientMap.comp hq,
    ?_, Φ.injective.comp_injOn hia, Φ.injective.comp_injOn hib,
    fun x y hxy => hfib x y (Φ.injective hxy), hpb⟩
  · exact Manifold.Orientation.PreservesAt.comp (hΦ (pr x)) (ho x)
      (Φ.mdifferentiable (by simp) _) (hs.mdifferentiableAt (by simp))
  · rw [image_comp, image_comp, him]

/-- An edge gluing preceded by an orientation-preserving diffeomorphism onto the surface that is
glued, from a surface that may be modelled on another space, is an edge gluing of the
corresponding two edges. -/
theorem isEdgeGluing_comp_diffeomorph {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {S₁ : Type u}
    [TopologicalSpace S₁] [ChartedSpace H₁ S₁] [IsManifold I₁ ∞ S₁]
    (h : IsEdgeGluing o₀ o a b pr)
    {o₁ : Manifold.Orientation I₁ S₁} (Ψ : S₁ ≃ₘ^∞⟮I₁, I₀⟯ S₀) (hΨ : o₁.Preserves o₀ Ψ) :
    IsEdgeGluing o₁ o (Ψ ⁻¹' a) (Ψ ⁻¹' b) (pr ∘ Ψ) := by
  obtain ⟨ha, hb, hne, hs, ho, hq, him, hia, hib, hfib, T, tT, cT, mT, oT, e, hpb, he⟩ := h
  have hsurj : Function.Surjective (Ψ : S₁ → S₀) := Ψ.toEquiv.surjective
  have hinj : Function.Injective (Ψ : S₁ → S₀) := Ψ.toEquiv.injective
  have hbd : Ψ.toHomeomorph.symm '' I₀.boundary S₀ = I₁.boundary S₁ := by
    rw [Ψ.toHomeomorph.image_symm]
    exact Ψ.preimage_boundary (by simp)
  have key : ∀ c : Set S₀, (∃ x ∈ I₀.boundary S₀, c = connectedComponentIn (I₀.boundary S₀) x) →
      ∃ x ∈ I₁.boundary S₁, Ψ ⁻¹' c = connectedComponentIn (I₁.boundary S₁) x := by
    rintro c ⟨x, hx, rfl⟩
    refine ⟨Ψ.toHomeomorph.symm x, hbd ▸ mem_image_of_mem _ hx, ?_⟩
    rw [← hbd, ← Ψ.toHomeomorph.symm.image_connectedComponentIn hx, Ψ.toHomeomorph.image_symm]
    rfl
  refine ⟨key a ha, key b hb, fun hab => hne ?_, hs.comp Ψ.contMDiff, fun x => ?_,
    hq.comp Ψ.toHomeomorph.isQuotientMap, ?_, fun x hx y hy hxy => hinj (hia hx hy hxy),
    fun x hx y hy hxy => hinj (hib hx hy hxy), fun x y hxy => ?_,
    T, tT, cT, mT, oT, Ψ.trans e, hpb, hΨ.diffeomorph_trans he⟩
  · rw [← hsurj.image_preimage a, hab, hsurj.image_preimage b]
  · exact Manifold.Orientation.PreservesAt.comp (ho (Ψ x)) (hΨ x)
      (hs.mdifferentiableAt (by simp)) (Ψ.mdifferentiable (by simp) _)
  · rw [image_comp, image_comp, hsurj.image_preimage, hsurj.image_preimage, him]
  · rcases hfib (Ψ x) (Ψ y) hxy with h | h | h
    · exact Or.inl (hinj h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- The glued surface is the quotient of the surface by the identification of the two edges:
it is homeomorphic to the quotient of the surface by the relation of having the same image. -/
theorem exists_homeomorph_quotient_of_isEdgeGluing (h : IsEdgeGluing o₀ o a b pr) :
    ∃ e : Quotient (Setoid.ker pr) ≃ₜ S, ∀ x, e (Quotient.mk (Setoid.ker pr) x) = pr x := by
  have hq := h.2.2.2.2.2.1
  exact ⟨Topology.IsQuotientMap.homeomorph (f := (⟨pr, hq.continuous⟩ : C(S₀, S))) hq,
    fun x => rfl⟩

/-- The glued surface is determined up to homeomorphism by the identification of the two edges:
two edge gluings of one surface that identify the same pairs of points have homeomorphic
targets, by a homeomorphism compatible with the projections. -/
theorem exists_homeomorph_of_isEdgeGluing {o' : Manifold.Orientation I' S'} {pr' : S₀ → S'}
    {a' b' : Set S₀} (h : IsEdgeGluing o₀ o a b pr) (h' : IsEdgeGluing o₀ o' a' b' pr')
    (hker : ∀ x y, pr x = pr y ↔ pr' x = pr' y) : ∃ e : S ≃ₜ S', ∀ x, e (pr x) = pr' x := by
  have hq := h.2.2.2.2.2.1
  have hq' := h'.2.2.2.2.2.1
  have h1 : ∀ x, pr' (Function.surjInv hq.surjective (pr x)) = pr' x := fun x =>
    (hker _ _).1 (Function.surjInv_eq hq.surjective (pr x))
  have h2 : ∀ x, pr (Function.surjInv hq'.surjective (pr' x)) = pr x := fun x =>
    (hker _ _).2 (Function.surjInv_eq hq'.surjective (pr' x))
  refine ⟨⟨⟨fun s => pr' (Function.surjInv hq.surjective s),
    fun s => pr (Function.surjInv hq'.surjective s), fun s => ?_, fun s => ?_⟩, ?_, ?_⟩, h1⟩
  · obtain ⟨x, rfl⟩ := hq.surjective s
    change pr (Function.surjInv hq'.surjective (pr' (Function.surjInv hq.surjective (pr x)))) = _
    rw [h1, h2]
  · obtain ⟨x, rfl⟩ := hq'.surjective s
    change pr' (Function.surjInv hq.surjective (pr (Function.surjInv hq'.surjective (pr' x)))) = _
    rw [h2, h1]
  · rw [hq.continuous_iff]
    exact hq'.continuous.congr fun x => (h1 x).symm
  · rw [hq'.continuous_iff]
    exact hq.continuous.congr fun x => (h2 x).symm

end Transfer

end General

section Punctured

variable {S₀ : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]
  {o₀ : Manifold.Orientation (𝓡∂ 2) S₀} {o : Manifold.Orientation I S} {a b : Set S₀}
  {pr : S₀ → S}

/-- A surface charted over the half-plane two of whose boundary edges are glued is a punctured
bordered surface, with its own charts and its own orientation. -/
theorem isPuncturedBordered_of_isEdgeGluing (h : IsEdgeGluing o₀ o a b pr) :
    IsPuncturedBordered o₀ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, S', tS', cS', mS', o', e, hpb, he⟩ := h
  exact PuncturedBorderedSanity.isPuncturedBordered_of_diffeomorph e.symm he.diffeomorph_symm hpb

/-- **The notion of the sources**, for a surface `S₀` charted over the half-plane: the map `pr`
glues the boundary edges `a` and `b` of `S₀` exactly when `S₀` is a punctured bordered surface,
`a` and `b` are two different connected components of its boundary, and `pr` is a smooth,
orientation-preserving quotient map that sends `a` and `b` onto one set and identifies two
different points only if one lies on `a` and the other one on `b`.  In particular the two
injectivity conditions follow from the others. -/
theorem isEdgeGluing_iff_forall_eq_or_mem :
    IsEdgeGluing o₀ o a b pr ↔ IsPuncturedBordered o₀ ∧
      (∃ x ∈ (𝓡∂ 2).boundary S₀, a = connectedComponentIn ((𝓡∂ 2).boundary S₀) x) ∧
      (∃ y ∈ (𝓡∂ 2).boundary S₀, b = connectedComponentIn ((𝓡∂ 2).boundary S₀) y) ∧ a ≠ b ∧
      ContMDiff (𝓡∂ 2) I ∞ pr ∧ o₀.Preserves o pr ∧ Topology.IsQuotientMap pr ∧
      pr '' a = pr '' b ∧ ∀ x y, pr x = pr y → x = y ∨ (x ∈ a ∧ y ∈ b) ∨ (x ∈ b ∧ y ∈ a) := by
  constructor
  · intro h
    have hpb := isPuncturedBordered_of_isEdgeGluing h
    obtain ⟨ha, hb, hne, hs, ho, hq, him, -, -, hfib, -⟩ := h
    exact ⟨hpb, ha, hb, hne, hs, ho, hq, him, hfib⟩
  · rintro ⟨hpb, ha, hb, hne, hs, ho, hq, him, hfib⟩
    have hdis : Disjoint a b := by
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      rw [Set.disjoint_left]
      intro z hza hzb
      exact hne ((connectedComponentIn_eq hza).trans (connectedComponentIn_eq hzb).symm)
    refine ⟨ha, hb, hne, hs, ho, hq, him, fun x hx y hy hxy => ?_, fun x hx y hy hxy => ?_, hfib,
      S₀, inferInstance, inferInstance, inferInstance, o₀, Diffeomorph.refl (𝓡∂ 2) S₀ ∞, hpb,
      Manifold.Orientation.preserves_diffeomorph_refl o₀⟩
    · rcases hfib x y hxy with h | h | h
      · exact h
      · exact absurd h.2 (Set.disjoint_left.1 hdis hy)
      · exact absurd h.1 (Set.disjoint_left.1 hdis hx)
    · rcases hfib x y hxy with h | h | h
      · exact h
      · exact absurd h.1 (Set.disjoint_right.1 hdis hx)
      · exact absurd h.2 (Set.disjoint_right.1 hdis hy)

/-- The two glued edges are boundary edges of a punctured bordered surface: neither of them is
compact, so neither is a closed boundary curve. -/
theorem not_isCompact_of_isEdgeGluing (h : IsEdgeGluing o₀ o a b pr) :
    ¬ IsCompact a ∧ ¬ IsCompact b := by
  have hpb := isPuncturedBordered_of_isEdgeGluing h
  obtain ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, -⟩ := h
  exact ⟨PuncturedBorderedSanity.not_isCompact_connectedComponentIn_boundary hpb hx,
    PuncturedBorderedSanity.not_isCompact_connectedComponentIn_boundary hpb hy⟩

/-- The surface whose edges are glued is Hausdorff, as every punctured bordered surface. -/
theorem t2Space_of_isEdgeGluing (h : IsEdgeGluing o₀ o a b pr) : T2Space S₀ :=
  PuncturedBorderedSanity.t2Space_of_isPuncturedBordered (isPuncturedBordered_of_isEdgeGluing h)

end Punctured

section HalfSpace

variable {n : ℕ} [NeZero n] {S₀ : Type*} [TopologicalSpace S₀]
  [ChartedSpace (EuclideanHalfSpace n) S₀] [IsManifold (𝓡∂ n) ∞ S₀] {S : Type*}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace n) S] [IsManifold (𝓡∂ n) ∞ S]
  {o₀ : Manifold.Orientation (𝓡∂ n) S₀} {o : Manifold.Orientation (𝓡∂ n) S} {a b : Set S₀}
  {pr : S₀ → S}

/-- When two boundary edges of a Hausdorff surface modelled on the half-plane are glued, the arc
`pr '' a = pr '' b` along which they are glued lies in the interior of the glued surface; the
same holds in every dimension, for manifolds modelled on a Euclidean half-space. -/
theorem image_subset_interior_of_isEdgeGluing [T2Space S₀] (h : IsEdgeGluing o₀ o a b pr) :
    pr '' a ⊆ (𝓡∂ n).interior S := by
  rintro _ ⟨x, hx, rfl⟩
  by_contra hnot
  have hp : (𝓡∂ n).IsBoundaryPoint (pr x) :=
    ((𝓡∂ n).isBoundaryPoint_iff_not_isInteriorPoint (pr x)).2 hnot
  obtain ⟨y, hy, hyx⟩ : pr x ∈ pr '' b := h.2.2.2.2.2.2.1 ▸ mem_image_of_mem pr hx
  have hxy : x ≠ y := fun hxy =>
    Set.disjoint_left.1 (disjoint_of_isEdgeGluing h) hx (hxy ▸ hy)
  obtain ⟨hab, hbb⟩ := subset_boundary_of_isEdgeGluing h
  have hbij : ∀ z, Function.Bijective (mfderiv (𝓡∂ n) (𝓡∂ n) pr z) := by
    intro z
    obtain ⟨A, hA, -⟩ := h.2.2.2.2.1 z
    have hco : ⇑A = ⇑(mfderiv (𝓡∂ n) (𝓡∂ n) pr z) := funext hA
    rw [← hco]
    exact A.bijective
  have hsm : ∀ z, ContMDiffAt (𝓡∂ n) (𝓡∂ n) 1 pr z := fun z =>
    (h.2.2.2.1 z).of_le (by simp)
  obtain ⟨x', hx', y', hy', hne, heq⟩ :=
    Manifold.HalfSpace.exists_interior_ne_of_isBoundaryPoint (k := ∞) (by simp) hxy hyx.symm
      (hsm x) (hsm y) (hbij x) (hbij y) (hab hx) (hbb hy) hp
  have hdis := Set.disjoint_left.1 ((𝓡∂ n).disjoint_interior_boundary (M := S₀))
  rcases h.2.2.2.2.2.2.2.2.2.1 x' y' heq with h1 | h1 | h1
  · exact hne h1
  · exact hdis hx' (hab h1.1)
  · exact hdis hx' (hbb h1.1)

/-- The projection of an edge gluing sends the boundary points that lie on neither of the two
glued edges to boundary points of the glued surface. -/
theorem mapsTo_boundary_of_isEdgeGluing (h : IsEdgeGluing o₀ o a b pr) :
    MapsTo pr ((𝓡∂ n).boundary S₀ \ (a ∪ b)) ((𝓡∂ n).boundary S) := by
  rintro x ⟨hx, hxab⟩
  obtain ⟨hacl, hbcl, -⟩ := isClosed_of_isEdgeGluing h
  let U : TopologicalSpace.Opens S₀ := ⟨(a ∪ b)ᶜ, (hacl.union hbcl).isOpen_compl⟩
  have hemb : Topology.IsOpenEmbedding (fun z : U => pr z) :=
    (isOpenEmbedding_restrict_of_isEdgeGluing h).1
  have h1 := Brouwer.isBoundaryPoint_iff_of_isOpenEmbedding (𝓡∂ n) (𝓡∂ n) hemb (⟨x, hxab⟩ : U)
  exact h1.2 ((𝓡∂ n).isBoundaryPoint_iff_isBoundaryPoint_val.2 hx)

/-- The boundary of the surface glued from a Hausdorff surface is the image of what is left of
the boundary when the two glued edges are removed: `∂S = pr '' (∂S₀ \ (a ∪ b))`. -/
theorem boundary_eq_image_of_isEdgeGluing [T2Space S₀] (h : IsEdgeGluing o₀ o a b pr) :
    (𝓡∂ n).boundary S = pr '' ((𝓡∂ n).boundary S₀ \ (a ∪ b)) := by
  refine Subset.antisymm ?_ (mapsTo_boundary_of_isEdgeGluing h).image_subset
  intro s hs
  obtain ⟨z, rfl⟩ := surjective_of_isEdgeGluing h s
  have hdis := Set.disjoint_left.1 ((𝓡∂ n).disjoint_interior_boundary (M := S))
  have hint := image_subset_interior_of_isEdgeGluing h
  refine ⟨z, ⟨?_, ?_⟩, rfl⟩
  · by_contra hz
    have hz' : z ∈ (𝓡∂ n).interior S₀ :=
      ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint z).2 hz
    exact hdis (mapsTo_interior_of_isEdgeGluing h hz') hs
  · rintro (hz | hz)
    · exact hdis (hint (mem_image_of_mem pr hz)) hs
    · exact hdis (hint (h.2.2.2.2.2.2.1 ▸ mem_image_of_mem pr hz)) hs

/-- The boundary edges that are not glued survive: the projection of an edge gluing of a
Hausdorff surface carries every connected component of the boundary other than the two glued
edges onto a connected component of the boundary of the glued surface. -/
theorem image_connectedComponentIn_of_isEdgeGluing [T2Space S₀] (h : IsEdgeGluing o₀ o a b pr)
    {x : S₀} (hx : x ∈ (𝓡∂ n).boundary S₀) (hxab : x ∉ a ∪ b) :
    pr '' connectedComponentIn ((𝓡∂ n).boundary S₀) x =
      connectedComponentIn ((𝓡∂ n).boundary S) (pr x) := by
  have hmaps := mapsTo_boundary_of_isEdgeGluing h
  have hbd := boundary_eq_image_of_isEdgeGluing h
  -- the component of `x` meets neither of the two edges
  have hC : connectedComponentIn ((𝓡∂ n).boundary S₀) x ⊆ (𝓡∂ n).boundary S₀ \ (a ∪ b) := by
    intro z hz
    refine ⟨connectedComponentIn_subset _ _ hz, ?_⟩
    have hzx := connectedComponentIn_eq hz
    rintro (hza | hza)
    · obtain ⟨x₁, -, rfl⟩ := h.1
      refine hxab (Or.inl ?_)
      rw [connectedComponentIn_eq hza, ← hzx]
      exact mem_connectedComponentIn hx
    · obtain ⟨y₁, -, rfl⟩ := h.2.1
      refine hxab (Or.inr ?_)
      rw [connectedComponentIn_eq hza, ← hzx]
      exact mem_connectedComponentIn hx
  refine Subset.antisymm ?_ ?_
  · refine (isPreconnected_connectedComponentIn.image pr
      (continuous_of_isEdgeGluing h).continuousOn).subset_connectedComponentIn
      (mem_image_of_mem pr (mem_connectedComponentIn hx)) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hmaps (hC hz)
  · obtain ⟨hemb, himg⟩ := isOpenEmbedding_restrict_of_isEdgeGluing h
    set D := connectedComponentIn ((𝓡∂ n).boundary S) (pr x) with hD
    have hDsub : D ⊆ (𝓡∂ n).boundary S := connectedComponentIn_subset _ _
    have hDrange : D ⊆ range ((a ∪ b)ᶜ.domRestrict pr) := by
      intro s hs
      obtain ⟨z, hz, rfl⟩ := hbd ▸ hDsub hs
      exact ⟨⟨z, hz.2⟩, rfl⟩
    have hpre : IsPreconnected ((a ∪ b)ᶜ.domRestrict pr ⁻¹' D) :=
      isPreconnected_connectedComponentIn.preimage_of_isOpenMap hemb.injective hemb.isOpenMap
        hDrange
    have hpre' : IsPreconnected (Subtype.val '' ((a ∪ b)ᶜ.domRestrict pr ⁻¹' D)) :=
      hpre.image _ continuous_subtype_val.continuousOn
    have hxD : pr x ∈ D := mem_connectedComponentIn (hmaps ⟨hx, hxab⟩)
    have hsub : Subtype.val '' ((a ∪ b)ᶜ.domRestrict pr ⁻¹' D) ⊆
        connectedComponentIn ((𝓡∂ n).boundary S₀) x := by
      refine hpre'.subset_connectedComponentIn ⟨⟨x, hxab⟩, hxD, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      by_contra hzb
      have hz' : (z : S₀) ∈ (𝓡∂ n).interior S₀ :=
        ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint _).2 hzb
      exact Set.disjoint_left.1 ((𝓡∂ n).disjoint_interior_boundary (M := S))
        (mapsTo_interior_of_isEdgeGluing h hz') (hDsub hz)
    intro s hs
    obtain ⟨z, hz, rfl⟩ := hbd ▸ hDsub hs
    exact ⟨z, hsub ⟨⟨z, hz.2⟩, hs, rfl⟩, rfl⟩

/-- When the surface and the glued surface are Hausdorff, the projection of an edge gluing is a
closed map.  The proof shows that the identification of the two edges, which the definition only
reads off the projection as a bijection, is continuous. -/
theorem isClosedMap_of_isEdgeGluing [T2Space S₀] [T2Space S] (h : IsEdgeGluing o₀ o a b pr) :
    IsClosedMap pr := by
  have : LocallyCompactSpace (EuclideanHalfSpace n) :=
    Manifold.HalfSpace.locallyCompactSpace_euclideanHalfSpace n
  have : LocallyCompactSpace S₀ := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace n) S₀
  have : FirstCountableTopology (EuclideanHalfSpace n) :=
    inferInstanceAs (FirstCountableTopology {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  have : FirstCountableTopology S :=
    Manifold.HalfSpace.firstCountableTopology_of_chartedSpace (EuclideanHalfSpace n) S
  -- near a point `y` of one edge, the partners of the points of that edge are near the partner
  have key : ∀ {a b : Set S₀}, IsEdgeGluing o₀ o a b pr → ∀ x ∈ a, ∀ y ∈ b, pr x = pr y →
      ∀ U ∈ nhds x, ∀ᶠ y' in nhds y, y' ∈ b → ∃ x' ∈ a ∩ U, pr x' = pr y' := by
    intro a b h x hx y hy hxy U hU
    have hq := h.2.2.2.2.2.1
    have hdis := disjoint_of_isEdgeGluing h
    have hne : x ≠ y := fun e => Set.disjoint_left.1 hdis hx (e ▸ hy)
    obtain ⟨Vx, Vy, hVx, hVy, hxVx, hyVy, hVV⟩ := t2_separation hne
    obtain ⟨C, hCx, hCsub, hCc⟩ := local_compact_nhds (Filter.inter_mem hU (hVx.mem_nhds hxVx))
    have hfib : pr ⁻¹' {pr y} ⊆ interior C ∪ interior Vy := by
      intro z hz
      rcases h.2.2.2.2.2.2.2.2.2.1 z y hz with e | e | e
      · exact Or.inr (e ▸ (hVy.interior_eq.symm ▸ hyVy))
      · exact Or.inl (h.2.2.2.2.2.2.2.1 e.1 hx (hz.trans hxy.symm) ▸
          mem_interior_iff_mem_nhds.2 hCx)
      · exact absurd hy (fun hb' => Set.disjoint_left.1 hdis e.2 hb')
    have hN : ∀ V ∈ nhds y, pr '' (C ∪ V) ∈ nhds (pr y) := by
      intro V hV
      have hfib' : pr ⁻¹' {pr y} ⊆ interior C ∪ interior (V ∩ Vy) := fun z hz => by
        rcases hfib hz with hz' | hz'
        · exact Or.inl hz'
        · rcases h.2.2.2.2.2.2.2.2.2.1 z y hz with e | e | e
          · exact Or.inr (e ▸ mem_interior_iff_mem_nhds.2
              (Filter.inter_mem hV (hVy.mem_nhds hyVy)))
          · exact Or.inl (h.2.2.2.2.2.2.2.1 e.1 hx (hz.trans hxy.symm) ▸
              mem_interior_iff_mem_nhds.2 hCx)
          · exact absurd hy (fun hb' => Set.disjoint_left.1 hdis e.2 hb')
      refine Filter.mem_of_superset (Manifold.HalfSpace.image_mem_nhds_of_isQuotientMap hq
        (isOpen_interior.union isOpen_interior) hfib') (image_mono ?_)
      exact union_subset_union interior_subset (interior_subset.trans inter_subset_left)
    have hint : (𝓡∂ n).IsInteriorPoint (pr y) :=
      image_subset_interior_of_isEdgeGluing h ⟨x, hx, hxy⟩
    have hbij : Function.Bijective (mfderiv (𝓡∂ n) (𝓡∂ n) pr y) := by
      obtain ⟨A, hA, -⟩ := h.2.2.2.2.1 y
      have hco : ⇑A = ⇑(mfderiv (𝓡∂ n) (𝓡∂ n) pr y) := funext hA
      rw [← hco]
      exact A.bijective
    have hQ := Manifold.HalfSpace.eventually_mem_image_of_isBoundaryPoint (k := ∞) (by simp)
      hq.continuous ((h.2.2.2.1 y).of_le (by simp)) hbij hint hCc hN
    filter_upwards [hQ, hVy.mem_nhds hyVy] with y' h1 h2 hy'b
    obtain ⟨x', hx'C, hx'⟩ := h1 ((subset_boundary_of_isEdgeGluing h).2 hy'b)
    refine ⟨x', ⟨?_, (hCsub hx'C).1⟩, hx'⟩
    rcases h.2.2.2.2.2.2.2.2.2.1 x' y' hx' with e | e | e
    · exact absurd h2 (fun hy'V => Set.disjoint_left.1 hVV (hCsub hx'C).2 (e ▸ hy'V))
    · exact e.1
    · exact absurd hy'b (fun hb' => Set.disjoint_left.1 hdis e.2 hb')
  -- the saturation of a closed set is closed
  intro F hF
  have hq := h.2.2.2.2.2.1
  obtain ⟨hacl, hbcl, -⟩ := isClosed_of_isEdgeGluing h
  have hdis := disjoint_of_isEdgeGluing h
  rw [← hq.isClosed_preimage]
  refine isClosed_of_closure_subset fun z hz => ?_
  by_contra hzn
  have hzF : z ∉ F := fun hzF => hzn ⟨z, hzF, rfl⟩
  -- one side of the argument, for a point of the closure on the edge `b`
  have side : ∀ {a b : Set S₀}, IsEdgeGluing o₀ o a b pr → IsClosed a → z ∈ b → False := by
    intro a b h hacl hzb
    have hdis := disjoint_of_isEdgeGluing h
    obtain ⟨x, hx, hxz⟩ : pr z ∈ pr '' a := h.2.2.2.2.2.2.1 ▸ mem_image_of_mem pr hzb
    have hxF : x ∉ F := fun hxF => hzn ⟨x, hxF, hxz⟩
    have hza : z ∉ a := fun hza => Set.disjoint_left.1 hdis hza hzb
    have hev := key h x hx z hzb hxz Fᶜ (hF.isOpen_compl.mem_nhds hxF)
    obtain ⟨y', ⟨⟨hy'1, hy'F⟩, hy'a⟩, w, hwF, hwy'⟩ := mem_closure_iff_nhds.1 hz _
      (Filter.inter_mem (Filter.inter_mem hev (hF.isOpen_compl.mem_nhds hzF))
        (hacl.isOpen_compl.mem_nhds hza))
    rcases h.2.2.2.2.2.2.2.2.2.1 w y' hwy' with e | e | e
    · exact hy'F (e ▸ hwF)
    · obtain ⟨x', ⟨hx'a, hx'F⟩, hx'⟩ := hy'1 e.2
      exact hx'F (h.2.2.2.2.2.2.2.1 hx'a e.1 (hx'.trans hwy'.symm) ▸ hwF)
    · exact hy'a e.2
  by_cases hzab : z ∈ a ∪ b
  · rcases hzab with hza | hzb
    · exact side (isEdgeGluing_comm.1 h) hbcl hza
    · exact side h hacl hzb
  · obtain ⟨y', ⟨hy'F, hy'ab⟩, w, hwF, hwy'⟩ := mem_closure_iff_nhds.1 hz _
      (Filter.inter_mem (hF.isOpen_compl.mem_nhds hzF)
        ((hacl.union hbcl).isOpen_compl.mem_nhds hzab))
    rcases h.2.2.2.2.2.2.2.2.2.1 w y' hwy' with e | e | e
    · exact hy'F (e ▸ hwF)
    · exact hy'ab (Or.inr e.2)
    · exact hy'ab (Or.inl e.2)

/-- For Hausdorff surfaces the projection of an edge gluing embeds each of the two glued edges
as a closed subset: the arc `pr '' a` is a homeomorphic copy of the edge `a`. -/
theorem isClosedEmbedding_restrict_of_isEdgeGluing [T2Space S₀] [T2Space S]
    (h : IsEdgeGluing o₀ o a b pr) : Topology.IsClosedEmbedding (a.domRestrict pr) := by
  obtain ⟨hacl, -, -⟩ := isClosed_of_isEdgeGluing h
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    ((continuous_of_isEdgeGluing h).comp continuous_subtype_val) ?_
    ((isClosedMap_of_isEdgeGluing h).comp hacl.isClosedEmbedding_subtypeVal.isClosedMap)
  intro x y hxy
  exact Subtype.ext (h.2.2.2.2.2.2.2.1 x.2 y.2 hxy)

/-- For Hausdorff surfaces the identification of the two glued edges, which the projection
determines, is a homeomorphism of the edge `a` onto the edge `b`. -/
theorem exists_homeomorph_edges_of_isEdgeGluing [T2Space S₀] [T2Space S]
    (h : IsEdgeGluing o₀ o a b pr) : ∃ g : a ≃ₜ b, ∀ x : a, pr (g x) = pr x := by
  have ha := (isClosedEmbedding_restrict_of_isEdgeGluing h).isEmbedding
  have hb := (isClosedEmbedding_restrict_of_isEdgeGluing (isEdgeGluing_comm.1 h)).isEmbedding
  have hr : range (a.domRestrict pr) = range (b.domRestrict pr) := by
    rw [range_domRestrict, range_domRestrict, h.2.2.2.2.2.2.1]
  refine ⟨ha.toHomeomorph.trans ((Homeomorph.setCongr hr).trans hb.toHomeomorph.symm),
    fun x => ?_⟩
  have h1 : hb.toHomeomorph ((ha.toHomeomorph.trans
      ((Homeomorph.setCongr hr).trans hb.toHomeomorph.symm)) x) =
      Homeomorph.setCongr hr (ha.toHomeomorph x) := by
    simp
  exact congrArg Subtype.val h1

end HalfSpace

section HalfPlanes

/-- Two closed half-planes, with any orientations, form a punctured bordered surface, two ideal
monogons: the disjoint union of two closed discs minus a point on each boundary circle. -/
theorem isPuncturedBordered_halfPlanes
    (o₁ o₂ : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2)) :
    IsPuncturedBordered (o₁.sum o₂) :=
  isPuncturedBordered_sum (PuncturedBorderedSanity.isPuncturedBordered_halfPlane o₁)
    (PuncturedBorderedSanity.isPuncturedBordered_halfPlane o₂)

/-- Two closed half-planes, with one and the same constant orientation `w`, are glued along their
boundary lines to the plane with the orientation `w`: the first half-plane is included in the
plane, the second one is included and rotated by a half turn, `x ↦ -x`.  This is the gluing of
two ideal monogons along their edges, which gives the sphere minus one point. -/
theorem isEdgeGluing_halfPlanes (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    IsEdgeGluing
      ((Manifold.Orientation.ofModel (𝓡∂ 2) w).sum (Manifold.Orientation.ofModel (𝓡∂ 2) w))
      (Manifold.Orientation.ofModel (𝓡 2) w)
      (Sum.inl '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (Sum.inr '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (Sum.elim (fun x : EuclideanHalfSpace 2 => (x.val : EuclideanSpace ℝ (Fin 2)))
        (fun x : EuclideanHalfSpace 2 => -(x.val : EuclideanSpace ℝ (Fin 2)))) :=
  ⟨⟨Sum.inl HalfPlanes.origin, HalfPlanes.inl_origin_mem_boundary,
      (HalfPlanes.connectedComponentIn_boundary_inl HalfPlanes.origin_mem_boundary).symm⟩,
    ⟨Sum.inr HalfPlanes.origin, HalfPlanes.inr_origin_mem_boundary,
      (HalfPlanes.connectedComponentIn_boundary_inr HalfPlanes.origin_mem_boundary).symm⟩,
    HalfPlanes.inl_boundary_ne_inr_boundary, HalfPlanes.contMDiff_glue,
    HalfPlanes.preserves_glue w, HalfPlanes.isQuotientMap_glue,
    HalfPlanes.image_glue_inl_boundary.trans HalfPlanes.image_glue_inr_boundary.symm,
    HalfPlanes.injOn_glue_inl, HalfPlanes.injOn_glue_inr,
    fun _ _ h => HalfPlanes.eq_or_mem_of_glue_eq h,
    EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2, inferInstance, inferInstance, inferInstance, _,
    Diffeomorph.refl (𝓡∂ 2) _ ∞, isPuncturedBordered_halfPlanes _ _,
    Manifold.Orientation.preserves_diffeomorph_refl _⟩

/-- In the gluing of two half-planes to the plane, the point `(0, t)` of the first boundary line
is identified with the point `(0, -t)` of the second one, and the two boundary lines are glued
along the line `x₀ = 0` of the plane. -/
theorem isEdgeGluing_halfPlanes_identification (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    (pr : EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2))
    (hpr : pr = Sum.elim (fun x : EuclideanHalfSpace 2 => (x.val : EuclideanSpace ℝ (Fin 2)))
      (fun x : EuclideanHalfSpace 2 => -(x.val : EuclideanSpace ℝ (Fin 2))))
    (x y : EuclideanHalfSpace 2) :
    IsEdgeGluing
      ((Manifold.Orientation.ofModel (𝓡∂ 2) w).sum (Manifold.Orientation.ofModel (𝓡∂ 2) w))
      (Manifold.Orientation.ofModel (𝓡 2) w)
      (Sum.inl '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (Sum.inr '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) pr ∧
    (pr (Sum.inl x) = pr (Sum.inr y) ↔ x.val 0 = 0 ∧ y.val 0 = 0 ∧ y.val 1 = -x.val 1) ∧
    pr '' (Sum.inl '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) = {z | z 0 = 0} := by
  subst hpr
  exact ⟨isEdgeGluing_halfPlanes w, HalfPlanes.glue_inl_eq_inr_iff x y,
    HalfPlanes.image_glue_inl_boundary⟩

/-- The same gluing with the plane charted over the closed half-plane, so that both surfaces are
modelled on the half-plane. -/
theorem isEdgeGluing_halfPlanes_overHalfSpace (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    IsEdgeGluing
      ((Manifold.Orientation.ofModel (𝓡∂ 2) w).sum (Manifold.Orientation.ofModel (𝓡∂ 2) w))
      (Manifold.OverHalfSpace.orientation 2 (Manifold.Orientation.ofModel (𝓡 2) w))
      (Sum.inl '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (Sum.inr '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (Manifold.OverHalfSpace.diffeomorph 2 (EuclideanSpace ℝ (Fin 2)) ∞ ∘
        Sum.elim (fun x : EuclideanHalfSpace 2 => (x.val : EuclideanSpace ℝ (Fin 2)))
          (fun x : EuclideanHalfSpace 2 => -(x.val : EuclideanSpace ℝ (Fin 2)))) :=
  isEdgeGluing_diffeomorph_comp (isEdgeGluing_halfPlanes w)
    (Manifold.OverHalfSpace.diffeomorph 2 (EuclideanSpace ℝ (Fin 2)) ∞)
    (Manifold.ModelChange.preserves_equiv _ _ _)

/-- The gluing of two half-planes by a half turn is compatible with constant orientations
`w₁`, `w₂` of the half-planes and an orientation `o` of the plane exactly when `w₁ = w₂` and `o`
is the constant orientation `w₁`. -/
theorem isEdgeGluing_halfPlanes_iff (w₁ w₂ : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))) :
    IsEdgeGluing
      ((Manifold.Orientation.ofModel (𝓡∂ 2) w₁).sum (Manifold.Orientation.ofModel (𝓡∂ 2) w₂)) o
      (Sum.inl '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (Sum.inr '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (Sum.elim (fun x : EuclideanHalfSpace 2 => (x.val : EuclideanSpace ℝ (Fin 2)))
        (fun x : EuclideanHalfSpace 2 => -(x.val : EuclideanSpace ℝ (Fin 2)))) ↔
      w₁ = w₂ ∧ o = Manifold.Orientation.ofModel (𝓡 2) w₁ := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (Manifold.Orientation.preserves_sum_iff _ _ _ _).1 h.2.2.2.2.1
    have key : ∀ {w : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
        {f : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)} {x : EuclideanHalfSpace 2},
        (Manifold.Orientation.ofModel (𝓡∂ 2) w).PreservesAt o f x →
        (Manifold.Orientation.ofModel (𝓡∂ 2) w).PreservesAt
          (Manifold.Orientation.ofModel (𝓡 2) w) f x → o.toFun (f x) = w := by
      rintro w f x ⟨A, hA, hAo⟩ ⟨A', hA', hA'o⟩
      have hAA' : A = A' := LinearEquiv.ext fun v => (hA v).trans (hA' v).symm
      subst hAA'
      exact hAo.symm.trans hA'o
    have e1 : o.toFun 0 = w₁ := key (h1 HalfPlanes.origin) (HalfPlanes.preserves_incl 2 w₁ _)
    have e2 : o.toFun (-0) = w₂ := key (h2 HalfPlanes.origin) (HalfPlanes.preserves_neg_incl w₂ _)
    rw [neg_zero] at e2
    have hw : w₁ = w₂ := e1.symm.trans e2
    subst hw
    exact ⟨rfl, eq_of_isEdgeGluing_of_isEdgeGluing h (isEdgeGluing_halfPlanes w₁)⟩
  · rintro ⟨rfl, rfl⟩
    exact isEdgeGluing_halfPlanes w₁

/-- The gluing of two half-planes by a half turn is not an edge gluing when the two half-planes
carry opposite orientations, whatever the orientation of the plane is. -/
theorem not_isEdgeGluing_halfPlanes_opposite (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))) :
    ¬ IsEdgeGluing
      ((Manifold.Orientation.ofModel (𝓡∂ 2) w).sum (Manifold.Orientation.ofModel (𝓡∂ 2) (-w))) o
      (Sum.inl '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (Sum.inr '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (Sum.elim (fun x : EuclideanHalfSpace 2 => (x.val : EuclideanSpace ℝ (Fin 2)))
        (fun x : EuclideanHalfSpace 2 => -(x.val : EuclideanSpace ℝ (Fin 2)))) := fun h =>
  Module.Ray.ne_neg_self w ((isEdgeGluing_halfPlanes_iff w (-w) o).1 h).1

/-- The gluing of two half-planes by a half turn is not an edge gluing onto the plane with the
opposite orientation. -/
theorem not_isEdgeGluing_halfPlanes_neg (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    ¬ IsEdgeGluing
      ((Manifold.Orientation.ofModel (𝓡∂ 2) w).sum (Manifold.Orientation.ofModel (𝓡∂ 2) w))
      (-Manifold.Orientation.ofModel (𝓡 2) w)
      (Sum.inl '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (Sum.inr '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (Sum.elim (fun x : EuclideanHalfSpace 2 => (x.val : EuclideanSpace ℝ (Fin 2)))
        (fun x : EuclideanHalfSpace 2 => -(x.val : EuclideanSpace ℝ (Fin 2)))) :=
  not_isEdgeGluing_neg (isEdgeGluing_halfPlanes w)

/-- Laying two half-planes on top of each other is not an edge gluing: the map that sends both
copies identically onto one half-plane identifies interior points, whatever the orientations and
the two edges are. -/
theorem not_isEdgeGluing_fold
    (o₀ : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2))
    (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2))
    (a b : Set (EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2)) :
    ¬ IsEdgeGluing o₀ o a b
      (Sum.elim (fun x : EuclideanHalfSpace 2 => x) (fun x : EuclideanHalfSpace 2 => x)) := by
  intro h
  let p : EuclideanHalfSpace 2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hb := (mem_boundary_of_isEdgeGluing h (x := Sum.inl p) (y := Sum.inr p) rfl
    Sum.inl_ne_inr).1
  rw [ModelWithCorners.boundary_disjointUnion] at hb
  rcases hb with ⟨q, hq, hqp⟩ | ⟨q, -, hqp⟩
  · rw [Sum.inl_injective hqp] at hq
    have h0 := (HalfPlanes.mem_boundary_iff p).1 hq
    simp [p] at h0
  · exact Sum.inr_ne_inl hqp

/-- The identity map of the closed half-plane is not an edge gluing, whatever the constant
orientation and the two edges are. -/
theorem not_isEdgeGluing_id_halfPlane (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) (a b : Set (EuclideanHalfSpace 2)) :
    ¬ IsEdgeGluing (Manifold.Orientation.ofModel (𝓡∂ 2) w)
      (Manifold.Orientation.ofModel (𝓡∂ 2) w) a b (fun x : EuclideanHalfSpace 2 => x) :=
  not_isEdgeGluing_id _ _ a b

/-- Two half-planes left apart are not glued: the identity map of the disjoint union of two
closed half-planes is not an edge gluing, whatever the orientations and the two edges are; the
two edges must be sent onto the same arc. -/
theorem not_isEdgeGluing_id_halfPlanes
    (o₁ o₂ : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2))
    (a b : Set (EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2)) :
    ¬ IsEdgeGluing o₁ o₂ a b (fun x : EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2 => x) :=
  not_isEdgeGluing_id _ _ a b

/-- Of three maps defined on two half-planes with the orientation `w`, only one glues the two
boundary lines.  The half turn onto the plane is an edge gluing.  The map that lays the two
half-planes on top of each other is not: it sends the two boundary lines onto one line as well,
but it identifies interior points too.  The identity map is not either: it identifies
nothing. -/
theorem isEdgeGluing_halfPlanes_and_not_fold_and_not_id
    (w : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    IsEdgeGluing
      ((Manifold.Orientation.ofModel (𝓡∂ 2) w).sum (Manifold.Orientation.ofModel (𝓡∂ 2) w))
      (Manifold.Orientation.ofModel (𝓡 2) w)
      (Sum.inl '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (Sum.inr '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (Sum.elim (fun x : EuclideanHalfSpace 2 => (x.val : EuclideanSpace ℝ (Fin 2)))
        (fun x : EuclideanHalfSpace 2 => -(x.val : EuclideanSpace ℝ (Fin 2)))) ∧
    ¬ IsEdgeGluing
      ((Manifold.Orientation.ofModel (𝓡∂ 2) w).sum (Manifold.Orientation.ofModel (𝓡∂ 2) w))
      (Manifold.Orientation.ofModel (𝓡∂ 2) w)
      (Sum.inl '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (Sum.inr '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (Sum.elim (fun x : EuclideanHalfSpace 2 => x) (fun x : EuclideanHalfSpace 2 => x)) ∧
    ¬ IsEdgeGluing
      ((Manifold.Orientation.ofModel (𝓡∂ 2) w).sum (Manifold.Orientation.ofModel (𝓡∂ 2) w))
      ((Manifold.Orientation.ofModel (𝓡∂ 2) w).sum (Manifold.Orientation.ofModel (𝓡∂ 2) w))
      (Sum.inl '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (Sum.inr '' (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (fun x : EuclideanHalfSpace 2 ⊕ EuclideanHalfSpace 2 => x) :=
  ⟨isEdgeGluing_halfPlanes w, not_isEdgeGluing_fold _ _ _ _, not_isEdgeGluing_id_halfPlanes _ _ _ _⟩

end HalfPlanes

section Interval

/-- The closed interval wrapped once around the circle, `t ↦ exp (2 π i t)`, is not an edge
gluing of its two end points, although it is a smooth quotient map that preserves the
orientations, the end points are the two components of the boundary of the interval, and the map
identifies them and nothing else (`Canon.Lemmas.Surface.IntervalCircle`): the interval is not a
punctured bordered surface. -/
theorem not_isEdgeGluing_intervalCircle :
    ¬ IsEdgeGluing (Manifold.Orientation.icc 0 1) circleOrientation
      ({⊥} : Set (Icc (0 : ℝ) 1)) {⊤} intervalCircle :=
  not_isEdgeGluing_of_compactSpace

end Interval

end Surface.EdgeGluingSanity
