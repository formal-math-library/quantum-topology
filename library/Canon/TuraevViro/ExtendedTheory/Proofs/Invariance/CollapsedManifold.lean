/-
The boundary of the collapse of a triangulated cobordism with corners.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.CollapsedManifold
import Canon.Lemmas.ShortProofs.TuraevViro.Invariance.CollapsedTopology
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.CobordismProgram.Realization.ChainWeights

/-!
# The two ends in a triangulated cobordism with corners

For any charts over the half-space the boundary of a collapsed cobordism with corners consists of
the images of the source and of the target, which a triangulation exhibits as the subcomplexes
of its two surfaces.

## Main results

* `ShortProofs.TVInvariance.boundary_collapsed_eq`: the boundary.
* `ShortProofs.TVInvariance.mem_range_source_iff`, `mem_range_target_iff`: its subcomplexes.
-/

open Set Function AbstractSimplicialComplex
open CobordismProgram.Realization (map_apply_of_injective map_apply_eq_zero)
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TVInvariance

/-- A vertex with positive pushed forward weight is the image of a vertex with positive weight. -/
theorem exists_weight_of_map_ne {m n : ℕ} {f : Fin m → Fin n} {y : stdSimplex ℝ (Fin m)}
    {i : Fin n} (h : stdSimplex.map f y i ≠ 0) : ∃ p, f p = i ∧ y p ≠ 0 := by
  by_contra! hc
  exact h (map_apply_eq_zero f y hc)

/-- An injective map of vertices carries a realisation onto the points of the larger one whose
carrier lies in the image of a simplex. -/
theorem exists_map_eq_iff {n m : ℕ} {f : Fin n → Fin m} (hf : Injective f)
    {A : AbstractSimplicialComplex (Fin n)} {L : AbstractSimplicialComplex (Fin m)}
    (z : L.stdRealization) :
    (∃ x : stdSimplex ℝ (Fin n), (x : Fin n → ℝ) ∈ A.stdRealization ∧
        (stdSimplex.map f x : Fin m → ℝ) = z) ↔
      ∃ a ∈ A.faces, ∀ i, (z : Fin m → ℝ) i ≠ 0 → i ∈ a.image f := by
  classical
  constructor
  · rintro ⟨x, hx, hz⟩
    obtain ⟨a, ha, -, hsupp⟩ := mem_iUnion₂.1 hx
    refine ⟨a, ha, fun i hi => ?_⟩
    obtain ⟨p, rfl, hp⟩ := exists_weight_of_map_ne (hz ▸ hi)
    exact Finset.mem_image_of_mem f (by_contra fun h => hp (hsupp p h))
  · rintro ⟨a, ha, hsupp⟩
    obtain ⟨s, -, ⟨h0, h1⟩, -⟩ := mem_iUnion₂.1 z.2
    have hx : (fun p => (z : Fin m → ℝ) (f p)) ∈ stdSimplex ℝ (Fin n) := by
      refine ⟨fun p => h0 _, ?_⟩
      rw [← h1]
      exact Fintype.sum_of_injective f hf _ _ (fun i hi => by_contra fun h => hi <| by
        obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (hsupp i h)
        exact ⟨p, rfl⟩) fun _ => rfl
    refine ⟨⟨_, hx⟩, mem_iUnion₂.2 ⟨a, ha, hx, fun p hp => by_contra fun h => hp ?_⟩,
      funext fun i => ?_⟩
    · obtain ⟨q, hq, e⟩ := Finset.mem_image.1 (hsupp _ h)
      exact hf e ▸ hq
    · by_cases hi : i ∈ range f
      · obtain ⟨p, rfl⟩ := hi
        exact map_apply_of_injective hf _ p
      · rw [show (z : Fin m → ℝ) i = 0 from by_contra fun h => hi <| by
          obtain ⟨p, -, e⟩ := Finset.mem_image.1 (hsupp i h)
          exact ⟨p, e⟩]
        exact by_contra fun h => hi (let ⟨p, hp, _⟩ := exists_weight_of_map_ne h; ⟨p, hp⟩)

variable {N : BordismB.ClosedOrientedManifold 1}
  {S S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {reversed : Bool} {ι : Type} {p : ι → N.carrier} {W : BordismB.TwoBordism S S'}
  {T : TuraevViro.SurfaceTriangulation reversed S p}
  {T' : TuraevViro.SurfaceTriangulation reversed S' p}
  (K : TuraevViro.CobordismTriangulation W T T')

include K in
/-- The collapsed cobordism is a Hausdorff space. -/
theorem t2Space_collapsed : T2Space W.Collapsed :=
  K.triangulation.toHomeomorph.t2Space

/-- A point lies in the image of the source exactly when its carrier lies in the image of one of
its simplices. -/
theorem mem_range_source_iff (z : K.triangulation.complex.stdRealization) :
    K.triangulation.toHomeomorph z ∈
        range (fun s : S.carrier => Quot.mk W.SameSegment (W.sourceCollar (start, s))) ↔
      ∃ a ∈ T.triangulation.faces, ∀ i, (z : Fin _ → ℝ) i ≠ 0 → i ∈ a.image K.relative.source := by
  refine Iff.trans ?_ (exists_map_eq_iff K.relative.source_strictMono.injective
    (A := T.triangulation.complex) z)
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ := T.triangulation.toHomeomorph.surjective s
    obtain ⟨a, ha, hxs, hsupp⟩ := mem_iUnion₂.1 hx
    have hy : (stdSimplex.map K.relative.source ⟨x, hxs⟩ : Fin _ → ℝ) ∈
        K.triangulation.complex.stdRealization := by
      refine mem_iUnion₂.2 ⟨_, K.relative.image_source_mem a ha,
        (stdSimplex.map K.relative.source ⟨x, hxs⟩).2, fun i hi => by_contra fun h => hi ?_⟩
      obtain ⟨q, rfl, hq⟩ := exists_weight_of_map_ne h
      exact Finset.mem_image_of_mem _ (by_contra fun h => hq (hsupp q h))
    exact ⟨⟨x, hxs⟩, hx, congrArg Subtype.val
      (K.triangulation.toHomeomorph.injective ((K.source_point ⟨x, hxs⟩ hx hy).trans hs))⟩
  · rintro ⟨x, hx, he⟩
    exact ⟨T.triangulation.toHomeomorph ⟨_, hx⟩,
      ((K.source_point x hx (he ▸ z.2)).symm.trans
        (congrArg K.triangulation.toHomeomorph (Subtype.ext he)))⟩

/-- A point lies in the image of the target exactly when its carrier lies in the image of one of
its simplices. -/
theorem mem_range_target_iff (z : K.triangulation.complex.stdRealization) :
    K.triangulation.toHomeomorph z ∈
        range (fun s : S'.carrier => Quot.mk W.SameSegment (W.targetCollar (start, s))) ↔
      ∃ a ∈ T'.triangulation.faces,
        ∀ i, (z : Fin _ → ℝ) i ≠ 0 → i ∈ a.image K.relative.target := by
  refine Iff.trans ?_ (exists_map_eq_iff K.relative.target_strictMono.injective
    (A := T'.triangulation.complex) z)
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ := T'.triangulation.toHomeomorph.surjective s
    obtain ⟨a, ha, hxs, hsupp⟩ := mem_iUnion₂.1 hx
    have hy : (stdSimplex.map K.relative.target ⟨x, hxs⟩ : Fin _ → ℝ) ∈
        K.triangulation.complex.stdRealization := by
      refine mem_iUnion₂.2 ⟨_, K.relative.image_target_mem a ha,
        (stdSimplex.map K.relative.target ⟨x, hxs⟩).2, fun i hi => by_contra fun h => hi ?_⟩
      obtain ⟨q, rfl, hq⟩ := exists_weight_of_map_ne h
      exact Finset.mem_image_of_mem _ (by_contra fun h => hq (hsupp q h))
    exact ⟨⟨x, hxs⟩, hx, congrArg Subtype.val
      (K.triangulation.toHomeomorph.injective ((K.target_point ⟨x, hxs⟩ hx hy).trans hs))⟩
  · rintro ⟨x, hx, he⟩
    exact ⟨T'.triangulation.toHomeomorph ⟨_, hx⟩,
      ((K.target_point x hx (he ▸ z.2)).symm.trans
        (congrArg K.triangulation.toHomeomorph (Subtype.ext he)))⟩

/-- **The boundary of the collapsed cobordism consists of the two ends**, for any charts over
the half-space. -/
theorem boundary_collapsed_eq [ChartedSpace (EuclideanHalfSpace 3) W.Collapsed] :
    (𝓡∂ 3).boundary W.Collapsed = ends W := by
  have h0 : Manifold.halfLineMk 0 = start := eq_start (by simp [Manifold.halfLineMk])
  rw [← TopManifold.boundary_eq_modelBoundary,
    ShortProofs.TuraevViroExtended.boundary_collapsed_of_isEmpty W, h0]
  rfl

/-- The interior is the image of the interior. -/
theorem interior_collapsed_eq [ChartedSpace (EuclideanHalfSpace 3) W.Collapsed] :
    (𝓡∂ 3).interior W.Collapsed = Quot.mk W.SameSegment '' interior W := by
  ext z
  rw [← ModelWithCorners.compl_boundary, boundary_collapsed_eq]
  obtain ⟨q, rfl⟩ := Quot.mk_surjective z
  rw [mem_compl_iff, mk_mem_ends_iff, not_not]
  exact ⟨fun h => mem_image_of_mem _ h, fun ⟨r, hr, e⟩ => eq_of_mk_eq_mk W hr e.symm ▸ hr⟩

end ShortProofs.TVInvariance
