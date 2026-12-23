import Canon.Other.Proofs.Lemmas.Manifold.Relative.CohomologyAbsolute
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundingPairHomology
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.GluingClass
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Relabel

/-!
# Bounding pair maps relabel decorated surfaces

On a connected decorated surface a bounding pair map whose bands miss the base point is the
identity near the marked points and at the base point, and induces the identity on first homology
of the surface and of the complement of the points. So it carries all decorations to themselves,
and its mapping cylinder is the relabelled identity cylinder.

## Main results

* `Canon.IsBoundingPair.exists_relabelling`.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {P : Set M} {h : ℕ} {a b : ℝ × ℝ → M}

/-- A bounding pair map is the identity near every point off the two bands. -/
theorem IsBoundingPair.eventuallyEq_id (hab : IsBoundingPair o P h a b) {x : M}
    (ha : x ∉ range a) (hb : x ∉ range b) : ⇑(hab.map : M ≃ₜ M) =ᶠ[𝓝 x] id := by
  filter_upwards [(Band.isClosed_image_strip hab.isBand_left).isOpen_compl.mem_nhds
      fun h ↦ ha (image_subset_range _ _ h),
    (Band.isClosed_image_strip hab.isBand_right).isOpen_compl.mem_nhds
      fun h ↦ hb (image_subset_range _ _ h)] with y hy hy'
  exact congrArg Subtype.val
    ((hab.of_subset (empty_subset P)).complMap_of_notMem (y := ⟨y, notMem_empty y⟩) hy hy')

namespace DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] (S : DecoratedSurface r) [ConnectedSpace S.surface.carrier]

/-- A connected decorated surface has at most one base point. -/
lemma subsingleton_range_basePoint : (range S.basePoint).Subsingleton := by
  have : PreconnectedSpace S.surface.carrier := ConnectedSpace.toPreconnectedSpace
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact congrArg S.basePoint (S.bijective_component.1 (Subsingleton.elim _ _))

/-- The complement of the points of a connected decorated surface is path connected. -/
lemma pathConnectedSpace_punctured : PathConnectedSpace S.Punctured := by
  obtain ⟨i, -⟩ := S.bijective_component.2
    (ConnectedComponents.mk (Classical.arbitrary S.surface.carrier))
  have hi : S.basePoint i ∈ S.pointsᶜ := fun ⟨k, hk⟩ ↦ S.point_ne_basePoint k i hk
  have hj : ∀ y : S.Punctured, Joined y ⟨S.basePoint i, hi⟩ := fun y ↦ by
    obtain ⟨j, hy⟩ := S.exists_joinedIn_basePoint y.2
    rw [S.subsingleton_range_basePoint ⟨j, rfl⟩ ⟨i, rfl⟩] at hy
    exact hy.joined_subtype
  exact ⟨⟨⟨_, hi⟩⟩, fun y z ↦ (hj y).trans (hj z).symm⟩

end DecoratedSurface

/-- A bounding pair map whose bands miss the base point carries all decorations of a connected
surface to themselves. -/
theorem IsBoundingPair.exists_relabelling {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r}
    [ConnectedSpace S.surface.carrier] {h : ℕ} {a b : ℝ × ℝ → S.surface.carrier}
    (hab : IsBoundingPair S.surface.orientation (range fun i ↦ (S.point i).proj) h a b)
    (ha : Disjoint (range a) (range S.basePoint)) (hb : Disjoint (range b) (range S.basePoint)) :
    ∃ L : DecoratedSurface.Relabelling S S,
      ∀ x, L.toDiffeomorph x = (hab.map : S.surface.carrier ≃ₜ S.surface.carrier) x := by
  let φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier :=
    ⟨(hab.map : S.surface.carrier ≃ₜ S.surface.carrier).toEquiv, hab.map.2.1.1, hab.map.2.1.2⟩
  have hfix : ∀ i, ⇑φ =ᶠ[𝓝 (S.point i).proj] id := fun i ↦
    hab.eventuallyEq_id (disjoint_right.1 hab.disjoint_left_marked ⟨i, rfl⟩)
      (disjoint_right.1 hab.disjoint_right_marked ⟨i, rfl⟩)
  have hbase : ∀ i, φ (S.basePoint i) = S.basePoint i := fun i ↦
    (hab.eventuallyEq_id (disjoint_right.1 ha ⟨i, rfl⟩)
      (disjoint_right.1 hb ⟨i, rfl⟩)).self_of_nhds
  have : PathConnectedSpace S.Punctured := S.pathConnectedSpace_punctured
  have : LocallyPathConnectedSpace S.surface.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.surface.carrier
  have : PathConnectedSpace S.surface.carrier :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  refine ⟨⟨φ, hab.map.2.2.1, Equiv.refl _, ?_, fun p ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl,
    fun g hg hgv ↦ ?_, ?_⟩, fun _ ↦ rfl⟩
  · rw [← range_comp]
    exact congrArg range (funext hbase)
  · refine Bundle.TotalSpace.ext (hfix p).self_of_nhds.symm (heq_of_eq ?_)
    rw [differential, (hfix p).mfderiv_eq, mfderiv_id]
    rfl
  · have hs : S.baseSet.Subsingleton :=
      S.subsingleton_range_basePoint.preimage Subtype.val_injective
    refine RelativeCohomologyOne.injective_toHomologyHom_of_subsingleton hs
      (AddMonoidHom.ext fun c ↦ ?_)
    rw [RelativeCohomologyOne.toHomologyHom_map]
    refine congrArg _ ?_
    conv_lhs => rw [← hab.singularHomologyMap_complMap finrank_euclideanSpace_fin c]
    rw [← singularHomologyMap_comp, show g.comp hab.complMap = ContinuousMap.id _ from
      ContinuousMap.ext fun y ↦ Subtype.ext ((hgv _).trans (φ.symm_apply_apply y.1)),
      singularHomologyMap_id]
  · refine Eq.trans (Submodule.comap_id _).symm (congrArg (Submodule.comap · _) ?_)
    refine LinearMap.ext fun u ↦ AddMonoidHom.ext fun c ↦ congrArg u ?_
    exact (hab.singularHomologyMap_map finrank_euclideanSpace_fin c).symm

end Canon

end
