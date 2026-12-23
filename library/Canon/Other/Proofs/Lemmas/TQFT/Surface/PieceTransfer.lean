import Canon.Other.Proofs.Lemmas.TQFT.Surface.Piece

/-!
# Pieces carried into another manifold

A map which is injective on a piece and a local diffeomorphism at its points carries it to a piece
of the other manifold with an equivalent bordism, also with orientations if it preserves them.

## Main definitions

* `SmoothPiece.map`, `CollaredPiece.map`: the image piece.

## Main results

* `SmoothPiece.isEquivalent_map`, `CollaredPiece.isEquivalent_map`.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon

variable {d : ℕ} {M M' : Type} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
  [TopologicalSpace M']
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M'] [T2Space M']

namespace SmoothPiece

variable [IsManifold (collarModel d) ∞ M] [IsManifold (collarModel d) ∞ M'] {A B : Type}
  [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin d)) A] [IsManifold (𝓡 d) ∞ A]
  [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin d)) B] [IsManifold (𝓡 d) ∞ B]

/-- The image of a piece under a map which is injective on it and a local diffeomorphism at each of
its points. -/
def map (P : SmoothPiece (d := d) M A B) (G : M → M') (hinj : InjOn G P.carrier)
    (hl : ∀ q ∈ P.carrier, IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞ G q) :
    SmoothPiece (d := d) M' A B where
  carrier := G '' P.carrier
  inMap := G ∘ P.inMap
  outMap := G ∘ P.outMap
  isCompact_carrier :=
    P.isCompact_carrier.image_of_continuousOn fun q hq ↦
      (hl q hq).contMDiffAt.continuousAt.continuousWithinAt
  inMap_mem p := mem_image_of_mem G (P.inMap_mem p)
  outMap_mem p := mem_image_of_mem G (P.outMap_mem p)
  isOpenEmbedding_inMap := by
    have : CompactSpace P.carrier := isCompact_iff_compactSpace.1 P.isCompact_carrier
    have hc : Continuous fun q : P.carrier ↦
        (⟨G q, mem_image_of_mem G q.2⟩ : G '' P.carrier) :=
      (continuous_iff_continuousAt.2 fun q : P.carrier ↦
        (hl q q.2).contMDiffAt.continuousAt.comp
          (continuous_subtype_val (p := (· ∈ P.carrier))).continuousAt).subtype_mk _
    exact ((hc.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn G P.carrier hinj)
      ).isOpenEmbedding.comp P.isOpenEmbedding_inMap :)
  isOpenEmbedding_outMap := by
    have : CompactSpace P.carrier := isCompact_iff_compactSpace.1 P.isCompact_carrier
    have hc : Continuous fun q : P.carrier ↦
        (⟨G q, mem_image_of_mem G q.2⟩ : G '' P.carrier) :=
      (continuous_iff_continuousAt.2 fun q : P.carrier ↦
        (hl q q.2).contMDiffAt.continuousAt.comp
          (continuous_subtype_val (p := (· ∈ P.carrier))).continuousAt).subtype_mk _
    exact ((hc.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn G P.carrier hinj)
      ).isOpenEmbedding.comp P.isOpenEmbedding_outMap :)
  contMDiff_inMap p := (hl _ (P.inMap_mem p)).contMDiffAt.comp p (P.contMDiff_inMap p)
  contMDiff_outMap p := (hl _ (P.outMap_mem p)).contMDiffAt.comp p (P.contMDiff_outMap p)
  isLocalDiffeomorphAt_inMap p hp :=
    (P.isLocalDiffeomorphAt_inMap p hp).comp _ _ (hl _ (P.inMap_mem p))
  isLocalDiffeomorphAt_outMap p hp :=
    (P.isLocalDiffeomorphAt_outMap p hp).comp _ _ (hl _ (P.outMap_mem p))
  disjoint_maps := by
    rw [disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact disjoint_left.1 P.disjoint_maps ⟨p, rfl⟩
      ⟨q, hinj (P.outMap_mem q) (P.inMap_mem p) hq⟩
  isOpen_inner := by
    rw [image_comp, image_comp, ← image_union, ← hinj.image_sdiff_subset (union_subset
      (image_subset_iff.2 fun p _ ↦ P.inMap_mem p) (image_subset_iff.2 fun p _ ↦ P.outMap_mem p))]
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨Φ, hqΦ, hΦ⟩ := hl q hq.1
    have hopen : IsOpen (Φ.toOpenPartialHomeomorph '' (Φ.source ∩ (P.inner : Set M))) :=
      Φ.toOpenPartialHomeomorph.isOpen_image_source_inter P.inner.isOpen
    refine mem_of_superset (hopen.mem_nhds ⟨q, ⟨hqΦ, hq⟩, (hΦ hqΦ).symm⟩) ?_
    rintro _ ⟨r, ⟨hrΦ, hr⟩, rfl⟩
    exact ⟨r, hr, hΦ hrΦ⟩
  isInteriorPoint := by
    rw [image_comp, image_comp, ← image_union, ← hinj.image_sdiff_subset (union_subset
      (image_subset_iff.2 fun p _ ↦ P.inMap_mem p) (image_subset_iff.2 fun p _ ↦ P.outMap_mem p))]
    rintro _ ⟨q, hq, rfl⟩
    exact ((hl q hq.1).isInteriorPoint_iff (by simp)).1 (P.isInteriorPoint q hq)

/-- A piece is diffeomorphic to its image, compatibly with the collars. -/
theorem exists_diffeomorph_map (P : SmoothPiece (d := d) M A B) (G : M → M')
    (hinj : InjOn G P.carrier)
    (hl : ∀ q ∈ P.carrier, IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞ G q) :
    ∃ φ : P.Space ≃ₘ^∞⟮collarModel d, collarModel d⟯ (P.map G hinj hl).Space,
      (∀ q, (P.map G hinj hl).val (φ q) = G (P.val q)) ∧
      (∀ p, φ (P.inIncl p) = (P.map G hinj hl).inIncl p) ∧
      ∀ p, φ (P.outIncl p) = (P.map G hinj hl).outIncl p := by
  set P' := P.map G hinj hl
  let φ : P.Space → P'.Space := fun q ↦ ⟨G (P.val q), mem_image_of_mem G (P.val_mem q)⟩
  have hφc : Continuous φ := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun q ↦
    (hl _ (P.val_mem q)).contMDiffAt.continuousAt.comp P.continuous_val.continuousAt) _
  have hloc : IsLocalDiffeomorph (collarModel d) (collarModel d) ∞ φ := fun q ↦ by
    obtain ⟨(w | p) | p, rfl⟩ := P.surjective_cover q
    · refine IsLocalDiffeomorphAt.of_comp (f := P'.val) (P'.isLocalDiffeomorphAt_val ?_)
        hφc.continuousAt ((P.isLocalDiffeomorphAt_val (q := P.innerIncl w) w.2).comp
          (K := collarModel d) (P := M') (hl _ w.2.1))
      refine ⟨mem_image_of_mem G w.2.1, ?_⟩
      rintro (⟨r, hr, hr'⟩ | ⟨r, hr, hr'⟩)
      · exact w.2.2 (.inl ⟨r, hr, hinj (P.inMap_mem r) w.2.1 hr'⟩)
      · exact w.2.2 (.inr ⟨r, hr, hinj (P.outMap_mem r) w.2.1 hr'⟩)
    · exact (P.isLocalDiffeomorph_inIncl p).of_comp_right (P'.isLocalDiffeomorph_inIncl p)
    · exact (P.isLocalDiffeomorph_outIncl p).of_comp_right (P'.isLocalDiffeomorph_outIncl p)
  have hb : Bijective φ := by
    refine ⟨fun u v h ↦ P.val_injective (hinj (P.val_mem u) (P.val_mem v) (congrArg P'.val h)),
      fun r ↦ ?_⟩
    obtain ⟨q, hq, hqr⟩ := P'.val_mem r
    exact ⟨⟨q, hq⟩, P'.val_injective hqr⟩
  exact ⟨Manifold.diffeomorphOfBijectiveLocal φ hloc hb, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The image of a piece has an equivalent bordism. -/
theorem isEquivalent_map [T2Space M] {X Y : ClosedManifold d}
    (P : SmoothPiece (d := d) M X.carrier Y.carrier) (G : M → M') (hinj : InjOn G P.carrier)
    (hl : ∀ q ∈ P.carrier, IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞ G q) :
    UnorientedBordism.IsEquivalent P.toUnorientedBordism
      (P.map G hinj hl).toUnorientedBordism :=
  let ⟨φ, _, hin, hout⟩ := P.exists_diffeomorph_map G hinj hl
  ⟨φ, fun _ ↦ .of_forall hin, fun _ ↦ .of_forall hout⟩

end SmoothPiece

namespace CollaredPiece

variable [IsManifold (collarModel d) ∞ M] [IsManifold (collarModel d) ∞ M']
  {o : ManifoldOrientation (collarModel d) M} {o' : ManifoldOrientation (collarModel d) M'}
  {A B : ClosedOrientedManifold d}

/-- The image of a piece under a map which is injective on it and an orientation-preserving local
diffeomorphism at each of its points. -/
def map (P : CollaredPiece o A B) (G : M → M') (hinj : InjOn G P.carrier)
    (hl : ∀ q ∈ P.carrier, IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞ G q)
    (ho : ∀ q ∈ P.carrier, PreservesOrientationAt o o' G q) : CollaredPiece o' A B where
  toSmoothPiece := P.toSmoothPiece.map G hinj hl
  isOrientationPreserving_inMap p := PreservesOrientationAt.comp (g := G) (ho _ (P.inMap_mem p))
    (P.isOrientationPreserving_inMap p) ((hl _ (P.inMap_mem p)).mdifferentiableAt (by simp))
    ((P.contMDiff_inMap p).mdifferentiableAt (by simp))
  isOrientationReversing_outMap p := PreservesOrientationAt.comp (g := G)
    (preservesOrientationAt_neg_neg_iff.2 (ho _ (P.outMap_mem p)))
    (P.isOrientationReversing_outMap p) ((hl _ (P.outMap_mem p)).mdifferentiableAt (by simp))
    ((P.contMDiff_outMap p).mdifferentiableAt (by simp))

/-- The image of a piece has an equivalent oriented bordism. -/
theorem isEquivalent_map [T2Space M] (P : CollaredPiece o A B) (G : M → M')
    (hinj : InjOn G P.carrier)
    (hl : ∀ q ∈ P.carrier, IsLocalDiffeomorphAt (collarModel d) (collarModel d) ∞ G q)
    (ho : ∀ q ∈ P.carrier, PreservesOrientationAt o o' G q) :
    Bordism.IsEquivalent P.toBordism (P.map G hinj hl ho).toBordism := by
  obtain ⟨φ, hφ, hin, hout⟩ := P.toSmoothPiece.exists_diffeomorph_map G hinj hl
  set P' := P.map G hinj hl ho
  refine ⟨φ, fun q ↦ ?_, fun _ ↦ .of_forall hin, fun _ ↦ .of_forall hout⟩
  exact PreservesOrientationAt.of_comp_left (o' := P'.orientation) (g := P'.val)
    (P'.isOrientationPreserving_val _)
    (PreservesOrientationAt.congr (PreservesOrientationAt.comp (g := G) (ho _ (P.val_mem q))
      (P.isOrientationPreserving_val q)
      ((hl _ (P.val_mem q)).mdifferentiableAt (by simp))
      ((P.contMDiff_val _).mdifferentiableAt (by simp))) (.of_forall fun r ↦ hφ r))
    ((P'.contMDiff_val _).mdifferentiableAt (by simp)) (φ.mdifferentiable (by simp) q)

end CollaredPiece

end Canon
