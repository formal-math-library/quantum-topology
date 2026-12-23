import Canon.Other.Proofs.Lemmas.Manifold.ComponentInduction
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LinkPresentationExistence
import Canon.Other.Proofs.Lemmas.Skein.SurfaceAlgebra.Components
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.ClosedSides
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Transport
import Canon.Other.Proofs.TQFT.BHMV.UniversalConstruction

/-!
# Existence of the values of `θ_p`

At a level `p ≥ 3` and a primitive `2p`-th root of unity the invariant of a connected closed
manifold with a banded link has a value, since the link has a diagram. The components of a closed
linked bordism are such pairs, so `θ_p` has a value on every closed linked bordism.

## Main results

* `Canon.ClosedOrientedManifold.exists_isPairValue`
* `Canon.LinkedBordism.exists_isThetaValue`
-/

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

variable {p : ℕ} {a : ℂˣ}

/-- The invariant of a connected manifold with a banded link has a value. -/
theorem ClosedOrientedManifold.exists_isPairValue (M : ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (L : FramedLink (𝓡 3) M.carrier) : ∃ x, M.IsPairValue p a L x :=
  let ⟨D, S, h⟩ := M.exists_isLinkPresentedBy L
  ⟨D.pairValue p a S, ⟨hp, ha⟩, D, S, h, rfl⟩

/-- The components of a framed link in a clopen part form a link of that part, and they are the
framed points over it. -/
theorem FramedLink.exists_support_eq_preimage {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
    [TopologicalSpace X] [T2Space X] [ChartedSpace H X] [IsManifold I ∞ X]
    (L : FramedLink I X) {U : Opens X} (hU : IsClosed (U : Set X)) :
    ∃ K : FramedLink I U, tangentMap I I (Subtype.val : U → X) '' K.support =
      L.support ∩ Bundle.TotalSpace.proj ⁻¹' (U : Set X) := by
  classical
  let s := Finset.univ.filter fun i => (L.band i 0).proj ∈ U
  have hin : ∀ i t, (L.band i t).proj ∈ U → i ∈ s := fun i t ht => Finset.mem_filter.2
    ⟨Finset.mem_univ _, (isPreconnected_range
      (L.isFramedLinkBand.contMDiff_proj i).continuous).subset_isClopen ⟨hU, U.isOpen⟩
        ⟨_, mem_range_self t, ht⟩ (mem_range_self (f := fun t => (L.band i t).proj) 0)⟩
  let K₁ := L.sublink (s.orderEmbOfFin rfl).toEmbedding
  have hK₁ : K₁.image ⊆ (U : Set X) := fun x hx => by
    obtain ⟨j, t, rfl⟩ := FramedLink.mem_image.1 hx
    have h0 := (Finset.mem_filter.1 (s.orderEmbOfFin_mem rfl j)).2
    exact (isPreconnected_range (L.isFramedLinkBand.contMDiff_proj _).continuous).subset_isClopen
      ⟨hU, U.isOpen⟩ ⟨_, mem_range_self 0, h0⟩
      (mem_range_self (f := fun t => (L.band (s.orderEmbOfFin rfl j) t).proj) t)
  obtain ⟨K, hK⟩ := K₁.exists_map_subtypeVal_eq U hK₁
  refine ⟨K, ?_⟩
  have himm : ∀ x : U, Injective (mfderiv I I (Subtype.val : U → X) x) := fun x =>
    ((U.isLocalDiffeomorph_val (n := ∞) x).mfderivToContinuousLinearEquiv (by simp)).injective
  rw [← FramedLink.support_map K (contMDiff_subtype_val (n := ∞)) Subtype.val_injective himm,
    hK Subtype.val_injective himm]
  ext v
  constructor
  · intro hv
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hv
    exact ⟨mem_iUnion.2 ⟨_, t, rfl⟩, hK₁ (FramedLink.mem_image.2 ⟨j, t, rfl⟩)⟩
  · rintro ⟨hv, hvU⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv
    obtain ⟨j, hj⟩ := (Set.ext_iff.1 (s.range_orderEmbOfFin rfl) i).2 (hin i t hvU)
    exact mem_iUnion.2 ⟨j, t, by show L.band _ t = _; rw [← hj]; rfl⟩

/-- `θ_p` has a value on every closed linked bordism. -/
theorem LinkedBordism.exists_isThetaValue
    (W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty) (hp : 3 ≤ p)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) : ∃ x, W.IsThetaValue p a x := by
  classical
  have : IsEmpty ExtendedSurface.empty.surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  obtain ⟨C, κ, hκ⟩ : ∃ (C : ClosedOrientedManifold 3)
      (κ : C.carrier ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ W.bordism.carrier),
      IsOrientationPreserving C.orientation W.bordism.orientation κ :=
    W.bordism.exists_closedOrientedManifold_diffeomorph
  let L := W.link.mapAt (f := κ.symm) κ.symm.injective fun _ _ => κ.symm.isLocalDiffeomorph _
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) C.carrier
  obtain ⟨ι, hι, U, hcov, hdis, hUc⟩ := exists_connected_opens C.carrier
  have hcl : ∀ i, IsClosed (U i : Set C.carrier) := fun i =>
    have := (hUc i).1
    (isCompact_iff_compactSpace.2 inferInstance).isClosed
  have := Fintype.ofFinite ι
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  choose K hK using fun i => L.exists_support_eq_preimage (hcl i)
  have hv : ∀ i, ∃ x, (C.part (U i) (hcl i)).IsPairValue p a (K i) x := fun i =>
    have : ConnectedSpace (C.part (U i) (hcl i)).carrier := (hUc i).2
    ClosedOrientedManifold.exists_isPairValue _ hp ha _
  choose v hv using hv
  have hl : ∀ i, IsLocalDiffeomorph (𝓡 3) (collarModel 2) ∞
      (κ ∘ (Subtype.val : U i → C.carrier)) := fun i x =>
    ((U i).isLocalDiffeomorph_val x).comp _ _ (κ.isLocalDiffeomorph _)
  have hrange : ∀ i, range (κ ∘ (Subtype.val : U i → C.carrier)) = κ '' U i := fun i => by
    rw [range_comp, Subtype.range_coe]
  refine ⟨_, _, fun k => C.part (U (e k)) (hcl _), fun k => κ ∘ Subtype.val, fun k => K (e k),
    fun k => v (e k), fun k => ⟨(hUc _).2, κ.injective.comp Subtype.val_injective, hl _,
      hκ.comp (C.orientation.isOrientationPreserving_restrict _) (κ.mdifferentiable (by simp))
        ((U (e k)).isLocalDiffeomorph_val.mdifferentiable (n := ∞) (by simp))⟩,
    fun k l hkl => ?_, ?_, ?_, fun k => hv _, rfl⟩
  · show Disjoint (range _) (range _)
    rw [hrange, hrange]
    exact (disjoint_image_iff κ.injective).2 (hdis (e.injective.ne hkl))
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨i, hi⟩ := hcov (κ.symm y)
    exact mem_iUnion.2 ⟨e.symm i, ⟨κ.symm y, by rwa [e.apply_symm_apply]⟩,
      κ.apply_symm_apply y⟩
  · have hLs : tangentMap (𝓡 3) (collarModel 2) κ '' L.support = W.link.support := by
      rw [W.link.support_mapAt, image_image]
      refine (image_congr fun q _ => ?_).trans (image_id _)
      rw [← tangentMap_comp_at q (κ.mdifferentiable (by simp) _)
        (κ.symm.mdifferentiable (by simp) _), show κ ∘ κ.symm = id from funext κ.apply_symm_apply,
        tangentMap_id]
    rw [← hLs, show L.support = ⋃ k, L.support ∩ Bundle.TotalSpace.proj ⁻¹'
      (U (e k) : Set C.carrier) from ?_, image_iUnion]
    · refine iUnion_congr fun k => ?_
      rw [← hK, image_image]
      exact image_congr fun q _ => tangentMap_comp_at q (κ.mdifferentiable (by simp) _)
        ((U (e k)).isLocalDiffeomorph_val.mdifferentiable (n := ∞) (by simp) _)
    · refine Subset.antisymm (fun q hq => ?_) (iUnion_subset fun k => inter_subset_left)
      obtain ⟨i, hi⟩ := hcov q.proj
      exact mem_iUnion.2 ⟨e.symm i, hq, by rwa [mem_preimage, e.apply_symm_apply]⟩

end Canon

end
