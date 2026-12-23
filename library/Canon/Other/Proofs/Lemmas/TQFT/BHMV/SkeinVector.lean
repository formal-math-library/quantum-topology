import Canon.Other.Proofs.Lemmas.Skein.FramedLink.InteriorExtension
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaRelations
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Equivalence

/-!
# Vectors of the skein module of a filling

For an invariant `θ` of closed linked bordisms with values of `θ_p`, invariant under equivalence,
the vector of a weighted filling of a surface with a link in its interior depends only on the
skein class of the link, linearly, as soon as the invariants of connected closed manifolds are
linear in the skein class.

## Main results

* `Canon.WeightedBordism.exists_skeinVector`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.WeightedBordism

variable {S T : ExtendedSurface}

/-- Containing isotopic links of the interior, a weighted bordism gives equivalent linked
bordisms. -/
theorem isEquivalent_withLink (x : WeightedBordism S T)
    {L L' : FramedLink (collarModel 2) x.bordism.carrier} (h : L.IsIsotopic L') (hL hL') :
    (x.withLink L hL).IsEquivalent (x.withLink L' hL') :=
  ⟨rfl, Diffeomorph.refl _ _ _, isOrientationPreserving_id _, fun _ => .rfl, fun _ => .rfl,
    Relation.EqvGen.trans _ L _ (FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i =>
      funext fun t => by
      show L.band i t = tangentMap (collarModel 2) (collarModel 2) id (L.band i t)
      rw [tangentMap_id]
      rfl) h⟩

variable (x : WeightedBordism ExtendedSurface.empty S)
  (y : LinkedBordism S ExtendedSurface.empty)

/-- A ball in the interior of a filling is carried to a positive ball of the composite with a
test, off the link of the test. -/
theorem exists_positiveEmbedding_comp {φ : EuclideanSpace ℝ (Fin 3) → x.bordism.carrier}
    (hφ : Skein.IsPositiveEmbedding x.bordism.orientation φ) :
    Skein.IsPositiveEmbedding (x.comp y.toWeightedBordism).bordism.orientation
        ((x.bordism.gluing y.bordism).inl ∘ φ) ∧
      (∀ q, MDifferentiableAt (collarModel 2) (collarModel 2) (x.bordism.gluing y.bordism).inl
        (φ q)) ∧
      Disjoint (Bundle.TotalSpace.proj ''
          (tangentMap (collarModel 2) (collarModel 2) (x.bordism.gluing y.bordism).inr ''
            y.link.support))
        ((x.bordism.gluing y.bordism).inl '' range φ) := by
  have hint := fun q => hφ.range_subset_interior ⟨q, rfl⟩
  have haway := fun q => (LinkedBordism.notMem_zeroSections x.bordism (hint q)).2
  have hd := fun q => (x.bordism.gluing y.bordism).isLocalDiffeomorphAt_inl (haway q)
  refine ⟨hφ.comp_at (x.bordism.gluing y.bordism).inl_injective hd
    (fun q => (x.bordism.gluing y.bordism).preservesOrientationAt_inl
      (hc₁ := x.bordism.isOrientationPreserving_gluing₁ y.bordism)
      (hc₂ := x.bordism.isOrientationReversing_gluing₂ y.bordism) (haway q)),
    fun q => (hd q).mdifferentiableAt (by simp), ?_⟩
  refine (LinkedBordism.disjoint_interior_images x.bordism y.bordism).symm.mono ?_
    (image_mono hφ.range_subset_interior)
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  exact ⟨q.proj, y.link_subset_interior ⟨q, hq, rfl⟩, rfl⟩

/-- A link that agrees with a local model in a ball and whose other framed points lie over the
interior lies in the interior. -/
theorem proj_band_mem_interior_of_agreesWith {W : Bordism S.surface T.surface}
    {φ : EuclideanSpace ℝ (Fin 3) → W.carrier} (hφ : Skein.IsPositiveEmbedding W.orientation φ)
    {K : Set (TangentBundle (collarModel 2) W.carrier)} {P : Set (EuclideanSpace ℝ (Fin 3))}
    {L : FramedLink (collarModel 2) W.carrier} (h : Skein.AgreesWith φ K P L)
    (hK : ∀ q ∈ K, q.proj ∈ (collarModel 2).interior W.carrier) (i : Fin L.numComponents) (t : ℝ) :
    (L.band i t).proj ∈ (collarModel 2).interior W.carrier := by
  have hm : L.band i t ∈ L.support := mem_iUnion.2 ⟨i, t, rfl⟩
  rw [h.2] at hm
  rcases hm with hm | ⟨q, -, hq⟩
  · exact hK _ hm
  · exact hq ▸ hφ.range_subset_interior ⟨q, rfl⟩

/-- A link of the interior has its framed points over the interior. -/
theorem proj_mem_interior_of_mem_support {W : Bordism S.surface T.surface}
    {L : FramedLink (collarModel 2) W.carrier}
    (hL : ∀ i t, (L.band i t).proj ∈ (collarModel 2).interior W.carrier) :
    ∀ q ∈ L.support, q.proj ∈ (collarModel 2).interior W.carrier := by
  intro q hq
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
  exact hL i t

/-- For a weighted filling, the vector of the filling with a link in its interior is a linear
function of the skein class of the link. -/
theorem exists_skeinVector {p : ℕ} {a : ℂˣ}
    {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    (hinv : ∀ W W', W.IsEquivalent W' → θ W = θ W')
    (hlin : ∀ A : ClosedOrientedManifold 3, ConnectedSpace A.carrier →
      ∃ Φ : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ, ∀ (K : FramedLink (𝓡 3) A.carrier) v,
        A.IsPairValue p a K v → v = Φ (SkeinModule.mk A.orientation ℂ a K)) :
    ∃ q : SkeinModule (I := collarModel 2) x.bordism.orientation ℂ a →ₗ[ℂ] bhmvSpace θ S,
      ∀ (L : FramedLink (collarModel 2) x.bordism.carrier)
        (hL : ∀ i t, (L.band i t).proj ∈ (collarModel 2).interior x.bordism.carrier),
        q (SkeinModule.mk (I := collarModel 2) x.bordism.orientation ℂ a L) =
          bhmvSpace.vector θ (x.withLink L hL) := by
  classical
  let F : FramedLink (collarModel 2) x.bordism.carrier → bhmvSpace θ S := fun L =>
    if h : ∀ i t, (L.band i t).proj ∈ (collarModel 2).interior x.bordism.carrier then
      bhmvSpace.vector θ (x.withLink L h) else 0
  have hF : ∀ L h, F L = bhmvSpace.vector θ (x.withLink L h) := fun L h => dif_pos h
  have hiso : ∀ {L L' : FramedLink (collarModel 2) x.bordism.carrier}, L.IsIsotopic L' →
      ∀ hL hL', F L = F L' := fun {L L'} h hL hL' => by
    rw [hF L hL, hF L' hL']
    refine universalSpace.ext_evaluate fun y => ?_
    show universalSpace.evaluate y (universalSpace.vector _ _) =
      universalSpace.evaluate y (universalSpace.vector _ _)
    rw [universalSpace.evaluate_vector, universalSpace.evaluate_vector]
    exact hinv _ _ ((x.isEquivalent_withLink h hL hL').comp (.refl y))
  obtain ⟨F', hF', hF'F⟩ := FramedLink.IsInteriorInvariant.exists_extension (f := F)
    fun L L' e r Φ hΦ hint h0 h1 => hiso (.rel _ _ ⟨e, r, Φ, hΦ.1, hΦ.2, h0, h1⟩)
      (fun i t => h0 i t ▸ hint i (0, t))
      fun j t => by
        show (collarModel 2).IsInteriorPoint _
        obtain ⟨i, rfl⟩ := e.surjective j
        have := hint i (1, if r i then -t else t)
        rw [h1] at this
        cases hr : r i <;> simp_all
  refine ⟨SkeinModule.lift F' (fun L L' h => hF' L L' (.rel _ _ h)) ?_ ?_, fun L hL => ?_⟩
  · intro L LA LB h
    obtain ⟨L', LA', LB', e, eA, eB, hint, φ, K, hφ, h₁, h₂, h₃⟩ := h.exists_interior
    rw [hF' L L' e, hF' LA LA' eA, hF' LB LB' eB]
    have hi : ∀ i t, (L'.band i t).proj ∈ (collarModel 2).interior x.bordism.carrier :=
      fun i t => hint (L'.proj_band_mem_image i t)
    have hK : ∀ q ∈ K, q.proj ∈ (collarModel 2).interior x.bordism.carrier :=
      fun q hq => proj_mem_interior_of_mem_support hi q (h₁.2.ge (.inl hq))
    have hiA := proj_band_mem_interior_of_agreesWith hφ h₂ hK
    have hiB := proj_band_mem_interior_of_agreesWith hφ h₃ hK
    rw [hF'F L' hi, hF'F LA' hiA, hF'F LB' hiB, hF L' hi, hF LA' hiA, hF LB' hiB]
    refine universalSpace.ext_evaluate fun y => ?_
    obtain ⟨hφ', hd, hC⟩ := x.exists_positiveEmbedding_comp y hφ
    let ev : bhmvSpace θ S →ₗ[ℂ] ℂ := universalSpace.evaluate y
    show ev _ = ev _
    rw [map_add, map_smul, map_smul]
    show universalSpace.evaluate y (universalSpace.vector _ _) =
      (a : ℂ) • universalSpace.evaluate y (universalSpace.vector _ _) +
        (↑a⁻¹ : ℂ) • universalSpace.evaluate y (universalSpace.vector _ _)
    rw [universalSpace.evaluate_vector, universalSpace.evaluate_vector,
      universalSpace.evaluate_vector, smul_eq_mul, smul_eq_mul]
    exact thetaValue_kauffmanTriple hlin (W := x.comp y.toWeightedBordism)
      (L := ((x.withLink L' hi).comp y).link) (LA := ((x.withLink LA' hiA).comp y).link)
      (LB := ((x.withLink LB' hiB).comp y).link)
      (hL := fun i t => ((x.withLink L' hi).comp y).link_subset_interior
        (FramedLink.proj_band_mem_image _ i t))
      (hA := fun i t => ((x.withLink LA' hiA).comp y).link_subset_interior
        (FramedLink.proj_band_mem_image _ i t))
      (hB := fun i t => ((x.withLink LB' hiB).comp y).link_subset_interior
        (FramedLink.proj_band_mem_image _ i t))
      ⟨_, _, hφ', h₁.map_union_at hφ.2.1 hd (x.bordism.gluing y.bordism).inl_injective hC
          ((x.withLink L' hi).support_comp y),
        h₂.map_union_at hφ.2.1 hd (x.bordism.gluing y.bordism).inl_injective hC
          ((x.withLink LA' hiA).support_comp y),
        h₃.map_union_at hφ.2.1 hd (x.bordism.gluing y.bordism).inl_injective hC
          ((x.withLink LB' hiB).support_comp y)⟩ (hθ ((x.withLink L' hi).comp y))
      (hθ ((x.withLink LA' hiA).comp y)) (hθ ((x.withLink LB' hiB).comp y))
  · intro L L₁ h
    obtain ⟨L', L₁', e, e₁, hint, φ, hφ, h₁⟩ := h.exists_interior
    rw [hF' L L' e, hF' L₁ L₁' e₁]
    have hi : ∀ i t, (L'.band i t).proj ∈ (collarModel 2).interior x.bordism.carrier :=
      fun i t => hint (L'.proj_band_mem_image i t)
    have hi₁ := proj_band_mem_interior_of_agreesWith hφ h₁ (proj_mem_interior_of_mem_support hi)
    rw [hF'F L' hi, hF'F L₁' hi₁, hF L' hi, hF L₁' hi₁]
    refine universalSpace.ext_evaluate fun y => ?_
    obtain ⟨hφ', hd, hC⟩ := x.exists_positiveEmbedding_comp y hφ
    let ev : bhmvSpace θ S →ₗ[ℂ] ℂ := universalSpace.evaluate y
    show ev _ = ev _
    rw [map_smul]
    show universalSpace.evaluate y (universalSpace.vector _ _) =
      -((a : ℂ) ^ 2 + (↑a⁻¹ : ℂ) ^ 2) • universalSpace.evaluate y (universalSpace.vector _ _)
    rw [universalSpace.evaluate_vector, universalSpace.evaluate_vector, smul_eq_mul]
    have hs := h₁.map_union_at hφ.2.1 hd (x.bordism.gluing y.bordism).inl_injective hC
      ((x.withLink L₁' hi₁).support_comp y)
    have hsupp : ((x.withLink L' hi).comp y).link.support =
        tangentMap (collarModel 2) (collarModel 2) (x.bordism.gluing y.bordism).inl '' L'.support ∪
          tangentMap (collarModel 2) (collarModel 2) (x.bordism.gluing y.bordism).inr ''
            y.link.support :=
      (x.withLink L' hi).support_comp y
    exact thetaValue_trivialCircleExtension hlin (W := x.comp y.toWeightedBordism)
      (L := ((x.withLink L' hi).comp y).link) (L' := ((x.withLink L₁' hi₁).comp y).link)
      (hL := fun i t => ((x.withLink L' hi).comp y).link_subset_interior
        (FramedLink.proj_band_mem_image _ i t))
      (hL' := fun i t => ((x.withLink L₁' hi₁).comp y).link_subset_interior
        (FramedLink.proj_band_mem_image _ i t))
      ⟨_, hφ', hsupp ▸ hs⟩ (hθ ((x.withLink L' hi).comp y)) (hθ ((x.withLink L₁' hi₁).comp y))
  · rw [SkeinModule.lift_mk, hF'F L hL]
    exact hF L hL

end Canon.WeightedBordism

end
