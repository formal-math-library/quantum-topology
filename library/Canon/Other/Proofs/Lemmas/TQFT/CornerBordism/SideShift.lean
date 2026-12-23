import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Glue.Faces
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Shift
import Canon.Other.Proofs.Lemmas.Manifold.ReparamComponents
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.EquivalentVia

/-!
# Moving the sides of a bordism with corners

Bordisms with corners matched by a diffeomorphism up to a fibrewise shift of the interval of
each side, fixed near the ends, are equivalent.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon.CornerBordism

open Canon.Manifold

variable {d : ℕ} {X Y : ClosedOrientedManifold d} {W W' : Bordism X Y}

/-- A boundary point among those moved by a shift along a side lies on the side. -/
theorem snd_eq_zero_of_mem_support {Z : ClosedOrientedManifold d} {A : Type*} [TopologicalSpace A]
    [ChartedSpace (ModelProd (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1))
      (EuclideanHalfSpace 1)) A] [IsManifold (cornerModel d) ∞ A]
    {S : Z.SideCollar → A} (hS : IsLocalDiffeomorph (cornerModel d) (cornerModel d) ∞ S)
    {g : IntervalShift} {q : Z.SideCollar} (hq : q ∈ g.support)
    (hb : (cornerModel d).IsBoundaryPoint (S q)) : q.2 = 0 := by
  rw [← (hS q).isBoundaryPoint_iff (by simp)] at hb
  change q ∈ (cornerModel d).boundary _ at hb
  rw [ModelWithCorners.boundary_prod, ModelWithCorners.boundary_prod, boundary_Icc,
    ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡 d)] at hb
  have := g.margin_pos
  rcases hb with ⟨-, h⟩ | ⟨⟨-, h | h⟩ | h, -⟩
  · exact halfLineCoord_eq_zero.1 (isBoundaryPoint_halfLine_iff.1 h)
  · exact absurd (congrArg Subtype.val h) (ne_of_gt (this.trans_le hq.1))
  · exact absurd (congrArg Subtype.val h) (ne_of_lt (lt_of_le_of_lt hq.2.1 (sub_lt_self 1 this)))
  · exact h.1.elim

variable (M : CornerBordism W W')

/-- The shift along the side over the source. -/
def inShift (g : IntervalShift) : M.carrier ≃ₘ^∞⟮cornerModel d, cornerModel d⟯ M.carrier :=
  g.along M.isOpenEmbedding_inSide.injective M.isLocalDiffeomorph_inSide

/-- The shift along the side over the target. -/
def outShift (g : IntervalShift) : M.carrier ≃ₘ^∞⟮cornerModel d, cornerModel d⟯ M.carrier :=
  g.along M.isOpenEmbedding_outSide.injective M.isLocalDiffeomorph_outSide

variable {M}

theorem eventually_symm_along {Z : ClosedOrientedManifold d} {A : Type*} [TopologicalSpace A]
    {S : Z.SideCollar → M.carrier} (g : IntervalShift) (hS : Injective S)
    (hS' : IsLocalDiffeomorph (cornerModel d) (cornerModel d) ∞ S) {c : A → M.carrier} {a : A}
    (hc : ContinuousAt c a) (ha : c a ∉ S '' g.support) :
    ∀ᶠ p in 𝓝 a, (g.along hS hS').symm (c p) = c p :=
  (hc.eventually (g.along_eventuallyEq_id hS hS' ha)).mono fun _ hp ↦
    (g.along hS hS').symm_apply_eq.2 hp.symm

theorem botCollar_notMem_support (g : IntervalShift) (w : W.carrier) :
    M.botCollar (w, 0) ∉ M.inSide '' g.support ∧ M.botCollar (w, 0) ∉ M.outSide '' g.support := by
  have hb : (cornerModel d).IsBoundaryPoint (M.botCollar (w, 0)) :=
    isBoundaryPoint_zeroSection M.isLocalDiffeomorph_botCollar w
  constructor
  all_goals
    rintro ⟨⟨⟨x, u⟩, s⟩, hq, he⟩
    rw [← he] at hb
  · obtain rfl := snd_eq_zero_of_mem_support M.isLocalDiffeomorph_inSide hq hb
    exact (g.margin_pos.trans_le hq.1).ne' (M.botCollar_eq_inSide he.symm).1
  · obtain rfl := snd_eq_zero_of_mem_support M.isLocalDiffeomorph_outSide hq hb
    exact (g.margin_pos.trans_le hq.1).ne' (M.botCollar_eq_outSide he.symm).1

theorem topCollar_notMem_support (g : IntervalShift) (w : W'.carrier) :
    M.topCollar (w, 0) ∉ M.inSide '' g.support ∧ M.topCollar (w, 0) ∉ M.outSide '' g.support := by
  have hb : (cornerModel d).IsBoundaryPoint (M.topCollar (w, 0)) :=
    isBoundaryPoint_zeroSection M.isLocalDiffeomorph_topCollar w
  constructor
  all_goals
    rintro ⟨⟨⟨x, u⟩, s⟩, hq, he⟩
    rw [← he] at hb
  · obtain rfl := snd_eq_zero_of_mem_support M.isLocalDiffeomorph_inSide hq hb
    exact (lt_of_le_of_lt hq.2.1 (sub_lt_self 1 g.margin_pos)).ne
      (M.topCollar_eq_inSide he.symm).1
  · obtain rfl := snd_eq_zero_of_mem_support M.isLocalDiffeomorph_outSide hq hb
    exact (lt_of_le_of_lt hq.2.1 (sub_lt_self 1 g.margin_pos)).ne
      (M.topCollar_eq_outSide he.symm).1

/-- A diffeomorphism which matches the bottom and the top, and the sides up to shifts of their
intervals, gives an equivalence that moves components in the same way. -/
theorem IsEquivalentVia.of_shift {M M' : CornerBordism W W'} (g g' : IntervalShift)
    (F : M.carrier ≃ₘ^∞⟮cornerModel d, cornerModel d⟯ M'.carrier)
    (hF : IsOrientationPreserving M.orientation M'.orientation F)
    {f : ConnectedComponents M.carrier → ConnectedComponents M'.carrier}
    (hf : ∀ p, ConnectedComponents.mk (F p) = f (ConnectedComponents.mk p))
    (hb : ∀ w, F ∘ M.botCollar =ᶠ[𝓝 (w, 0)] M'.botCollar)
    (ht : ∀ w, F ∘ M.topCollar =ᶠ[𝓝 (w, 0)] M'.topCollar)
    (hi : ∀ a, F ∘ M.inSide =ᶠ[𝓝 (a, 0)]
      M'.inSide ∘ Prod.map (Prod.map id g.onIcc) id)
    (ho : ∀ a, F ∘ M.outSide =ᶠ[𝓝 (a, 0)]
      M'.outSide ∘ Prod.map (Prod.map id g'.onIcc) id) :
    IsEquivalentVia M M' f := by
  let σ := M'.inShift g
  let τ := M'.outShift g'
  have hσ : IsOrientationPreserving M'.orientation M'.orientation σ.symm :=
    (g.isOrientationPreserving_along _ _ M'.orientation).symm_diffeomorph
  have hτ : IsOrientationPreserving M'.orientation M'.orientation τ.symm :=
    (g'.isOrientationPreserving_along _ _ M'.orientation).symm_diffeomorph
  have hlow : ∀ {A : Type} [TopologicalSpace A] (a : A),
      ∀ᶠ p : A × EuclideanHalfSpace 1 in 𝓝 (a, 0), halfLineCoord p.2 ≤ 1 / 2 := fun a ↦
    (Bordism.eventually_halfLineCoord_lt a (by norm_num : (0 : ℝ) < 1 / 2)).mono fun _ h ↦ h.le
  have houts : ∀ q, σ.symm (M'.outSide q) = M'.outSide q := fun q ↦
    σ.symm_apply_eq.2 (g.along_eventuallyEq_id _ _ fun hq ↦
      disjoint_left.1 M'.disjoint_sides (image_subset_range _ _ hq) ⟨q, rfl⟩).self_of_nhds.symm
  have hins : ∀ q, τ.symm (M'.inSide q) = M'.inSide q := fun q ↦
    τ.symm_apply_eq.2 (g'.along_eventuallyEq_id _ _ fun hq ↦
      disjoint_left.1 M'.disjoint_sides ⟨q, rfl⟩ (image_subset_range _ _ hq)).self_of_nhds.symm
  refine ⟨(F.trans σ.symm).trans τ.symm,
    hτ.comp (hσ.comp hF (σ.symm.mdifferentiable (by simp)) (F.mdifferentiable (by simp)))
      (τ.symm.mdifferentiable (by simp)) ((F.trans σ.symm).mdifferentiable (by simp)),
    fun w ↦ ?_, fun w ↦ ?_, fun a ↦ ?_, fun a ↦ ?_, fun p ↦ ?_⟩
  · have hc := M'.isOpenEmbedding_botCollar.continuous.continuousAt (x := (w, 0))
    filter_upwards [hb w,
      eventually_symm_along g M'.isOpenEmbedding_inSide.injective M'.isLocalDiffeomorph_inSide hc
        (botCollar_notMem_support g w).1,
      eventually_symm_along g' M'.isOpenEmbedding_outSide.injective M'.isLocalDiffeomorph_outSide hc
        (botCollar_notMem_support g' w).2] with p hp hp₁ hp₂
    change τ.symm (σ.symm (F (M.botCollar p))) = _
    rw [show F (M.botCollar p) = M'.botCollar p from hp]
    exact (congrArg τ.symm hp₁).trans hp₂
  · have hc := M'.isOpenEmbedding_topCollar.continuous.continuousAt (x := (w, 0))
    filter_upwards [ht w,
      eventually_symm_along g M'.isOpenEmbedding_inSide.injective M'.isLocalDiffeomorph_inSide hc
        (topCollar_notMem_support g w).1,
      eventually_symm_along g' M'.isOpenEmbedding_outSide.injective M'.isLocalDiffeomorph_outSide hc
        (topCollar_notMem_support g' w).2] with p hp hp₁ hp₂
    change τ.symm (σ.symm (F (M.topCollar p))) = _
    rw [show F (M.topCollar p) = M'.topCollar p from hp]
    exact (congrArg τ.symm hp₁).trans hp₂
  · filter_upwards [hi a, hlow a] with p hp hp'
    have h : σ.symm (F (M.inSide p)) = M'.inSide p :=
      σ.symm_apply_eq.2 (hp.trans (g.along_apply _ _ hp').symm)
    exact (congrArg τ.symm h).trans (hins p)
  · filter_upwards [ho a, hlow a] with p hp hp'
    change τ.symm (σ.symm (F (M.outSide p))) = _
    rw [show F (M.outSide p) = _ from hp]
    exact (congrArg τ.symm (houts _)).trans
      (τ.symm_apply_eq.2 (g'.along_apply _ _ hp').symm)
  · exact ((g'.mk_along_symm M'.isOpenEmbedding_outSide.injective M'.isLocalDiffeomorph_outSide
      (σ.symm (F p))).trans (g.mk_along_symm M'.isOpenEmbedding_inSide.injective
        M'.isLocalDiffeomorph_inSide (F p))).trans (hf p)

/-- A diffeomorphism which matches the bottom and the top, and the sides up to shifts of their
intervals, gives an equivalence. -/
theorem IsEquivalent.of_shift {M M' : CornerBordism W W'} (g g' : IntervalShift)
    (F : M.carrier ≃ₘ^∞⟮cornerModel d, cornerModel d⟯ M'.carrier)
    (hF : IsOrientationPreserving M.orientation M'.orientation F)
    (hb : ∀ w, F ∘ M.botCollar =ᶠ[𝓝 (w, 0)] M'.botCollar)
    (ht : ∀ w, F ∘ M.topCollar =ᶠ[𝓝 (w, 0)] M'.topCollar)
    (hi : ∀ a, F ∘ M.inSide =ᶠ[𝓝 (a, 0)]
      M'.inSide ∘ Prod.map (Prod.map id g.onIcc) id)
    (ho : ∀ a, F ∘ M.outSide =ᶠ[𝓝 (a, 0)]
      M'.outSide ∘ Prod.map (Prod.map id g'.onIcc) id) :
    IsEquivalent M M' :=
  (IsEquivalentVia.of_shift g g' F hF (f := F.continuous.connectedComponentsMap) (fun _ ↦ rfl)
    hb ht hi ho).isEquivalent

end Canon.CornerBordism
