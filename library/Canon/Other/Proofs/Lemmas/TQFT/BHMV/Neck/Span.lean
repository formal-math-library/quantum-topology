import Canon.Other.Proofs.FiniteType.SurfaceCylinder
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.Lift
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.ShellReduction
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.JoinSpan
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.Filling
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.Separation
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SkeinVectorKilling
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaExistence

/-!
# A connected filling spanned by fillings side by side

For a disjoint union of two non-empty surfaces the neck followed by connected bordisms from
spheres is a connected filling. The vector of a link in it that misses a sphere of the neck is a
multiple of that of two fillings side by side, if the vector of the neck is a multiple of that of
two balls. Every link reduces to such links as soon as the colour `r - 1` vanishes on closed
manifolds.

## Main definitions

* `Canon.Neck.filling`

## Main results

* `Canon.Neck.vector_withLink_mem_joinSpan`
* `Canon.Neck.exists_connectedSpace_linkSpan_le_joinSpan`
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Polynomial
open scoped Manifold ContDiff

namespace Canon

/-- The components of a link over the range of a closed open piece come from a link of the
piece. -/
theorem FramedLink.exists_lift_of_isClosed_range {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {A B : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A] [Nonempty A]
    [TopologicalSpace B] [T2Space B] [ChartedSpace H B] [IsManifold I ∞ B] (L : FramedLink I B)
    {f : A → B} (hfi : Injective f) (hf : IsLocalDiffeomorph I I ∞ f)
    (hc : IsClosed (range f)) :
    ∃ K : FramedLink I A,
      tangentMap I I f '' K.support = L.support ∩ Bundle.TotalSpace.proj ⁻¹' range f := by
  let U : Opens B := ⟨range f, hf.isOpenMap.isOpen_range⟩
  obtain ⟨K₀, hK₀⟩ := L.exists_support_eq_preimage (U := U) hc
  have hv : ∀ x : U, Injective (mfderiv I I (Subtype.val : U → B) x) := fun x =>
    ((U.isLocalDiffeomorph_val (n := ∞) x).mfderivToContinuousLinearEquiv (by simp)).injective
  set L₀ := K₀.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective hv
  have hs : L₀.support = L.support ∩ Bundle.TotalSpace.proj ⁻¹' range f :=
    (FramedLink.support_map K₀ _ _ _).trans hK₀
  obtain ⟨K, -, hK⟩ := L₀.exists_lift_of_injective hfi isOpen_univ (fun a _ => hf a) (by
    rintro _ ⟨v, hv, rfl⟩
    rw [hs] at hv
    rw [image_univ]
    exact hv.2)
  exact ⟨K, hK.trans hs⟩

namespace Neck

open Canon.Manifold
open SphereCurves (sphere₂)

variable {P Q : ExtendedSurface} (X : Bordism sphere₂ P.surface) (X' : Bordism sphere₂ Q.surface)

/-- The neck followed by two bordisms from spheres, all of weight zero. -/
def filling : WeightedBordism ExtendedSurface.empty (P.disjointUnion Q) :=
  shellFilling.toWeightedBordism.comp
    ((⟨X, 0⟩ : WeightedBordism sphere P).sum (⟨X', 0⟩ : WeightedBordism sphere Q))

variable {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
  (hθ : ∀ {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty},
    W.IsEquivalent W' → θ W = θ W')
  (hneck : ∃ c : ℂ, bhmvSpace.vector θ shellFilling =
    c • bhmvSpace.vector θ (ballFilling.join ballFilling))

include hθ hneck in
/-- A link that misses a sphere of the neck gives a vector in the span of fillings side by
side. -/
theorem vector_withLink_mem_joinSpan [Nonempty X.carrier] [Nonempty X'.carrier]
    (L : FramedLink (collarModel 2) (filling X X').bordism.carrier)
    (hL : ∀ i t, (L.band i t).proj ∈ (collarModel 2).interior (filling X X').bordism.carrier)
    {u : ℝ} (hu : u ∈ Ioo (1 / 2 : ℝ) 2) (hLu : ∀ z ∈ L.image, cutLevel X X' z ≠ u) :
    bhmvSpace.vector θ ((filling X X').withLink L hL) ∈ bhmvSpace.joinSpan θ P Q := by
  let H := filling X X'
  obtain ⟨Φ, hΦo, hΦb, hΦL⟩ := exists_diffeomorph_off_neck X X' L.isCompact_image hu hLu
  set L₁ : FramedLink (collarModel 2) H.bordism.carrier :=
    L.mapAt Φ.injective fun _ _ => Φ.isLocalDiffeomorph _
  have hL₁ : ∀ i t, (L₁.band i t).proj ∈ (collarModel 2).interior H.bordism.carrier := fun i t =>
    ((Φ.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1 (hL i t)
  have e₁ : (H.withLink L hL).IsEquivalent (H.withLink L₁ hL₁) := by
    refine ⟨rfl, Φ, hΦo, fun x => isEmptyElim x, fun y => ?_,
      FramedLink.isIsotopic_of_support_eq rfl⟩
    exact (hΦb _ (H.bordism.boundary_eq.ge (Or.inr ⟨(y, 0), rfl, rfl⟩))).comp_tendsto
      H.bordism.isOpenEmbedding_outCollar.continuous.continuousAt
  -- the link pulled back to the bordisms from the spheres
  have : Nonempty (X.sum X').carrier := ‹Nonempty X.carrier›.map Sum.inl
  set G := cutGluing X X'
  let f : (X.sum X').carrier → H.bordism.carrier := G.inr
  obtain ⟨K, hKi, hK⟩ := L₁.exists_lift_of_injective (f := f) G.inr_injective
    ((collarModel 2).isOpen_interior (n := ∞) (by simp))
    (fun w hw => LinkedBordism.isLocalDiffeomorphAt_inr shell (X.sum X') hw)
    (by
      intro z hz
      have hzi := LinkedBordism.image_subset_interior (M := H) hL₁ hz
      obtain ⟨w, hw, rfl⟩ := hΦL ((FramedLink.image_mapAt (N := H.bordism.carrier) L _ _).subset hz)
      exact ⟨w, ((G.isLocalDiffeomorphAt_inr hw).isInteriorPoint_iff (by simp)).2 hzi, rfl⟩)
  obtain ⟨K₁, hK₁⟩ := K.exists_lift_of_isClosed_range
    (f := (Sum.inl : X.carrier → (X.sum X').carrier))
    Sum.inl_injective isLocalDiffeomorph_inl isClosed_range_inl
  obtain ⟨K₂, hK₂⟩ := K.exists_lift_of_isClosed_range
    (f := (Sum.inr : X'.carrier → (X.sum X').carrier))
    Sum.inr_injective isLocalDiffeomorph_inr isClosed_range_inr
  have hint : ∀ {Y Z : ClosedOrientedManifold 2} {W : Bordism Y Z}
      {g : W.carrier → (X.sum X').carrier} (M : FramedLink (collarModel 2) W.carrier),
      IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ g →
      tangentMap (collarModel 2) (collarModel 2) g '' M.support ⊆ K.support →
      ∀ i t, (M.band i t).proj ∈ (collarModel 2).interior W.carrier := by
    intro Y Z W g M hg hM i t
    refine ((hg _).isInteriorPoint_iff (by simp)).2 (hKi ?_)
    exact mem_image_of_mem _ (hM (mem_image_of_mem _ (mem_iUnion.2 ⟨i, t, rfl⟩)))
  have h₁ := hint (W := X) K₁ isLocalDiffeomorph_inl (hK₁.le.trans inter_subset_left)
  have h₂ := hint (W := X') K₂ isLocalDiffeomorph_inr (hK₂.le.trans inter_subset_left)
  let M : LinkedBordism sphere P := (⟨X, 0⟩ : WeightedBordism sphere P).withLink K₁ h₁
  let N : LinkedBordism sphere Q := (⟨X', 0⟩ : WeightedBordism sphere Q).withLink K₂ h₂
  have hsum : (M.sum N).link.support = K.support := by
    rw [LinkedBordism.support_sum]
    refine (congrArg₂ (· ∪ ·) hK₁ hK₂).trans ?_
    rw [← inter_union_distrib_left, ← preimage_union]
    exact inter_eq_left.2 fun v _ => (Set.ext_iff.1 range_inl_union_range_inr v.proj).2 trivial
  have e₂ : (shellFilling.comp (M.sum N)).IsEquivalent (H.withLink L₁ hL₁) := by
    refine LinkedBordism.isEquivalent_of_support_eq rfl (Diffeomorph.refl _ _ _)
      (isOrientationPreserving_id _) (fun _ => .rfl) (fun _ => .rfl) ?_
    refine ((image_congr fun v _ => congrFun tangentMap_id v).trans (image_id _)).trans ?_
    refine (LinkedBordism.support_comp shellFilling (M.sum N)).trans ?_
    rw [show shellFilling.link.support = ∅ from iUnion_eq_empty.2 fun i => i.elim0, image_empty,
      empty_union, hsum]
    exact hK
  obtain ⟨c, hc⟩ := hneck
  rw [bhmvSpace.vector_congr hθ (e₁.trans e₂.symm), ← bhmvSpace.map_vector hθ, hc, map_smul,
    bhmvSpace.map_vector, bhmvSpace.vector_congr hθ (LinkedBordism.join_comp_sum _ _ M N)]
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨(_, _), rfl⟩)

/-- A disjoint union of two non-empty surfaces has a connected filling all whose links give
vectors in the span of fillings side by side. -/
theorem exists_connectedSpace_linkSpan_le_joinSpan {p : ℕ} {a : ℂˣ} {r : ℕ} (hr : 2 ≤ r)
    (ha : orderOf (a ^ 4) = r) (hval : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    (hθ : ∀ {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty},
      W.IsEquivalent W' → θ W = θ W')
    (hvanish : ∀ A : ClosedOrientedManifold 3, ConnectedSpace A.carrier →
      ∃ Φ : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ, (∀ (K : FramedLink (𝓡 3) A.carrier) v,
          A.IsPairValue p a K v → v = Φ (SkeinModule.mk A.orientation ℂ a K)) ∧
        ∀ (L : FramedLink (𝓡 3) A.carrier) (R : Fin L.numComponents → ℂ[X]) i,
          R i = Chebyshev.S ℂ ((r : ℤ) - 1) →
          Φ (SkeinModule.threadEach A.orientation a L R) = 0)
    (hneck : ∃ c : ℂ, bhmvSpace.vector θ shellFilling =
      c • bhmvSpace.vector θ (ballFilling.join ballFilling))
    [Nonempty P.surface.carrier] [Nonempty Q.surface.carrier] :
    ∃ H : WeightedBordism ExtendedSurface.empty (P.disjointUnion Q),
      ConnectedSpace H.bordism.carrier ∧ bhmvSpace.linkSpan θ H ≤ bhmvSpace.joinSpan θ P Q := by
  obtain ⟨X, hX⟩ := exists_bordism_sphere P.surface
  obtain ⟨X', hX'⟩ := exists_bordism_sphere Q.surface
  have : Nonempty sphere₂.carrier := ⟨RadialCollar.direction 0⟩
  have := connectedSpace_shell
  let H := filling X X'
  refine ⟨H, connectedSpace_comp_sum shell X X', Submodule.span_le.2 ?_⟩
  rintro _ ⟨⟨L, hL⟩, rfl⟩
  obtain ⟨q, hq⟩ := H.exists_skeinVector hval (fun _ _ h => hθ h)
    fun A hA => (hvanish A hA).imp fun _ h => h.1
  obtain ⟨M, _, _, _, _, o, ι, hι, hιe, hιr, hιo⟩ :=
    exists_interiorModel_of_equiv planeLineEquiv H.bordism.orientation
  obtain ⟨Ψ, hΨ⟩ := exists_isShellChart X X' hι hιe.injective hιr hιo
  have hιc : ContMDiff (𝓡 3) (collarModel 2) ∞ ι := hι.contMDiff
  have hkey : ∀ L' : FramedLink (𝓡 3) M,
      q.comp (SkeinModule.map ℂ a hιc hιe.injective hιo) (SkeinModule.mk o ℂ a L') ∈
        bhmvSpace.joinSpan θ P Q := by
    refine hΨ.map_mk_mem hr ha (by exact_mod_cast (show r ≠ 0 by omega)) (fun G i R hR =>
      H.skeinVector_map_threadEach_eq_zero hιc hιe.injective hιo hval hvanish q hq G R i hR)
      fun L' ⟨u, hu, hLu⟩ => ?_
    rw [LinearMap.comp_apply, H.skeinVector_map_mk hιc hιe.injective hιo q hq]
    refine vector_withLink_mem_joinSpan X X' hθ hneck _ _ hu fun z hz => ?_
    rw [FramedLink.image_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact hLu y hy
  have : Nonempty M := by
    obtain ⟨x, -⟩ := hιr.ge (isInteriorPoint_shellPoint X X' (v := stretch
      (EuclideanSpace.single 0 1)) (norm_stretch_mem (by norm_num [Skein.Shell.shell])))
    exact ⟨x⟩
  obtain ⟨L', -, hL'⟩ := L.exists_lift_of_injective hιe.injective isOpen_univ (fun x _ => hι x)
    (by rw [image_univ, hιr]; exact LinkedBordism.image_subset_interior (M := H) hL)
  have h := hkey L'
  rw [LinearMap.comp_apply, SkeinModule.map_mk] at h
  rw [SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq
    ((FramedLink.support_map L' _ _ _).trans hL')), hq L hL] at h
  exact h

end Neck

end Canon

end
