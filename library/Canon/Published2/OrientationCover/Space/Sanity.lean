/-
Tests for the space of the orientation covering of a manifold.
-/
import Canon.Lemmas.Manifold.MoebiusStrip
import Canon.Lemmas.Manifold.OrientationCover.Smooth
import Canon.Manifold.SpinCovering
import Canon.Published2.OrientationCover.Space
import Canon.Topology.VectorBundle.OrientationDoubleCover.Sanity

/-!
# Tests for the orientation covering as a space

Its points, that it is a covering, and that it is the orientation double cover of the tangent
bundle.  The covering of the open Möbius strip is connected.
-/

namespace Published2.OrientationCoverSanity

open scoped Manifold Topology
open Module Set OrientationCover Bundle

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Link. The orientation covering is the one beneath the library's twisted `I`-bundle. -/
theorem eq_twistedIBundle_cover : OrientationCover I M = Manifold.TwistedIBundle.Cover I M := rfl

/-- Property. The projection is a covering map. -/
theorem isCoveringMap_proj : IsCoveringMap (proj : OrientationCover I M → M) :=
  Manifold.TwistedIBundle.Cover.isCoveringMap_proj

/-- The frames that a linear chart gives at two points correspond under every linear equivalence of
the fibres that respects the coordinates of the chart. -/
private theorem map_frame {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {n m : ℕ} (e : V ≃ₗ[ℝ] (Fin n → ℝ)) (e' : W ≃ₗ[ℝ] (Fin n → ℝ)) (A : V ≃ₗ[ℝ] W)
    (h : ∀ v, e v = e' (A v)) (σ : Fin n ≃ Fin m) :
    Orientation.map (Fin m) A ((Basis.ofEquivFun e).reindex σ).orientation =
      ((Basis.ofEquivFun e').reindex σ).orientation := by
  rw [← Basis.orientation_map]
  congr 1
  refine Basis.eq_of_apply_eq fun i => e'.injective ?_
  rw [Basis.map_apply, ← h, Basis.reindex_apply, Basis.reindex_apply, Basis.coe_ofEquivFun,
    Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Link. The orientation covering is the orientation double cover of the tangent bundle. -/
theorem isHomeomorph_orientationDoubleCover [FiniteDimensional ℝ E] :
    IsHomeomorph (Y := (orientationDoubleCover
        (isRealVectorBundle_of_vectorBundle E (TangentSpace I : M → Type _))).1)
      fun ξ : OrientationCover I M => ⟨ξ.proj, ξ.localOrientation⟩ := by
  set hV := isRealVectorBundle_of_vectorBundle E (TangentSpace I : M → Type _)
  set f : OrientationCover I M → (orientationDoubleCover hV).1 :=
    fun ξ => ⟨ξ.proj, ξ.localOrientation⟩
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.2 fun ξ₀ => ?_
    have he := isLinearChart_transFiberHomeomorph
      (trivializationAt E (TangentSpace I : M → Type _) ξ₀.proj)
    have hx₀ : ξ₀.proj ∈ (trivializationAt E (TangentSpace I : M → Type _) ξ₀.proj).baseSet :=
      mem_baseSet_trivializationAt E _ _
    obtain ⟨s, hs⟩ := OrientationDoubleCoverSanity.exists_orientationSheet_eq hV he (f ξ₀) hx₀
    let w (x : M) (hx : x ∈ (trivializationAt E (TangentSpace I : M → Type _) ξ₀.proj).baseSet) :
        Orientation ℝ E (Fin (finrank ℝ E)) := (he.frameAt (x := x) hx).orientation
    have hs₀ : (show Orientation ℝ E (Fin (finrank ℝ E)) from ξ₀.localOrientation) =
        cond s (w _ hx₀) (-w _ hx₀) :=
      (congrArg (fun q : (orientationDoubleCover hV).1 =>
        (show Orientation ℝ E (Fin (finrank ℝ E)) from q.2)) hs).symm
    have hev : ∀ᶠ ξ in 𝓝 ξ₀, ∃ hξ : ξ.proj ∈
        (trivializationAt E (TangentSpace I : M → Type _) ξ₀.proj).baseSet,
        f ξ = he.orientationSheet (⟨ξ.proj, hξ⟩, s) := by
      filter_upwards [Manifold.TwistedIBundle.Cover.sheet_mem_nhds ξ₀
        ((trivializationAt E (TangentSpace I : M → Type _) ξ₀.proj).open_baseSet.mem_nhds hx₀)]
        with ξ ⟨hξ, A, hA, hAo⟩
      have hw : Orientation.map (Fin (finrank ℝ E)) (show E ≃ₗ[ℝ] E from A) (w _ hξ) = w _ hx₀ :=
        map_frame (he.equivAt (x := ξ.proj) hξ) (he.equivAt hx₀) A (fun v => by
          have h2 : tangentCoordChange I ξ₀.proj ξ₀.proj ξ₀.proj (A v) = A v :=
            tangentCoordChange_self (mem_extChartAt_source ξ₀.proj)
          exact congrArg (Module.finBasis ℝ E).equivFun ((hA v).symm.trans h2.symm)) _
      refine ⟨hξ, congrArg (Sigma.mk ξ.proj)
        ((Orientation.map (Fin (finrank ℝ E)) (show E ≃ₗ[ℝ] E from A)).injective
          ((hAo.trans hs₀).trans ?_))⟩
      rw [← hw]
      cases s
      · exact (Orientation.map_neg _ _).symm
      · rfl
    have hg : Continuous (Y := (orientationDoubleCover hV).1)
        fun x : (trivializationAt E (TangentSpace I : M → Type _) ξ₀.proj).baseSet =>
          he.orientationSheet (x, s) :=
      (OrientationDoubleCoverSanity.continuous_orientationSheet hV he).comp
        (continuous_id.prodMk continuous_const)
    intro W hW
    rw [← hs] at hW
    have hW' := (((trivializationAt E (TangentSpace I : M → Type _)
      ξ₀.proj).open_baseSet.isOpenEmbedding_subtypeVal.image_mem_nhds (x := ⟨ξ₀.proj, hx₀⟩)).2
        (hg.continuousAt hW))
    have hp : ∀ᶠ ξ : OrientationCover I M in 𝓝 ξ₀, ξ.proj ∈ _ :=
      isCoveringMap_proj.continuous.continuousAt hW'
    refine Filter.mem_map.2 ?_
    filter_upwards [hev, hp] with ξ ⟨hξ, h1⟩ ⟨⟨x, hx⟩, hxW, (hxξ : x = ξ.proj)⟩
    subst hxξ
    exact (congrArg (· ∈ W) h1).mpr hxW
  refine ⟨hcont, ?_, ?_⟩
  · have h : IsLocalHomeomorph f := IsLocalHomeomorph.of_comp (g := (orientationDoubleCover hV).2.1)
      isCoveringMap_proj.isLocalHomeomorph
      (OrientationDoubleCoverSanity.isCoveringMap_proj hV).isLocalHomeomorph hcont
    exact h.isOpenMap
  · exact ⟨fun ξ η h => h, fun ξ => ⟨mk ξ.1 ξ.2, rfl⟩⟩

/-- Value. The point `(x, o)` lies over `x`. -/
theorem proj_mk (x : M) (o : Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) :
    (mk x o).proj = x := rfl

/-- Value. The point `(x, o)` stands for `o`. -/
theorem localOrientation_mk (x : M) (o : Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) :
    (mk x o).localOrientation = o := rfl

/-- Property. Every point is the pair of a point of the manifold and an orientation there. -/
theorem mk_proj_localOrientation (ξ : OrientationCover I M) : mk ξ.proj ξ.localOrientation = ξ :=
  rfl

end General

/-- Example. The open Möbius strip is not orientable: its orientation covering is connected. -/
theorem connectedSpace_moebiusStrip :
    ConnectedSpace (OrientationCover 𝓘(ℝ, ℝ × ℝ) Manifold.MoebiusStrip) :=
  Manifold.TwistedIBundle.Cover.connectedSpace_of_not_isOrientableB fun ⟨o⟩ =>
    Manifold.MoebiusStrip.not_exists_coherent_orientation ⟨o.toFun, o.locally_const⟩

end Published2.OrientationCoverSanity
