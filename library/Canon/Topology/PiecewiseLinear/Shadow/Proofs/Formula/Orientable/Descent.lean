/-
Shadows with orientable regions, reduced to spaces of finite dimension.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Image
import Canon.Lemmas.SimplicialComplex.ImageOrientation
import Canon.Topology.PiecewiseLinear.Shadow.GermFrame
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.Reduction

/-!
# Descent to spaces of finite dimension

Orientations of regions follow injective linear maps, so a shadow with orientable regions in the
span of the vertices of a manifold gives one in the space of the manifold.

## Main results

* `Geometry.SimplicialComplex.RegionOrientation.nonempty_imageOfInjOn`: the image.
* `HandleCalculus.Shadow.exists_orientableShadow_of_finiteDimensional`: the descent.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex

namespace Geometry.SimplicialComplex

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [DecidableEq E] [DecidableEq F]

/-- An injective linear map keeps the edges in three or more triangles. -/
theorem isSingularEdge_imageOfInjOn_iff (K : SimplicialComplex ℝ E) (Φ : E →ₗ[ℝ] F)
    (hΦ : Function.Injective Φ) (x y : E) :
    (K.imageOfInjOn Φ hΦ.injOn).IsSingularEdge (Φ x) (Φ y) ↔ K.IsSingularEdge x y := by
  have hset : {t | t ∈ (K.imageOfInjOn Φ hΦ.injOn).faces ∧ t.card = 3 ∧ Φ x ∈ t ∧ Φ y ∈ t} =
      Finset.image Φ '' {t | t ∈ K.faces ∧ t.card = 3 ∧ x ∈ t ∧ y ∈ t} := by
    ext t
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hc, hx, hy⟩
      exact ⟨s, ⟨hs, (Finset.card_image_of_injective s hΦ).symm.trans hc,
        hΦ.mem_finset_image.1 hx, hΦ.mem_finset_image.1 hy⟩, rfl⟩
    · rintro ⟨s, ⟨hs, hc, hx, hy⟩, rfl⟩
      exact ⟨⟨s, hs, rfl⟩, (Finset.card_image_of_injective s hΦ).trans hc,
        Finset.mem_image_of_mem Φ hx, Finset.mem_image_of_mem Φ hy⟩
  rw [IsSingularEdge, IsSingularEdge, hset, (Finset.image_injective hΦ).injOn.encard_image,
    hΦ.ne_iff]

/-- Orientations of regions follow injective linear maps. -/
theorem RegionOrientation.nonempty_imageOfInjOn {K : SimplicialComplex ℝ E}
    (ε : K.RegionOrientation) (Φ : E →ₗ[ℝ] F) (hΦ : Function.Injective Φ) :
    Nonempty (K.imageOfInjOn Φ hΦ.injOn).RegionOrientation := by
  classical
  obtain ⟨Ψ, hΨ'⟩ := Φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hΦ)
  have hΨ : Function.LeftInverse Ψ Φ := fun x ↦ LinearMap.congr_fun hΨ' x
  set L := K.imageOfInjOn Φ hΦ.injOn
  have key : ∀ f : Fin 3 → F,
      L.IsOrderedFace f ↔ K.IsOrderedFace (Ψ ∘ f) ∧ ∀ i, Φ (Ψ (f i)) = f i :=
    isOrderedFace_imageOfInjOn_iff K Φ Ψ hΨ
  refine ⟨
    { toFun := fun f ↦ if L.IsOrderedFace f then ε.toFun (Ψ ∘ f) else 0
      toFun_eq_zero := fun f hf ↦ by simp only [if_neg hf]
      toFun_eq_one_or := fun f hf ↦ by
        simp only [if_pos hf]
        exact ε.toFun_eq_one_or _ ((key f).1 hf).1
      toFun_comp_perm := fun f π ↦ ?_
      opposite := fun a b x y hab hxy ha hb ↦ ?_ }⟩
  · have hiff : L.IsOrderedFace (f ∘ π) ↔ L.IsOrderedFace f := by
      unfold IsOrderedFace
      rw [Function.Injective.of_comp_iff' f π.bijective, ← Finset.image_image,
        Finset.image_univ_equiv]
    by_cases hf : L.IsOrderedFace f
    · simp only [if_pos hf, if_pos (hiff.2 hf)]
      exact ε.toFun_comp_perm (Ψ ∘ f) π
    · simp only [if_neg hf, if_neg fun h ↦ hf (hiff.1 h), mul_zero]
  · obtain ⟨ha', hfa⟩ := (key _).1 ha
    obtain ⟨hb', hfb⟩ := (key _).1 hb
    have hvec : ∀ z, Ψ ∘ ![z, x, y] = ![Ψ z, Ψ x, Ψ y] := fun z ↦ by ext i; fin_cases i <;> rfl
    rw [hvec] at ha' hb'
    simp only [if_pos ha, if_pos hb, hvec]
    refine ε.opposite _ _ _ _ (fun h ↦ hab ?_) (fun h ↦ hxy ?_) ha' hb'
    · exact ((hfa 0).symm.trans (congrArg Φ h)).trans (hfb 0)
    · have := (isSingularEdge_imageOfInjOn_iff K Φ hΦ _ _).2 h
      rwa [show Φ (Ψ x) = x from hfa 1, show Φ (Ψ y) = y from hfa 2] at this

end Geometry.SimplicialComplex

namespace HandleCalculus.Shadow

/-- **Shadows with orientable regions reduce to finite dimension.** -/
theorem exists_orientableShadow_of_finiteDimensional
    (h : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [DecidableEq V] (W : SimplicialComplex ℝ V), W.IsCombinatorialManifoldWithBoundary 4 →
      ∀ X₀, IsFlatSimpleSubpolyhedron X₀ W.space → PolyhedronCollapses W.space X₀ →
        ∃ (X : Set V) (T : SimplicialComplex ℝ V), IsFlatSimpleSubpolyhedron X W.space ∧
          PolyhedronCollapses W.space X ∧ T.faces.Finite ∧ T.space = X ∧
            Nonempty T.RegionOrientation)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    (W : SimplicialComplex ℝ E) (oW : W.Orientation 4)
    (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hX : ∃ X, IsFlatSimpleSubpolyhedron X W.space ∧ PolyhedronCollapses W.space X) :
    ∃ (X : Set E) (T : SimplicialComplex ℝ E), IsFlatSimpleSubpolyhedron X W.space ∧
      PolyhedronCollapses W.space X ∧ T.faces.Finite ∧ T.space = X ∧
        Nonempty T.RegionOrientation := by
  obtain ⟨X, hX, hWX⟩ := hX
  obtain ⟨V, _, _, π, W₀, -, hfaces, hJ, -, hW₀, -⟩ := exists_finiteDimensional_model W oW hW
  obtain ⟨hfin, hback, hJ'⟩ := transport_symm hW.1 hfaces hJ
  have hcol : PolyhedronCollapses W₀.space (π '' X) := by
    rw [space_image hfaces]
    exact polyhedronCollapses_image (isPLEmbeddingOn_linear hW.1 hJ) subset_rfl hWX
  obtain ⟨X', T', hX', hWX', hT', rfl, ⟨ε⟩⟩ :=
    h W₀ hW₀ (π '' X) (isFlatSimpleSubpolyhedron_image hW.1 hfaces hJ hX) hcol
  refine ⟨V.subtypeL '' T'.space,
    T'.imageOfInjOn V.subtype V.injective_subtype.injOn,
    isFlatSimpleSubpolyhedron_image hfin hback hJ' hX', ?_,
    finite_faces_imageOfInjOn _ _ _ hT', space_imageOfInjOn _ _ _,
    ε.nonempty_imageOfInjOn V.subtype V.injective_subtype⟩
  rw [space_image hback]
  exact polyhedronCollapses_image (isPLEmbeddingOn_linear hfin hJ') subset_rfl hWX'

end HandleCalculus.Shadow
