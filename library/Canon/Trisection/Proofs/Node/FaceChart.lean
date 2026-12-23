/-
Charts of the manifold along the face of a diagram.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Trisection.Proofs.Node.FaceMap

/-!
# Charts along the face

Every chart of the side continues to coordinates of the manifold in which the face is the side in
the hyperplane, and inside the side the two pieces are the two half spaces.

## Main results

* `HandleCalculus.eventually_mem_image_slice_iff`: an injective image of a compact set in
  coordinates that straighten the map.
* `HandleCalculus.IsFaceMap.exists_chart_center`: the coordinates.
-/

open Set Filter Metric Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

section Slice

variable {P Y M : Type*} [TopologicalSpace P] [TopologicalSpace Y] [TopologicalSpace M]
  [T2Space M]

/-- Where injective coordinates straighten an injective map, the image of a compact set is the
set on the slice. -/
theorem eventually_mem_image_slice_iff {A : Set Y} (hA : IsCompact A) {J : Y → M}
    (hJ : ContinuousOn J A) (hi : InjOn J A) {χ : OpenPartialHomeomorph Y P} {y : Y} (hy : y ∈ A)
    (hyχ : y ∈ χ.source) {θ : P × ℝ → M} (hθ : ContinuousAt θ (χ y, 0))
    {O : Set (P × ℝ)} (hO : O ∈ 𝓝 (χ y, (0 : ℝ))) (hθi : InjOn θ O)
    (heq : ∀ᶠ v in 𝓝 (χ y), θ (v, 0) = J (χ.symm v)) :
    ∀ᶠ z in 𝓝 (χ y, (0 : ℝ)), θ z ∈ J '' A ↔ z.2 = 0 ∧ χ.symm z.1 ∈ A := by
  have hev : ∀ᶠ v in 𝓝 (χ y), θ (v, 0) = J (χ.symm v) ∧ (v, (0 : ℝ)) ∈ O ∧ v ∈ χ.target :=
    heq.and (((continuous_id.prodMk continuous_const).tendsto' (χ y) _ rfl).eventually hO |>.and
      (χ.open_target.mem_nhds (χ.map_source hyχ)))
  obtain ⟨Q, hQ, hQo, hyQ⟩ := _root_.eventually_nhds_iff.1 hev
  set S : Set Y := χ.source ∩ χ ⁻¹' Q
  have hS : IsOpen S := χ.isOpen_inter_preimage hQo
  have hK : IsCompact (A \ S) := hA.diff hS
  have hoff : θ (χ y, 0) ∉ J '' (A \ S) := by
    rintro ⟨y', hy', e⟩
    rw [heq.self_of_nhds, χ.left_inv hyχ] at e
    exact hy'.2 (hi hy'.1 hy e ▸ ⟨hyχ, hyQ⟩)
  filter_upwards [hθ.eventually_mem
    ((hK.image_of_continuousOn (hJ.mono sdiff_subset)).isClosed.isOpen_compl.mem_nhds hoff), hO,
    (continuous_fst.tendsto' (χ y, (0 : ℝ)) _ rfl).eventually (hQo.mem_nhds hyQ)] with z hz hzO hzQ
  constructor
  · rintro ⟨y', hy', e⟩
    have hS' : y' ∈ S := by_contra fun h => hz ⟨y', ⟨hy', h⟩, e⟩
    obtain ⟨h1, h2, -⟩ := hQ _ hS'.2
    rw [χ.left_inv hS'.1] at h1
    have hzv : z = (χ y', 0) := hθi hzO h2 (e.symm.trans h1.symm)
    rw [hzv, χ.left_inv hS'.1]
    exact ⟨rfl, hy'⟩
  · rintro ⟨h0, hA'⟩
    exact ⟨_, hA', by rw [← (hQ _ hzQ).1, ← h0]⟩

end Slice

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier} {piece : Fin 3 → Set X.carrier}
  {c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → (PieceSplitting.boundary (T.k 1)).carrier}
  {A U : Set (PieceSplitting.boundary (T.k 1)).carrier}
  {J : (PieceSplitting.boundary (T.k 1)).carrier → X.carrier}

/-- The two axes of the plane from a line and a number, the line vertical. -/
def axesPlane : (EuclideanSpace ℝ (Fin 1) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => !₂[q.2, q.1 0]
      invFun := fun u => (!₂[u 1], u 0)
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun a q => by ext i; fin_cases i <;> simp
      left_inv := fun q => by
        refine Prod.ext ?_ ?_
        · ext i; fin_cases i; simp
        · simp
      right_inv := fun u => by ext i; fin_cases i <;> simp }

/-- On the line the map is the vertical axis. -/
theorem axesPlane_zero (v : EuclideanSpace ℝ (Fin 1)) : axesPlane (v, 0) = vertical v :=
  rfl

/-- Near the surface the vertical axis continues to coordinates of the manifold. -/
theorem IsFaceMap.exists_chart_surface (hJ : IsFaceMap T Φ piece c A U J)
    (h : IsDiagramTube T X Φ piece) (q : T.surface.carrier × EuclideanSpace ℝ (Fin 1)) :
    ∃ θ : (PieceSplitting.boundary (T.k 1)).carrier × ℝ → X.carrier,
      IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ θ (c q, 0) ∧
        ∀ᶠ y in 𝓝 (c q), θ (y, 0) = J y := by
  obtain ⟨Ψ, hΨ, heq⟩ := hJ.isLocalDiffeomorph q
  have hcq : Ψ.toPartialEquiv q = c q := (heq hΨ).symm
  have hinv : IsLocalDiffeomorphAt (𝓡 3) ((𝓡 2).prod (𝓡 1)) ∞ Ψ.symm (c q) :=
    ⟨Ψ.symm, hcq ▸ Ψ.map_source hΨ, fun _ _ => rfl⟩
  refine ⟨fun z => Φ ((Ψ.symm z.1).1, axesPlane (shrink 1 (Ψ.symm z.1).2, z.2)), ?_, ?_⟩
  · have h1 : IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (((𝓡 2).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
        (Prod.map Ψ.symm (id : ℝ → ℝ)) (c q, 0) :=
      hinv.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph 0)
    have hax : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞
        (axesPlane ∘ Prod.map (shrink 1 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
          (id : ℝ → ℝ)) := fun z =>
      IsLocalDiffeomorphAt.comp (𝓡 2) (EuclideanSpace ℝ (Fin 2))
        ((isLocalDiffeomorph_shrink one_pos z.1).prodMap
          ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph z.2))
        (by
          rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
          exact axesPlane.toDiffeomorph.isLocalDiffeomorph _)
    let as : ((T.surface.carrier × EuclideanSpace ℝ (Fin 1)) × ℝ)
        ≃ₘ⟮((𝓡 2).prod (𝓡 1)).prod 𝓘(ℝ, ℝ), (𝓡 2).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))⟯
        T.surface.carrier × EuclideanSpace ℝ (Fin 1) × ℝ :=
      { toEquiv := Equiv.prodAssoc _ _ _
        contMDiff_toFun := (contMDiff_fst.comp contMDiff_fst).prodMk
          ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
        contMDiff_invFun := (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
          (contMDiff_snd.comp contMDiff_snd) }
    have h2 := as.isLocalDiffeomorph
    exact h1.comp (𝓡 4) X.carrier ((h2 _).comp (𝓡 4) X.carrier
      ((((Diffeomorph.refl (𝓡 2) T.surface.carrier ∞).isLocalDiffeomorph.prodMap hax) _).comp (𝓡 4)
        X.carrier (h.isLocalDiffeomorph _)))
  · filter_upwards [Ψ.open_target.mem_nhds (hcq ▸ Ψ.map_source hΨ)] with y hy
    rw [axesPlane_zero, ← hJ.apply_surface, Prod.mk.eta]
    exact congrArg J ((heq (Ψ.map_target hy)).trans (Ψ.right_inv hy))

/-- **Coordinates along the face.** -/
theorem IsFaceMap.exists_chart_center (hJ : IsFaceMap T Φ piece c A U J)
    (h : IsDiagramTube T X Φ piece) {y : (PieceSplitting.boundary (T.k 1)).carrier} (hy : y ∈ A)
    {χ : OpenPartialHomeomorph (PieceSplitting.boundary (T.k 1)).carrier
      (EuclideanSpace ℝ (Fin 3))}
    (hχ : χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (PieceSplitting.boundary (T.k 1)).carrier)
    (hyχ : y ∈ χ.source) (hχ0 : χ y = 0) :
    ∃ θ : EuclideanSpace ℝ (Fin 3) × ℝ → X.carrier,
      IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡 4) ∞ θ 0 ∧ θ 0 = J y ∧
        (∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), θ (v, 0) = J (χ.symm v)) ∧
        (∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 3) × ℝ),
          θ z ∈ J '' A ↔ z.2 = 0 ∧ χ.symm z.1 ∈ A) ∧
        (y ∈ interior A → ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 3) × ℝ),
          (θ z ∈ openedPart Φ piece 1 ↔ z.2 ≤ 0) ∧ (θ z ∈ openedPart Φ piece 2 ↔ 0 ≤ z.2) ∧
            θ z ∉ openedPart Φ piece 0) := by
  obtain ⟨θ, hθ, hθJ, hside⟩ : ∃ θ : (PieceSplitting.boundary (T.k 1)).carrier × ℝ → X.carrier,
      IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ θ (y, 0) ∧
        (∀ᶠ y' in 𝓝 y, θ (y', 0) = J y') ∧
        (y ∈ interior A → ∀ᶠ z in 𝓝 (y, (0 : ℝ)), (θ z ∈ openedPart Φ piece 1 ↔ z.2 ≤ 0) ∧
          (θ z ∈ openedPart Φ piece 2 ↔ 0 ≤ z.2) ∧ θ z ∉ openedPart Φ piece 0) := by
    by_cases hi : y ∈ interior A
    · obtain ⟨θ, h1, h2, h3⟩ := hJ.exists_chart y hi
      exact ⟨θ, h1, h2, fun _ => h3⟩
    · have hfy : y ∈ frontier A := ⟨subset_closure hy, hi⟩
      rw [hJ.frontier_eq] at hfy
      obtain ⟨x, rfl⟩ := hfy
      obtain ⟨θ, h1, h2⟩ := hJ.exists_chart_surface h (x, 0)
      exact ⟨θ, h1, h2, fun h' => absurd h' hi⟩
  have hsymm : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ χ.symm 0 := by
    refine ⟨⟨χ.symm.toPartialEquiv, χ.open_target, χ.open_source,
      contMDiffOn_symm_of_mem_maximalAtlas hχ, contMDiffOn_of_mem_maximalAtlas hχ⟩,
      hχ0 ▸ χ.map_source hyχ, fun _ _ => rfl⟩
  have hsy : χ.symm 0 = y := hχ0 ▸ χ.left_inv hyχ
  have hm : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map χ.symm (id : ℝ → ℝ)) 0 := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hsymm.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph 0)
  have htend : Tendsto (Prod.map χ.symm (id : ℝ → ℝ))
      (𝓝 (0 : EuclideanSpace ℝ (Fin 3) × ℝ)) (𝓝 (y, 0)) := by
    have := hm.contMDiffAt.continuousAt
    rwa [ContinuousAt, show Prod.map χ.symm (id : ℝ → ℝ) 0 = (y, 0) from Prod.ext hsy rfl] at this
  set η : EuclideanSpace ℝ (Fin 3) × ℝ → X.carrier := θ ∘ Prod.map χ.symm id
  have hη : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡 4) ∞ η 0 :=
    IsLocalDiffeomorphAt.comp (𝓡 4) X.carrier hm
      (show IsLocalDiffeomorphAt _ _ _ θ (χ.symm 0, 0) by rwa [hsy])
  have hJ0 : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), η (v, 0) = J (χ.symm v) := by
    have := hsymm.contMDiffAt.continuousAt
    rw [ContinuousAt, hsy] at this
    exact this.eventually hθJ
  refine ⟨η, hη, hJ0.self_of_nhds.trans (by rw [hsy]), hJ0, ?_, fun hi => htend.eventually
    (hside hi)⟩
  obtain ⟨Ψ, hΨ, heq⟩ := hη
  have hc : IsCompact A := by
    exact hJ.isSmoothHandlebody.isCompact
  have := eventually_mem_image_slice_iff hc
    (hJ.contMDiffOn.continuousOn.mono hJ.subset) (hJ.injOn.mono hJ.subset) hy hyχ
    (θ := η) (O := Ψ.source)
    (by rw [hχ0]; exact (IsLocalDiffeomorphAt.contMDiffAt ⟨Ψ, hΨ, heq⟩).continuousAt)
    (by rw [hχ0]; exact Ψ.open_source.mem_nhds hΨ)
    (fun a ha b hb e => Ψ.toPartialEquiv.injOn ha hb ((heq ha).symm.trans (e.trans (heq hb))))
    (by rw [hχ0]; exact hJ0)
  rwa [hχ0] at this

end HandleCalculus

end
