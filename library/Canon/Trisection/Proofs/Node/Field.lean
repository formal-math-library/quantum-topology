/-
A field of a diagram.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Existence
import Canon.Trisection.Proofs.Node.Band
import Canon.Trisection.Proofs.Node.Fitted
import Canon.Trisection.Proofs.Node.Pseudo

/-!
# A field of a diagram

A field fitted to the barriers and the face of a diagram is a field of the diagram: its zeros of
index at most one are those below the cut and those of index two are the saddles of the face.

## Main results

* `HandleCalculus.IsFittedField.isDiagramField`: a fitted field is a field of the diagram.
* `HandleCalculus.IsDiagramTube.exists_diagramField`: a field of a diagram.
-/

open Set Filter Topology Function
open Canon (IsFlowCut IsFlowOf IsLinearChart IsLinearZero linField differential morseSign)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier} {piece : Fin 3 → Set X.carrier}
  {τ : X.carrier → ℝ} {δ : ℝ} {u B : Fin 3 → X.carrier → ℝ} {ε : Fin 3 → ℝ}
  {S : Fin 3 → Finset X.carrier}
  {c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → (PieceSplitting.boundary (T.k 1)).carrier}
  {A U : Set (PieceSplitting.boundary (T.k 1)).carrier}
  {J : (PieceSplitting.boundary (T.k 1)).carrier → X.carrier}
  {ψ : (PieceSplitting.boundary (T.k 1)).carrier → ℝ}
  {V : (PieceSplitting.boundary (T.k 1)).carrier → EuclideanSpace ℝ (Fin 3)}
  {φ : ℝ → (PieceSplitting.boundary (T.k 1)).carrier → (PieceSplitting.boundary (T.k 1)).carrier}
  {p : Fin T.genus → (PieceSplitting.boundary (T.k 1)).carrier}
  {Z : X.carrier → EuclideanSpace ℝ (Fin 4)}

/-- At a zero of the field of the face a fitted field has a linear zero of the same index. -/
theorem IsFittedField.exists_linearZero_face (hZ : IsFittedField T Φ piece τ δ u B ε S A J V Z)
    {y : (PieceSplitting.boundary (T.k 1)).carrier} (hy : y ∈ A) (hy0 : V y = 0) :
    ∃ i, (i = 2 ∨ i = 3) ∧ IsLinearZero V y i ∧ IsLinearZero Z (J y) i := by
  obtain ⟨-, i, e, hi, he, θ, hθ, h0, -, -, hfield⟩ := hZ.saddle y hy hy0
  have hi3 : i ≤ 3 := by omega
  exact ⟨i, hi, ⟨hi3, e, he.mem_atlas, he.mem_source, he.map_center, he.differential_apply⟩,
    h0 ▸ isLinearZero_joinLine hi3 hθ hfield⟩

/-- **A fitted field is a field of the diagram.** -/
theorem IsFittedField.isDiagramField (hZ : IsFittedField T Φ piece τ δ u B ε S A J V Z)
    (hB : IsBarrierSystem T Φ piece τ δ u B ε S) (hJ : IsFaceMap T Φ piece c A U J)
    (hV : IsFaceField T c A ψ V φ p) (h : IsDiagramTube T X Φ piece)
    (hτ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ τ) (hle : ∀ y, τ y ≤ 0 ↔ y ∈ openedPart Φ piece 0)
    (hlt : ∀ y, τ y < 0 ↔ y ∈ interior (openedPart Φ piece 0))
    {χ : ℝ → X.carrier → X.carrier} (hχ : IsFlowOf χ Z) :
    IsDiagramField T τ A J V p Z χ := by
  have hcase : ∀ y, Z y = 0 → (τ y < 0 ∧ ∃ i, i ≤ 1 ∧ IsLinearZero Z y i) ∨
      (0 < τ y ∧ ∃ i, 3 ≤ i ∧ IsLinearZero Z y i) ∨
      ∃ y' ∈ A, J y' = y ∧ V y' = 0 ∧ 0 < τ y := by
    intro y hy
    rcases hZ.eq_zero_cases hB hJ h hle hlt hy with ⟨d, hd⟩ | ⟨y', hy', rfl, hy0⟩
    · rcases eq_or_ne d 0 with rfl | hd0
      · exact Or.inl ⟨(hlt y).2 (hB.saddle 0 y hd).1, hZ.low y hd⟩
      · exact Or.inr (Or.inl ⟨not_le.1 fun hle' => disjoint_left.1
          (h.disjoint_interior_openedPart hd0) (hB.saddle d y hd).1 ((hle y).1 hle'),
          hZ.high d hd0 y hd⟩)
    · exact Or.inr (Or.inr ⟨y', hy', rfl, hy0, hB.pos.trans (hZ.saddle y' hy' hy0).1⟩)
  refine ⟨hZ.contMDiff_field, hχ, fun y hy => ?_,
    ⟨hτ, fun y hy => hZ.level y hy.ge (hy.le.trans hB.pos.le)⟩, fun y i hi => ?_,
    hZ.exists_pseudoGradient hB hJ hV h hτ hle hlt hχ, hZ.apply_face, fun y => ⟨fun hy2 => ?_, ?_⟩,
    fun i => ?_⟩
  · rcases hcase y hy with ⟨-, i, -, hi⟩ | ⟨-, i, -, hi⟩ | ⟨y', hy', rfl, hy0, -⟩
    · exact ⟨i, hi⟩
    · exact ⟨i, hi⟩
    · obtain ⟨i, -, -, hi⟩ := hZ.exists_linearZero_face hy' hy0
      exact ⟨i, hi⟩
  · rcases hcase y hi.field_eq_zero with
      ⟨hneg, j, hj, hjz⟩ | ⟨hpos, j, hj, hjz⟩ | ⟨y', hy', rfl, hy0, hpos⟩
    · exact iff_of_true hneg (hi.unique hjz ▸ hj)
    · exact iff_of_false hpos.not_gt (by rw [hi.unique hjz]; omega)
    · obtain ⟨j, hj, -, hjz⟩ := hZ.exists_linearZero_face hy' hy0
      exact iff_of_false hpos.not_gt (by rw [hi.unique hjz]; omega)
  · rcases hcase y hy2.field_eq_zero with
      ⟨-, j, hj, hjz⟩ | ⟨-, j, hj, hjz⟩ | ⟨y', hy', rfl, hy0, -⟩
    · have := hy2.unique hjz; omega
    · have := hy2.unique hjz; omega
    · obtain ⟨j, -, hjV, hjz⟩ := hZ.exists_linearZero_face hy' hy0
      obtain ⟨i, rfl⟩ := hV.mem_range y' hy' (hy2.unique hjz ▸ hjV)
      exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨hpA, hp2⟩ := hV.saddle i
    obtain ⟨j, -, hjV, hjz⟩ := hZ.exists_linearZero_face hpA hp2.field_eq_zero
    exact hp2.unique hjV ▸ hjz
  obtain ⟨hpA, hp2⟩ := hV.saddle i
  obtain ⟨-, j, e, -, he, θ, hθ, h0, hflat, -, hfield⟩ := hZ.saddle _ hpA hp2.field_eq_zero
  have hce : Tendsto e (𝓝 (p i)) (𝓝 0) := he.map_center ▸ (e.continuousAt he.mem_source).tendsto
  have hc2 : Tendsto (fun z : (PieceSplitting.boundary (T.k 1)).carrier × ℝ => (e z.1, z.2))
      (𝓝 (p i, (0 : ℝ))) (𝓝 0) :=
    (hce.comp (continuous_fst.tendsto (p i, (0 : ℝ)))).prodMk_nhds (continuous_snd.tendsto _)
  refine ⟨fun z => θ (e z.1, z.2), ?_, ?_, ?_⟩
  · have hid : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (id : ℝ → ℝ) 0 :=
      (ContinuousLinearEquiv.refl ℝ ℝ).toDiffeomorph.isLocalDiffeomorph 0
    have hm : IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) ∞
        (Prod.map e id) (p i, (0 : ℝ)) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact (Canon.isLocalDiffeomorphAt_of_mem_maximalAtlas he.mem_atlas he.mem_source).prodMap hid
    have h00 : Prod.map e id (p i, (0 : ℝ)) = 0 := Prod.ext he.map_center rfl
    exact IsLocalDiffeomorphAt.comp (𝓡 4) X.carrier hm (h00.symm ▸ hθ)
  · filter_upwards [e.open_source.mem_nhds he.mem_source, hce.eventually hflat] with y hy hyf
    rw [e.left_inv hy] at hyf
    exact hyf
  · obtain ⟨Ψ, hΨ, heq⟩ := hθ
    filter_upwards [continuous_fst.continuousAt.eventually_mem
      (e.open_source.mem_nhds (show ((p i, (0 : ℝ))).1 ∈ e.source from he.mem_source)),
      hc2.eventually hfield, hc2.eventually (Ψ.open_source.mem_nhds hΨ)] with z hz hzf hzl
    have hd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡 4) θ (e z.1, z.2) :=
      IsLocalDiffeomorphAt.mdifferentiableAt ⟨Ψ, hzl, heq⟩ (by simp)
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hd hzf
    have he1 : MDifferentiableAt (𝓡 3) (𝓡 3) e z.1 :=
      (contMDiffAt_of_mem_maximalAtlas he.mem_atlas hz).mdifferentiableAt (by simp)
    show Z (θ (e z.1, z.2)) = mfderiv _ _ (θ ∘ Prod.map e id) z (V z.1, z.2)
    rw [hzf, mfderiv_comp z hd (he1.prodMap mdifferentiableAt_id),
      mfderiv_prodMap he1 mdifferentiableAt_id, mfderiv_id]
    refine congrArg (fun v => mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) θ (e z.1, z.2) (v, z.2)) ?_
    ext l
    exact ((he.differential_apply _ hz l).trans (Canon.linField_apply j (e z.1) l).symm).symm

/-- **A diagram has a field.** -/
theorem IsDiagramTube.exists_diagramField (h : IsDiagramTube T X Φ piece) :
    ∃ τ c A U J ψ V φ p Z χ, IsFaceMap T Φ piece c A U J ∧ IsFaceField T c A ψ V φ p ∧
      IsDiagramField T τ A J V p Z χ ∧ (∀ y, τ y ≤ 0 ↔ y ∈ openedPart Φ piece 0) ∧
      ∀ y, τ y < 0 ↔ y ∈ interior (openedPart Φ piece 0) := by
  have := h.compactSpace
  obtain ⟨f, e, hd⟩ := h.exists_pieceData 0
  obtain ⟨τ, hτ, hle, hlt, hreg⟩ := hd.exists_levelFunction h
  obtain ⟨c, A, U, J, hJ⟩ := h.exists_faceMap
  obtain ⟨ψ, V, φ, p, hV⟩ := hJ.exists_faceField h
  obtain ⟨δ, u, B, ε, S, hB, hdepth, hband, hface⟩ := exists_band hJ h hV hτ hle hreg
  obtain ⟨Z, hZ⟩ := exists_fittedField hJ h hV hB hdepth hτ hle hlt hreg hband hface
  obtain ⟨χ, hχ⟩ := Canon.exists_isFlowOf hZ.contMDiff_field
  exact ⟨τ, c, A, U, J, ψ, V, φ, p, Z, χ, hJ, hV,
    hZ.isDiagramField hB hJ hV h hτ hle hlt hχ, hle, hlt⟩

end HandleCalculus

end
