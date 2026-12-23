import Canon.Other.Proofs.Lemmas.Manifold.HalfLine
import Canon.Other.Proofs.Lemmas.Manifold.InverseWithin
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedCobordism

/-!
# Diffeomorphisms glued from their halves

Two cobordisms glued along seams that are read in bicollars are diffeomorphic as soon as their
halves are, by diffeomorphisms that take the collars on the one side of the seam to those on the
other: the map that is the given one on each half is then the identity in the bicollars.

## Main definitions

* `Canon.DecoratedCobordism.IsSeamed`: halves of a manifold meeting in a seam with a bicollar.

## Main results

* `Canon.DecoratedCobordism.IsSeamed.exists_glued_diffeomorph`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open Canon.Manifold

variable {r : ℕ} [r.AtLeastTwo] {S T U : DecoratedSurface r}

/-- The halves `j₁`, `j₂` of `N` preserve orientation, fill it and meet in the common surface, and
their collars `c₁`, `c₂` of it make up the bicollar `σ` at the heights below `a`. -/
structure IsSeamed (M₁ : DecoratedCobordism S T) (M₂ : DecoratedCobordism T U)
    (N : DecoratedCobordism S U) (j₁ : M₁.Carrier → N.Carrier) (j₂ : M₂.Carrier → N.Carrier)
    (c₁ : T.surface.Collar → M₁.Carrier) (c₂ : T.surface.Collar → M₂.Carrier)
    (σ : T.surface.carrier × ℝ → N.Carrier) (a : ℝ) : Prop where
  contMDiff₁ : ContMDiff (collarModel 2) (collarModel 2) ∞ j₁
  contMDiff₂ : ContMDiff (collarModel 2) (collarModel 2) ∞ j₂
  injective₁ : Injective j₁
  injective₂ : Injective j₂
  preserves₁ : IsOrientationPreserving M₁.bordism.orientation N.bordism.orientation j₁
  preserves₂ : IsOrientationPreserving M₂.bordism.orientation N.bordism.orientation j₂
  union : range j₁ ∪ range j₂ = univ
  inter : range j₁ ∩ range j₂ = j₁ '' M₁.bordism.outBoundary
  face : ∀ y, j₁ (M₁.bordism.outFace y) = j₂ (M₂.bordism.inFace y)
  collar₁ : ∀ y, c₁ (y, 0) = M₁.bordism.outFace y
  collar₂ : ∀ y, c₂ (y, 0) = M₂.bordism.inFace y
  pos : 0 < a
  isLocalDiffeomorphAt : ∀ q : T.surface.carrier × ℝ, |q.2| < a →
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) ∞ σ q
  rel : ∀ q : T.surface.Collar, halfLineCoord q.2 < a →
    j₁ (c₁ q) = σ (q.1, -halfLineCoord q.2) ∧ j₂ (c₂ q) = σ (q.1, halfLineCoord q.2)

/-- Off a closed set, a map is smooth when its composite with an injective immersion of a compact
manifold of the same dimension that covers the rest is. -/
private lemma contMDiffAt_of_comp_o {W Z V : Type} [TopologicalSpace W] [CompactSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
    [IsManifold (collarModel 2) ∞ W] [TopologicalSpace Z] [T2Space Z]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) Z]
    [IsManifold (collarModel 2) ∞ Z] [TopologicalSpace V]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) V]
    {j : W → Z} (hj : ContMDiff (collarModel 2) (collarModel 2) ∞ j) (hji : Injective j)
    (hjb : ∀ p, Bijective (differential (collarModel 2) (collarModel 2) j p)) {C : Set Z}
    (hC : IsClosed C) (hcov : Cᶜ ⊆ range j) {f : Z → V}
    (hf : ContMDiff (collarModel 2) (collarModel 2) ∞ (f ∘ j)) {x : Z} (hx : x ∉ C) :
    ContMDiffAt (collarModel 2) (collarModel 2) ∞ f x := by
  obtain ⟨p, -⟩ := hcov hx
  have : Nonempty W := ⟨p⟩
  have hinv : ∀ y ∈ Cᶜ, j (invFun j y) = y := fun y hy ↦ invFun_eq (hcov hy)
  have hcont : ContinuousOn (invFun j) Cᶜ :=
    (hj.continuous.isClosedEmbedding hji).isInducing.continuousOn_iff.2
      (continuousOn_id.congr hinv)
  have hs := contMDiffOn_of_rightInvOn isOpen_univ hC.isOpen_compl hj.contMDiffOn hcont
    (fun _ _ ↦ mem_univ _) hinv fun y _ ↦ hjb _
  refine ((hf.comp_contMDiffOn hs).congr fun y hy ↦ ?_).contMDiffAt (hC.isOpen_compl.mem_nhds hx)
  exact (congrArg f (hinv y hy)).symm

namespace IsSeamed

variable {M₁ : DecoratedCobordism S T} {M₂ : DecoratedCobordism T U} {N : DecoratedCobordism S U}
  {j₁ : M₁.Carrier → N.Carrier} {j₂ : M₂.Carrier → N.Carrier}
  {c₁ : T.surface.Collar → M₁.Carrier} {c₂ : T.surface.Collar → M₂.Carrier}
  {σ : T.surface.carrier × ℝ → N.Carrier} {a : ℝ}
  {M₁' : DecoratedCobordism S T} {M₂' : DecoratedCobordism T U} {N' : DecoratedCobordism S U}
  {j₁' : M₁'.Carrier → N'.Carrier} {j₂' : M₂'.Carrier → N'.Carrier}
  {c₁' : T.surface.Collar → M₁'.Carrier} {c₂' : T.surface.Collar → M₂'.Carrier}
  {σ' : T.surface.carrier × ℝ → N'.Carrier} {a' : ℝ}

/-- Maps of the halves that agree with the collars near the seam make up one smooth map. -/
theorem exists_glued_map (h : IsSeamed M₁ M₂ N j₁ j₂ c₁ c₂ σ a)
    (h' : IsSeamed M₁' M₂' N' j₁' j₂' c₁' c₂' σ' a')
    {ψ₁ : M₁.Carrier → M₁'.Carrier} (hψ₁ : ContMDiff (collarModel 2) (collarModel 2) ∞ ψ₁)
    {ψ₂ : M₂.Carrier → M₂'.Carrier} (hψ₂ : ContMDiff (collarModel 2) (collarModel 2) ∞ ψ₂)
    {b : ℝ} (hb : 0 < b) (hg₁ : ∀ q, halfLineCoord q.2 ≤ b → ψ₁ (c₁ q) = c₁' q)
    (hg₂ : ∀ q, halfLineCoord q.2 ≤ b → ψ₂ (c₂ q) = c₂' q) :
    ∃ Ψ : N.Carrier → N'.Carrier, ContMDiff (collarModel 2) (collarModel 2) ∞ Ψ ∧
      (∀ p, Ψ (j₁ p) = j₁' (ψ₁ p)) ∧ ∀ q, Ψ (j₂ q) = j₂' (ψ₂ q) := by
  classical
  have hcov : ∀ x, x ∉ range j₁ → ∃ q, j₂ q = x := fun x hx ↦
    (h.union.ge (mem_univ x)).resolve_left hx
  set Ψ : N.Carrier → N'.Carrier := fun x ↦
    if hx : x ∈ range j₁ then j₁' (ψ₁ hx.choose) else j₂' (ψ₂ (hcov x hx).choose)
  have h₁ : ∀ p, Ψ (j₁ p) = j₁' (ψ₁ p) := fun p ↦ by
    have hx : j₁ p ∈ range j₁ := mem_range_self p
    simp only [Ψ, dif_pos hx]
    rw [h.injective₁ hx.choose_spec]
  have h₂ : ∀ q, Ψ (j₂ q) = j₂' (ψ₂ q) := fun q ↦ by
    by_cases hx : j₂ q ∈ range j₁
    · simp only [Ψ, dif_pos hx]
      obtain ⟨-, ⟨y, rfl⟩, hy⟩ := h.inter.le ⟨hx, mem_range_self q⟩
      have e₁ : hx.choose = M₁.bordism.outFace y := h.injective₁ (hx.choose_spec.trans hy.symm)
      have e₂ : q = M₂.bordism.inFace y := h.injective₂ (hy.symm.trans (h.face y))
      have hz : halfLineCoord (0 : EuclideanHalfSpace 1) ≤ b := by simpa using hb.le
      rw [e₁, e₂, ← h.collar₁, ← h.collar₂, hg₁ (y, 0) hz, hg₂ (y, 0) hz, h'.collar₁, h'.collar₂,
        h'.face]
    · simp only [Ψ, dif_neg hx]
      rw [h.injective₂ (hcov _ hx).choose_spec]
  refine ⟨Ψ, fun x ↦ ?_, h₁, h₂⟩
  have hcl₁ : IsClosed (range j₁) := (isCompact_range h.contMDiff₁.continuous).isClosed
  have hcl₂ : IsClosed (range j₂) := (isCompact_range h.contMDiff₂.continuous).isClosed
  by_cases hx₂ : x ∈ range j₂
  swap
  · refine contMDiffAt_of_comp_o h.contMDiff₁ h.injective₁
      (fun p ↦ PreservesOrientation.bijective (h.preserves₁ p)) hcl₂
      (fun y hy ↦ (h.union.ge (mem_univ y)).resolve_right hy) ?_ hx₂
    rw [show Ψ ∘ j₁ = j₁' ∘ ψ₁ from funext h₁]
    exact h'.contMDiff₁.comp hψ₁
  by_cases hx₁ : x ∈ range j₁
  swap
  · refine contMDiffAt_of_comp_o h.contMDiff₂ h.injective₂
      (fun q ↦ PreservesOrientation.bijective (h.preserves₂ q)) hcl₁
      (fun y hy ↦ (h.union.ge (mem_univ y)).resolve_left hy) ?_ hx₁
    rw [show Ψ ∘ j₂ = j₂' ∘ ψ₂ from funext h₂]
    exact h'.contMDiff₂.comp hψ₂
  -- on the seam the map is the identity in the bicollars
  obtain ⟨-, ⟨y, rfl⟩, rfl⟩ := h.inter.le ⟨hx₁, hx₂⟩
  have hσ0 : σ (y, 0) = j₁ (M₁.bordism.outFace y) := by
    rw [← h.collar₁, (h.rel (y, 0) (by simpa using h.pos)).1]
    simp
  have hev : Ψ ∘ σ =ᶠ[𝓝 (y, (0 : ℝ))] σ' := by
    have hm : {q : T.surface.carrier × ℝ | |q.2| < min a (min a' b)} ∈ 𝓝 (y, (0 : ℝ)) :=
      (isOpen_lt continuous_snd.abs continuous_const).mem_nhds
        (by simpa using lt_min h.pos (lt_min h'.pos hb))
    filter_upwards [hm] with q hq
    obtain ⟨hqa, hqa', hqb⟩ : |q.2| < a ∧ |q.2| < a' ∧ |q.2| < b := by
      simpa [lt_min_iff] using hq
    set z := halfLineMk |q.2|
    have hz : halfLineCoord z = |q.2| := by simp [z]
    obtain ⟨e₁, e₂⟩ := h.rel (q.1, z) (hz.trans_lt hqa)
    obtain ⟨e₁', e₂'⟩ := h'.rel (q.1, z) (hz.trans_lt hqa')
    rw [hz] at e₁ e₂ e₁' e₂'
    have hzb : halfLineCoord z ≤ b := hz.trans_le hqb.le
    rcases abs_choice q.2 with habs | habs
    · rw [habs] at e₂ e₂'
      rw [comp_apply, ← e₂, h₂, hg₂ _ hzb]
      exact e₂'
    · rw [habs, neg_neg] at e₁ e₁'
      rw [comp_apply, ← e₁, h₁, hg₁ _ hzb]
      exact e₁'
  have hloc := h.isLocalDiffeomorphAt (y, 0) (by simpa using h.pos)
  show ContMDiffAt (collarModel 2) (collarModel 2) ∞ Ψ (j₁ (M₁.bordism.outFace y))
  rw [← hσ0]
  refine hloc.contMDiffAt_comp_iff_o.1 ?_
  exact ((h'.isLocalDiffeomorphAt (y, 0) (by simpa using h'.pos)).contMDiffAt).congr_of_eventuallyEq
    hev

/-- Diffeomorphisms of the halves that take collars to collars near the seam and preserve
orientation make up one orientation-preserving diffeomorphism. -/
theorem exists_glued_diffeomorph (h : IsSeamed M₁ M₂ N j₁ j₂ c₁ c₂ σ a)
    (h' : IsSeamed M₁' M₂' N' j₁' j₂' c₁' c₂' σ' a')
    {ψ₁ : M₁.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M₁'.Carrier}
    (ho₁ : IsOrientationPreserving M₁.bordism.orientation M₁'.bordism.orientation ψ₁)
    {ψ₂ : M₂.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M₂'.Carrier}
    (ho₂ : IsOrientationPreserving M₂.bordism.orientation M₂'.bordism.orientation ψ₂)
    {b : ℝ} (hb : 0 < b) (hg₁ : ∀ q, halfLineCoord q.2 ≤ b → ψ₁ (c₁ q) = c₁' q)
    (hg₂ : ∀ q, halfLineCoord q.2 ≤ b → ψ₂ (c₂ q) = c₂' q) :
    ∃ Ψ : N.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ N'.Carrier,
      IsOrientationPreserving N.bordism.orientation N'.bordism.orientation Ψ ∧
      (∀ p, Ψ (j₁ p) = j₁' (ψ₁ p)) ∧ ∀ q, Ψ (j₂ q) = j₂' (ψ₂ q) := by
  obtain ⟨Ψ, hΨ, h₁, h₂⟩ := h.exists_glued_map h' ψ₁.contMDiff ψ₂.contMDiff hb hg₁ hg₂
  obtain ⟨Ψ', hΨ', h₁', h₂'⟩ := h'.exists_glued_map h ψ₁.symm.contMDiff ψ₂.symm.contMDiff hb
    (fun q hq ↦ ψ₁.symm_apply_eq.2 (hg₁ q hq).symm) fun q hq ↦ ψ₂.symm_apply_eq.2 (hg₂ q hq).symm
  have hl : ∀ x, Ψ' (Ψ x) = x := fun x ↦ by
    rcases h.union.ge (mem_univ x) with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · rw [h₁, h₁', ψ₁.symm_apply_apply]
    · rw [h₂, h₂', ψ₂.symm_apply_apply]
  have hr : ∀ x, Ψ (Ψ' x) = x := fun x ↦ by
    rcases h'.union.ge (mem_univ x) with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · rw [h₁', h₁, ψ₁.apply_symm_apply]
    · rw [h₂', h₂, ψ₂.apply_symm_apply]
  refine ⟨⟨⟨Ψ, Ψ', hl, hr⟩, hΨ, hΨ'⟩, fun x ↦ ?_, h₁, h₂⟩
  show PreservesOrientationAt _ _ Ψ x
  rcases h.union.ge (mem_univ x) with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · refine PreservesOrientationAt.of_comp_right (h.preserves₁ p) ?_
      (hΨ.mdifferentiable (by simp) _) (h.contMDiff₁.mdifferentiable (by simp) _)
    rw [show Ψ ∘ j₁ = j₁' ∘ ψ₁ from funext h₁]
    exact PreservesOrientationAt.comp (h'.preserves₁ (ψ₁ p)) (ho₁ p)
      (h'.contMDiff₁.mdifferentiable (by simp) _) (ψ₁.mdifferentiable (by simp) _)
  · refine PreservesOrientationAt.of_comp_right (h.preserves₂ q) ?_
      (hΨ.mdifferentiable (by simp) _) (h.contMDiff₂.mdifferentiable (by simp) _)
    rw [show Ψ ∘ j₂ = j₂' ∘ ψ₂ from funext h₂]
    exact PreservesOrientationAt.comp (h'.preserves₂ (ψ₂ q)) (ho₂ q)
      (h'.contMDiff₂.mdifferentiable (by simp) _) (ψ₂.mdifferentiable (by simp) _)

end IsSeamed

end Canon.DecoratedCobordism

end
