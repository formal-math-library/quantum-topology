import Canon.RingTheory.GradedAlgebra.GroupGraded
import Mathlib.RingTheory.TensorProduct.Finite

noncomputable section

open TensorProduct

namespace GroupGradedAgreement

variable {π K L L' : Type*} [Group π] [CommRing K]
  [Ring L] [Algebra K L] [Ring L'] [Algebra K L']

abbrev PrintedTensorPiece (𝒜 : π → Submodule K L) (𝒜' : π → Submodule K L') (α : π) :
    Type _ :=
  𝒜 α ⊗[K] 𝒜' α

def PrintedTensorProduct (𝒜 : π → Submodule K L) (𝒜' : π → Submodule K L') : Prop :=
  IsGroupGradedAlgebra 𝒜 → IsGroupGradedAlgebra 𝒜' →
    Subalgebra.toSubmodule (GroupGrading.carrier (GroupGrading.tensorPiece 𝒜 𝒜')) =
        ⨆ α, GroupGrading.tensorPiece 𝒜 𝒜' α ∧
      IsGroupGradedAlgebra (GroupGrading.restrict (GroupGrading.tensorPiece 𝒜 𝒜')) ∧
      ∀ α, Nonempty (GroupGrading.restrict (GroupGrading.tensorPiece 𝒜 𝒜') α ≃ₗ[K]
        PrintedTensorPiece 𝒜 𝒜' α)

theorem exists_retraction {𝒜 : π → Submodule K L} (h : IsGroupGradedAlgebra 𝒜) (α : π) :
    ∃ r : L →ₗ[K] 𝒜 α, r ∘ₗ (𝒜 α).subtype = LinearMap.id ∧
      ∀ β, β ≠ α → r ∘ₗ (𝒜 β).subtype = 0 := by
  classical
  have hi : DirectSum.IsInternal 𝒜 :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top h.independent h.iSup_eq_top
  refine ⟨DirectSum.component K π (fun i => 𝒜 i) α ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝒜) hi).symm.toLinearMap, ?_, ?_⟩
  · exact LinearMap.ext fun x => hi.ofBijective_coeLinearMap_same x
  · intro β hβ
    exact LinearMap.ext fun x => hi.ofBijective_coeLinearMap_of_ne hβ x

theorem map_subtype_injective {𝒜 : π → Submodule K L} {𝒜' : π → Submodule K L'}
    (h : IsGroupGradedAlgebra 𝒜) (h' : IsGroupGradedAlgebra 𝒜') (α : π) :
    Function.Injective (TensorProduct.map (𝒜 α).subtype (𝒜' α).subtype) := by
  obtain ⟨r, hr, -⟩ := exists_retraction h α
  obtain ⟨r', hr', -⟩ := exists_retraction h' α
  refine Function.LeftInverse.injective (g := TensorProduct.map r r') fun x => ?_
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hr, hr', TensorProduct.map_id,
    LinearMap.id_apply]

def tensorPieceEquiv {𝒜 : π → Submodule K L} {𝒜' : π → Submodule K L'}
    (h : IsGroupGradedAlgebra 𝒜) (h' : IsGroupGradedAlgebra 𝒜') (α : π) :
    GroupGrading.tensorPiece 𝒜 𝒜' α ≃ₗ[K] PrintedTensorPiece 𝒜 𝒜' α :=
  (LinearEquiv.ofInjective _ (map_subtype_injective h h' α)).symm

theorem tensorPieceEquiv_symm_apply {𝒜 : π → Submodule K L} {𝒜' : π → Submodule K L'}
    (h : IsGroupGradedAlgebra 𝒜) (h' : IsGroupGradedAlgebra 𝒜') (α : π)
    (u : PrintedTensorPiece 𝒜 𝒜' α) :
    ((tensorPieceEquiv h h' α).symm u : L ⊗[K] L') =
      TensorProduct.map (𝒜 α).subtype (𝒜' α).subtype u :=
  rfl

theorem tensorPieceEquiv_symm_tmul {𝒜 : π → Submodule K L} {𝒜' : π → Submodule K L'}
    (h : IsGroupGradedAlgebra 𝒜) (h' : IsGroupGradedAlgebra 𝒜') (α : π) (a : 𝒜 α)
    (a' : 𝒜' α) :
    ((tensorPieceEquiv h h' α).symm (a ⊗ₜ a') : L ⊗[K] L') = (a : L) ⊗ₜ[K] (a' : L') := by
  rw [tensorPieceEquiv_symm_apply, TensorProduct.map_tmul]
  rfl

theorem tensorPiece_mul_mem {𝒜 : π → Submodule K L} {𝒜' : π → Submodule K L'}
    (h : IsGroupGradedAlgebra 𝒜) (h' : IsGroupGradedAlgebra 𝒜') {α β : π}
    {x y : L ⊗[K] L'} (hx : x ∈ GroupGrading.tensorPiece 𝒜 𝒜' α)
    (hy : y ∈ GroupGrading.tensorPiece 𝒜 𝒜' β) :
    x * y ∈ GroupGrading.tensorPiece 𝒜 𝒜' (α * β) := by
  unfold GroupGrading.tensorPiece at *
  rw [TensorProduct.range_map_eq_span_tmul] at *
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
  | smul c _ _ h₁ => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h₁
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
    | smul c _ _ h₁ => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h₁
    | mem y hy =>
      obtain ⟨a, a', rfl⟩ := hx
      obtain ⟨b, b', rfl⟩ := hy
      refine Submodule.subset_span
        ⟨⟨a * b, h.mul_mem a.2 b.2⟩, ⟨a' * b', h'.mul_mem a'.2 b'.2⟩, ?_⟩
      simp [Algebra.TensorProduct.tmul_mul_tmul]

theorem one_mem_tensorPiece {𝒜 : π → Submodule K L} {𝒜' : π → Submodule K L'}
    (h : IsGroupGradedAlgebra 𝒜) (h' : IsGroupGradedAlgebra 𝒜') :
    (1 : L ⊗[K] L') ∈ GroupGrading.tensorPiece 𝒜 𝒜' 1 :=
  LinearMap.mem_range.2 ⟨⟨1, h.one_mem⟩ ⊗ₜ ⟨1, h'.one_mem⟩, by rw [TensorProduct.map_tmul]; rfl⟩

theorem carrier_tensorPiece {𝒜 : π → Submodule K L} {𝒜' : π → Submodule K L'}
    (h : IsGroupGradedAlgebra 𝒜) (h' : IsGroupGradedAlgebra 𝒜') :
    Subalgebra.toSubmodule (GroupGrading.carrier (GroupGrading.tensorPiece 𝒜 𝒜')) =
      ⨆ α, GroupGrading.tensorPiece 𝒜 𝒜' α := by
  unfold GroupGrading.carrier
  rw [Algebra.adjoin_eq_span_of_subset, Submodule.span_iUnion]
  · simp only [Submodule.span_eq]
  rw [Submodule.span_iUnion]
  simp only [Submodule.span_eq]
  intro z hz
  induction hz using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨α, hα⟩ := Set.mem_iUnion.1 hx
    exact Submodule.mem_iSup_of_mem α hα
  | one => exact Submodule.mem_iSup_of_mem 1 (one_mem_tensorPiece h h')
  | mul x y hxc hyc hx hy =>
    clear hxc hyc
    rw [SetLike.mem_coe] at hx hy ⊢
    induction hx using Submodule.iSup_induction' with
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
    | mem α x hx =>
      induction hy using Submodule.iSup_induction' with
      | zero => simp
      | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
      | mem β y hy =>
        exact Submodule.mem_iSup_of_mem (α * β) (tensorPiece_mul_mem h h' hx hy)

theorem iSupIndep_tensorPiece {𝒜 : π → Submodule K L} (𝒜' : π → Submodule K L')
    (h : IsGroupGradedAlgebra 𝒜) : iSupIndep (GroupGrading.tensorPiece 𝒜 𝒜') := by
  rw [iSupIndep_def]
  intro α
  obtain ⟨r, hr, hr0⟩ := exists_retraction h α
  let q : L ⊗[K] L' →ₗ[K] L ⊗[K] L' := TensorProduct.map ((𝒜 α).subtype ∘ₗ r) LinearMap.id
  have hfix : ∀ y ∈ GroupGrading.tensorPiece 𝒜 𝒜' α, q y = y := by
    rintro _ ⟨u, rfl⟩
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_assoc, hr,
      LinearMap.comp_id, LinearMap.id_comp]
  have hkill : (⨆ (β) (_ : β ≠ α), GroupGrading.tensorPiece 𝒜 𝒜' β) ≤ LinearMap.ker q :=
    iSup₂_le fun β hβ => by
      rintro _ ⟨u, rfl⟩
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
        LinearMap.comp_assoc, hr0 β hβ, LinearMap.comp_zero, TensorProduct.map_zero_left,
        LinearMap.zero_apply]
  exact Submodule.disjoint_def.2 fun x hx hy => (hfix x hx).symm.trans (hkill hy)

omit [Group π] in
theorem tensorPiece_le_carrier (𝒜 : π → Submodule K L) (𝒜' : π → Submodule K L') (α : π) :
    GroupGrading.tensorPiece 𝒜 𝒜' α ≤
      Subalgebra.toSubmodule (GroupGrading.carrier (GroupGrading.tensorPiece 𝒜 𝒜')) :=
  fun _ hx => Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨α, hx⟩)

def tensorEquivTensorPiece (𝒜 : π → Submodule K L) (𝒜' : π → Submodule K L') (α : π) :
    GroupGrading.restrict (GroupGrading.tensorPiece 𝒜 𝒜') α ≃ₗ[K]
      GroupGrading.tensorPiece 𝒜 𝒜' α where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, tensorPiece_le_carrier 𝒜 𝒜' α y.2⟩, y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

def tensorEquiv {𝒜 : π → Submodule K L} {𝒜' : π → Submodule K L'}
    (h : IsGroupGradedAlgebra 𝒜) (h' : IsGroupGradedAlgebra 𝒜') (α : π) :
    GroupGrading.restrict (GroupGrading.tensorPiece 𝒜 𝒜') α ≃ₗ[K]
      PrintedTensorPiece 𝒜 𝒜' α :=
  (tensorEquivTensorPiece 𝒜 𝒜' α).trans (tensorPieceEquiv h h' α)

theorem tensorEquiv_symm_tmul {𝒜 : π → Submodule K L} {𝒜' : π → Submodule K L'}
    (h : IsGroupGradedAlgebra 𝒜) (h' : IsGroupGradedAlgebra 𝒜') (α : π) (a : 𝒜 α)
    (a' : 𝒜' α) :
    (((tensorEquiv h h' α).symm (a ⊗ₜ a') : GroupGrading.carrier (GroupGrading.tensorPiece 𝒜 𝒜'))
      : L ⊗[K] L') = (a : L) ⊗ₜ[K] (a' : L') :=
  tensorPieceEquiv_symm_tmul h h' α a a'

theorem isGroupGradedAlgebra_tensor {𝒜 : π → Submodule K L} {𝒜' : π → Submodule K L'}
    (h : IsGroupGradedAlgebra 𝒜) (h' : IsGroupGradedAlgebra 𝒜') :
    IsGroupGradedAlgebra (GroupGrading.restrict (GroupGrading.tensorPiece 𝒜 𝒜')) := by
  set C := GroupGrading.carrier (GroupGrading.tensorPiece 𝒜 𝒜')
  refine
    { independent := ?_
      iSup_eq_top := ?_
      one_mem := Submodule.mem_comap.2 (one_mem_tensorPiece h h')
      mul_mem := fun _ _ _ _ ha hb => Submodule.mem_comap.2
        (tensorPiece_mul_mem h h' (Submodule.mem_comap.1 ha) (Submodule.mem_comap.1 hb))
      projective := fun α => ?_
      finite := fun α => ?_ }
  · rw [iSupIndep_def]
    intro α
    refine Submodule.disjoint_def.2 fun x hx hy => ?_
    have hy' : (x : L ⊗[K] L') ∈ ⨆ (β) (_ : β ≠ α), GroupGrading.tensorPiece 𝒜 𝒜' β := by
      refine (iSup₂_le fun β hβ => ?_ :
        (⨆ (β) (_ : β ≠ α), GroupGrading.restrict (GroupGrading.tensorPiece 𝒜 𝒜') β) ≤
        (⨆ (β) (_ : β ≠ α), GroupGrading.tensorPiece 𝒜 𝒜' β).comap C.val.toLinearMap) hy
      exact Submodule.comap_mono (le_iSup₂_of_le β hβ le_rfl)
    have h0 : (x : L ⊗[K] L') = 0 :=
      Submodule.disjoint_def.1 ((iSupIndep_def.1 (iSupIndep_tensorPiece 𝒜' h)) α) _
        (Submodule.mem_comap.1 hx) hy'
    exact Subtype.ext h0
  · refine eq_top_iff.2 fun x _ => ?_
    have hx : (x : L ⊗[K] L') ∈ ⨆ α, GroupGrading.tensorPiece 𝒜 𝒜' α :=
      carrier_tensorPiece h h' ▸ x.2
    obtain ⟨hc, hmem⟩ := Submodule.iSup_induction (GroupGrading.tensorPiece 𝒜 𝒜')
      (motive := fun z => ∃ hc : z ∈ C,
        (⟨z, hc⟩ : C) ∈ ⨆ α, GroupGrading.restrict (GroupGrading.tensorPiece 𝒜 𝒜') α) hx
      (fun α z hz => ⟨tensorPiece_le_carrier 𝒜 𝒜' α hz,
        Submodule.mem_iSup_of_mem α (Submodule.mem_comap.2 hz)⟩)
      ⟨zero_mem C, zero_mem _⟩
      (fun _ _ ⟨hc₁, h₁⟩ ⟨hc₂, h₂⟩ => ⟨add_mem hc₁ hc₂, add_mem h₁ h₂⟩)
    exact hmem
  · have := h.projective α
    have := h'.projective α
    exact Module.Projective.of_equiv (tensorEquiv h h' α).symm
  · have := h.finite α
    have := h'.finite α
    exact Module.Finite.equiv (tensorEquiv h h' α).symm

theorem printedTensorProduct (𝒜 : π → Submodule K L) (𝒜' : π → Submodule K L') :
    PrintedTensorProduct 𝒜 𝒜' := fun h h' =>
  ⟨carrier_tensorPiece h h', isGroupGradedAlgebra_tensor h h', fun α => ⟨tensorEquiv h h' α⟩⟩

end GroupGradedAgreement
