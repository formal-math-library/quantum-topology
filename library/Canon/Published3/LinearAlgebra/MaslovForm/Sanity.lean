/-
Tests for the symmetric bilinear form whose signature is the Maslov index.
-/
import Canon.LinearAlgebra.MaslovIndex.Sanity
import Canon.Published3.LinearAlgebra.MaslovForm

/-!
# Tests for `Published3.maslovSpace` and `Published3.maslovForm`

The form is the only bilinear form on `L₃ ∩ (L₁ + L₂)` with value `ω b w` at `a + b` and `w`.  In
the setting of the source, an alternating form and isotropic subspaces, it is symmetric, and its
signature is the Maslov index.  For the two axes and the diagonal of the symplectic plane it is the
form `-s t` on the diagonal, and exchanging the two axes changes the sign.
-/

namespace Published3

namespace MaslovFormSanity

open QuadraticMap

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
  {L₁ L₂ L₃ : Submodule ℝ V}

/-! ### The space -/

/-- A vector belongs to the space exactly when it lies in `L₃` and is the sum of a vector of `L₁`
and a vector of `L₂`. -/
theorem mem_maslovSpace {v : V} :
    v ∈ maslovSpace L₁ L₂ L₃ ↔ v ∈ L₃ ∧ ∃ a ∈ L₁, ∃ b ∈ L₂, a + b = v := by
  rw [maslovSpace, Submodule.mem_inf, Submodule.mem_sup]

/-- If `L₁` and `L₂` are complementary, the space is all of `L₃`. -/
theorem maslovSpace_of_isCompl (h : IsCompl L₁ L₂) : maslovSpace L₁ L₂ L₃ = L₃ := by
  rw [maslovSpace, h.sup_eq_top, inf_top_eq]

/-- The space is the set of the sums of the pairs in `L₁ × L₂` with sum in `L₃`, from which the
Maslov index is computed. -/
theorem map_add_maslovDomain :
    (LinearMap.BilinForm.maslovDomain L₁ L₂ L₃).map (LinearMap.fst ℝ V V + LinearMap.snd ℝ V V) =
      maslovSpace L₁ L₂ L₃ := by
  ext v
  rw [mem_maslovSpace]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨ha, hb, hab⟩ := LinearMap.BilinForm.mem_maslovDomain.1 hp
    exact ⟨hab, _, ha, _, hb, rfl⟩
  · rintro ⟨h₃, a, ha, b, hb, rfl⟩
    exact ⟨(a, b), LinearMap.BilinForm.mem_maslovDomain.2 ⟨ha, hb, h₃⟩, rfl⟩

/-! ### The form -/

section Form

variable (h₁ : ∀ x ∈ L₁, ∀ y ∈ L₁, ω x y = 0) (h₂ : ∀ x ∈ L₂, ∀ y ∈ L₂, ω x y = 0)

/-- The value at `v = a + b` and `w` is `ω b w`, for every such decomposition of `v`. -/
theorem maslovForm_apply (v w : maslovSpace L₁ L₂ L₃) {a b : V} (ha : a ∈ L₁) (hb : b ∈ L₂)
    (hv : (v : V) = a + b) : maslovForm ω h₁ h₂ L₃ v w = ω b w := by
  have h := (exists_sub_mem v).choose_spec
  exact apply_eq_of_sub_mem h₁ h₂ h.1 h.2 hb (by rwa [hv, add_sub_cancel_right]) w.2.2

/-- The form is the only bilinear form with these values. -/
theorem eq_maslovForm {β : LinearMap.BilinForm ℝ (maslovSpace L₁ L₂ L₃)}
    (hβ : ∀ (v w : maslovSpace L₁ L₂ L₃), ∀ a ∈ L₁, ∀ b ∈ L₂, (v : V) = a + b → β v w = ω b w) :
    β = maslovForm ω h₁ h₂ L₃ := by
  refine LinearMap.ext₂ fun v w => ?_
  obtain ⟨-, a, ha, b, hb, hv⟩ := mem_maslovSpace.1 v.2
  rw [hβ v w a ha b hb hv.symm, maslovForm_apply h₁ h₂ v w ha hb hv.symm]

/-- Vectors of `L₁` are orthogonal to the whole space. -/
theorem maslovForm_apply_of_mem (v w : maslovSpace L₁ L₂ L₃) (hv : (v : V) ∈ L₁) :
    maslovForm ω h₁ h₂ L₃ v w = 0 := by
  rw [maslovForm_apply h₁ h₂ v w hv L₂.zero_mem (add_zero _).symm, map_zero, LinearMap.zero_apply]

/-- In the setting of the source, an alternating form and three isotropic subspaces, the form is
symmetric. -/
theorem isSymm_maslovForm (hω : ω.IsAlt) (h₃ : ∀ x ∈ L₃, ∀ y ∈ L₃, ω x y = 0) :
    (maslovForm ω h₁ h₂ L₃).IsSymm := by
  refine ⟨fun v w => ?_⟩
  obtain ⟨hv₃, a, ha, b, hb, hv⟩ := mem_maslovSpace.1 v.2
  obtain ⟨hw₃, c, hc, d, hd, hw⟩ := mem_maslovSpace.1 w.2
  have h := h₃ _ hv₃ _ hw₃
  rw [RingHom.id_apply, maslovForm_apply h₁ h₂ v w ha hb hv.symm,
    maslovForm_apply h₁ h₂ w v hc hd hw.symm]
  rw [← hv, ← hw] at h ⊢
  simp only [map_add, LinearMap.add_apply, h₁ _ ha _ hc, h₂ _ hb _ hd, h₂ _ hd _ hb] at h ⊢
  linarith [hω.neg a d]

/-- In the setting of the source the form changes sign when the first two subspaces are
exchanged. -/
theorem maslovForm_swap (h₃ : ∀ x ∈ L₃, ∀ y ∈ L₃, ω x y = 0) (v w : maslovSpace L₁ L₂ L₃)
    (v' w' : maslovSpace L₂ L₁ L₃) (hv : (v : V) = v') (hw : (w : V) = w') :
    maslovForm ω h₂ h₁ L₃ v' w' = -maslovForm ω h₁ h₂ L₃ v w := by
  obtain ⟨hv₃, a, ha, b, hb, hab⟩ := mem_maslovSpace.1 v.2
  have h := h₃ _ hv₃ _ w.2.1
  rw [← hab, map_add, LinearMap.add_apply] at h
  rw [maslovForm_apply h₁ h₂ v w ha hb hab.symm,
    maslovForm_apply h₂ h₁ v' w' hb ha (by rw [← hv, ← hab, add_comm]), ← hw]
  exact eq_neg_of_add_eq_zero_left h

/-- The Maslov index of the three subspaces is the signature of the form. -/
theorem maslovIndexB_eq_signature [FiniteDimensional ℝ V] (L₃ : Submodule ℝ V) :
    LinearMap.BilinForm.maslovIndexB ω L₁ L₂ L₃ =
      (sigPos (maslovForm ω h₁ h₂ L₃).toQuadraticMap : ℤ) -
        (sigNeg (maslovForm ω h₁ h₂ L₃).toQuadraticMap : ℤ) :=
  LinearMap.BilinForm.maslovIndex_eq_signature ω L₁ L₂ L₃ _ fun _ _ ha hb _ =>
    maslovForm_apply h₁ h₂ _ _ ha hb rfl

end Form

/-- For three copies of one isotropic subspace `L` the space is `L`, and the form is zero. -/
theorem maslovForm_self (h : ∀ x ∈ L₁, ∀ y ∈ L₁, ω x y = 0) :
    maslovSpace L₁ L₁ L₁ = L₁ ∧ maslovForm ω h h L₁ = 0 :=
  ⟨by rw [maslovSpace, sup_idem, inf_idem],
    LinearMap.ext₂ fun v w => maslovForm_apply_of_mem h h v w v.2.1⟩

/-! ### The plane -/

/-- The standard symplectic form `ω((a, b), (c, d)) = a d - b c` of the plane. -/
def area : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => x.1 * y.2 - x.2 * y.1)
    (fun x x' y => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- The symplectic form of the plane vanishes on every line. -/
theorem area_line (u : ℝ × ℝ) : ∀ x ∈ ℝ ∙ u, ∀ y ∈ ℝ ∙ u, area x y = 0 := by
  intro x hx y hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
  simp only [area, LinearMap.mk₂_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Example: for the two axes and the diagonal of the plane the space is the diagonal. -/
theorem mem_maslovSpace_plane {p : ℝ × ℝ} :
    p ∈ maslovSpace (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((0, 1) : ℝ × ℝ)) (ℝ ∙ ((1, 1) : ℝ × ℝ)) ↔
      ∃ s : ℝ, p = (s, s) := by
  rw [mem_maslovSpace]
  constructor
  · rintro ⟨h, -⟩
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨s, by simp⟩
  · rintro ⟨s, rfl⟩
    exact ⟨Submodule.mem_span_singleton.2 ⟨s, by simp⟩,
      (s, 0), Submodule.mem_span_singleton.2 ⟨s, by simp⟩,
      (0, s), Submodule.mem_span_singleton.2 ⟨s, by simp⟩, by simp⟩

/-- What fails: if the first two subspaces are both the horizontal axis, no vector of the diagonal
but zero is a sum of the kind required. -/
theorem maslovSpace_plane_eq_bot :
    maslovSpace (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((1, 1) : ℝ × ℝ)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun p hp => ?_
  rw [maslovSpace, sup_idem] at hp
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hp.1
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hp.2
  have h : (0 : ℝ) = s := by simpa using congrArg Prod.snd ht
  rw [← h, zero_smul]

/-- Value: for the two axes and the diagonal of the plane the form is `-s t` at the vectors `(s, s)`
and `(t, t)`. -/
theorem maslovForm_plane (s t : ℝ)
    (v w : maslovSpace (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((0, 1) : ℝ × ℝ)) (ℝ ∙ ((1, 1) : ℝ × ℝ)))
    (hv : (v : ℝ × ℝ) = (s, s)) (hw : (w : ℝ × ℝ) = (t, t)) :
    maslovForm area (area_line _) (area_line _) _ v w = -(s * t) := by
  rw [maslovForm_apply (area_line _) (area_line _) v w
    (Submodule.mem_span_singleton.2 ⟨s, rfl⟩) (Submodule.mem_span_singleton.2 ⟨s, rfl⟩)
    (by simp [hv]), hw]
  simp [area]

/-- Value: with the two axes exchanged the form is `s t` at the same two vectors. -/
theorem maslovForm_plane_swap (s t : ℝ)
    (v w : maslovSpace (ℝ ∙ ((0, 1) : ℝ × ℝ)) (ℝ ∙ ((1, 0) : ℝ × ℝ)) (ℝ ∙ ((1, 1) : ℝ × ℝ)))
    (hv : (v : ℝ × ℝ) = (s, s)) (hw : (w : ℝ × ℝ) = (t, t)) :
    maslovForm area (area_line _) (area_line _) _ v w = s * t := by
  rw [maslovForm_apply (area_line _) (area_line _) v w
    (Submodule.mem_span_singleton.2 ⟨s, rfl⟩) (Submodule.mem_span_singleton.2 ⟨s, rfl⟩)
    (by simp [hv]), hw]
  simp [area]

end MaslovFormSanity

end Published3
