import Canon.CharacterVariety.Character
import Canon.Lemmas.Links3.CharacterVariety.InversionTrace
import Canon.Published3.GroupTheory.HyperellipticInvolution
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Tests for the hyperelliptic involution on the group of the surface of genus two

The images of the generators extend to an automorphism of the surface group. It fixes the separating
curve, its square is the inner automorphism of that curve, and it acts as `-1` on the abelianised
group. It preserves the trace of every representation in `SL₂(ℂ)` in which the separating curve does
not have trace two.
-/

namespace Published3.HyperellipticInvolution.Sanity

open PresentedGroup Sum

open scoped commutatorElement MatrixGroups

/-- Value: on the first handle, the image of `a₁` is `b₁ a₁⁻¹ b₁⁻¹`. -/
theorem image_inl_zero : hyperellipticImage (inl 0) =
    of (inr 0) * (of (inl 0))⁻¹ * (of (inr 0))⁻¹ := by
  simp [hyperellipticImage, mul_assoc]

/-- Value: on the first handle, the image of `b₁` is `b₁ a₁ b₁⁻¹ a₁⁻¹ b₁⁻¹`. -/
theorem image_inr_zero : hyperellipticImage (inr 0) =
    of (inr 0) * of (inl 0) * (of (inr 0))⁻¹ * (of (inl 0))⁻¹ * (of (inr 0))⁻¹ := by
  simp [hyperellipticImage, mul_assoc]

/-- Value: on the second handle, the image of `a₂` is `a₂ b₂ a₂⁻¹ b₂⁻¹ a₂⁻¹`. -/
theorem image_inl_one : hyperellipticImage (inl 1) =
    of (inl 1) * of (inr 1) * (of (inl 1))⁻¹ * (of (inr 1))⁻¹ * (of (inl 1))⁻¹ := by
  simp [hyperellipticImage, mul_assoc]

/-- Value: on the second handle, the image of `b₂` is `a₂ b₂⁻¹ a₂⁻¹`. -/
theorem image_inr_one : hyperellipticImage (inr 1) =
    of (inl 1) * (of (inr 1))⁻¹ * (of (inl 1))⁻¹ := by
  simp [hyperellipticImage, mul_assoc]

/-- The relator of the surface group of genus two. -/
theorem relator_two : SurfaceGroup.relator 2 =
    ⁅(FreeGroup.of (inl 0) : FreeGroup (Fin 2 ⊕ Fin 2)), FreeGroup.of (inr 0)⁆ *
      ⁅(FreeGroup.of (inl 1) : FreeGroup (Fin 2 ⊕ Fin 2)), FreeGroup.of (inr 1)⁆ := by
  simp [SurfaceGroup.relator, List.ofFn_succ]

/-- The relation of the surface group of genus two: the two handles have inverse boundaries. -/
theorem relation : ⁅(of (inl 1) : SurfaceGroup 2), (of (inr 1) : SurfaceGroup 2)⁆ =
    ⁅(of (inl 0) : SurfaceGroup 2), (of (inr 0) : SurfaceGroup 2)⁆⁻¹ :=
  eq_inv_of_mul_eq_one_right ((congrArg (mk {SurfaceGroup.relator 2}) relator_two).symm.trans
    (PresentedGroup.one_of_mem (rels := {SurfaceGroup.relator 2}) rfl))

/-- Property: the images of the generators of either handle have the same commutator as these
generators. -/
theorem commutator_image (i : Fin 2) :
    ⁅hyperellipticImage (inl i), hyperellipticImage (inr i)⁆ =
      ⁅(of (inl i) : SurfaceGroup 2), (of (inr i) : SurfaceGroup 2)⁆ := by
  fin_cases i
  · simp only [Fin.zero_eta, image_inl_zero, image_inr_zero, commutatorElement_def]
    group
  · simp only [Fin.mk_one, image_inl_one, image_inr_one, commutatorElement_def]
    group

/-- Property: the images of the generators extend to an endomorphism of the surface group, whose
square is the conjugation by the inverse `[b₁, a₁]` of the separating curve. -/
theorem exists_hom : ∃ φ : SurfaceGroup 2 →* SurfaceGroup 2,
    (∀ x, φ (of x) = hyperellipticImage x) ∧
      φ.comp φ = (MulAut.conj ⁅(of (inr 0) : SurfaceGroup 2), of (inl 0)⁆).toMonoidHom := by
  have h : ∀ r ∈ ({SurfaceGroup.relator 2} : Set (FreeGroup (Fin 2 ⊕ Fin 2))),
      FreeGroup.lift hyperellipticImage r = 1 := by
    rintro r rfl
    refine (congrArg (FreeGroup.lift hyperellipticImage) relator_two).trans ?_
    simp only [map_mul, map_commutatorElement, FreeGroup.lift_apply_of, commutator_image, relation,
      mul_inv_cancel]
  have h1 : ∀ x, toGroup h (of x) = hyperellipticImage x := fun x => toGroup.of h
  refine ⟨toGroup h, h1, PresentedGroup.ext fun x => ?_⟩
  have h2 := relation
  rw [commutatorElement_inv] at h2
  show toGroup h (toGroup h (of x)) = ⁅(of (inr 0) : SurfaceGroup 2), of (inl 0)⁆ * of x *
    ⁅(of (inr 0) : SurfaceGroup 2), of (inl 0)⁆⁻¹
  rw [h1]
  rcases x with i | i <;> fin_cases i
  · simp only [Fin.zero_eta, image_inl_zero, map_mul, map_inv, h1, image_inr_zero,
      commutatorElement_def]
    group
  · rw [← h2]
    simp only [Fin.mk_one, image_inl_one, map_mul, map_inv, h1, image_inr_one,
      commutatorElement_def]
    group
  · simp only [Fin.zero_eta, image_inl_zero, map_mul, map_inv, h1, image_inr_zero,
      commutatorElement_def]
    group
  · rw [← h2]
    simp only [Fin.mk_one, image_inl_one, map_mul, map_inv, h1, image_inr_one,
      commutatorElement_def]
    group

/-- Property: an endomorphism that takes these values is an automorphism. -/
theorem bijective {φ : SurfaceGroup 2 →* SurfaceGroup 2}
    (hφ : ∀ x, φ (of x) = hyperellipticImage x) : Function.Bijective φ := by
  obtain ⟨ψ, h1, h2⟩ := exists_hom
  obtain rfl : φ = ψ := PresentedGroup.ext fun x => (hφ x).trans (h1 x).symm
  have h3 : Function.Bijective (φ ∘ φ) := by
    rw [← MonoidHom.coe_comp, h2]
    exact (MulAut.conj _).bijective
  exact ⟨h3.1.of_comp, h3.2.of_comp⟩

/-- Property: the automorphism acts on the abelianised group as `-1`. -/
theorem abelianization_image (x : Fin 2 ⊕ Fin 2) :
    Abelianization.of (hyperellipticImage x) = (Abelianization.of (of x : SurfaceGroup 2))⁻¹ := by
  rw [hyperellipticImage, MulAut.conj_apply, map_mul, map_mul, map_inv, map_inv, mul_comm,
    inv_mul_cancel_left]

/-- A matrix of determinant one and its inverse add up to a scalar matrix. -/
theorem add_inv_eq (A : SL(2, ℂ)) : A.1 + A⁻¹.1 = A.1.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace_fin_two, add_comm]

/-- The intertwining relation of the first generator of a handle. -/
theorem intertwine_left (A B : SL(2, ℂ)) :
    (1 - ⁅B, A⁆.1) * A.1 = (B * A⁻¹ * B⁻¹).1 * (1 - ⁅B, A⁆.1) := by
  have h1 : ⁅B, A⁆ * A = B * A * B⁻¹ := by
    rw [commutatorElement_def]
    group
  have h2 : B * A⁻¹ * B⁻¹ * ⁅B, A⁆ = A⁻¹ := by
    rw [commutatorElement_def]
    group
  have h3 : (B * A * B⁻¹)⁻¹ = B * A⁻¹ * B⁻¹ := by group
  have h4 := add_inv_eq (B * A * B⁻¹)
  have h5 : (B * A * B⁻¹).1.trace = A.1.trace := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]
  rw [sub_mul, mul_sub, one_mul, mul_one, ← Matrix.SpecialLinearGroup.coe_mul,
    ← Matrix.SpecialLinearGroup.coe_mul, h1, h2, sub_eq_sub_iff_add_eq_add, add_inv_eq, ← h3,
    add_comm, h4, h5]

/-- The intertwining relation of the second generator of a handle. -/
theorem intertwine_right (A B : SL(2, ℂ)) :
    (1 - ⁅B, A⁆.1) * B.1 = (B * A * B⁻¹ * A⁻¹ * B⁻¹).1 * (1 - ⁅B, A⁆.1) := by
  have h1 : B * A * B⁻¹ * A⁻¹ * B⁻¹ = ⁅B, A⁆ * B⁻¹ := by rw [commutatorElement_def]
  have h2 : B = B * A * B⁻¹ * B * A⁻¹ := by group
  have h3 : ⁅B, A⁆ * B⁻¹ * ⁅B, A⁆ = B * A * B⁻¹ * B⁻¹ * A⁻¹ := by
    rw [commutatorElement_def]
    group
  have h4 : B.1 + (⁅B, A⁆ * B⁻¹ * ⁅B, A⁆).1 = (⁅B, A⁆ * B⁻¹).1 + (⁅B, A⁆ * B).1 := by
    have h5 : B.1 + (⁅B, A⁆ * B⁻¹ * ⁅B, A⁆).1 = (B * A * B⁻¹).1 * (B.1 + B⁻¹.1) * A⁻¹.1 := by
      rw [mul_add, add_mul, h3]
      nth_rewrite 1 [h2]
      simp only [Matrix.SpecialLinearGroup.coe_mul]
    have h6 : (⁅B, A⁆ * B⁻¹).1 + (⁅B, A⁆ * B).1 = ⁅B, A⁆.1 * (B.1 + B⁻¹.1) := by
      rw [mul_add, add_comm]
      simp only [Matrix.SpecialLinearGroup.coe_mul]
    rw [h5, h6, add_inv_eq, mul_smul_comm, mul_smul_comm, mul_one, mul_one, smul_mul_assoc,
      commutatorElement_def, ← Matrix.SpecialLinearGroup.coe_mul]
  rw [sub_mul, mul_sub, one_mul, mul_one, h1, ← Matrix.SpecialLinearGroup.coe_mul,
    ← Matrix.SpecialLinearGroup.coe_mul, sub_eq_sub_iff_add_eq_add, h4]

/-- Property: the automorphism does not change the character of a representation in `SL₂(ℂ)` in
which the separating curve does not have trace two. -/
theorem character_comp {φ : SurfaceGroup 2 →* SurfaceGroup 2}
    (hφ : ∀ x, φ (of x) = hyperellipticImage x) (ρ : SurfaceGroup 2 →* SL(2, ℂ))
    (hρ : (ρ ⁅(of (inr 0) : SurfaceGroup 2), of (inl 0)⁆).1.trace ≠ 2) :
    CharacterVariety.character (ρ.comp φ) = CharacterVariety.character ρ := by
  set C : SL(2, ℂ) := ρ ⁅(of (inr 0) : SurfaceGroup 2), of (inl 0)⁆ with hC
  have h2 := relation
  rw [commutatorElement_inv] at h2
  have h1 : ∀ x : Fin 2 ⊕ Fin 2, (1 - C.1) * (ρ (of x)).1 = (ρ (φ (of x))).1 * (1 - C.1) := by
    rintro (i | i) <;> fin_cases i
    · rw [hC, hφ, map_commutatorElement]
      simpa only [Fin.zero_eta, image_inl_zero, map_mul, map_inv] using intertwine_left _ _
    · rw [hC, hφ, ← h2, map_commutatorElement]
      simpa only [Fin.mk_one, image_inl_one, map_mul, map_inv] using intertwine_right _ _
    · rw [hC, hφ, map_commutatorElement]
      simpa only [Fin.zero_eta, image_inr_zero, map_mul, map_inv] using intertwine_right _ _
    · rw [hC, hφ, ← h2, map_commutatorElement]
      simpa only [Fin.mk_one, image_inr_one, map_mul, map_inv] using intertwine_left _ _
  have h3 : (1 - C.1).det ≠ 0 := by
    have h4 := C.2
    rw [Matrix.det_fin_two] at h4 ⊢
    intro h5
    refine hρ ?_
    rw [Matrix.trace_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Matrix.one_apply_ne] at h5
    linear_combination h4 - h5
  have h4 : ∀ a b : SL(2, ℂ), (1 - C.1) * a.1 = b.1 * (1 - C.1) →
      (1 - C.1) * a⁻¹.1 = b⁻¹.1 * (1 - C.1) := by
    intro a b h
    have h5 : a.1 * a⁻¹.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have h6 : b⁻¹.1 * b.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    calc (1 - C.1) * a⁻¹.1 = b⁻¹.1 * b.1 * (1 - C.1) * a⁻¹.1 := by rw [h6, one_mul]
      _ = b⁻¹.1 * (1 - C.1) * (a.1 * a⁻¹.1) := by
        rw [mul_assoc b⁻¹.1, ← h, mul_assoc, mul_assoc, mul_assoc]
      _ = _ := by rw [h5, mul_one]
  funext g
  refine (CharacterVariety.trace_eq_of_mul_eq_mul h3 ?_).symm
  show (1 - C.1) * (ρ g).1 = (ρ (φ g)).1 * (1 - C.1)
  have hg : g ∈ Subgroup.closure (Set.range (of (rels := {SurfaceGroup.relator 2}))) := by
    rw [PresentedGroup.closure_range_of]
    trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨x, rfl⟩ := hx
    exact h1 x
  | one => simp
  | mul x y _ _ hx hy =>
    rw [map_mul, map_mul, map_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, hx, mul_assoc, hy, mul_assoc]
  | inv x _ hx =>
    rw [map_inv, map_inv, map_inv]
    exact h4 _ _ hx

end Published3.HyperellipticInvolution.Sanity
