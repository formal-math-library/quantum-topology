/-
Tests for the section of the action of a separable algebra on a local module.
-/
import Canon.Lemmas.Links3.TensorCat.SquareAlgebra
import Canon.Published3.TensorCat.LocalModuleSection
import Canon.TensorCat.SeparableAlgebra

/-!
# Tests for `Published3.localModSection`

* Over a separable algebra the action on every local module has a section that is a morphism of
  modules.
* On the first factor of `k × k` neither `c ↦ c ⊗ (1, 1)` nor `0` is such a section.
* For an algebra of modules over a commutative ring it takes `m` to the sum of the `m p_j ⊗ q_j`,
  where the sum of the `p_j ⊗ q_j` is the image of the unit.
* On the first factor of the algebra `k × k` it is `c ↦ c ⊗ (1, 0)`, and not `c ↦ c ⊗ (1, 1)`.
-/

namespace Published3.LocalModuleSectionSanity

open CategoryTheory MonoidalCategory MonObj TensorCat TensorProduct

universe v u

/-- Over a separable algebra the action on every local module has a section that is a morphism to
the free module. -/
theorem exists_section {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    {A : C} [MonObj A] (hA : IsSeparableAlgebra A) (M : LocalMod A) : ∃ f : M.X ⟶ M.X ⊗ A,
      M.act ≫ f = f ▷ A ≫ (α_ M.X A A).hom ≫ M.X ◁ μ[A] ∧ f ≫ M.act = 𝟙 M.X := by
  obtain ⟨s, hs, hl, hr⟩ := hA
  exact ⟨_, (localModSection s hs hl hr M).2⟩

/-- If the unit is sent to the sum of the `p_j ⊗ q_j`, then the section takes `m` to the sum of the
`m p_j ⊗ q_j`. -/
theorem localModSection_apply {R : Type u} [CommRing R] {A : ModuleCat.{u} R} [MonObj A]
    (s : A ⟶ A ⊗ A) (hs : s ≫ μ[A] = 𝟙 A) (hl : A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A = μ[A] ≫ s)
    (hr : s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = μ[A] ≫ s) (M : LocalMod A) {ι : Type*} (J : Finset ι)
    (p q : ι → A) (hpq : s.hom (η[A].hom (1 : R)) = ∑ j ∈ J, p j ⊗ₜ[R] q j) (m : M.X) :
    (localModSection s hs hl hr M).1.hom m = ∑ j ∈ J, M.act.hom (m ⊗ₜ[R] p j) ⊗ₜ[R] q j := by
  change (M.act ▷ A).hom ((α_ M.X A A).inv.hom (m ⊗ₜ[R] s.hom (η[A].hom (1 : R)))) = _
  rw [hpq, TensorProduct.tmul_sum, map_sum, map_sum]
  rfl

attribute [local instance] moduleMonObj

open SquareAlgebra in
/-- Value on an example. The first factor of `k × k` is embedded in the free module on `k` by
`c ↦ c ⊗ (1, 0)`. -/
theorem localModSection_firstFactor (k : Type) [Field k] (c : k) :
    (localModSection (diagonal k) (diagonal_mul k) (diagonal_mul_left k) (diagonal_mul_right k)
      (firstFactor k)).1.hom c = c ⊗ₜ[k] ((1, 0) : k × k) := by
  refine (localModSection_apply (diagonal k) _ _ _ (firstFactor k) Finset.univ
    ![((1, 0) : k × k), (0, 1)] ![((1, 0) : k × k), (0, 1)] ?_ c).trans ?_
  · have h : (η[square k]).hom (1 : k) = ((1, 1) : k × k) := map_one (algebraMap k (k × k))
    rw [h, diagonal_apply, Fin.sum_univ_two]
    simp
  · rw [Fin.sum_univ_two]
    change (c * 1) ⊗ₜ[k] ((1, 0) : k × k) + (c * 0) ⊗ₜ[k] ((0, 1) : k × k) = _
    rw [_root_.mul_one, mul_zero, TensorProduct.zero_tmul, add_zero]

open SquareAlgebra in
/-- The section `c ↦ c ⊗ (1, 1)` of the action on the first factor is no morphism of modules. -/
theorem not_isModuleSection_one (k : Type) [Field k] : ¬ IsModuleSection (firstFactor k)
    (ModuleCat.ofHom ((TensorProduct.mk k k (k × k)).flip (1, 1))) := by
  rintro ⟨h, -⟩
  have h₁ : ((1 : k) * 0) ⊗ₜ[k] ((1, 1) : k × k) = (1 : k) ⊗ₜ[k] ((1, 1) * (0, 1) : k × k) :=
    congrArg (fun f => f.hom ((1 : k) ⊗ₜ[k] ((0, 1) : k × k))) h
  have h₂ := congrArg (fun t => (TensorProduct.lid k (k × k) t).2) h₁
  simp at h₂

open SquareAlgebra in
/-- The morphism `0` of modules is no section of the action on the first factor. -/
theorem not_isModuleSection_zero (k : Type) [Field k] : ¬ IsModuleSection (firstFactor k) 0 := by
  rintro ⟨-, h⟩
  have h₁ : (0 : k) = 1 := congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k k => f.hom (1 : k))
    (Limits.zero_comp.symm.trans h)
  exact zero_ne_one h₁

end Published3.LocalModuleSectionSanity
