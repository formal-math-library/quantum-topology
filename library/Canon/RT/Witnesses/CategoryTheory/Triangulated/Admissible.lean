import Canon.CategoryTheory.Triangulated.Admissible
import Canon.CategoryTheory.Triangulated.Admissible.Sanity
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Category.ModuleCat.Abelian

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Pretriangulated
  _root_.CategoryTheory.Triangulated _root_.ZeroObject

namespace RT.Witnesses.CategoryTheory.Triangulated.Admissible

section General

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

/-- BBD 1.3.6: the heart of a t-structure is an admissible abelian subcategory. -/
theorem heart_isAdmissibleAbelian (t : TStructure C) : t.heart.IsAdmissibleAbelian where
  negShiftedHomVanishing := ObjectProperty.heart_negShiftedHomVanishing t
  containsZero := ⟨⟨0, isZero_zero C, (t.mem_heart_iff 0).2 ⟨inferInstance, inferInstance⟩⟩⟩
  biprod_mem := by
    intro X Y hX hY
    rw [t.mem_heart_iff] at hX hY
    obtain ⟨hX₁, hX₂⟩ := hX
    obtain ⟨hY₁, hY₂⟩ := hY
    have hT := binaryBiproductTriangle_distinguished X Y
    exact ⟨X ⊞ Y, (t.mem_heart_iff _).2 ⟨t.isLE₂ _ hT 0 hX₁ hY₁, t.isGE₂ _ hT 0 hX₂ hY₂⟩,
      ⟨Iso.refl _⟩⟩
  isAdmissibleMorphism := by
    intro X Y f hX hY
    rw [t.mem_heart_iff] at hX hY
    obtain ⟨hX₁, hX₂⟩ := hX
    obtain ⟨hY₁, hY₂⟩ := hY
    obtain ⟨S, g, h, hT⟩ := distinguished_cocone_triangle f
    have hTr := rot_of_distTriang _ hT
    have hXs₀ : t.IsLE (X⟦(1 : ℤ)⟧) (-1) := t.isLE_shift X 0 1 (-1)
    have hXs₁ : t.IsLE (X⟦(1 : ℤ)⟧) 0 := t.isLE_of_le _ (-1) 0
    have hXs₂ : t.IsGE (X⟦(1 : ℤ)⟧) (-1) := t.isGE_shift X 0 1 (-1)
    have hY₃ : t.IsGE Y (-1) := t.isGE_of_ge Y (-1) 0
    have hS₁ : t.IsLE S 0 := t.isLE₂ _ hTr 0 hY₁ hXs₁
    have hS₂ : t.IsGE S (-1) := t.isGE₂ _ hTr (-1) hY₃ hXs₂
    obtain ⟨U, K, hU', hK', α, β, γ, hUK⟩ := t.exists_triangle S (-1) 0 (by omega)
    have hU : t.IsLE U (-1) := (t.le_iff_isLE _ _).1 hU'
    have hK : t.IsGE K 0 := (t.ge_iff_isGE _ _).1 hK'
    have hUr := inv_rot_of_distTriang _ hUK
    have hKs : t.IsGE (K⟦(-1 : ℤ)⟧) 1 := t.isGE_shift K 0 (-1) 1
    have hKs' : t.IsGE (K⟦(-1 : ℤ)⟧) (-1) := t.isGE_of_ge _ (-1) 1
    have hU₂ : t.IsGE U (-1) := t.isGE₂ _ hUr (-1) hKs' hS₂
    have hUs : t.IsLE (U⟦(1 : ℤ)⟧) (-2) := t.isLE_shift U (-1) 1 (-2)
    have hUs' : t.IsLE (U⟦(1 : ℤ)⟧) 0 := t.isLE_of_le _ (-2) 0
    have hK₁ : t.IsLE K 0 := t.isLE₂ _ (rot_of_distTriang _ hUK) 0 hS₁ hUs'
    let N : C := U⟦(-1 : ℤ)⟧
    have hN₁ : t.IsLE N 0 := t.isLE_shift U (-1) (-1) 0
    have hN₂ : t.IsGE N 0 := t.isGE_shift U (-1) (-1) 0
    let e : N⟦(1 : ℤ)⟧ ≅ U := (shiftFunctorCompIsoId C (-1 : ℤ) 1 (by omega)).app U
    refine ⟨(t.mem_heart_iff _).2 ⟨hX₁, hX₂⟩, (t.mem_heart_iff _).2 ⟨hY₁, hY₂⟩, S,
      ⟨g, h, hT⟩, N, K, e.hom ≫ α, β, γ ≫ e.inv⟦(1 : ℤ)⟧', ?_,
      (t.mem_heart_iff _).2 ⟨hN₁, hN₂⟩, (t.mem_heart_iff _).2 ⟨hK₁, hK⟩⟩
    refine isomorphic_distinguished _ hUK _
      (Triangle.isoMk _ _ e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
    · change (e.hom ≫ α) ≫ 𝟙 S = e.hom ≫ α
      simp
    · change β ≫ 𝟙 K = 𝟙 S ≫ β
      simp
    · change (γ ≫ e.inv⟦(1 : ℤ)⟧') ≫ e.hom⟦(1 : ℤ)⟧' = 𝟙 K ≫ γ
      simp only [Category.assoc, ← _root_.CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
        _root_.CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]

end General

attribute [local instance] HasDerivedCategory.standard

/-- The image of `ℤ-Mod` in its derived category `D(ℤ-Mod)` (the heart of the canonical
t-structure, BBD 1.2.1 and 1.3.2) is an admissible abelian subcategory.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 1.2.1, 1.3.2, 1.3.6. -/
theorem heart_derivedCategory_int_isAdmissibleAbelian :
    (DerivedCategory.TStructure.t (C := ModuleCat.{0} ℤ)).heart.IsAdmissibleAbelian :=
  heart_isAdmissibleAbelian _

/-- Non-degeneracy of the model: `ℤ` placed in degree `0` lies in the heart of the canonical
t-structure on `D(ℤ-Mod)` and is not a zero object. -/
theorem heart_derivedCategory_int_single_zero :
    (DerivedCategory.TStructure.t (C := ModuleCat.{0} ℤ)).heart
        ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)) ∧
      ¬ IsZero ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)) := by
  refine ⟨(DerivedCategory.TStructure.t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩, ?_⟩
  intro h
  have h' : IsZero (ModuleCat.of ℤ ℤ) := by
    rw [IsZero.iff_id_eq_zero]
    apply (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).map_injective
    rw [_root_.CategoryTheory.Functor.map_id, _root_.CategoryTheory.Functor.map_zero]
    exact h.eq_of_src _ _
  have : (1 : ℤ) = 0 := by
    simpa using congrArg (fun φ => (φ : ModuleCat.of ℤ ℤ ⟶ _).hom (1 : ℤ))
      (h'.eq_of_src (𝟙 _) 0)
  exact one_ne_zero this

end RT.Witnesses.CategoryTheory.Triangulated.Admissible
