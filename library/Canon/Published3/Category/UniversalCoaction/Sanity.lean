/-
Tests for the universal coaction of a coend.
-/
import Canon.Lemmas.CoendAlgebra.CrossedCoend
import Canon.Lemmas.TensorCat.ChosenDualCoend
import Canon.Published3.Category.UniversalCoaction
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.End

/-!
# Tests for the universal coaction of a coend

* The coaction determines the components of the coend (`whiskerLeft_app`).  It is universal: every
  natural transformation `Y ⟶ Y ⊗ M` comes from exactly one morphism out of the coend
  (`existsUnique_comp`).
* It is a coaction of the coend as a coalgebra (`app_comp_comul`, `app_comp_counit`).
* For finite-dimensional vector spaces it is `v ↦ ∑ b_k ⊗ i (b_k* ⊗ v)` (`app_apply`).
* In the crossed sets of a group the coend consists of the pairs `(s, c)` of elements of the group.
  The coaction relates `c • v` to `v` and the pair of the degree of `v` and `c` (`rel_app`).
-/

namespace Published3.universalCoaction.Sanity

open CategoryTheory MonoidalCategory TensorCat

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {F : C}
  {i : ∀ Y : C, (Yᘁ : C) ⊗ Y ⟶ F} (h : IsRightDualCoend F i)

/-- Property. The coaction determines the components of the coend. -/
theorem whiskerLeft_app (Y : C) :
    Yᘁ ◁ (universalCoaction h).app Y ≫ (α_ Yᘁ Y F).inv ≫ ε_ Y Yᘁ ▷ F ≫ (λ_ F).hom = i Y :=
  (tensorLeftHomEquiv Y Y Yᘁ F).symm_apply_apply (i Y)

/-- Property. Every natural transformation `Y ⟶ Y ⊗ M` is the universal coaction followed by exactly
one morphism from the coend to `M`. -/
theorem existsUnique_comp (M : C) (γ : 𝟭 C ⟶ tensorRight M) :
    ∃! g : F ⟶ M, ∀ Y : C, (universalCoaction h).app Y ≫ Y ◁ g = γ.app Y := by
  have key : ∀ (Y : C) (g : F ⟶ M), (universalCoaction h).app Y ≫ Y ◁ g = γ.app Y ↔
      i Y ≫ g = (tensorLeftHomEquiv Y Y Yᘁ M).symm (γ.app Y) := by
    intro Y g
    rw [Equiv.eq_symm_apply, tensorLeftHomEquiv_naturality]
    rfl
  simp only [key]
  refine h.universal _ fun V W f => ?_
  have hγ : γ.app V ≫ f ▷ M = f ≫ γ.app W := (γ.naturality f).symm
  change fᘁ ▷ V ≫ Vᘁ ◁ γ.app V ≫ (α_ _ _ _).inv ≫ ε_ V Vᘁ ▷ M ≫ (λ_ M).hom =
    Wᘁ ◁ f ≫ Wᘁ ◁ γ.app W ≫ (α_ _ _ _).inv ≫ ε_ W Wᘁ ▷ M ≫ (λ_ M).hom
  calc
    _ = Wᘁ ◁ γ.app V ≫ (α_ _ _ _).inv ≫ (fᘁ ▷ V ≫ ε_ V Vᘁ) ▷ M ≫ (λ_ M).hom := by
      rw [← whisker_exchange_assoc]; simp
    _ = Wᘁ ◁ (γ.app V ≫ f ▷ M) ≫ (α_ _ _ _).inv ≫ ε_ W Wᘁ ▷ M ≫ (λ_ M).hom := by
      rw [rightAdjointMate_comp_evaluation]; simp
    _ = _ := by rw [hγ]; simp

/-- Property. For the coproduct of the coend, which inserts a coevaluation into each component, the
universal coaction is coassociative. -/
theorem app_comp_comul {Δ : F ⟶ F ⊗ F} (hΔ : ∀ Y : C, i Y ≫ Δ =
      Yᘁ ◁ ((λ_ Y).inv ≫ η_ Y Yᘁ ▷ Y ≫ (α_ Y Yᘁ Y).hom) ≫ (α_ Yᘁ Y (Yᘁ ⊗ Y)).inv ≫
        (i Y ⊗ₘ i Y)) (Y : C) :
    (universalCoaction h).app Y ≫ Y ◁ Δ =
      (universalCoaction h).app Y ≫ (universalCoaction h).app Y ▷ F ≫ (α_ Y F F).hom := by
  change ((λ_ Y).inv ≫ η_ Y Yᘁ ▷ Y ≫ (α_ Y Yᘁ Y).hom ≫ Y ◁ i Y) ≫ Y ◁ Δ =
    ((λ_ Y).inv ≫ η_ Y Yᘁ ▷ Y ≫ (α_ Y Yᘁ Y).hom ≫ Y ◁ i Y) ≫
      ((λ_ Y).inv ≫ η_ Y Yᘁ ▷ Y ≫ (α_ Y Yᘁ Y).hom ≫ Y ◁ i Y) ▷ F ≫ (α_ Y F F).hom
  calc
    _ = 𝟙 _ ⊗≫ η_ Y Yᘁ ▷ Y ⊗≫ Y ◁ (i Y ≫ Δ) := by monoidal
    _ = 𝟙 _ ⊗≫ (η_ Y Yᘁ ▷ 𝟙_ C ≫ (Y ⊗ Yᘁ) ◁ η_ Y Yᘁ) ▷ Y ⊗≫
          Y ◁ ((Yᘁ ⊗ Y) ◁ i Y ≫ i Y ▷ F) ⊗≫ 𝟙 _ := by
      rw [hΔ, MonoidalCategory.tensorHom_def']; monoidal
    _ = 𝟙 _ ⊗≫ η_ Y Yᘁ ▷ Y ⊗≫ (η_ Y Yᘁ ▷ (Y ⊗ (Yᘁ ⊗ Y)) ≫ (Y ⊗ Yᘁ) ◁ (Y ◁ i Y)) ⊗≫
          Y ◁ i Y ▷ F ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [← whisker_exchange]; monoidal

/-- Property. For the counit of the coend, which evaluates each component, the universal coaction is
counital. -/
theorem app_comp_counit {ε : F ⟶ 𝟙_ C} (hε : ∀ Y : C, i Y ≫ ε = ε_ Y Yᘁ) (Y : C) :
    (universalCoaction h).app Y ≫ Y ◁ ε = (ρ_ Y).inv := by
  change ((λ_ Y).inv ≫ η_ Y Yᘁ ▷ Y ≫ (α_ Y Yᘁ Y).hom ≫ Y ◁ i Y) ≫ Y ◁ ε = _
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hε]
  rw [ExactPairing.evaluation_coevaluation, Iso.inv_hom_id_assoc]

end General

section VectorSpaces

open FGModuleCat TensorProduct Module

/-- Value. The coaction on a vector space with the basis `b`. -/
theorem app_apply (K : Type u) [Field K] {L : FGModuleCat K} {i : ∀ V : FGModuleCat K, Vᘁ ⊗ V ⟶ L}
    (h : IsRightDualCoend L i) (V : FGModuleCat K) (v : V) :
    ((universalCoaction h).app V).hom.hom v = ∑ k, Basis.ofVectorSpace K V k ⊗ₜ[K]
      (i V).hom.hom ((Basis.ofVectorSpace K V).coord k ⊗ₜ[K] v) := by
  let i' : Dual K V ⊗[K] V →ₗ[K] L := (i V).hom.hom
  change i'.lTensor V (TensorProduct.assoc K V (Dual K V) V (coevaluation K V 1 ⊗ₜ[K] v)) = _
  rw [coevaluation_apply_one, sum_tmul, map_sum, map_sum]
  rfl

end VectorSpaces

section CrossedSets

open CrossedRel

variable {G : Type} [Group G]

/-- The pairs of elements of a group form the coend of its crossed sets. -/
theorem isRightDualCoend_coend : IsRightDualCoend (coend G) fun V => coendι V :=
  isRightDualCoend_of_universal (fun V W _ _ f => coendι_dinatural V W f) fun _ g hg =>
    ⟨coendDesc g hg, fun V _ => coendι_coendDesc g hg V, fun h' hh => coendDesc_unique g hg h' hh⟩

/-- Example. In crossed sets the coaction relates `c • v` to `v` and the pair `(s, c)`, where `s` is
the degree of `v`. -/
theorem rel_app (h : IsRightDualCoend (coend G) fun V => coendι V) (V : CrossedRel G) (w : V.α)
    (p : V.α × CoendPt G) :
    Hom.rel ((universalCoaction h).app V) w p ↔ p.2.base = V.deg p.1 ∧ w = p.2.move • p.1 := by
  change Hom.rel ((λ_ V).inv ≫ η_ V Vᘁ ▷ V ≫ (α_ V Vᘁ V).hom ≫ V ◁ coendι V) w p ↔ _
  simp only [rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_associator_hom, rel_leftUnitor_inv,
    rel_coevaluation, exists_tensor, exists_eq_left']
  constructor
  · rintro ⟨_, _, _, ⟨rfl, rfl⟩, rfl, v, hv, h⟩
    obtain rfl : p.1 = v := hv
    exact h
  · exact fun h => ⟨_, _, _, ⟨rfl, rfl⟩, rfl, _, rfl, h⟩

end CrossedSets

end Published3.universalCoaction.Sanity
