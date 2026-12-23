/-
Tests for right module categories as bimodule categories.
-/
import Canon.Lemmas.Links.TensorCategory.VectModule
import Canon.Published.TensorCategory.VectAction.Sanity
import Canon.Published.TensorCategory.VectBimodule
import Canon.TensorCat.Bimodule.Sanity
import Mathlib

/-!
# Tests for right module categories as bimodule categories

* There is only one bimodule category with the two actions of `vectBimodule`.
* Every linear category is a bimodule category from `Vect` to `Vect`, by the canonical left action and
  the canonical right action, in exactly one way.
* In the category of rational vector spaces, a plane sends a line to a plane.
-/

namespace Published.TensorCategory

namespace VectBimoduleSanity

open CategoryTheory Limits MonoidalCategory MonoidalRightAction Module TensorCat

universe w

variable {k : Type w} [Field k]

theorem copowerι_eq {C : Type*} [Category* C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]
    (V : FGModuleCat.{w} k) (X : C) (v : V) :
    copowerι V X v = (copowerUnit X).inv ≫ copowerMap (vectorHom V v) (𝟙 X) := by
  refine .trans ?_ (copowerι_map (vectorHom V v) (𝟙 X) (1 : k)).symm
  rw [Category.id_comp, vectorHom_apply_one]

section Unique

variable {D M : Type (w + 1)} [Category.{w} D] [MonoidalCategory D] [Category.{w} M]
  [Preadditive M] [Linear k M] [HasFiniteBiproducts M] [R : MonoidalRightAction D M]
  [∀ d : D, (actionRight M d).Additive] [∀ d : D, (actionRight M d).Linear k]

/-- The two actions of the bimodule category are the canonical one and the given one. -/
theorem vectBimodule_actions :
    (vectBimodule k D M).leftAction = vectLeftAction k M ∧ (vectBimodule k D M).rightAction = R :=
  ⟨rfl, rfl⟩

/-- There is only one bimodule category with these two actions. -/
theorem eq_vectBimodule (B : BimoduleStructure (FGModuleCat.{w} k) D M)
    (hl : B.leftAction = vectLeftAction k M) (hr : B.rightAction = R) : B = vectBimodule k D M := by
  obtain @⟨L, R', m, hm, h₁, h₂⟩ := B
  obtain rfl : L = vectLeftAction k M := hl
  obtain rfl : R' = R := hr
  suffices m = copowerMiddle by subst this; rfl
  funext V X d
  let := vectLeftAction k M
  have h : (m (𝟙_ _) X d).hom ≫ (copowerUnit (X ⊙ᵣ d)).hom = (copowerUnit X).hom ⊵ᵣ d :=
    triangle_left_of_pentagon_left m hm h₁ X d
  have h' : (copowerUnit X).inv ⊵ᵣ d ≫ (m (𝟙_ _) X d).hom = (copowerUnit (X ⊙ᵣ d)).inv := by
    rw [← cancel_mono (copowerUnit (X ⊙ᵣ d)).hom, Category.assoc, h, inv_hom_actionHomLeft,
      Iso.inv_hom_id]
  have hn (V : FGModuleCat.{w} k) (v : V) : copowerMap (vectorHom V v) (𝟙 X) ⊵ᵣ d ≫ (m V X d).hom =
      (m (𝟙_ _) X d).hom ≫ copowerMap (vectorHom V v) (𝟙 (X ⊙ᵣ d)) := by
    have := hm (vectorHom V v) (𝟙 X) (𝟙 d)
    rw [actionHom_id, actionHom_id, id_actionHomLeft] at this
    exact this
  refine Iso.ext (map_copower_hom_ext (actionRight M d) fun v => ?_)
  change copowerι V X v ⊵ᵣ d ≫ _ = copowerι V X v ⊵ᵣ d ≫ _
  rw [copowerι_middle_hom, copowerι_eq, copowerι_eq, comp_actionHomLeft, Category.assoc, hn,
    reassoc_of% h']

end Unique

/-- Every linear category is a bimodule category over finite-dimensional vector spaces on both sides,
by the two canonical actions, in exactly one way. -/
theorem existsUnique_bimoduleStructure (C : Type (w + 1)) [Category.{w} C] [Preadditive C]
    [Linear k C] [HasFiniteBiproducts C] :
    ∃! B : BimoduleStructure (FGModuleCat.{w} k) (FGModuleCat.{w} k) C,
      B.leftAction = vectLeftAction k C ∧ B.rightAction = vectRightAction k C := by
  let := vectRightAction k C
  have (V : FGModuleCat.{w} k) : (actionRight C V).Additive := ⟨copowerMap_add_right _ _ _⟩
  have (V : FGModuleCat.{w} k) : (actionRight C V).Linear k :=
    ⟨fun f c => copowerMap_smul_right c _ f⟩
  exact ⟨vectBimodule k (FGModuleCat.{w} k) C, ⟨rfl, rfl⟩, fun B h => eq_vectBimodule B h.1 h.2⟩

section Rational

theorem additive_actionRight (V : FGModuleCat.{0} ℚ) :
    (actionRight (FGModuleCat.{0} ℚ) V).Additive :=
  ⟨MonoidalPreadditive.add_whiskerRight _ _⟩

theorem linear_actionRight (V : FGModuleCat.{0} ℚ) :
    (actionRight (FGModuleCat.{0} ℚ) V).Linear ℚ :=
  ⟨fun f c => MonoidalLinear.smul_whiskerRight c f V⟩

attribute [local instance] Abelian.hasFiniteBiproducts additive_actionRight linear_actionRight

/-- The category of rational vector spaces is a right module category over itself. In its bimodule
category, a plane sends a line to a plane. -/
theorem finrank_leftAction :
    finrank ℚ ((vectBimodule ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).leftAction.actionObj
      (FGModuleCat.of ℚ (Fin 2 → ℚ)) (FGModuleCat.of ℚ ℚ)) = 2 :=
  VectActionSanity.finrank_left

end Rational

end VectBimoduleSanity

end Published.TensorCategory
