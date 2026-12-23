import Canon.Lemmas.StringNet.BulkFusion.BraidingUnique
import Canon.Lemmas.StringNet.BulkFusion.ToricExchange
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.StringNet.BulkFusion
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the bulk excitations on the trivial domain wall

* On the vacuum of the trivial wall a string pulled around the excitation from either side is
  tensoring with it on that side.
* Example: the centre of a multifusion category, in particular that of the toric code, is
  the category of bulk excitations with fusion and braiding.
* The exchange fixes the braiding, and its inverse exchanges back; for the toric code the inverse
  braiding in the other order is rejected.
* Non-example: a category with zero unit object does not describe the bulk of a nonzero category.
-/

namespace StringNet.BulkFusionSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite TensorCat
open TensorCat.BoundaryExcitation

universe w v u v' u'

attribute [local instance] twoSidedLeftAction

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

section Vacuum

variable [IsLocallyFinite k C]

/-- A string from the left passes the vacuum by tensoring on the left. -/
theorem stripLeft_vacuum (x : C) {a b : C} (e : a ⟶ b) :
    stripLeft (vacuum k (C × Cᴹᵒᵖ) C) x a b e = (x ◁ e : x ⊗ a ⟶ x ⊗ b) := by
  change ((ρ_ (x ⊗ a)).inv ≫ (x ◁ e) ▷ 𝟙_ C) ≫ (ρ_ (x ⊗ b)).hom = _
  simp

/-- A string from the right passes the vacuum by tensoring on the right. -/
theorem stripRight_vacuum (y : C) {a b : C} (e : a ⟶ b) :
    stripRight (vacuum k (C × Cᴹᵒᵖ) C) y a b e = (e ▷ y : a ⊗ y ⟶ b ⊗ y) := by
  change ((λ_ a).inv ▷ y ≫ (𝟙_ C ◁ e) ▷ y) ≫ (λ_ b).hom ▷ y = _
  rw [← comp_whiskerRight, ← comp_whiskerRight]
  simp

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [IsMultifusion k C]

/-- Non-example: a braided category with zero unit object does not describe the bulk excitations
of a category whose unit object is not zero. -/
theorem isEmpty_of_isZero_unit (h : IsZero (𝟙_ D)) (hC : 𝟙 (𝟙_ C) ≠ 0) :
    IsEmpty (BulkFusionEquivalence (k := k) (C := C) D) :=
  ⟨fun Φ => hC (by
    let F := Φ.fusionEquivalence
    have h0 : ∀ y : (F.equiv.functor.obj (𝟙_ D)).obj (𝟙_ C) (𝟙_ C), y = 0 := fun y => by
      have := F.map_add_smul (𝟙 (𝟙_ D)) (𝟙 (𝟙_ D)) 1 _ _ y
      rw [h.eq_of_src ((1 : k) • 𝟙 (𝟙_ D) + 𝟙 (𝟙_ D)) (𝟙 _), F.equiv.functor.map_id,
        one_smul] at this
      exact add_left_cancel (this.symm.trans (add_zero y).symm)
    have h1 : ∀ y : (vacuum k (C × Cᴹᵒᵖ) C).obj (𝟙_ C) (𝟙_ C),
        F.unitIso.hom.app _ _ (F.unitIso.inv.app _ _ y) = y := fun y =>
      congrArg (fun t => Hom.app t _ _ y) F.unitIso.inv_hom_id
    exact (h1 (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C)).symm.trans
      ((congrArg (F.unitIso.hom.app _ _) (h0 _)).trans (map_zero _)))⟩

omit [IsLocallyFinite k C] in
/-- The inverse braiding exchanges two excitations back. -/
theorem map_braiding_inv (Φ : BulkFusionEquivalence (k := k) (C := C) D) (F G : D) {p u q v : C}
    (e : (Φ.fusionEquivalence.equiv.functor.obj F).obj p u)
    (e' : (Φ.fusionEquivalence.equiv.functor.obj G).obj q v) :
    (Φ.fusionEquivalence.equiv.functor.map (β_ F G).inv).app (p ⊗ q) (u ⊗ v)
        ((Φ.fusionEquivalence.fusion G F).pairing (p ⊗ q) (u ⊗ q) (u ⊗ v)
          (stripLeft (Φ.fusionEquivalence.equiv.functor.obj G) u q v e')
          (stripRight (Φ.fusionEquivalence.equiv.functor.obj F) q p u e)) =
      (Φ.fusionEquivalence.fusion F G).pairing (p ⊗ q) (p ⊗ v) (u ⊗ v)
        (stripRight (Φ.fusionEquivalence.equiv.functor.obj F) v p u e)
        (stripLeft (Φ.fusionEquivalence.equiv.functor.obj G) p q v e') := by
  rw [← Φ.map_braiding F G e e']
  have h : Φ.fusionEquivalence.equiv.functor.map (β_ F G).hom ≫
      Φ.fusionEquivalence.equiv.functor.map (β_ F G).inv = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  exact congrArg (fun f => Hom.app f (p ⊗ q) (u ⊗ v) _) h

end Vacuum

section Centre

variable [IsAlgClosed k] [IsMultifusion k C]

/-- Example: the Drinfeld centre is the category of bulk excitations with fusion and braiding. -/
theorem nonempty_center :
    Nonempty (BulkFusionEquivalence (k := k) (C := C) (DrinfeldCenter C)) :=
  BulkFusion.nonempty_bulkFusionEquivalence k C

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]

/-- The exchange of two excitations fixes the braiding. -/
theorem eq_braiding_of_exchange (Φ : BulkFusionEquivalence (k := k) (C := C) D) {F G : D}
    (t : F ⊗ G ⟶ G ⊗ F)
    (h : ∀ (p u q v : C) (e : (Φ.fusionEquivalence.equiv.functor.obj F).obj p u)
      (e' : (Φ.fusionEquivalence.equiv.functor.obj G).obj q v),
      (Φ.fusionEquivalence.equiv.functor.map t).app (p ⊗ q) (u ⊗ v)
          ((Φ.fusionEquivalence.fusion F G).pairing (p ⊗ q) (p ⊗ v) (u ⊗ v)
            (stripRight (Φ.fusionEquivalence.equiv.functor.obj F) v p u e)
            (stripLeft (Φ.fusionEquivalence.equiv.functor.obj G) p q v e')) =
        (Φ.fusionEquivalence.fusion G F).pairing (p ⊗ q) (u ⊗ q) (u ⊗ v)
          (stripLeft (Φ.fusionEquivalence.equiv.functor.obj G) u q v e')
          (stripRight (Φ.fusionEquivalence.equiv.functor.obj F) q p u e)) :
    t = (β_ F G).hom :=
  BulkFusion.eq_braiding Φ t h

end Centre

section ToricCode

/-- Example: the bulk of the toric code, with fusion and braiding, is the centre of the vector
spaces graded by the group of order two. -/
theorem nonempty_toric :
    Nonempty (BulkFusionEquivalence (k := ℂ)
      (C := VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
      BulkFusion.ToricCentre) :=
  BulkFusion.nonempty_bulkFusionEquivalence ℂ _

/-- Non-example: for two anyons of the toric code the inverse braiding does not exchange the
excitations. -/
theorem exists_toric_not_exchange_inv :
    ∃ F G : BulkFusion.ToricCentre,
      ¬ ∀ (p u q v : VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))
        (e : (BulkFusion.centerExcitation F ℂ).obj p u) (e' : (BulkFusion.centerExcitation G ℂ).obj q v),
        ((BulkFusion.centerExcitationFunctor _ ℂ).map (β_ G F).inv).app (p ⊗ q) (u ⊗ v)
            ((BulkFusion.centerFusion ℂ F G).pairing (p ⊗ q) (p ⊗ v) (u ⊗ v)
              (stripRight (BulkFusion.centerExcitation F ℂ) v p u e)
              (stripLeft (BulkFusion.centerExcitation G ℂ) p q v e')) =
          (BulkFusion.centerFusion ℂ G F).pairing (p ⊗ q) (u ⊗ q) (u ⊗ v)
            (stripLeft (BulkFusion.centerExcitation G ℂ) u q v e')
            (stripRight (BulkFusion.centerExcitation F ℂ) q p u e) := 
  BulkFusion.exists_toric_not_exchange_inv

end ToricCode

end StringNet.BulkFusionSanity
