import Canon.PrTensor.Presentation.Proofs.Model.BimoduleCode

/-!
# Bimodule functors that commute with crossings

A crossing of an object `x` acting on the left and an object `y` acting on the right of a bimodule
category is a family of morphisms `x ⊙ₗ m ⟶ m ⊙ᵣ y`; the value of a centered structure at one
acting object is one. A bimodule functor may carry one crossing to another. This passes to
composites, and is detected after sandwiching between two bimodule functors that carry crossings
and are equivalences.

## Main definitions

* `BraidedDualizability.BrTensModel.CarriesCrossing`: a bimodule functor carries one crossing to
  another.

## Main results

* `BraidedDualizability.BrTensModel.CarriesCrossing.comp`: composites.
* `BraidedDualizability.BrTensModel.carriesCrossing_conjugate_iff`: sandwiching.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear
open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

variable {k : Type u} [CommRing k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M' : Type u₃} [Category.{v₃} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction C M'] [MonoidalRightAction D M'] [BimoduleCategory k C D M']
  {M : Type u₄} [Category.{v₄} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u₅} [Category.{v₅} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory k C D N]
  {N' : Type u₆} [Category.{v₆} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction C N'] [MonoidalRightAction D N'] [BimoduleCategory k C D N']

/-- The bimodule functor carries the crossing `e` to the crossing `e'`, through its two
comparisons. -/
def CarriesCrossing (F : BimoduleFunctor k C D M N) {x : C} {y : D}
    (e : ∀ m : M, x ⊙ₗ m ⟶ m ⊙ᵣ y) (e' : ∀ n : N, x ⊙ₗ n ⟶ n ⊙ᵣ y) : Prop :=
  ∀ m, μₗ F.toFunctor x m ≫ F.toFunctor.map (e m) =
    e' (F.toFunctor.obj m) ≫ μᵣ F.toFunctor m y

variable {x : C} {y : D}

/-- Composites carry crossings. -/
theorem CarriesCrossing.comp {F : BimoduleFunctor k C D M' M} {G : BimoduleFunctor k C D M N}
    {e₀ : ∀ m : M', x ⊙ₗ m ⟶ m ⊙ᵣ y} {e : ∀ m : M, x ⊙ₗ m ⟶ m ⊙ᵣ y}
    {e' : ∀ n : N, x ⊙ₗ n ⟶ n ⊙ᵣ y} (hF : CarriesCrossing F e₀ e) (hG : CarriesCrossing G e e') :
    CarriesCrossing (F.comp G) e₀ e' := by
  intro m
  change (μₗ G.toFunctor x (F.toFunctor.obj m) ≫ G.toFunctor.map (μₗ F.toFunctor x m)) ≫
      G.toFunctor.map (F.toFunctor.map (e₀ m)) =
    e' (G.toFunctor.obj (F.toFunctor.obj m)) ≫
      μᵣ G.toFunctor (F.toFunctor.obj m) y ≫ G.toFunctor.map (μᵣ F.toFunctor m y)
  rw [Category.assoc, ← Functor.map_comp, hF m, Functor.map_comp, ← Category.assoc, hG,
    Category.assoc]

/-- A crossing carried by the first of two isomorphic functors is carried by the second, when the
crossing of the target is natural. -/
theorem CarriesCrossing.of_iso {F G : BimoduleFunctor k C D M N} (i : F ≅ G)
    {e : ∀ m : M, x ⊙ₗ m ⟶ m ⊙ᵣ y} {e' : ∀ n : N, x ⊙ₗ n ⟶ n ⊙ᵣ y}
    (he' : ∀ {n n' : N} (g : n ⟶ n'), x ⊴ₗ g ≫ e' n' = e' n ≫ g ⊵ᵣ y)
    (h : CarriesCrossing F e e') : CarriesCrossing G e e' := by
  intro m
  have hi : ∀ m, i.hom.toNatTrans.app m ≫ i.inv.toNatTrans.app m = 𝟙 _ := fun m ↦
    congrArg (fun t : F ⟶ F ↦ t.toNatTrans.app m) i.hom_inv_id
  have hi' : ∀ m, i.inv.toNatTrans.app m ≫ i.hom.toNatTrans.app m = 𝟙 _ := fun m ↦
    congrArg (fun t : G ⟶ G ↦ t.toNatTrans.app m) i.inv_hom_id
  have : IsIso (x ⊴ₗ i.hom.toNatTrans.app m) :=
    ⟨x ⊴ₗ i.inv.toNatTrans.app m, by rw [← MonoidalLeftAction.actionHomRight_comp, hi,
      MonoidalLeftAction.actionHomRight_id], by rw [← MonoidalLeftAction.actionHomRight_comp, hi',
      MonoidalLeftAction.actionHomRight_id]⟩
  rw [← cancel_epi (x ⊴ₗ i.hom.toNatTrans.app m), ← reassoc_of% (i.hom.left_comm x m),
    ← i.hom.toNatTrans.naturality, reassoc_of% (h m), reassoc_of% (he' (i.hom.toNatTrans.app m))]
  exact congrArg (e' _ ≫ ·) (i.hom.right_comm m y)

section Conjugate

variable {P : BimoduleFunctor k C D M' M} {Q : BimoduleFunctor k C D N N'}
  {F : BimoduleFunctor k C D M N} {e₀ : ∀ m : M', x ⊙ₗ m ⟶ m ⊙ᵣ y}
  {e : ∀ m : M, x ⊙ₗ m ⟶ m ⊙ᵣ y} {e' : ∀ n : N, x ⊙ₗ n ⟶ n ⊙ᵣ y}
  {e₁ : ∀ n : N', x ⊙ₗ n ⟶ n ⊙ᵣ y}

/-- A functor sandwiched between two equivalences that carry crossings carries a crossing exactly
when the composite does. -/
theorem carriesCrossing_conjugate_iff [P.toFunctor.EssSurj] [Q.toFunctor.Faithful]
    (hP : CarriesCrossing P e₀ e) (hQ : CarriesCrossing Q e' e₁)
    (he : ∀ {m m' : M} (g : m ⟶ m'), x ⊴ₗ g ≫ e m' = e m ≫ g ⊵ᵣ y)
    (he' : ∀ {n n' : N} (g : n ⟶ n'), x ⊴ₗ g ≫ e' n' = e' n ≫ g ⊵ᵣ y) :
    CarriesCrossing ((conjugate P Q).obj F) e₀ e₁ ↔ CarriesCrossing F e e' := by
  refine ⟨fun h m ↦ ?_, fun h ↦ (hP.comp h).comp hQ⟩
  suffices key : ∀ m' : M', μₗ F.toFunctor x (P.toFunctor.obj m') ≫
      F.toFunctor.map (e (P.toFunctor.obj m')) =
        e' (F.toFunctor.obj (P.toFunctor.obj m')) ≫ μᵣ F.toFunctor (P.toFunctor.obj m') y by
    let φ := P.toFunctor.objObjPreimageIso m
    have hl := μₗ_naturality_right F.toFunctor x φ.hom
    have hr := μᵣ_naturality_left F.toFunctor φ.hom y
    rw [← cancel_epi (x ⊴ₗ F.toFunctor.map φ.hom), reassoc_of% hl, ← Functor.map_comp, he,
      Functor.map_comp, reassoc_of% (key _), ← hr, reassoc_of% (he' (F.toFunctor.map φ.hom))]
  intro m'
  have h' := h m'
  change (μₗ Q.toFunctor x _ ≫ Q.toFunctor.map (μₗ F.toFunctor x _ ≫
        F.toFunctor.map (μₗ P.toFunctor x m'))) ≫
      Q.toFunctor.map (F.toFunctor.map (P.toFunctor.map (e₀ m'))) =
    e₁ (Q.toFunctor.obj (F.toFunctor.obj (P.toFunctor.obj m'))) ≫ μᵣ Q.toFunctor _ y ≫
      Q.toFunctor.map (μᵣ F.toFunctor _ y ≫ F.toFunctor.map (μᵣ P.toFunctor m' y)) at h'
  rw [Category.assoc, ← Functor.map_comp, Category.assoc, ← Functor.map_comp, hP m',
    ← Category.assoc (e₁ _), ← hQ, Category.assoc, ← Functor.map_comp, cancel_epi] at h'
  have h'' := Q.toFunctor.map_injective h'
  rw [F.toFunctor.map_comp, ← Category.assoc, ← Category.assoc, cancel_mono] at h''
  exact h''

end Conjugate

end BraidedDualizability.BrTensModel

end
