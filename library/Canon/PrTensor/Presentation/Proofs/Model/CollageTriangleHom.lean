import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BalancedSquare
import Canon.PrTensor.Presentation.Proofs.Model.CollageEdgeHom
import Canon.PrTensor.Presentation.Proofs.Model.CollageTriangle

/-!
# Maps of triangle collages

A square between two cocontinuous balanced functors of presentable bimodule categories induces a
morphism of the triangle collages they define, whose three edges are the maps of the cocontinuous
bimodule functors of the square. A transformation of squares induces an icon in the same way.

## Main definitions

* `BraidedDualizability.TensModel.Collage.compositeMap`: the morphism of a square.
* `BraidedDualizability.TensModel.Collage.compositeIcon`: the icon of a transformation of squares.
-/

noncomputable section

open Canon CategoryTheory Limits MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear Simplicial

namespace BraidedDualizability.TensModel

universe u

namespace CollageHom

variable {k : Type u} [Field k] {P : Type} [Preorder P]

/-- Morphisms between equal collages are equal if their functors and comparisons are. -/
theorem heq_of_heq {B₁ B₁' B₂ B₂' : Collage k P} (h : B₁ = B₂) (h' : B₁' = B₂')
    {F : CollageHom B₁ B₁'} {G : CollageHom B₂ B₂'}
    (happ : ∀ i j e, HEq (F.app i j e) (G.app i j e))
    (hμ : ∀ {i j l : P} (e : i ≤ j) (e' : j ≤ l) (X : B₁.Cell i j e) (Y : B₁.Cell j l e')
      (X' : B₂.Cell i j e) (Y' : B₂.Cell j l e'), HEq X X' → HEq Y Y' →
        HEq (F.μ e e' X Y) (G.μ e e' X' Y'))
    (hε : ∀ i, HEq (F.ε i) (G.ε i)) : HEq F G := by
  subst h h'
  exact heq_of_eq (ext_of_comparisons
    (funext fun i ↦ funext fun j ↦ funext fun e ↦ eq_of_heq (happ i j e))
    (fun e e' X Y ↦ hμ e e' X Y X Y HEq.rfl HEq.rfl) hε)

/-- Icons between equal morphisms of equal collages are equal if their components are. -/
theorem icon_heq_of_heq {B₁ B₁' B₂ B₂' : Collage k P} (h : B₁ = B₂) (h' : B₁' = B₂')
    {F G : CollageHom B₁ B₁'} {F' G' : CollageHom B₂ B₂'} (hF : HEq F F') (hG : HEq G G')
    {η : F ⟶ G} {θ : F' ⟶ G'} (happ : ∀ i j e, HEq (η.app i j e) (θ.app i j e)) : HEq η θ := by
  subst h h'
  cases hF
  cases hG
  exact heq_of_eq (hom_ext fun i j e ↦ eq_of_heq (happ i j e))

end CollageHom

namespace Collage

variable {k : Type u} [Field k] {A B C : PrCode k}
  [MonoidalCategory A.Obj] [MonoidalPreadditive A.Obj]
  [MonoidalLinear k A.Obj] [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory B.Obj] [MonoidalPreadditive B.Obj]
  [MonoidalLinear k B.Obj] [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : B.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  [MonoidalCategory C.Obj] [MonoidalPreadditive C.Obj]
  [MonoidalLinear k C.Obj] [∀ X : C.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : C.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]
  {M N R M' N' R' : PrCode k}
  [MonoidalLeftAction A.Obj M.Obj] [MonoidalRightAction B.Obj M.Obj]
  [BimoduleCategory k A.Obj B.Obj M.Obj]
  [IsCocontinuousBimodule A.Obj B.Obj M.Obj]
  [MonoidalLeftAction B.Obj N.Obj] [MonoidalRightAction C.Obj N.Obj]
  [BimoduleCategory k B.Obj C.Obj N.Obj]
  [IsCocontinuousBimodule B.Obj C.Obj N.Obj]
  [MonoidalLeftAction A.Obj R.Obj] [MonoidalRightAction C.Obj R.Obj]
  [BimoduleCategory k A.Obj C.Obj R.Obj]
  [IsCocontinuousBimodule A.Obj C.Obj R.Obj]
  [MonoidalLeftAction A.Obj M'.Obj] [MonoidalRightAction B.Obj M'.Obj]
  [BimoduleCategory k A.Obj B.Obj M'.Obj]
  [IsCocontinuousBimodule A.Obj B.Obj M'.Obj]
  [MonoidalLeftAction B.Obj N'.Obj] [MonoidalRightAction C.Obj N'.Obj]
  [BimoduleCategory k B.Obj C.Obj N'.Obj]
  [IsCocontinuousBimodule B.Obj C.Obj N'.Obj]
  [MonoidalLeftAction A.Obj R'.Obj] [MonoidalRightAction C.Obj R'.Obj]
  [BimoduleCategory k A.Obj C.Obj R'.Obj]
  [IsCocontinuousBimodule A.Obj C.Obj R'.Obj]
  {T : BimoduleBalancedFunctor k A.Obj B.Obj C.Obj M.Obj N.Obj R.Obj}
  {T' : BimoduleBalancedFunctor k A.Obj B.Obj C.Obj M'.Obj N'.Obj R'.Obj}
  {hT : IsCocontinuousBilinear k T.toFunctor} {hT' : IsCocontinuousBilinear k T'.toFunctor}
  {F F₁ : BimHom k A.Obj B.Obj M.Obj M'.Obj}
  {G G₁ : BimHom k B.Obj C.Obj N.Obj N'.Obj}
  {H H₁ : BimHom k A.Obj C.Obj R.Obj R'.Obj}

/-- The functors of the morphism of collages of a square. -/
def compositeMapApp (F : BimoduleFunctor k A.Obj B.Obj M.Obj M'.Obj)
    (G : BimoduleFunctor k B.Obj C.Obj N.Obj N'.Obj)
    (H : BimoduleFunctor k A.Obj C.Obj R.Obj R'.Obj) : ∀ i j (h : i ≤ j),
    (compositeHom A B C M N R i j h).Obj ⥤ (compositeHom A B C M' N' R' i j h).Obj
  | 0, 0, _ => 𝟭 A.Obj
  | 0, 1, _ => F.toFunctor
  | 0, 2, _ => H.toFunctor
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => 𝟭 B.Obj
  | 1, 2, _ => G.toFunctor
  | 2, 0, h => absurd h (by decide)
  | 2, 1, h => absurd h (by decide)
  | 2, 2, _ => 𝟭 C.Obj

variable (s : BimoduleBalancedFunctor.Square T T' F.obj G.obj H.obj)

/-- The comparisons of the morphism of collages of a square. -/
def compositeMapμ : ∀ {i j l : Fin 3} (h : i ≤ j) (h' : j ≤ l)
    (X : (compositeHom A B C M N R i j h).Obj) (Y : (compositeHom A B C M N R j l h').Obj),
    ((compositeComp A B C M' N' R' T' h h').obj
      ((compositeMapApp F.obj G.obj H.obj i j h).obj X)).obj
        ((compositeMapApp F.obj G.obj H.obj j l h').obj Y) ≅
      (compositeMapApp F.obj G.obj H.obj i l (h.trans h')).obj
        (((compositeComp A B C M N R T h h').obj X).obj Y) :=
  fun {i j l} h h' ↦ match i, j, h with
  | 0, 0, _ => match l, h' with
    | 0, _ => fun _ _ ↦ Iso.refl _
    | 1, _ => fun (c : A.Obj) (m : M.Obj) ↦ Functor.LeftLinear.μₗIso F.obj.toFunctor c m
    | 2, _ => fun (c : A.Obj) (r : R.Obj) ↦ Functor.LeftLinear.μₗIso H.obj.toFunctor c r
  | 0, 1, _ => match l, h' with
    | 0, h' => absurd h' (by decide)
    | 1, _ => fun (m : M.Obj) (d : B.Obj) ↦ Functor.RightLinear.μᵣIso F.obj.toFunctor m d
    | 2, _ => fun (m : M.Obj) (n : N.Obj) ↦ (s.iso m n).symm
  | 0, 2, _ => match l, h' with
    | 0, h' => absurd h' (by decide)
    | 1, h' => absurd h' (by decide)
    | 2, _ => fun (r : R.Obj) (e : C.Obj) ↦ Functor.RightLinear.μᵣIso H.obj.toFunctor r e
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => match l, h' with
    | 0, h' => absurd h' (by decide)
    | 1, _ => fun _ _ ↦ Iso.refl _
    | 2, _ => fun (d : B.Obj) (n : N.Obj) ↦ Functor.LeftLinear.μₗIso G.obj.toFunctor d n
  | 1, 2, _ => match l, h' with
    | 0, h' => absurd h' (by decide)
    | 1, h' => absurd h' (by decide)
    | 2, _ => fun (n : N.Obj) (e : C.Obj) ↦ Functor.RightLinear.μᵣIso G.obj.toFunctor n e
  | 2, 0, h => absurd h (by decide)
  | 2, 1, h => absurd h (by decide)
  | 2, 2, _ => match l, h' with
    | 0, h' => absurd h' (by decide)
    | 1, h' => absurd h' (by decide)
    | 2, _ => fun _ _ ↦ Iso.refl _

set_option maxHeartbeats 800000 in
-- the laws are checked on each of the fifteen monotone quadruples of points
/-- The morphism of collages of a square of balanced functors. -/
def compositeMap :
    CollageHom (composite A B C M N R T hT) (composite A B C M' N' R' T' hT') where
  app := compositeMapApp F.obj G.obj H.obj
  cocontinuous i j h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    exacts [(edgeMap F).cocontinuous (0 : Fin 2) 0 (by decide), F.isCocontinuousLinear,
      H.isCocontinuousLinear, (edgeMap F).cocontinuous (1 : Fin 2) 1 (by decide),
      G.isCocontinuousLinear, (edgeMap G).cocontinuous (1 : Fin 2) 1 (by decide)]
  isEquivalence i := by
    fin_cases i
    exacts [inferInstanceAs (𝟭 A.Obj).IsEquivalence, inferInstanceAs (𝟭 B.Obj).IsEquivalence,
      inferInstanceAs (𝟭 C.Obj).IsEquivalence]
  μ h h' := compositeMapμ s h h'
  ε := fun i ↦ match i with
    | 0 => Iso.refl _
    | 1 => Iso.refl _
    | 2 => Iso.refl _
  μ_naturality_left {i j l} h h' := by
    induction i, j, l, h, h' using forall_monotone_three
    · exact (edgeMap F).μ_naturality_left (i := 0) (j := 0) (l := 0) (by decide) (by decide)
    · exact (edgeMap F).μ_naturality_left (i := 0) (j := 0) (l := 1) (by decide) (by decide)
    · exact (edgeMap H).μ_naturality_left (i := 0) (j := 0) (l := 1) (by decide) (by decide)
    · exact (edgeMap F).μ_naturality_left (i := 0) (j := 1) (l := 1) (by decide) (by decide)
    · exact fun {_ _} f Y ↦ s.inv_naturality_left f Y
    · exact (edgeMap H).μ_naturality_left (i := 0) (j := 1) (l := 1) (by decide) (by decide)
    · exact (edgeMap F).μ_naturality_left (i := 1) (j := 1) (l := 1) (by decide) (by decide)
    · exact (edgeMap G).μ_naturality_left (i := 0) (j := 0) (l := 1) (by decide) (by decide)
    · exact (edgeMap G).μ_naturality_left (i := 0) (j := 1) (l := 1) (by decide) (by decide)
    · exact (edgeMap G).μ_naturality_left (i := 1) (j := 1) (l := 1) (by decide) (by decide)
  μ_naturality_right {i j l} h h' := by
    induction i, j, l, h, h' using forall_monotone_three
    · exact (edgeMap F).μ_naturality_right (i := 0) (j := 0) (l := 0) (by decide) (by decide)
    · exact (edgeMap F).μ_naturality_right (i := 0) (j := 0) (l := 1) (by decide) (by decide)
    · exact (edgeMap H).μ_naturality_right (i := 0) (j := 0) (l := 1) (by decide) (by decide)
    · exact (edgeMap F).μ_naturality_right (i := 0) (j := 1) (l := 1) (by decide) (by decide)
    · exact fun X {_ _} g ↦ s.inv_naturality_right X g
    · exact (edgeMap H).μ_naturality_right (i := 0) (j := 1) (l := 1) (by decide) (by decide)
    · exact (edgeMap F).μ_naturality_right (i := 1) (j := 1) (l := 1) (by decide) (by decide)
    · exact (edgeMap G).μ_naturality_right (i := 0) (j := 0) (l := 1) (by decide) (by decide)
    · exact (edgeMap G).μ_naturality_right (i := 0) (j := 1) (l := 1) (by decide) (by decide)
    · exact (edgeMap G).μ_naturality_right (i := 1) (j := 1) (l := 1) (by decide) (by decide)
  μ_assoc {i j l p} h h' h'' := by
    induction i, j, l, p, h, h', h'' using forall_monotone_four
    · exact (edgeMap F).μ_assoc (i := 0) (j := 0) (l := 0) (p := 0) (by decide) (by decide)
        (by decide)
    · exact (edgeMap F).μ_assoc (i := 0) (j := 0) (l := 0) (p := 1) (by decide) (by decide)
        (by decide)
    · exact (edgeMap H).μ_assoc (i := 0) (j := 0) (l := 0) (p := 1) (by decide) (by decide)
        (by decide)
    · exact (edgeMap F).μ_assoc (i := 0) (j := 0) (l := 1) (p := 1) (by decide) (by decide)
        (by decide)
    · exact s.inv_leftAction
    · exact (edgeMap H).μ_assoc (i := 0) (j := 0) (l := 1) (p := 1) (by decide) (by decide)
        (by decide)
    · exact (edgeMap F).μ_assoc (i := 0) (j := 1) (l := 1) (p := 1) (by decide) (by decide)
        (by decide)
    · exact s.inv_balance
    · exact s.inv_rightAction
    · exact (edgeMap H).μ_assoc (i := 0) (j := 1) (l := 1) (p := 1) (by decide) (by decide)
        (by decide)
    · exact (edgeMap F).μ_assoc (i := 1) (j := 1) (l := 1) (p := 1) (by decide) (by decide)
        (by decide)
    · exact (edgeMap G).μ_assoc (i := 0) (j := 0) (l := 0) (p := 1) (by decide) (by decide)
        (by decide)
    · exact (edgeMap G).μ_assoc (i := 0) (j := 0) (l := 1) (p := 1) (by decide) (by decide)
        (by decide)
    · exact (edgeMap G).μ_assoc (i := 0) (j := 1) (l := 1) (p := 1) (by decide) (by decide)
        (by decide)
    · exact (edgeMap G).μ_assoc (i := 1) (j := 1) (l := 1) (p := 1) (by decide) (by decide)
        (by decide)
  μ_lu {i j} h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact (edgeMap F).μ_lu (i := 0) (j := 0) (by decide)
    · exact (edgeMap F).μ_lu (i := 0) (j := 1) (by decide)
    · exact (edgeMap H).μ_lu (i := 0) (j := 1) (by decide)
    · exact (edgeMap F).μ_lu (i := 1) (j := 1) (by decide)
    · exact (edgeMap G).μ_lu (i := 0) (j := 1) (by decide)
    · exact (edgeMap G).μ_lu (i := 1) (j := 1) (by decide)
  μ_ru {i j} h := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide))
    · exact (edgeMap F).μ_ru (i := 0) (j := 0) (by decide)
    · exact (edgeMap F).μ_ru (i := 0) (j := 1) (by decide)
    · exact (edgeMap H).μ_ru (i := 0) (j := 1) (by decide)
    · exact (edgeMap F).μ_ru (i := 1) (j := 1) (by decide)
    · exact (edgeMap G).μ_ru (i := 0) (j := 1) (by decide)
    · exact (edgeMap G).μ_ru (i := 1) (j := 1) (by decide)

/-- The first face of the morphism of a square. -/
theorem compositeMap_pullback_first :
    HEq ((compositeMap (hT := hT) (hT' := hT') s).pullback (SimplexCategory.δ 2)) (edgeMap F) := by
  refine CollageHom.heq_of_heq (composite_pullback_first A B C M N R T hT)
    (composite_pullback_first A B C M' N' R' T' hT') (fun i j h ↦ ?_)
    (fun {i j l} h h' X Y X' Y' hX hY ↦ ?_) (fun i ↦ ?_)
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;> exact HEq.rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide)) <;>
      (obtain rfl := eq_of_heq hX; obtain rfl := eq_of_heq hY; exact HEq.rfl)
  · fin_cases i <;> exact HEq.rfl

/-- The second face of the morphism of a square. -/
theorem compositeMap_pullback_second :
    HEq ((compositeMap (hT := hT) (hT' := hT') s).pullback (SimplexCategory.δ 0)) (edgeMap G) := by
  refine CollageHom.heq_of_heq (composite_pullback_second A B C M N R T hT)
    (composite_pullback_second A B C M' N' R' T' hT') (fun i j h ↦ ?_)
    (fun {i j l} h h' X Y X' Y' hX hY ↦ ?_) (fun i ↦ ?_)
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;> exact HEq.rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide)) <;>
      (obtain rfl := eq_of_heq hX; obtain rfl := eq_of_heq hY; exact HEq.rfl)
  · fin_cases i <;> exact HEq.rfl

/-- The composed face of the morphism of a square. -/
theorem compositeMap_pullback_composed :
    HEq ((compositeMap (hT := hT) (hT' := hT') s).pullback (SimplexCategory.δ 1)) (edgeMap H) := by
  refine CollageHom.heq_of_heq (composite_pullback_composed A B C M N R T hT)
    (composite_pullback_composed A B C M' N' R' T' hT') (fun i j h ↦ ?_)
    (fun {i j l} h h' X Y X' Y' hX hY ↦ ?_) (fun i ↦ ?_)
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;> exact HEq.rfl
  · fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide)) <;>
      (obtain rfl := eq_of_heq hX; obtain rfl := eq_of_heq hY; exact HEq.rfl)
  · fin_cases i <;> exact HEq.rfl

/-- The components of the icon of a transformation of squares. -/
def compositeIconApp (η : F ⟶ F₁) (θ : G ⟶ G₁) (ζ : H ⟶ H₁) : ∀ i j (h : i ≤ j),
    compositeMapApp F.obj G.obj H.obj i j h ⟶ compositeMapApp F₁.obj G₁.obj H₁.obj i j h
  | 0, 0, _ => 𝟙 _
  | 0, 1, _ => η.hom.toNatTrans
  | 0, 2, _ => ζ.hom.toNatTrans
  | 1, 0, h => absurd h (by decide)
  | 1, 1, _ => 𝟙 _
  | 1, 2, _ => θ.hom.toNatTrans
  | 2, 0, h => absurd h (by decide)
  | 2, 1, h => absurd h (by decide)
  | 2, 2, _ => 𝟙 _

variable {s} {s₁ : BimoduleBalancedFunctor.Square T T' F₁.obj G₁.obj H₁.obj} {η : F ⟶ F₁}
  {θ : G ⟶ G₁} {ζ : H ⟶ H₁}
    (ht : s.IsTransformation s₁ η.hom.toNatTrans θ.hom.toNatTrans ζ.hom.toNatTrans)

/-- The icon of a transformation of squares. -/
def compositeIcon :
    compositeMap (hT := hT) (hT' := hT') s ⟶ compositeMap (hT := hT) (hT' := hT') s₁ where
  app := compositeIconApp η θ ζ
  μ_comm {i j l} h h' := by
    fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;>
      fin_cases l <;> (try exact absurd h' (by decide))
    · exact (edgeIcon η).μ_comm (i := 0) (j := 0) (l := 0) (by decide) (by decide)
    · exact (edgeIcon η).μ_comm (i := 0) (j := 0) (l := 1) (by decide) (by decide)
    · exact (edgeIcon ζ).μ_comm (i := 0) (j := 0) (l := 1) (by decide) (by decide)
    · exact (edgeIcon η).μ_comm (i := 0) (j := 1) (l := 1) (by decide) (by decide)
    · intro X Y
      change M.Obj at X
      change N.Obj at Y
      change (s.iso X Y).inv ≫ ζ.hom.toNatTrans.app ((T.toFunctor.obj X).obj Y) =
        (T'.toFunctor.map (η.hom.toNatTrans.app X)).app (G.obj.toFunctor.obj Y) ≫
          (T'.toFunctor.obj (F₁.obj.toFunctor.obj X)).map (θ.hom.toNatTrans.app Y) ≫
            (s₁.iso X Y).inv
      rw [← cancel_mono (s₁.iso X Y).hom, Category.assoc, ht X Y]
      simp
    · exact (edgeIcon ζ).μ_comm (i := 0) (j := 1) (l := 1) (by decide) (by decide)
    · exact (edgeIcon η).μ_comm (i := 1) (j := 1) (l := 1) (by decide) (by decide)
    · exact (edgeIcon θ).μ_comm (i := 0) (j := 0) (l := 1) (by decide) (by decide)
    · exact (edgeIcon θ).μ_comm (i := 0) (j := 1) (l := 1) (by decide) (by decide)
    · exact (edgeIcon θ).μ_comm (i := 1) (j := 1) (l := 1) (by decide) (by decide)
  ε_comm i := by
    fin_cases i <;> exact Category.id_comp _

/-- The first face of the icon of a transformation of squares. -/
theorem compositeIcon_pullback_first :
    HEq ((CollageHom.pullbackFunctor (SimplexCategory.δ 2)).map
      (compositeIcon (hT := hT) (hT' := hT') ht))
      (edgeIcon η) := by
  refine CollageHom.icon_heq_of_heq (composite_pullback_first A B C M N R T hT)
    (composite_pullback_first A B C M' N' R' T' hT') (compositeMap_pullback_first s)
    (compositeMap_pullback_first s₁) fun i j h ↦ ?_
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;> exact HEq.rfl

/-- The second face of the icon of a transformation of squares. -/
theorem compositeIcon_pullback_second :
    HEq ((CollageHom.pullbackFunctor (SimplexCategory.δ 0)).map
      (compositeIcon (hT := hT) (hT' := hT') ht))
      (edgeIcon θ) := by
  refine CollageHom.icon_heq_of_heq (composite_pullback_second A B C M N R T hT)
    (composite_pullback_second A B C M' N' R' T' hT') (compositeMap_pullback_second s)
    (compositeMap_pullback_second s₁) fun i j h ↦ ?_
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;> exact HEq.rfl

/-- The composed face of the icon of a transformation of squares. -/
theorem compositeIcon_pullback_composed :
    HEq ((CollageHom.pullbackFunctor (SimplexCategory.δ 1)).map
      (compositeIcon (hT := hT) (hT' := hT') ht))
      (edgeIcon ζ) := by
  refine CollageHom.icon_heq_of_heq (composite_pullback_composed A B C M N R T hT)
    (composite_pullback_composed A B C M' N' R' T' hT') (compositeMap_pullback_composed s)
    (compositeMap_pullback_composed s₁) fun i j h ↦ ?_
  fin_cases i <;> fin_cases j <;> (try exact absurd h (by decide)) <;> exact HEq.rfl

end Collage

end BraidedDualizability.TensModel

end
