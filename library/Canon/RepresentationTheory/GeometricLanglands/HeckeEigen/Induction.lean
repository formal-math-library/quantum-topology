import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantization
import Canon.CategoryTheory.Monoidal.Module.Presentable
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Action.Opposites
import Mathlib.CategoryTheory.Monoidal.Center

noncomputable section

universe u v₁ u₁

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj

namespace CategoryTheory.DeEquivariantization

variable (k : Type u) [Field k] (G : Type u) [Group G] [Finite G]
  (D : Type u₁) [Category.{v₁} D] [MonoidalLeftAction (Rep.FinDim k G) D]

/-- Helper notation: the regular algebra `O_H = Fun(G)` of `Rep(G)`. -/
local notation "𝒪" => Rep.FinDim.funAlgebra k G

/-- The induction functor `Ind : D → D^Hecke`, `M ↦ M ⋆ O_H`: the free `Fun(G)`-module
`Fun(G) ⊙ₗ M`, on which `Fun(G)` acts by
`Fun(G) ⊙ₗ (Fun(G) ⊙ₗ M) ≅ (Fun(G) ⊗ Fun(G)) ⊙ₗ M → Fun(G) ⊙ₗ M` (the multiplication of `Fun(G)`),
and `f ↦ Fun(G) ⊴ₗ f` on morphisms.
See more: frenkel-langlands-loop-groups, §10.3.6, prose.
Catalogue: rt-con-induction-functor-ind-c-c-hecke. -/
def ind : D ⥤ DeEquivariantization k G D where
  obj X :=
    { X := 𝒪 ⊙ₗ X
      mod :=
        { smul := (αₗ 𝒪 𝒪 X).inv ≫ μ[𝒪] ⊵ₗ X
          one_smul := by
            rw [actionHomLeft_action_assoc, Iso.hom_inv_id_assoc, ← comp_actionHomLeft,
              MonObj.one_mul, leftUnitor_actionHom, Iso.inv_hom_id_assoc]
          mul_smul := by
            have e : (αₗ (𝒪 ⊗ 𝒪) 𝒪 X).inv ≫ (α_ 𝒪 𝒪 𝒪).hom ⊵ₗ X ≫ (αₗ 𝒪 (𝒪 ⊗ 𝒪) X).hom =
                (αₗ 𝒪 𝒪 (𝒪 ⊙ₗ X)).hom ≫ 𝒪 ⊴ₗ (αₗ 𝒪 𝒪 X).inv := by
              rw [Iso.inv_comp_eq, ← associator_actionHom_assoc, actionHomRight_hom_inv,
                Category.comp_id]
            rw [actionHomLeft_action_assoc, Iso.hom_inv_id_assoc, ← comp_actionHomLeft,
              MonObj.mul_assoc, comp_actionHomLeft, comp_actionHomLeft, whiskerLeft_actionHomLeft]
            simp only [Category.assoc, actionHomRight_comp]
            rw [reassoc_of% e] } }
  map {X Y} f := Mod.Hom.mk' (𝒪 ⊴ₗ f) (by
    change ((αₗ 𝒪 𝒪 X).inv ≫ μ[𝒪] ⊵ₗ X) ≫ 𝒪 ⊴ₗ f = 𝒪 ⊴ₗ 𝒪 ⊴ₗ f ≫ (αₗ 𝒪 𝒪 Y).inv ≫ μ[𝒪] ⊵ₗ Y
    rw [Category.assoc, ← action_exchange, tensor_actionHomRight_assoc, Iso.inv_hom_id_assoc])
  map_id X := Mod.hom_ext _ _ (actionHomRight_id _ _)
  map_comp f g := Mod.hom_ext _ _ (actionHomRight_comp _ _ _)

end CategoryTheory.DeEquivariantization

namespace CategoryTheory.MonoidalCategory

variable {A : Type*} [Category A] [MonoidalCategory A] {B : Type*} [Category B]
  [MonoidalCategory B] {H : Type*} [Category H] [MonoidalCategory H]
  (D : Type*) [Category D] [MonoidalLeftAction H D]

/-- The left action of `A` on `D` through a monoidal functor `F : A ⥤ H`: `a ⊙ₗ m := F a ⊙ₗ m`,
with associator and unitor those of the `H`-action composed with the monoidal structure of `F`.
For `D = D_HC^z`, `H = H_z`, `A = Rep(^LG)` and `F` the Satake equivalence `Rep(^LG) ≃ P` followed
by `P → H_z`, this is the action `∗` of `Rep(^LG)` on `D_HC^z`.
See more: beilinson-drinfeld-hitchin, §5.4.9 (continued), unnumbered prose before 5.4.10.
Catalogue: rt-con-fl-bimodule-structure-d-hc-z. -/
abbrev MonoidalLeftAction.ofMonoidalFunctor (F : A ⥤ H) [F.Monoidal] : MonoidalLeftAction A D :=
  actionOfMonoidalFunctorToEndofunctorMop (F ⋙ curriedActionMop H D)

/-- The middle associator of the `A`-`B`-bimodule structure on `D`:
`(a ⊙ₗ m) ⊙ᵣ b = Z b ⊙ₗ (F a ⊙ₗ m) ≅ (Z b ⊗ F a) ⊙ₗ m ≅ (F a ⊗ Z b) ⊙ₗ m ≅ F a ⊙ₗ (Z b ⊙ₗ m) =
a ⊙ₗ (m ⊙ᵣ b)`, the middle step the half-braiding of `Z b ∈ Z(H)` at `F a`: the two actions
commute because `Z` lands in the Drinfeld centre of `H`. No braiding on `H` is used.
See more: beilinson-drinfeld-hitchin, §5.4.9 (continued), unnumbered prose before 5.4.10.
Catalogue: rt-con-fl-bimodule-structure-d-hc-z. -/
def centralMiddleAssoc (F : A ⥤ H) (Z : B ⥤ Center H) (a : A) (m : D) (b : B) :
    (Z.obj b).1 ⊙ₗ F.obj a ⊙ₗ m ≅ F.obj a ⊙ₗ (Z.obj b).1 ⊙ₗ m :=
  (αₗ _ _ m).symm ≪≫ asIso (((Z.obj b).2.β (F.obj a)).hom ⊵ₗ m) ≪≫ αₗ _ _ m

variable [BraidedCategory B]

/-- The right action of a braided monoidal `B` on `D` through a monoidal functor `Z : B ⥤ Z(H)`
into the Drinfeld centre: `m ⊙ᵣ b := Z b ⊙ₗ m`, i.e. the left action of `Bᴹᵒᵖ` through
`Bᴹᵒᵖ ≃ B` (monoidal by the braiding of `B`), `Z`, the forgetful `Z(H) ⥤ H` and the `H`-action.
For `B = M(Aut_Z O)^fl` (symmetric, `⊗ = ⊗_z`) this is the action `W ∗ V := W ⊗_z V` on `D_HC^z`.
See more: beilinson-drinfeld-hitchin, §5.4.9 (continued), unnumbered prose before 5.4.10.
Catalogue: rt-con-fl-bimodule-structure-d-hc-z. -/
abbrev MonoidalRightAction.ofCentralFunctor (Z : B ⥤ Center H) [Z.Monoidal] :
    MonoidalRightAction B D :=
  letI : MonoidalLeftAction Bᴹᵒᵖ D := actionOfMonoidalFunctorToEndofunctorMop
    (unmopFunctor B ⋙ Z ⋙ Center.forget H ⋙ curriedActionMop H D)
  MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction B D

/-- The `A`-`B`-bimodule structure on `D` (`BimoduleAction`, qt-def-bimodule-category-2): the left
`A`-action `a ⊙ₗ m := F a ⊙ₗ m` (`ofMonoidalFunctor D F`), the right `B`-action
`m ⊙ᵣ b := Z b ⊙ₗ m` (`ofCentralFunctor D Z`), and the middle associator `centralMiddleAssoc D F Z`
(the half-braiding of `Z b` at `F a`). The pentagon against `αₗ` is the monoidality of the
half-braidings with the monoidal structure of `F`; the pentagon against `αᵣ` and the triangle
against `ρᵣ` hold because `Z.map`, `δ Z` and `η Z` are morphisms of `Z(H)`; the triangle against
`λₗ` is the half-braiding at `𝟙_ H`. No braiding of `Z` (nor of `H`) is used. For `D = D_HC^z`,
`A = Rep(^LG)`, `B = M(Aut_Z O)^fl`: `D_HC^z` is a `(Rep(^LG), M(Aut_Z O)^fl)`-bimodule.
See more: beilinson-drinfeld-hitchin, §5.4.9 (continued), unnumbered prose before 5.4.10.
Catalogue: rt-con-fl-bimodule-structure-d-hc-z. -/
abbrev BimoduleAction.ofCentralFunctor (F : A ⥤ H) [F.Monoidal] (Z : B ⥤ Center H)
    [Z.Monoidal] :
    letI := MonoidalLeftAction.ofMonoidalFunctor D F
    letI := MonoidalRightAction.ofCentralFunctor D Z
    BimoduleAction A B D :=
  letI := MonoidalLeftAction.ofMonoidalFunctor D F
  letI := MonoidalRightAction.ofCentralFunctor D Z
  { middleAssoc := centralMiddleAssoc D F Z
    middleAssoc_naturality_left := fun {a a'} f m b => by
      show (Z.obj b).1 ⊴ₗ F.map f ⊵ₗ m ≫ (αₗ (Z.obj b).1 (F.obj a') m).inv ≫
          ((Z.obj b).2.β (F.obj a')).hom ⊵ₗ m ≫ (αₗ (F.obj a') (Z.obj b).1 m).hom =
        ((αₗ (Z.obj b).1 (F.obj a) m).inv ≫ ((Z.obj b).2.β (F.obj a)).hom ⊵ₗ m ≫
          (αₗ (F.obj a) (Z.obj b).1 m).hom) ≫ F.map f ⊵ₗ ((Z.obj b).1 ⊙ₗ m)
      have h : (Z.obj b).1 ⊴ₗ F.map f ⊵ₗ m ≫ (αₗ (Z.obj b).1 (F.obj a') m).inv =
          (αₗ (Z.obj b).1 (F.obj a) m).inv ≫ ((Z.obj b).1 ◁ F.map f) ⊵ₗ m := by
        simp only [whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
      rw [reassoc_of% h, ← comp_actionHomLeft_assoc, HalfBraiding.naturality]
      simp only [comp_actionHomLeft, Category.assoc, actionHomLeft_action, Iso.hom_inv_id_assoc]
    middleAssoc_naturality_mid := fun a {m m'} g b => by
      show (Z.obj b).1 ⊴ₗ F.obj a ⊴ₗ g ≫ (αₗ (Z.obj b).1 (F.obj a) m').inv ≫
          ((Z.obj b).2.β (F.obj a)).hom ⊵ₗ m' ≫ (αₗ (F.obj a) (Z.obj b).1 m').hom =
        ((αₗ (Z.obj b).1 (F.obj a) m).inv ≫ ((Z.obj b).2.β (F.obj a)).hom ⊵ₗ m ≫
          (αₗ (F.obj a) (Z.obj b).1 m).hom) ≫ F.obj a ⊴ₗ (Z.obj b).1 ⊴ₗ g
      have h₁ : (Z.obj b).1 ⊴ₗ F.obj a ⊴ₗ g ≫ (αₗ (Z.obj b).1 (F.obj a) m').inv =
          (αₗ (Z.obj b).1 (F.obj a) m).inv ≫ ((Z.obj b).1 ⊗ F.obj a) ⊴ₗ g := by
        simp only [tensor_actionHomRight, Iso.inv_hom_id_assoc]
      have h₂ : (F.obj a ⊗ (Z.obj b).1) ⊴ₗ g ≫ (αₗ (F.obj a) (Z.obj b).1 m').hom =
          (αₗ (F.obj a) (Z.obj b).1 m).hom ≫ F.obj a ⊴ₗ (Z.obj b).1 ⊴ₗ g := by
        simp only [tensor_actionHomRight, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      simp only [Category.assoc]
      rw [reassoc_of% h₁, action_exchange_assoc, h₂]
    middleAssoc_naturality_right := fun a m {b b'} h => by
      show (Z.map h).f ⊵ₗ (F.obj a ⊙ₗ m) ≫ (αₗ (Z.obj b').1 (F.obj a) m).inv ≫
          ((Z.obj b').2.β (F.obj a)).hom ⊵ₗ m ≫ (αₗ (F.obj a) (Z.obj b').1 m).hom =
        ((αₗ (Z.obj b).1 (F.obj a) m).inv ≫ ((Z.obj b).2.β (F.obj a)).hom ⊵ₗ m ≫
          (αₗ (F.obj a) (Z.obj b).1 m).hom) ≫ F.obj a ⊴ₗ (Z.map h).f ⊵ₗ m
      rw [actionHomLeft_action_assoc, Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc,
        (Z.map h).comm]
      simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    pentagon_left := fun a a' m b => by
      show ((αₗ (Z.obj b).1 (F.obj (a ⊗ a')) m).inv ≫ ((Z.obj b).2.β (F.obj (a ⊗ a'))).hom ⊵ₗ m ≫
          (αₗ (F.obj (a ⊗ a')) (Z.obj b).1 m).hom) ≫
          (Functor.OplaxMonoidal.δ F a a' ⊵ₗ ((Z.obj b).1 ⊙ₗ m) ≫
            (αₗ (F.obj a) (F.obj a') ((Z.obj b).1 ⊙ₗ m)).hom) =
        (Z.obj b).1 ⊴ₗ (Functor.OplaxMonoidal.δ F a a' ⊵ₗ m ≫ (αₗ (F.obj a) (F.obj a') m).hom) ≫
          ((αₗ (Z.obj b).1 (F.obj a) (F.obj a' ⊙ₗ m)).inv ≫
            ((Z.obj b).2.β (F.obj a)).hom ⊵ₗ (F.obj a' ⊙ₗ m) ≫
            (αₗ (F.obj a) (Z.obj b).1 (F.obj a' ⊙ₗ m)).hom) ≫
          F.obj a ⊴ₗ ((αₗ (Z.obj b).1 (F.obj a') m).inv ≫
            ((Z.obj b).2.β (F.obj a')).hom ⊵ₗ m ≫ (αₗ (F.obj a') (Z.obj b).1 m).hom)
      have nat : (Z.obj b).1 ⊴ₗ Functor.OplaxMonoidal.δ F a a' ⊵ₗ m ≫
          (αₗ (Z.obj b).1 (F.obj a ⊗ F.obj a') m).inv ≫
          ((Z.obj b).2.β (F.obj a ⊗ F.obj a')).hom ⊵ₗ m ≫
          (αₗ (F.obj a ⊗ F.obj a') (Z.obj b).1 m).hom =
          ((αₗ (Z.obj b).1 (F.obj (a ⊗ a')) m).inv ≫
            ((Z.obj b).2.β (F.obj (a ⊗ a'))).hom ⊵ₗ m ≫
            (αₗ (F.obj (a ⊗ a')) (Z.obj b).1 m).hom) ≫
          Functor.OplaxMonoidal.δ F a a' ⊵ₗ ((Z.obj b).1 ⊙ₗ m) := by
        have h : (Z.obj b).1 ⊴ₗ Functor.OplaxMonoidal.δ F a a' ⊵ₗ m ≫
            (αₗ (Z.obj b).1 (F.obj a ⊗ F.obj a') m).inv =
            (αₗ (Z.obj b).1 (F.obj (a ⊗ a')) m).inv ≫
              ((Z.obj b).1 ◁ Functor.OplaxMonoidal.δ F a a') ⊵ₗ m := by
          simp only [whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
        rw [reassoc_of% h, ← comp_actionHomLeft_assoc, HalfBraiding.naturality]
        simp only [comp_actionHomLeft, Category.assoc, actionHomLeft_action, Iso.hom_inv_id_assoc]
      have e₁ : ∀ (c₁ c₂ c₃ : H) (d : D), (α_ c₁ c₂ c₃).hom ⊵ₗ d = (αₗ (c₁ ⊗ c₂) c₃ d).hom ≫
          (αₗ c₁ c₂ (c₃ ⊙ₗ d)).hom ≫ c₁ ⊴ₗ (αₗ c₂ c₃ d).inv ≫ (αₗ c₁ (c₂ ⊗ c₃) d).inv := by
        intro c₁ c₂ c₃ d
        simp only [← associator_actionHom_assoc, actionHomRight_hom_inv_assoc, Iso.hom_inv_id,
          Category.comp_id]
      have e₂ : ∀ (c₁ c₂ c₃ : H) (d : D), (α_ c₁ c₂ c₃).inv ⊵ₗ d = (αₗ c₁ (c₂ ⊗ c₃) d).hom ≫
          c₁ ⊴ₗ (αₗ c₂ c₃ d).hom ≫ (αₗ c₁ c₂ (c₃ ⊙ₗ d)).inv ≫ (αₗ (c₁ ⊗ c₂) c₃ d).inv := by
        intro c₁ c₂ c₃ d
        rw [← cancel_epi ((α_ c₁ c₂ c₃).hom ⊵ₗ d), hom_inv_actionHomLeft,
          associator_actionHom_assoc]
        simp only [Iso.hom_inv_id_assoc, Iso.hom_inv_id]
      have core : (αₗ (Z.obj b).1 (F.obj a ⊗ F.obj a') m).inv ≫
          ((Z.obj b).2.β (F.obj a ⊗ F.obj a')).hom ⊵ₗ m ≫
          (αₗ (F.obj a ⊗ F.obj a') (Z.obj b).1 m).hom ≫
          (αₗ (F.obj a) (F.obj a') ((Z.obj b).1 ⊙ₗ m)).hom =
          (Z.obj b).1 ⊴ₗ (αₗ (F.obj a) (F.obj a') m).hom ≫
          (αₗ (Z.obj b).1 (F.obj a) (F.obj a' ⊙ₗ m)).inv ≫
          ((Z.obj b).2.β (F.obj a)).hom ⊵ₗ (F.obj a' ⊙ₗ m) ≫
          (αₗ (F.obj a) (Z.obj b).1 (F.obj a' ⊙ₗ m)).hom ≫
          F.obj a ⊴ₗ ((αₗ (Z.obj b).1 (F.obj a') m).inv ≫
            ((Z.obj b).2.β (F.obj a')).hom ⊵ₗ m ≫ (αₗ (F.obj a') (Z.obj b).1 m).hom) := by
        simp only [HalfBraiding.monoidal, comp_actionHomLeft, e₂, whiskerRight_actionHomLeft, e₁,
          whiskerLeft_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
          Category.comp_id, actionHomRight_comp]
      simp only [Category.assoc, actionHomRight_comp]
      rw [← reassoc_of% nat]
      congr 1
      simpa only [Category.assoc, actionHomRight_comp] using core
    pentagon_right := fun a m b b' => by
      show ((αₗ (Z.obj (b ⊗ b')).1 (F.obj a) m).inv ≫
          ((Z.obj (b ⊗ b')).2.β (F.obj a)).hom ⊵ₗ m ≫ (αₗ (F.obj a) (Z.obj (b ⊗ b')).1 m).hom) ≫
          F.obj a ⊴ₗ ((Z.map (β_ b' b).inv).f ⊵ₗ m ≫ (Functor.OplaxMonoidal.δ Z b' b).f ⊵ₗ m ≫
            𝟙 ((Z.obj b').1 ⊗ (Z.obj b).1) ⊵ₗ m ≫ (αₗ (Z.obj b').1 (Z.obj b).1 m).hom) =
        ((Z.map (β_ b' b).inv).f ⊵ₗ (F.obj a ⊙ₗ m) ≫
          (Functor.OplaxMonoidal.δ Z b' b).f ⊵ₗ (F.obj a ⊙ₗ m) ≫
          𝟙 ((Z.obj b').1 ⊗ (Z.obj b).1) ⊵ₗ (F.obj a ⊙ₗ m) ≫
          (αₗ (Z.obj b').1 (Z.obj b).1 (F.obj a ⊙ₗ m)).hom) ≫
        (Z.obj b').1 ⊴ₗ ((αₗ (Z.obj b).1 (F.obj a) m).inv ≫
          ((Z.obj b).2.β (F.obj a)).hom ⊵ₗ m ≫ (αₗ (F.obj a) (Z.obj b).1 m).hom) ≫
        (αₗ (Z.obj b').1 (F.obj a) ((Z.obj b).1 ⊙ₗ m)).inv ≫
          ((Z.obj b').2.β (F.obj a)).hom ⊵ₗ ((Z.obj b).1 ⊙ₗ m) ≫
          (αₗ (F.obj a) (Z.obj b').1 ((Z.obj b).1 ⊙ₗ m)).hom
      have nat : ∀ {X Y : Center H} (g : X ⟶ Y), g.f ⊵ₗ (F.obj a ⊙ₗ m) ≫
          (αₗ Y.1 (F.obj a) m).inv ≫ (Y.2.β (F.obj a)).hom ⊵ₗ m ≫ (αₗ (F.obj a) Y.1 m).hom =
          ((αₗ X.1 (F.obj a) m).inv ≫ (X.2.β (F.obj a)).hom ⊵ₗ m ≫
            (αₗ (F.obj a) X.1 m).hom) ≫ F.obj a ⊴ₗ g.f ⊵ₗ m := by
        intro X Y g
        rw [actionHomLeft_action_assoc, Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc,
          g.comm]
        simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, Category.assoc, Iso.inv_hom_id,
          Category.comp_id]
      have e₁ : ∀ (c₁ c₂ c₃ : H) (d : D), (α_ c₁ c₂ c₃).hom ⊵ₗ d = (αₗ (c₁ ⊗ c₂) c₃ d).hom ≫
          (αₗ c₁ c₂ (c₃ ⊙ₗ d)).hom ≫ c₁ ⊴ₗ (αₗ c₂ c₃ d).inv ≫ (αₗ c₁ (c₂ ⊗ c₃) d).inv := by
        intro c₁ c₂ c₃ d
        simp only [← associator_actionHom_assoc, actionHomRight_hom_inv_assoc, Iso.hom_inv_id,
          Category.comp_id]
      have e₂ : ∀ (c₁ c₂ c₃ : H) (d : D), (α_ c₁ c₂ c₃).inv ⊵ₗ d = (αₗ c₁ (c₂ ⊗ c₃) d).hom ≫
          c₁ ⊴ₗ (αₗ c₂ c₃ d).hom ≫ (αₗ c₁ c₂ (c₃ ⊙ₗ d)).inv ≫ (αₗ (c₁ ⊗ c₂) c₃ d).inv := by
        intro c₁ c₂ c₃ d
        rw [← cancel_epi ((α_ c₁ c₂ c₃).hom ⊵ₗ d), hom_inv_actionHomLeft,
          associator_actionHom_assoc]
        simp only [Iso.hom_inv_id_assoc, Iso.hom_inv_id]
      have core : (αₗ (Z.obj b' ⊗ Z.obj b).1 (F.obj a) m).inv ≫
          ((Z.obj b' ⊗ Z.obj b).2.β (F.obj a)).hom ⊵ₗ m ≫
          (αₗ (F.obj a) (Z.obj b' ⊗ Z.obj b).1 m).hom ≫
          F.obj a ⊴ₗ (αₗ (Z.obj b').1 (Z.obj b).1 m).hom =
          (αₗ (Z.obj b').1 (Z.obj b).1 (F.obj a ⊙ₗ m)).hom ≫
          (Z.obj b').1 ⊴ₗ (αₗ (Z.obj b).1 (F.obj a) m).inv ≫
          (Z.obj b').1 ⊴ₗ ((Z.obj b).2.β (F.obj a)).hom ⊵ₗ m ≫
          (Z.obj b').1 ⊴ₗ (αₗ (F.obj a) (Z.obj b).1 m).hom ≫
          (αₗ (Z.obj b').1 (F.obj a) ((Z.obj b).1 ⊙ₗ m)).inv ≫
          ((Z.obj b').2.β (F.obj a)).hom ⊵ₗ ((Z.obj b).1 ⊙ₗ m) ≫
          (αₗ (F.obj a) (Z.obj b').1 ((Z.obj b).1 ⊙ₗ m)).hom := by
        simp only [Center.tensor_fst, Center.tensor_β, Iso.trans_hom, whiskerLeftIso_hom,
          Iso.symm_hom, whiskerRightIso_hom, comp_actionHomLeft, e₁, whiskerLeft_actionHomLeft,
          e₂, whiskerRight_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc,
          actionHomRight_inv_hom, Category.comp_id]
      simp only [id_actionHomLeft, Category.assoc, actionHomRight_comp]
      rw [← reassoc_of% nat (Z.map (β_ b' b).inv),
        ← reassoc_of% nat (Functor.OplaxMonoidal.δ Z b' b)]
      congr 2
      erw [Category.id_comp, Category.id_comp]
      exact core
    triangle_left := fun m b => by
      show ((αₗ (Z.obj b).1 (F.obj (𝟙_ A)) m).inv ≫
          ((Z.obj b).2.β (F.obj (𝟙_ A))).hom ⊵ₗ m ≫ (αₗ (F.obj (𝟙_ A)) (Z.obj b).1 m).hom) ≫
          (Functor.OplaxMonoidal.η F ⊵ₗ ((Z.obj b).1 ⊙ₗ m) ≫ (λₗ ((Z.obj b).1 ⊙ₗ m)).hom) =
        (Z.obj b).1 ⊴ₗ (Functor.OplaxMonoidal.η F ⊵ₗ m ≫ (λₗ m).hom)
      have nat : (Z.obj b).1 ⊴ₗ Functor.OplaxMonoidal.η F ⊵ₗ m ≫
          (αₗ (Z.obj b).1 (𝟙_ H) m).inv ≫ ((Z.obj b).2.β (𝟙_ H)).hom ⊵ₗ m ≫
          (αₗ (𝟙_ H) (Z.obj b).1 m).hom =
          ((αₗ (Z.obj b).1 (F.obj (𝟙_ A)) m).inv ≫
            ((Z.obj b).2.β (F.obj (𝟙_ A))).hom ⊵ₗ m ≫
            (αₗ (F.obj (𝟙_ A)) (Z.obj b).1 m).hom) ≫
          Functor.OplaxMonoidal.η F ⊵ₗ ((Z.obj b).1 ⊙ₗ m) := by
        have h : (Z.obj b).1 ⊴ₗ Functor.OplaxMonoidal.η F ⊵ₗ m ≫
            (αₗ (Z.obj b).1 (𝟙_ H) m).inv =
            (αₗ (Z.obj b).1 (F.obj (𝟙_ A)) m).inv ≫
              ((Z.obj b).1 ◁ Functor.OplaxMonoidal.η F) ⊵ₗ m := by
          simp only [whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
        rw [reassoc_of% h, ← comp_actionHomLeft_assoc, HalfBraiding.naturality]
        simp only [comp_actionHomLeft, Category.assoc, actionHomLeft_action, Iso.hom_inv_id_assoc]
      have unit : ((Z.obj b).2.β (𝟙_ H)).hom = (ρ_ (Z.obj b).1).hom ≫ (λ_ (Z.obj b).1).inv := by
        have h := (Z.obj b).2.naturality (λ_ (𝟙_ H)).hom
        rw [HalfBraiding.monoidal] at h
        simp only [whiskerRight_id, id_whiskerLeft] at h
        have key : ((Z.obj b).1 ◁ (λ_ (𝟙_ H)).hom) ≫ ((Z.obj b).2.β (𝟙_ H)).hom =
            ((Z.obj b).1 ◁ (λ_ (𝟙_ H)).hom) ≫ ((Z.obj b).2.β (𝟙_ H)).hom ≫
            ((λ_ (Z.obj b).1).hom ≫ (ρ_ (Z.obj b).1).inv) ≫ ((Z.obj b).2.β (𝟙_ H)).hom := by
          conv_lhs => rw [h]
          monoidal
        have h' : ((λ_ (Z.obj b).1).hom ≫ (ρ_ (Z.obj b).1).inv) ≫
            ((Z.obj b).2.β (𝟙_ H)).hom = 𝟙 _ := by
          rw [← cancel_epi (((Z.obj b).1 ◁ (λ_ (𝟙_ H)).hom) ≫ ((Z.obj b).2.β (𝟙_ H)).hom),
            Category.comp_id]
          simpa only [Category.assoc] using key.symm
        calc ((Z.obj b).2.β (𝟙_ H)).hom
            = ((ρ_ (Z.obj b).1).hom ≫ (λ_ (Z.obj b).1).inv) ≫
                ((λ_ (Z.obj b).1).hom ≫ (ρ_ (Z.obj b).1).inv) ≫
                ((Z.obj b).2.β (𝟙_ H)).hom := by
              simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
          _ = _ := by rw [h', Category.comp_id]
      have e : (λ_ (Z.obj b).1).inv ⊵ₗ m ≫ (αₗ (𝟙_ H) (Z.obj b).1 m).hom ≫
          (λₗ ((Z.obj b).1 ⊙ₗ m)).hom = 𝟙 _ := by
        rw [← leftUnitor_actionHom, inv_hom_actionHomLeft]
      rw [← Category.assoc, ← nat, actionHomRight_comp, unit]
      simp only [Category.assoc] at e ⊢
      simp only [comp_actionHomLeft, rightUnitor_actionHom, Category.assoc, Iso.inv_hom_id_assoc]
      rw [e, Category.comp_id]
    triangle_right := fun a m => by
      show ((αₗ (Z.obj (𝟙_ B)).1 (F.obj a) m).inv ≫
          ((Z.obj (𝟙_ B)).2.β (F.obj a)).hom ⊵ₗ m ≫ (αₗ (F.obj a) (Z.obj (𝟙_ B)).1 m).hom) ≫
          F.obj a ⊴ₗ ((Z.map (𝟙 (𝟙_ B))).f ⊵ₗ m ≫ (Functor.OplaxMonoidal.η Z).f ⊵ₗ m ≫
            𝟙 (𝟙_ H) ⊵ₗ m ≫ (λₗ m).hom) =
        (Z.map (𝟙 (𝟙_ B))).f ⊵ₗ (F.obj a ⊙ₗ m) ≫ (Functor.OplaxMonoidal.η Z).f ⊵ₗ (F.obj a ⊙ₗ m) ≫
          𝟙 (𝟙_ H) ⊵ₗ (F.obj a ⊙ₗ m) ≫ (λₗ (F.obj a ⊙ₗ m)).hom
      have nat : (Functor.OplaxMonoidal.η Z).f ⊵ₗ (F.obj a ⊙ₗ m) ≫
          (αₗ (𝟙_ (Center H)).1 (F.obj a) m).inv ≫
          ((𝟙_ (Center H)).2.β (F.obj a)).hom ⊵ₗ m ≫
          (αₗ (F.obj a) (𝟙_ (Center H)).1 m).hom =
          ((αₗ (Z.obj (𝟙_ B)).1 (F.obj a) m).inv ≫
            ((Z.obj (𝟙_ B)).2.β (F.obj a)).hom ⊵ₗ m ≫
            (αₗ (F.obj a) (Z.obj (𝟙_ B)).1 m).hom) ≫
          F.obj a ⊴ₗ (Functor.OplaxMonoidal.η Z).f ⊵ₗ m := by
        rw [actionHomLeft_action_assoc, Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc,
          (Functor.OplaxMonoidal.η Z).comm]
        simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, Category.assoc, Iso.inv_hom_id,
          Category.comp_id]
      have core : (αₗ (𝟙_ H) (F.obj a) m).inv ≫
          ((λ_ (F.obj a)).hom ≫ (ρ_ (F.obj a)).inv) ⊵ₗ m ≫ (αₗ (F.obj a) (𝟙_ H) m).hom ≫
          F.obj a ⊴ₗ (λₗ m).hom = (λₗ (F.obj a ⊙ₗ m)).hom := by
        have e : (ρ_ (F.obj a)).inv ⊵ₗ m ≫ (αₗ (F.obj a) (𝟙_ H) m).hom ≫
            F.obj a ⊴ₗ (λₗ m).hom = 𝟙 _ := by
          rw [← rightUnitor_actionHom, inv_hom_actionHomLeft]
        rw [comp_actionHomLeft_assoc, e, Category.comp_id, leftUnitor_actionHom,
          Iso.inv_hom_id_assoc]
      simp only [Functor.map_id, Center.id_f, id_actionHomLeft, Category.id_comp,
        Category.assoc, actionHomRight_comp]
      rw [← reassoc_of% nat]
      congr 1
      erw [Category.id_comp, Category.id_comp]
      exact core }

end CategoryTheory.MonoidalCategory
