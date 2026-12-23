import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.SideActionExchange

/-!
# Acting twice and composing with two values

Composing a cell with two values of actions, regrouped by the associator and the tensor
constraints, is acting twice.

## Main results

* `BraidedDualizability.BrTensModel.SideAction.Mul.σ_inv_assoc`: two values on the left;
* `BraidedDualizability.BrTensModel.SideAction.Mul.σ'_inv_assoc`: two values on the right;
* `BraidedDualizability.BrTensModel.SideAction.Commute.σ_inv_σ'_inv`: one value on each side;
* `BraidedDualizability.BrTensModel.SideAction.σ_inv_naturality`,
  `BraidedDualizability.BrTensModel.SideAction.σ'_inv_naturality`: naturality;
* `BraidedDualizability.BrTensModel.SideAction.σ_inv_unit`,
  `BraidedDualizability.BrTensModel.SideAction.σ'_inv_unit`: the value of the unit.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {B : Collage k Q}
  {A A' : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} A']
  [MonoidalCategory A']

namespace SideAction

variable {S : SideAction B A} {p q r : Q}

/-- The value of the unit on the left is the unit isomorphism. -/
theorem σ_inv_unit (g : p ≤ q) (m : B.Cell p q g) :
    (S.σ g (𝟙_ A) m).inv ≫ B.mulRight le_rfl g (S.ε p).inv m ≫ (B.lu g m).hom =
      (S.j g m).hom := by
  rw [Iso.inv_comp_eq]
  have e := S.σ_tensorUnit g m
  rw [← cancel_mono (S.j g m).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id] at e
  rw [← e, ← Collage.mulRight_comp_assoc, Iso.inv_hom_id]
  exact (congrArg (· ≫ _) (NatTrans.congr_app ((B.comp le_rfl g).map_id _) m)).trans
    (Category.id_comp _)

/-- The value of the unit on the right is the unit isomorphism. -/
theorem σ'_inv_unit (g : p ≤ q) (m : B.Cell p q g) :
    (S.σ' g (𝟙_ A) m).inv ≫ B.mulLeft g le_rfl m (S.ε q).inv ≫ (B.ru g m).hom =
      (S.j g m).hom := by
  rw [Iso.inv_comp_eq]
  have e := S.σ'_tensorUnit g m
  rw [← cancel_mono (S.j g m).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id] at e
  rw [← e, ← Collage.mulLeft_comp_assoc, Iso.inv_hom_id]
  exact (congrArg (· ≫ _) (((B.comp g le_rfl).obj m).map_id _)).trans (Category.id_comp _)

/-- Replacing an acted cell by a composite with a value is natural. -/
theorem σ_inv_naturality (g : p ≤ q) {x x' : A} (f : x ⟶ x') {m m' : B.Cell p q g}
    (φ : m ⟶ m') :
    S.map g f φ ≫ (S.σ g x' m').inv =
      (S.σ g x m).inv ≫ B.mulHom le_rfl g ((S.at₀ p).map f) φ := by
  rw [Iso.comp_inv_eq, Category.assoc, S.σ_naturality, Iso.inv_hom_id_assoc]

/-- Replacing an acted cell by a composite with a value is natural. -/
theorem σ'_inv_naturality (g : p ≤ q) {x x' : A} (f : x ⟶ x') {m m' : B.Cell p q g}
    (φ : m ⟶ m') :
    S.map g f φ ≫ (S.σ' g x' m').inv =
      (S.σ' g x m).inv ≫ B.mulHom g le_rfl φ ((S.at₀ q).map f) := by
  rw [Iso.comp_inv_eq, Category.assoc, S.σ'_naturality, Iso.inv_hom_id_assoc]

namespace Mul

variable {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a} (M : S.Mul br)

/-- Two values on the left act in turn. -/
theorem σ_inv_assoc (hbr : (br (𝟙_ A) (𝟙_ A)).hom = 𝟙 _) (g : p ≤ q) (x y : A)
    (m : B.Cell p q g) :
    (S.σ g (x ⊗ y) m).inv ≫ B.mulRight le_rfl g (S.μ p x y).inv m ≫
        (B.assoc le_rfl le_rfl g ((S.at₀ p).obj x) ((S.at₀ p).obj y) m).hom =
      (M.κ g x y m).inv ≫ S.map g (𝟙 x) (S.σ g y m).inv ≫
        (S.σ g x (B.mul le_rfl g ((S.at₀ p).obj y) m)).inv := by
  have n := S.σ_naturality g (𝟙 x) (S.σ g y m).hom
  rw [CategoryTheory.Functor.map_id, Collage.mulHom_id_left] at n
  have e : B.mulRight le_rfl g (S.μ p x y).hom m ≫ (S.σ g (x ⊗ y) m).hom =
      (B.assoc le_rfl le_rfl g ((S.at₀ p).obj x) ((S.at₀ p).obj y) m).hom ≫
        (S.σ g x (B.mul le_rfl g ((S.at₀ p).obj y) m)).hom ≫ S.map g (𝟙 x) (S.σ g y m).hom ≫
          (M.κ g x y m).hom := by
    rw [S.μ_σ, ← M.σ_κ hbr, reassoc_of% n]
  have e' : (B.mulIso le_rfl g (S.μ p x y) (Iso.refl m) ≪≫ S.σ g (x ⊗ y) m) =
      (B.assoc le_rfl le_rfl g ((S.at₀ p).obj x) ((S.at₀ p).obj y) m ≪≫
        S.σ g x (B.mul le_rfl g ((S.at₀ p).obj y) m) ≪≫
          S.mapIso g (Iso.refl x) (S.σ g y m) ≪≫ M.κ g x y m) := by
    refine Iso.ext ?_
    simpa [Collage.mulIso_hom, Collage.mulHom_id_right] using e
  have e'' := congrArg Iso.inv e'
  simp only [Iso.trans_inv, Category.assoc] at e''
  have hm : (B.mulIso le_rfl g (S.μ p x y) (Iso.refl m)).inv =
      B.mulRight le_rfl g (S.μ p x y).inv m := B.mulHom_id_right _ _ _ _
  rw [← hm, reassoc_of% e'']
  simp [mapIso]

/-- Two values on the right act in turn, the second first. -/
theorem σ'_inv_assoc (g : p ≤ q) (x y : A) (m : B.Cell p q g) :
    S.map g (𝟙 x) (S.σ' g y m).inv ≫
        (S.σ' g x (B.mul g le_rfl m ((S.at₀ q).obj y))).inv ≫
          (B.assoc g le_rfl le_rfl m ((S.at₀ q).obj y) ((S.at₀ q).obj x)).hom ≫
            B.mulLeft g le_rfl m (S.μ q y x).hom =
      (M.κ g x y m).hom ≫ S.map g (br x y).hom (𝟙 m) ≫ (S.σ' g (y ⊗ x) m).inv := by
  have n := S.σ'_naturality g (𝟙 x) (S.σ' g y m).hom
  rw [CategoryTheory.Functor.map_id, Collage.mulHom_id_right] at n
  have e : (S.σ' g x (B.mul g le_rfl m ((S.at₀ q).obj y))).hom ≫
      S.map g (𝟙 x) (S.σ' g y m).hom ≫ (M.κ g x y m).hom ≫ S.map g (br x y).hom (𝟙 m) =
        (B.assoc g le_rfl le_rfl m ((S.at₀ q).obj y) ((S.at₀ q).obj x)).hom ≫
          B.mulLeft g le_rfl m (S.μ q y x).hom ≫ (S.σ' g (y ⊗ x) m).hom := by
    rw [← S.σ'_μ, ← M.σ'_κ g x y m, reassoc_of% n]
  rw [← cancel_mono (S.σ' g (y ⊗ x) m).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← e, Iso.inv_hom_id_assoc]
  simp [map, bimap_comp_assoc]

end Mul

namespace Commute

variable {T : SideAction B A'} (C : Commute S T)

/-- A value on either side act in turn. -/
theorem σ_inv_σ'_inv (g : p ≤ q) (x : A) (z : A') (m : B.Cell p q g) :
    T.map g (𝟙 z) (S.σ g x m).inv ≫
        (T.σ' g z (B.mul le_rfl g ((S.at₀ p).obj x) m)).inv ≫
          (B.assoc le_rfl g le_rfl ((S.at₀ p).obj x) m ((T.at₀ q).obj z)).hom =
      (C.c g x z m).hom ≫ S.map g (𝟙 x) (T.σ' g z m).inv ≫
        (S.σ g x (B.mul g le_rfl m ((T.at₀ q).obj z))).inv := by
  have n := S.σ_naturality g (𝟙 x) (T.σ' g z m).hom
  rw [CategoryTheory.Functor.map_id, Collage.mulHom_id_left] at n
  have e : (B.assoc le_rfl g le_rfl ((S.at₀ p).obj x) m ((T.at₀ q).obj z)).hom ≫
      (S.σ g x (B.mul g le_rfl m ((T.at₀ q).obj z))).hom ≫ S.map g (𝟙 x) (T.σ' g z m).hom =
        (T.σ' g z (B.mul le_rfl g ((S.at₀ p).obj x) m)).hom ≫
          T.map g (𝟙 z) (S.σ g x m).hom ≫ (C.c g x z m).hom := by
    rw [C.σ'_σ_c, n]
  rw [← cancel_mono (S.σ g x (B.mul g le_rfl m ((T.at₀ q).obj z)) ≪≫
    S.mapIso g (Iso.refl x) (T.σ' g z m)).hom]
  simp only [Iso.trans_hom, mapIso_hom, Iso.refl_hom, Category.assoc, e, Iso.inv_hom_id_assoc]
  simp [map, bimap_comp, bimap_comp_assoc]

end Commute

end SideAction

end BraidedDualizability.BrTensModel

end
