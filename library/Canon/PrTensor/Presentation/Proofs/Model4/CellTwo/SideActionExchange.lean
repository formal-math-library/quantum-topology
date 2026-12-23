import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.SideActionSystem
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CentralLaws

/-!
# Acting and composing with values

Composing with the values of an action intertwines the tensor constraint with acting twice, the
units with the unit of the collage, and exchanging middle factors with the comparison of the
action. So the exchanges of the central system of an action are conjugate to its comparison.

## Main results

* `BraidedDualizability.BrTensModel.SideAction.μ_σ`, `SideAction.σ'_μ`: values of tensor products;
* `BraidedDualizability.BrTensModel.SideAction.σ_tensorUnit`, `SideAction.σ'_tensorUnit`: the
  unit;
* `BraidedDualizability.BrTensModel.SideAction.middle_σ`, `SideAction.middle_σ'`: exchanges are
  conjugate to the comparison;
* `BraidedDualizability.BrTensModel.SideAction.Mul.system_leftExchange`,
  `SideAction.Mul.system_rightExchange`: the same for the exchanges of the central system;
* `BraidedDualizability.BrTensModel.SideAction.Commute.σ'_σ_c`: two actions.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

open Bicategory in
/-- An exchange of middle factors regrouped to the left. -/
theorem middleExchange_regroup_left {W : Type*} [Bicategory W] {a b c c' d e : W} (f : a ⟶ b)
    {g : b ⟶ c} {h : c ⟶ d} {g' : b ⟶ c'} {h' : c' ⟶ d} (γ : g ≫ h ⟶ g' ≫ h') (i : d ⟶ e) :
    middleExchange f γ i ≫ (α_ (f ≫ g') h' i).inv ≫ (α_ f g' h').hom ▷ i =
      (α_ (f ≫ g) h i).inv ≫ ((α_ f g h).hom ≫ f ◁ γ) ▷ i := by
  unfold middleExchange
  bicategory

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {B : Collage k Q}
  {A A' : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} A']
  [MonoidalCategory A']

namespace SideAction

variable (S : SideAction B A) {p q r : Q}

/-- A value of a tensor product composed with a cell is acting by the factors in turn. -/
theorem μ_σ (g : p ≤ q) (x y : A) (m : B.Cell p q g) :
    B.mulRight le_rfl g (S.μ p x y).hom m ≫ (S.σ g (x ⊗ y) m).hom =
      (B.assoc le_rfl le_rfl g ((S.at₀ p).obj x) ((S.at₀ p).obj y) m).hom ≫
        B.mulLeft le_rfl g ((S.at₀ p).obj x) (S.σ g y m).hom ≫
          S.Θ le_rfl g (𝟙 (x ⊗ y)) (B.lu g m).hom := by
  have t := S.Θ_tl le_rfl le_rfl g (B.lu le_rfl (B.unit p)).hom (B.lu g m).hom (B.lu g m).hom
    (B.lu g m).hom (by
      rw [collage_lu_unit]
      exact ((reassoc_of% (B.triangle le_rfl g (B.unit p) m)) _).symm) (𝟙 (x ⊗ y))
  rw [← S.μ_hom, ← S.σ_hom, ← S.σ_hom] at t
  exact t

/-- A cell composed with a value of a tensor product is acting by the factors in turn. -/
theorem σ'_μ (g : p ≤ q) (x y : A) (m : B.Cell p q g) :
    B.mulRight g le_rfl (S.σ' g x m).hom ((S.at₀ q).obj y) ≫
        S.Θ g le_rfl (𝟙 (x ⊗ y)) (B.ru g m).hom =
      (B.assoc g le_rfl le_rfl m ((S.at₀ q).obj x) ((S.at₀ q).obj y)).hom ≫
        B.mulLeft g le_rfl m (S.μ q x y).hom ≫ (S.σ' g (x ⊗ y) m).hom := by
  have t := S.tr_Θ g le_rfl le_rfl (B.ru g m).hom (B.ru g m).hom (B.lu le_rfl (B.unit q)).hom
    (B.ru g m).hom ((reassoc_of% (B.triangle g le_rfl m (B.unit q))) _).symm (𝟙 (x ⊗ y))
  rw [← S.σ'_hom, ← S.σ'_hom, ← S.μ_hom] at t
  exact t

/-- The value of the unit composed with a cell is the unit composed with it. -/
theorem σ_tensorUnit (g : p ≤ q) (m : B.Cell p q g) :
    B.mulRight le_rfl g (S.ε p).hom m ≫ (S.σ g (𝟙_ A) m).hom =
      (B.lu g m).hom ≫ (S.j g m).inv := by
  rw [S.j_inv_mul le_rfl g (B.lu g m).hom, σ_hom, tl, ← unitors_equal,
    ← Collage.mulHom_id_right]
  erw [Collage.mulHom_comp_assoc, Category.id_comp]
  exact congrArg (fun u ↦ B.mulHom le_rfl g u _ ≫ _) (Category.comp_id _)

/-- A cell composed with the value of the unit is composed with the unit. -/
theorem σ'_tensorUnit (g : p ≤ q) (m : B.Cell p q g) :
    B.mulLeft g le_rfl m (S.ε q).hom ≫ (S.σ' g (𝟙_ A) m).hom =
      (B.ru g m).hom ≫ (S.j g m).inv := by
  rw [S.j_inv_mul g le_rfl (B.ru g m).hom, σ'_hom, tr,
    ← Collage.mulHom_id_left]
  erw [Collage.mulHom_comp_assoc, Category.id_comp]
  exact congrArg (fun u ↦ B.mulHom g le_rfl _ u ≫ _) (Category.comp_id _)

/-- The exchange of middle factors along a crossing is conjugate to the comparison. -/
theorem middle_σ (g : p ≤ q) (g' : q ≤ r) (x y : A) (m : B.Cell p q g) (n : B.Cell q r g') :
    (middleIso ((S.at₀ p).obj x) (S.cross g y m) n).hom ≫
        B.mulHom g g' (S.σ g x m).hom (S.σ g' y n).hom ≫ (S.Φ g g' x m y n).hom =
      B.mulRight le_rfl (g.trans g') (S.μ p x y).hom (B.mul g g' m n) ≫
        (S.σ (g.trans g') (x ⊗ y) (B.mul g g' m n)).hom := by
  have t := S.tl_Θ le_rfl g g' (B.lu g m).hom (𝟙 (B.mul g g' m n)) (𝟙 (B.mul g g' m n))
    (B.lu (g.trans g') (B.mul g g' m n)).hom
    (by
      rw [Category.comp_id, ← B.assoc_lu g g' m n]
      simp [Collage.mulLeft]) (𝟙 (x ⊗ y))
  rw [← S.σ_hom] at t
  have hΦ : S.Θ g g' (𝟙 (x ⊗ y)) (𝟙 (B.mul g g' m n)) = (S.Φ g g' x m y n).hom := by
    simp [Θ, map]
  rw [show B.mulHom g g' (S.σ g x m).hom (S.σ g' y n).hom =
      B.mulLeft g g' (B.mul le_rfl g ((S.at₀ p).obj x) m) (S.σ g' y n).hom ≫
        B.mulRight g g' (S.σ g x m).hom (S.obj g' y n) from (B.exchange g g' _ _).symm,
    ← hΦ]
  simp only [Category.assoc]
  erw [t]
  rw [S.μ_σ]
  simp only [middleIso, Iso.trans_hom, Iso.symm_hom, Collage.mulIso_hom, Iso.refl_hom,
    Collage.mulHom_id_left, Category.assoc, Collage.mulHom_id_right]
  have n₁ := B.assoc_naturality_right le_rfl g g' ((S.at₀ p).obj x) m (S.σ g' y n).hom
  erw [reassoc_of% n₁, Iso.inv_hom_id_assoc]
  erw [← Collage.mulLeft_comp_assoc, ← Collage.mulLeft_comp_assoc]
  congr 2
  simp only [Category.assoc]
  rw [← S.σ'_σ g g' y m n, ← Collage.mulRight_comp_assoc]
  have e : (S.cross g y m).hom ≫ (S.σ' g y m).hom = (S.σ g y m).hom := by
    simp [cross]
  rw [e, S.σ_mul g g' y m n, Iso.inv_hom_id_assoc]

/-- The exchange of middle factors along an inverse crossing is conjugate to the comparison. -/
theorem middle_σ' (g : p ≤ q) (g' : q ≤ r) (x y : A) (m : B.Cell p q g) (n : B.Cell q r g') :
    (middleIso m (S.cross g' x n).symm ((S.at₀ r).obj y)).hom ≫
        B.mulHom g g' (S.σ' g x m).hom (S.σ' g' y n).hom ≫ (S.Φ g g' x m y n).hom =
      B.mulLeft (g.trans g') le_rfl (B.mul g g' m n) (S.μ r x y).hom ≫
        (S.σ' (g.trans g') (x ⊗ y) (B.mul g g' m n)).hom := by
  have t := S.tl_Θ g g' le_rfl (𝟙 (B.mul g g' m n)) (B.ru (g.trans g') (B.mul g g' m n)).hom
    (B.ru g' n).hom (𝟙 (B.mul g g' m n))
    (by
      rw [Category.comp_id, B.assoc_ru g g' m n]
      simp [Collage.mulRight]) (𝟙 (x ⊗ y))
  rw [← S.σ'_hom] at t
  have hΦ : S.Θ g g' (𝟙 (x ⊗ y)) (𝟙 (B.mul g g' m n)) = (S.Φ g g' x m y n).hom := by
    simp [Θ, map]
  have e₀ := S.σ'_μ (g.trans g') x y (B.mul g g' m n)
  have e : B.mulLeft (g.trans g') le_rfl (B.mul g g' m n) (S.μ r x y).hom ≫
        (S.σ' (g.trans g') (x ⊗ y) (B.mul g g' m n)).hom =
      (B.assoc (g.trans g') le_rfl le_rfl _ _ _).inv ≫
        B.mulRight (g.trans g') le_rfl (S.σ' (g.trans g') x (B.mul g g' m n)).hom
          ((S.at₀ r).obj y) ≫ S.Θ (g.trans g') le_rfl (𝟙 (x ⊗ y)) (B.ru (g.trans g') _).hom := by
    rw [e₀, Iso.inv_hom_id_assoc]
  have t' : B.mulLeft g g' (S.obj g x m) (S.σ' g' y n).hom ≫ (S.Φ g g' x m y n).hom =
      (B.assoc g g' le_rfl (S.obj g x m) n ((S.at₀ r).obj y)).inv ≫
        B.mulRight (g.trans g') le_rfl (S.tl g g' x (𝟙 (B.mul g g' m n))) ((S.at₀ r).obj y) ≫
          S.Θ (g.trans g') le_rfl (𝟙 (x ⊗ y)) (B.ru (g.trans g') _).hom := by
    erw [t, Iso.inv_hom_id_assoc]
    rw [hΦ]
    rfl
  rw [e, Collage.mulHom, Category.assoc, t']
  have n₁ : B.mulRight g g' (S.σ' g x m).hom (B.mul g' le_rfl n ((S.at₀ r).obj y)) ≫
      (B.assoc g g' le_rfl (S.obj g x m) n ((S.at₀ r).obj y)).inv =
    (B.assoc g g' le_rfl _ n ((S.at₀ r).obj y)).inv ≫
      B.mulRight (g.trans g') le_rfl (B.mulRight g g' (S.σ' g x m).hom n) ((S.at₀ r).obj y) := by
    rw [Iso.comp_inv_eq, Category.assoc, B.assoc_naturality_left g g' le_rfl, Iso.inv_hom_id_assoc]
  rw [reassoc_of% n₁]
  erw [← Collage.mulRight_comp_assoc, S.σ'_σ g g' x m n]
  have c : (middleIso m (S.cross g' x n).symm ((S.at₀ r).obj y)).hom ≫
      (B.assoc g g' le_rfl (B.mul g le_rfl m ((S.at₀ q).obj x)) n ((S.at₀ r).obj y)).inv ≫
        B.mulRight (g.trans g') le_rfl (B.assoc g le_rfl g' m ((S.at₀ q).obj x) n).hom
          ((S.at₀ r).obj y) =
      (B.assoc (g.trans g') le_rfl le_rfl (B.mul g g' m n) _ _).inv ≫
        B.mulRight (g.trans g') le_rfl
          ((B.assoc g g' le_rfl m n ((S.at₀ r).obj x)).hom ≫
            B.mulLeft g g' m (S.cross g' x n).inv) ((S.at₀ r).obj y) := by
    rw [middleIso_hom]
    exact middleExchange_regroup_left (W := CollagePoints B) (cellArrow m)
      (g := cellArrow n) (h := cellArrow ((S.at₀ r).obj x))
      (g' := cellArrow ((S.at₀ q).obj x)) (h' := cellArrow n)
      (S.cross g' x n).inv (cellArrow ((S.at₀ r).obj y))
  rw [B.mulRight_comp]
  refine Eq.trans (congrArg ((middleIso m (S.cross g' x n).symm ((S.at₀ r).obj y)).hom ≫ ·)
    (congrArg ((B.assoc g g' le_rfl (B.mul g le_rfl m ((S.at₀ q).obj x)) n
      ((S.at₀ r).obj y)).inv ≫ ·) (Category.assoc _ _ _))) ?_
  refine ((reassoc_of% c) _).trans ?_
  congr 1
  erw [← Collage.mulRight_comp_assoc]
  congr 2
  have e' : (S.cross g' x n).inv ≫ (S.σ g' x n).hom = (S.σ' g' x n).hom := by
    simp [cross]
  rw [Category.assoc, ← Collage.mulLeft_comp_assoc, e', S.σ'_mul g g' x m n]

namespace Mul

variable {S} [Preadditive A] [Linear k A] {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a} (M : S.Mul br)
  (hbr : (br (𝟙_ A) (𝟙_ A)).hom = 𝟙 _) (hS : ∀ p, IsCocontinuousLinear k (S.at₀ p))

/-- The exchange on the left is conjugate to the comparison. -/
theorem system_leftExchange (g : p ≤ q) (g' : q ≤ r) (x y : A) (m : B.Cell p q g)
    (n : B.Cell q r g') :
    ((M.system hbr hS).leftExchange g g' x y m n).hom ≫
        B.mulHom g g' (S.σ g x m).hom (S.σ g' y n).hom ≫ (S.Φ g g' x m y n).hom =
      (S.σ (g.trans g') (x ⊗ y) (B.mul g g' m n)).hom := by
  change (B.mulHom le_rfl (g.trans g') (S.μ p x y).inv (𝟙 _) ≫
    (middleIso ((S.at₀ p).obj x) (S.cross g y m) n).hom) ≫ _ = _
  erw [Category.assoc, S.middle_σ g g' x y m n]
  rw [Collage.mulHom_id_right, ← Collage.mulRight_comp_assoc, Iso.inv_hom_id]
  simp [Collage.mulRight]

/-- The exchange on the right is conjugate to the comparison. -/
theorem system_rightExchange (g : p ≤ q) (g' : q ≤ r) (x y : A) (m : B.Cell p q g)
    (n : B.Cell q r g') :
    ((M.system hbr hS).rightExchange g g' m n x y).hom ≫
        B.mulHom g g' (S.σ' g x m).hom (S.σ' g' y n).hom ≫ (S.Φ g g' x m y n).hom =
      (S.σ' (g.trans g') (x ⊗ y) (B.mul g g' m n)).hom := by
  change (B.mulHom (g.trans g') le_rfl (𝟙 _) (S.μ r x y).inv ≫
    (middleIso m (S.cross g' x n).symm ((S.at₀ r).obj y)).hom) ≫ _ = _
  erw [Category.assoc, S.middle_σ' g g' x y m n]
  rw [Collage.mulHom_id_left, ← Collage.mulLeft_comp_assoc, Iso.inv_hom_id]
  simp [Collage.mulLeft]

end Mul

namespace Commute

variable {S} {T : SideAction B A'} (C : Commute S T)

/-- Composing with values of both actions, in either order. -/
theorem σ'_σ_c (g : p ≤ q) (x : A) (z : A') (m : B.Cell p q g) :
    (T.σ' g z (B.mul le_rfl g ((S.at₀ p).obj x) m)).hom ≫
        T.map g (𝟙 z) (S.σ g x m).hom ≫ (C.c g x z m).hom =
      (B.assoc le_rfl g le_rfl ((S.at₀ p).obj x) m ((T.at₀ q).obj z)).hom ≫
        B.mulLeft le_rfl g ((S.at₀ p).obj x) (T.σ' g z m).hom ≫
          (S.σ g x (T.obj g z m)).hom := by
  have e : T.tr le_rfl g z (𝟙 (B.mul le_rfl g ((S.at₀ p).obj x) m)) ≫
      T.map g (𝟙 z) (S.σ g x m).hom = T.tr le_rfl g z (S.σ g x m).hom := by
    rw [tr, tr, Category.assoc, T.Θ_map, Category.comp_id, Category.id_comp]
  rw [C.σ_obj, ← e, ← T.σ'_mul le_rfl g z ((S.at₀ p).obj x) m]
  simp only [Category.assoc]

end Commute

end SideAction

end BraidedDualizability.BrTensModel

end
