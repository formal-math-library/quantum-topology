import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.SideActionCentral

/-!
# Commuting actions on a collage

Two actions on a collage commute when acting by one after the other may be exchanged, compatibly
with both comparisons and both units. Then the values of either cross those of the other inversely
to the crossing of the other.

## Main definitions

* `BraidedDualizability.BrTensModel.SideAction.Commute`: commuting actions;
* `BraidedDualizability.BrTensModel.SideAction.Commute.symm`: the same with the actions exchanged.

## Main results

* `BraidedDualizability.BrTensModel.SideAction.Commute.σ_obj`: composing a value with a cell
  acted on by the other action;
* `BraidedDualizability.BrTensModel.SideAction.Commute.cross_cross`: the values centralize each
  other.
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

/-- The unit composed with a value is acting on the right unitor. -/
theorem σ_unit (S : SideAction B A) (p : Q) (x : A) :
    (S.σ le_rfl x (B.unit p)).hom = (B.ru le_rfl ((S.at₀ p).obj x)).hom := by
  rw [σ_hom, collage_lu_unit, tl, Θ, Collage.mulHom_id_left]
  exact S.Φ_ru le_rfl x (B.unit p)

/-- Two actions commute. -/
structure Commute (S : SideAction B A) (T : SideAction B A') where
  /-- The exchange of the two actions. -/
  c : ∀ {p q : Q} (g : p ≤ q) (x : A) (z : A') (m : B.Cell p q g),
    T.obj g z (S.obj g x m) ≅ S.obj g x (T.obj g z m)
  /-- The exchange is natural. -/
  c_naturality : ∀ {p q : Q} (g : p ≤ q) {x x' : A} (f : x ⟶ x') {z z' : A'} (f' : z ⟶ z')
    {m m' : B.Cell p q g} (φ : m ⟶ m'),
    T.map g f' (S.map g f φ) ≫ (c g x' z' m').hom = (c g x z m).hom ≫ S.map g f (T.map g f' φ)
  /-- The exchange respects the comparisons. -/
  c_Φ : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (x y : A) (z w : A') (m : B.Cell p q g)
    (n : B.Cell q r g'),
    (T.Φ g g' z (S.obj g x m) w (S.obj g' y n)).hom ≫
        T.map (g.trans g') (𝟙 (z ⊗ w)) (S.Φ g g' x m y n).hom ≫
          (c (g.trans g') (x ⊗ y) (z ⊗ w) (B.mul g g' m n)).hom =
      B.mulHom g g' (c g x z m).hom (c g' y w n).hom ≫
        (S.Φ g g' x (T.obj g z m) y (T.obj g' w n)).hom ≫
          S.map (g.trans g') (𝟙 (x ⊗ y)) (T.Φ g g' z m w n).hom
  /-- Exchanging with the unit of the first action. -/
  c_unit_left : ∀ {p q : Q} (g : p ≤ q) (z : A') (m : B.Cell p q g),
    (c g (𝟙_ A) z m).hom ≫ (S.j g (T.obj g z m)).hom = T.map g (𝟙 z) (S.j g m).hom
  /-- Exchanging with the unit of the second action. -/
  c_unit_right : ∀ {p q : Q} (g : p ≤ q) (x : A) (m : B.Cell p q g),
    (c g x (𝟙_ A') m).hom ≫ S.map g (𝟙 x) (T.j g m).hom = (T.j g (S.obj g x m)).hom

namespace Commute

variable {S : SideAction B A} {T : SideAction B A'} (C : Commute S T) {p q r : Q}

/-- The exchange read backwards. -/
def symm : Commute T S where
  c g z x m := (C.c g x z m).symm
  c_naturality g _ _ f' _ _ f _ _ φ := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, C.c_naturality,
      Iso.inv_hom_id_assoc]
  c_Φ g g' z w x y m n := by
    simp only [Iso.symm_hom]
    rw [← cancel_mono (C.c (g.trans g') (x ⊗ y) (z ⊗ w) (B.mul g g' m n)).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [C.c_Φ g g' x y z w m n, Collage.mulHom_comp_assoc, Iso.inv_hom_id, Iso.inv_hom_id,
      Collage.mulHom_id, Category.id_comp]
  c_unit_left g x m := by
    rw [Iso.symm_hom, Iso.inv_comp_eq, C.c_unit_right]
  c_unit_right g z m := by
    rw [Iso.symm_hom, Iso.inv_comp_eq, C.c_unit_left]

/-- The exchange respects the comparisons followed by morphisms. -/
theorem c_Θ (g : p ≤ q) (g' : q ≤ r) {x y xy : A} {z w zw : A'} (v : x ⊗ y ⟶ xy)
    (v' : z ⊗ w ⟶ zw) {m : B.Cell p q g} {n : B.Cell q r g'} {o : B.Cell p r (g.trans g')}
    (φ : B.mul g g' m n ⟶ o) :
    T.Θ g g' v' (S.Θ g g' v φ) ≫ (C.c (g.trans g') xy zw o).hom =
      B.mulHom g g' (C.c g x z m).hom (C.c g' y w n).hom ≫ S.Θ g g' v (T.Θ g g' v' φ) := by
  have e : T.map (g.trans g') v' ((S.Φ g g' x m y n).hom ≫ S.map (g.trans g') v φ) =
      T.map (g.trans g') (𝟙 (z ⊗ w)) (S.Φ g g' x m y n).hom ≫
        T.map (g.trans g') v' (S.map (g.trans g') v φ) := by
    simp [SideAction.map, bimap_comp]
  have e' : S.map (g.trans g') v ((T.Φ g g' z m w n).hom ≫ T.map (g.trans g') v' φ) =
      S.map (g.trans g') (𝟙 (x ⊗ y)) (T.Φ g g' z m w n).hom ≫
        S.map (g.trans g') v (T.map (g.trans g') v' φ) := by
    simp [SideAction.map, bimap_comp]
  simp only [Θ, e, e', Category.assoc]
  rw [C.c_naturality (g.trans g') v v' φ, reassoc_of% (C.c_Φ g g' x y z w m n)]

/-- Composing a value with a cell acted on by the other action. -/
theorem σ_obj (g : p ≤ q) (x : A) (z : A') (m : B.Cell p q g) :
    (S.σ g x (T.obj g z m)).hom = T.tr le_rfl g z (S.σ g x m).hom ≫ (C.c g x z m).hom := by
  have u₁ : (T.j le_rfl (S.obj le_rfl x (B.unit p))).inv ≫
      (C.c le_rfl x (𝟙_ A') (B.unit p)).hom = S.map le_rfl (𝟙 x) (T.j le_rfl (B.unit p)).inv := by
    rw [← cancel_mono (S.mapIso le_rfl (Iso.refl x) (T.j le_rfl (B.unit p))).hom, Category.assoc,
      mapIso_hom, Iso.refl_hom, C.c_unit_right]
    simp [SideAction.map, bimap_comp]
  have u₂ : T.map g (𝟙 z) (S.j g m).inv ≫ (C.c g (𝟙_ A) z m).hom = (S.j g (T.obj g z m)).inv := by
    rw [← cancel_mono (S.j g (T.obj g z m)).hom, Category.assoc, C.c_unit_left]
    simp [SideAction.map, bimap_comp]
  have e : T.tr le_rfl g z (S.σ g x m).hom =
      B.mulHom le_rfl g (T.j le_rfl (S.obj le_rfl x (B.unit p))).inv
          (T.map g (𝟙 z) (S.j g m).inv) ≫
        T.Θ le_rfl g (λ_ z).hom (S.Θ le_rfl g (ρ_ x).hom (B.lu g m).hom) := by
    have n := T.Θ_naturality le_rfl g (λ_ z).hom (λ_ z).hom (f := 𝟙 (𝟙_ A')) (f' := 𝟙 z)
      (e := 𝟙 z) (by simp) (a := 𝟙 (S.obj le_rfl x (B.unit p))) (b := (S.j g m).inv)
      (c := 𝟙 _) (φ := (S.σ g x m).hom)
      (φ' := S.Θ le_rfl g (ρ_ x).hom (B.lu g m).hom) (Category.comp_id _).symm
    simp only [SideAction.map, bimap_id, Category.comp_id] at n
    rw [tr, ← n, Collage.mulHom_comp_assoc]
    simp only [SideAction.map, Category.id_comp]
    erw [bimap_id, Category.comp_id]
    rfl
  rw [e]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  erw [C.c_Θ le_rfl g (ρ_ x).hom (λ_ z).hom (B.lu g m).hom]
  change S.tl le_rfl g x (B.lu g (T.obj g z m)).hom = _
  rw [tl, ← T.Φ_lu g z m]
  erw [Collage.mulHom_comp_assoc]
  rw [u₁, u₂]
  have n := S.Θ_naturality le_rfl g (ρ_ x).hom (ρ_ x).hom (f := 𝟙 x) (f' := 𝟙 (𝟙_ A))
    (e := 𝟙 x) (by simp) (a := (T.j le_rfl (B.unit p)).inv) (b := 𝟙 (T.obj g z m))
    (c := 𝟙 _) (φ' := T.Θ le_rfl g (λ_ z).hom (B.lu g m).hom)
    (φ := B.mulRight le_rfl g (T.j le_rfl (B.unit p)).inv (T.obj g z m) ≫
      T.Θ le_rfl g (λ_ z).hom (B.lu g m).hom) (by simp [Collage.mulHom_id_right])
  simp only [SideAction.map, bimap_id, Category.comp_id] at n
  rw [show (T.Φ le_rfl g (𝟙_ A') (B.unit p) z m).hom ≫ T.map g (λ_ z).hom (B.lu g m).hom =
      T.Θ le_rfl g (λ_ z).hom (B.lu g m).hom from rfl, ← n, Collage.mulHom_comp_assoc]
  simp [SideAction.map]

include C in
/-- The values centralize each other. -/
theorem cross_cross (p : Q) (x : A) (z : A') :
    (S.cross le_rfl x ((T.at₀ p).obj z)).hom ≫ (T.cross le_rfl z ((S.at₀ p).obj x)).hom = 𝟙 _ := by
  have e₁ : (S.σ le_rfl x ((T.at₀ p).obj z)).hom =
      (T.σ' le_rfl z ((S.at₀ p).obj x)).hom ≫ (C.c le_rfl x z (B.unit p)).hom := by
    rw [show (S.σ le_rfl x ((T.at₀ p).obj z)).hom = _ from C.σ_obj le_rfl x z (B.unit p),
      S.σ_unit, σ'_hom]
    rfl
  have e₂ : (T.σ le_rfl z ((S.at₀ p).obj x)).hom =
      (S.σ' le_rfl x ((T.at₀ p).obj z)).hom ≫ (C.c le_rfl x z (B.unit p)).inv := by
    rw [show (T.σ le_rfl z ((S.at₀ p).obj x)).hom = _ from C.symm.σ_obj le_rfl z x (B.unit p),
      T.σ_unit, σ'_hom]
    rfl
  rw [← cancel_mono (T.σ' le_rfl z ((S.at₀ p).obj x)).hom]
  simp only [cross, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.id_comp]
  rw [e₁, e₂]
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.comp_id _))
  congr 1
  erw [Iso.inv_hom_id_assoc, Iso.hom_inv_id]

end Commute

end SideAction

end BraidedDualizability.BrTensModel

end
