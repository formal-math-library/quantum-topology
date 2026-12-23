import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.SideActionCentral
import Canon.PrTensor.Presentation.Proofs.Model4.Product.MidSwap

/-!
# Multiplicative actions on a collage

An action on a collage is multiplicative for a family `br` of isomorphisms `a ⊗ a' ≅ a' ⊗ a` when
acting twice is acting by the tensor product, and this respects the comparison up to the exchange
of the middle factors by `br`. Then two values cross by `br`.

## Main definitions

* `BraidedDualizability.BrTensModel.SideAction.Mul`: multiplicative actions.

## Main results

* `BraidedDualizability.BrTensModel.SideAction.Mul.σ_κ`, `Mul.σ'_κ`: composing a value with an
  acted cell;
* `BraidedDualizability.BrTensModel.SideAction.Mul.cross_braiding`: two values cross by `br`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {B : Collage k Q}
  {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]

namespace SideAction

variable (S : SideAction B A)

/-- Acting twice is acting by the tensor product, up to the exchange `br` of middle factors. -/
structure Mul (br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a) where
  /-- Two actions in turn. -/
  κ : ∀ {p q : Q} (g : p ≤ q) (x y : A) (m : B.Cell p q g),
    S.obj g x (S.obj g y m) ≅ S.obj g (x ⊗ y) m
  /-- The comparison is natural. -/
  κ_naturality : ∀ {p q : Q} (g : p ≤ q) {x x' y y' : A} (f : x ⟶ x') (f' : y ⟶ y')
    {m m' : B.Cell p q g} (φ : m ⟶ m'),
    S.map g f (S.map g f' φ) ≫ (κ g x' y' m').hom =
      (κ g x y m).hom ≫ S.map g (f ⊗ₘ f') φ
  /-- The comparison respects composition, the middle factors being exchanged. -/
  κ_Φ : ∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) (x x' y y' : A) (m : B.Cell p q g)
    (n : B.Cell q r g'),
    (S.Φ g g' x (S.obj g x' m) y (S.obj g' y' n)).hom ≫
        S.map (g.trans g') (𝟙 (x ⊗ y)) (S.Φ g g' x' m y' n).hom ≫
          (κ (g.trans g') (x ⊗ y) (x' ⊗ y') (B.mul g g' m n)).hom ≫
            S.map (g.trans g') (midSwap x (br y x').hom y') (𝟙 (B.mul g g' m n)) =
      B.mulHom g g' (κ g x x' m).hom (κ g' y y' n).hom ≫
        (S.Φ g g' (x ⊗ x') m (y ⊗ y') n).hom
  /-- Acting last by the unit. -/
  κ_unit_left : ∀ {p q : Q} (g : p ≤ q) (y : A) (m : B.Cell p q g),
    (κ g (𝟙_ A) y m).hom ≫ S.map g (λ_ y).hom (𝟙 m) = (S.j g (S.obj g y m)).hom
  /-- Acting first by the unit. -/
  κ_unit_right : ∀ {p q : Q} (g : p ≤ q) (x : A) (m : B.Cell p q g),
    (κ g x (𝟙_ A) m).hom ≫ S.map g (ρ_ x).hom (𝟙 m) = S.map g (𝟙 x) (S.j g m).hom

namespace Mul

variable {S} {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a} (M : Mul S br) {p q r : Q}

/-- The comparison of two composed actions, followed by morphisms. -/
theorem Φ_κ_map (g : p ≤ q) (g' : q ≤ r) {x x' y y' z : A}
    (v : (x ⊗ y) ⊗ (x' ⊗ y') ⟶ z) (v' : (x ⊗ x') ⊗ (y ⊗ y') ⟶ z)
    (h : v = midSwap x (br y x').hom y' ≫ v') {m : B.Cell p q g} {n : B.Cell q r g'}
    {o : B.Cell p r (g.trans g')} (φ : B.mul g g' m n ⟶ o) :
    (S.Φ g g' x (S.obj g x' m) y (S.obj g' y' n)).hom ≫
        S.map (g.trans g') (𝟙 (x ⊗ y)) (S.Φ g g' x' m y' n).hom ≫
          (M.κ (g.trans g') (x ⊗ y) (x' ⊗ y') (B.mul g g' m n)).hom ≫ S.map (g.trans g') v φ =
      B.mulHom g g' (M.κ g x x' m).hom (M.κ g' y y' n).hom ≫ S.Θ g g' v' φ := by
  have e : S.map (g.trans g') v φ =
      S.map (g.trans g') (midSwap x (br y x').hom y') (𝟙 (B.mul g g' m n)) ≫
        S.map (g.trans g') v' φ := by
    simp [SideAction.map, bimap_comp, h]
  rw [e, reassoc_of% (M.κ_Φ g g' x x' y y' m n)]
  rfl

/-- Composing a value with an acted cell on its right is acting by the tensor product. -/
theorem σ_κ (hbr : (br (𝟙_ A) (𝟙_ A)).hom = 𝟙 _) (g : p ≤ q) (x y : A) (m : B.Cell p q g) :
    (S.σ g x (S.obj g y m)).hom ≫ (M.κ g x y m).hom =
      S.Θ le_rfl g (𝟙 (x ⊗ y)) (B.lu g m).hom := by
  have e₁ : (S.σ g x (S.obj g y m)).hom =
      B.mulHom le_rfl g (S.map le_rfl (𝟙 x) (S.j le_rfl (B.unit p)).inv) (S.j g (S.obj g y m)).inv ≫
        (S.Φ le_rfl g x (S.obj le_rfl (𝟙_ A) (B.unit p)) (𝟙_ A) (S.obj g y m)).hom ≫
          S.map g (𝟙 (x ⊗ 𝟙_ A)) (S.Φ le_rfl g (𝟙_ A) (B.unit p) y m).hom ≫
            S.map g (ρ_ x).hom (S.map g (λ_ y).hom (B.lu g m).hom) := by
    have n := S.Φ_naturality le_rfl g (𝟙 x) (S.j le_rfl (B.unit p)).inv (𝟙 (𝟙_ A))
      (𝟙 (S.obj g y m))
    have e : B.mulHom le_rfl g (S.map le_rfl (𝟙 x) (S.j le_rfl (B.unit p)).inv)
          (S.j g (S.obj g y m)).inv =
        B.mulHom le_rfl g (𝟙 _) (S.j g (S.obj g y m)).inv ≫
          B.mulHom le_rfl g (bimap (S.act p p le_rfl) (𝟙 x) (S.j le_rfl (B.unit p)).inv)
            (bimap (S.act p q g) (𝟙 (𝟙_ A)) (𝟙 (S.obj g y m))) := by
      simp [Collage.mulHom_comp]
    rw [e, Category.assoc, reassoc_of% n, σ_hom, tl, Θ, ← S.Φ_lu g y m]
    simp [SideAction.map, bimap_comp, Collage.mulHom, Collage.mulLeft]
    rfl
  rw [σ_hom] at e₁
  change S.tl le_rfl g x (B.lu g (S.obj g y m)).hom ≫ (M.κ g x y m).hom = _
  rw [e₁, Category.assoc, Category.assoc, Category.assoc]
  erw [M.κ_naturality g (ρ_ x).hom (λ_ y).hom (B.lu g m).hom,
    M.Φ_κ_map le_rfl g ((ρ_ x).hom ⊗ₘ (λ_ y).hom) ((ρ_ x).hom ⊗ₘ (λ_ y).hom)
      (by rw [hbr]; simp [midSwap]) (B.lu g m).hom,
    Collage.mulHom_comp_assoc]
  have u₁ : S.map le_rfl (𝟙 x) (S.j le_rfl (B.unit p)).inv ≫
      (M.κ le_rfl x (𝟙_ A) (B.unit p)).hom = S.map le_rfl (ρ_ x).inv (𝟙 _) := by
    rw [← cancel_mono (S.mapIso le_rfl (ρ_ x) (Iso.refl (B.unit p))).hom, Category.assoc,
      mapIso_hom, Iso.refl_hom, M.κ_unit_right]
    simp [SideAction.map, bimap_comp]
  have u₂ : (S.j g (S.obj g y m)).inv ≫ (M.κ g (𝟙_ A) y m).hom = S.map g (λ_ y).inv (𝟙 m) := by
    rw [← cancel_mono (S.mapIso g (λ_ y) (Iso.refl m)).hom, Category.assoc, mapIso_hom,
      Iso.refl_hom, M.κ_unit_left]
    simp [SideAction.map, bimap_comp]
  rw [u₁, u₂, S.Θ_naturality le_rfl g (𝟙 (x ⊗ y)) _ (e := 𝟙 _) (by simp)
    (c := 𝟙 _) (φ := (B.lu g m).hom) (by simp)]
  simp [SideAction.map]

/-- Composing a value with an acted cell on its left is acting by the exchanged tensor
product. -/
theorem σ'_κ (g : p ≤ q) (x y : A) (m : B.Cell p q g) :
    (S.σ' g x (S.obj g y m)).hom ≫ (M.κ g x y m).hom ≫ S.map g (br x y).hom (𝟙 m) =
      S.Θ g le_rfl (𝟙 (y ⊗ x)) (B.ru g m).hom := by
  have e₁ : (S.σ' g x (S.obj g y m)).hom =
      B.mulHom g le_rfl (S.j g (S.obj g y m)).inv (S.map le_rfl (𝟙 x) (S.j le_rfl (B.unit q)).inv) ≫
        (S.Φ g le_rfl (𝟙_ A) (S.obj g y m) x (S.obj le_rfl (𝟙_ A) (B.unit q))).hom ≫
          S.map g (𝟙 (𝟙_ A ⊗ x)) (S.Φ g le_rfl y m (𝟙_ A) (B.unit q)).hom ≫
            S.map g (λ_ x).hom (S.map g (ρ_ y).hom (B.ru g m).hom) := by
    have n := S.Φ_naturality g le_rfl (𝟙 (𝟙_ A)) (𝟙 (S.obj g y m)) (𝟙 x)
      (S.j le_rfl (B.unit q)).inv
    have e : B.mulHom g le_rfl (S.j g (S.obj g y m)).inv
          (S.map le_rfl (𝟙 x) (S.j le_rfl (B.unit q)).inv) =
        B.mulHom g le_rfl (S.j g (S.obj g y m)).inv (𝟙 _) ≫
          B.mulHom g le_rfl (bimap (S.act p q g) (𝟙 (𝟙_ A)) (𝟙 (S.obj g y m)))
            (bimap (S.act q q le_rfl) (𝟙 x) (S.j le_rfl (B.unit q)).inv) := by
      simp [Collage.mulHom_comp]
    rw [e, Category.assoc, reassoc_of% n, σ'_hom, tr, Θ, ← S.Φ_ru g y m]
    simp [SideAction.map, bimap_comp, Collage.mulHom, Collage.mulRight]
    rfl
  rw [σ'_hom] at e₁
  change S.tr g le_rfl x (B.ru g (S.obj g y m)).hom ≫ (M.κ g x y m).hom ≫ _ = _
  rw [e₁, Category.assoc, Category.assoc, Category.assoc]
  erw [reassoc_of% (M.κ_naturality g (λ_ x).hom (ρ_ y).hom (B.ru g m).hom)]
  have e₂ : S.map g ((λ_ x).hom ⊗ₘ (ρ_ y).hom) (B.ru g m).hom ≫ S.map g (br x y).hom (𝟙 m) =
      S.map g (((λ_ x).hom ⊗ₘ (ρ_ y).hom) ≫ (br x y).hom) (B.ru g m).hom := by
    simp [SideAction.map, bimap_comp]
  rw [e₂]
  erw [M.Φ_κ_map g le_rfl (((λ_ x).hom ⊗ₘ (ρ_ y).hom) ≫ (br x y).hom)
      ((λ_ y).hom ⊗ₘ (ρ_ x).hom) (by simp [midSwap]; monoidal) (B.ru g m).hom,
    Collage.mulHom_comp_assoc]
  have u₁ : S.map le_rfl (𝟙 x) (S.j le_rfl (B.unit q)).inv ≫
      (M.κ le_rfl x (𝟙_ A) (B.unit q)).hom = S.map le_rfl (ρ_ x).inv (𝟙 _) := by
    rw [← cancel_mono (S.mapIso le_rfl (ρ_ x) (Iso.refl (B.unit q))).hom, Category.assoc,
      mapIso_hom, Iso.refl_hom, M.κ_unit_right]
    simp [SideAction.map, bimap_comp]
  have u₂ : (S.j g (S.obj g y m)).inv ≫ (M.κ g (𝟙_ A) y m).hom = S.map g (λ_ y).inv (𝟙 m) := by
    rw [← cancel_mono (S.mapIso g (λ_ y) (Iso.refl m)).hom, Category.assoc, mapIso_hom,
      Iso.refl_hom, M.κ_unit_left]
    simp [SideAction.map, bimap_comp]
  rw [u₁, u₂, S.Θ_naturality g le_rfl (𝟙 (y ⊗ x)) _ (e := 𝟙 _) (by simp)
    (c := 𝟙 _) (φ := (B.ru g m).hom) (by simp)]
  simp [SideAction.map]

include M in
/-- Two values cross by `br`. -/
theorem cross_braiding (hbr : (br (𝟙_ A) (𝟙_ A)).hom = 𝟙 _) (p : Q) (x y : A) :
    (S.cross le_rfl x ((S.at₀ p).obj y)).hom ≫ (S.μ p y x).hom =
      (S.μ p x y).hom ≫ (S.at₀ p).map (br x y).hom := by
  have e := M.σ'_κ le_rfl x y (B.unit p)
  rw [← collage_lu_unit] at e
  rw [μ_hom, μ_hom, at₀_map, ← e, cross, ← M.σ_κ hbr le_rfl x y (B.unit p)]
  exact (Category.assoc _ _ _).trans (Eq.trans
    (congrArg (fun t ↦ (S.σ le_rfl x (S.obj le_rfl y (B.unit p))).hom ≫ t)
      (Iso.inv_hom_id_assoc (S.σ' le_rfl x (S.obj le_rfl y (B.unit p))) _))
    (Category.assoc _ _ _).symm)

end Mul

end SideAction

end BraidedDualizability.BrTensModel

end
