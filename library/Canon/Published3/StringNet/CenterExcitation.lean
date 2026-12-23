/-
The bulk excitations of the Levin–Wen model that are given by objects of the Drinfeld centre.
-/
import Canon.Lemmas.DrinfeldCenter.Dual
import Canon.StringNet.BulkStrips
import Canon.TensorCat.DrinfeldCenter

/-!
# The bulk excitations of objects of the Drinfeld centre

The excitations in the bulk of the Levin–Wen model of `C` are the excitations on the trivial domain
wall, `C` itself with strings acting from its two sides.  An object `Z` of `C` with a half-braiding
gives such an excitation, the bimodule functor `b ↦ b ⊗ Z`: its states are the morphisms
`a ⟶ b ⊗ Z`, and the half-braiding lets the strings from the right pass `Z`.

## Main definitions

* `Published3.centerExcitation`: the excitation of an object of the centre.
-/

universe w v u

noncomputable section

namespace Published3

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat DrinfeldCenter

attribute [local instance] twoSidedLeftAction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Crossing

variable (Z : DrinfeldCenter C)

/-- A string `y` from the right passes the object `Z` of the centre, to the place between the
labels `x`, `b` and `Z`: the half-braiding of `Z` at `y` between associativity constraints. -/
def centerCrossing (x b y : C) :
    (x ⊗ b ⊗ (forget C).obj Z) ⊗ y ⟶ ((x ⊗ b) ⊗ y) ⊗ (forget C).obj Z :=
  (α_ x b _).inv ▷ y ≫ (α_ (x ⊗ b) _ y).hom ≫ (x ⊗ b) ◁ (halfBraiding Z y).hom ≫
    (α_ (x ⊗ b) y _).inv

/-- The crossing is natural in the string and in the labels next to it. -/
theorem centerCrossing_naturality {x x' b b' y y' : C} (f : x ⟶ x') (g : b ⟶ b') (h : y ⟶ y') :
    ((f ⊗ₘ g ▷ (forget C).obj Z) ⊗ₘ h) ≫ centerCrossing Z x' b' y' =
      centerCrossing Z x b y ≫ ((f ⊗ₘ g) ⊗ₘ h) ▷ (forget C).obj Z := by
  calc _ = (α_ x b _).inv ▷ y ≫ (α_ (x ⊗ b) _ y).hom ≫ (f ⊗ₘ g) ▷ (_ ⊗ y) ≫
        (x' ⊗ b') ◁ ((forget C).obj Z ◁ h ≫ (halfBraiding Z y').hom) ≫
          (α_ (x' ⊗ b') y' _).inv := by
        simp only [centerCrossing, tensorHom_def]
        monoidal
    _ = (α_ x b _).inv ▷ y ≫ (α_ (x ⊗ b) _ y).hom ≫ ((f ⊗ₘ g) ▷ (_ ⊗ y) ≫
        (x' ⊗ b') ◁ (halfBraiding Z y).hom) ≫ (x' ⊗ b') ◁ h ▷ (forget C).obj Z ≫
          (α_ (x' ⊗ b') y' _).inv := by
        rw [halfBraiding_naturality]
        simp
    _ = _ := by
        rw [← whisker_exchange]
        simp only [centerCrossing, tensorHom_def]
        monoidal

/-- A tensor product of two strings passes `Z` one string after the other. -/
theorem centerCrossing_tensor (x x' b y y' : C) :
    centerCrossing Z (x ⊗ x') b (y' ⊗ y) =
      (α_ _ y' y).inv ≫ ((α_ x x' _).hom ▷ y' ≫ (α_ x _ y').hom) ▷ y ≫
        (x ◁ centerCrossing Z x' b y') ▷ y ≫ centerCrossing Z x ((x' ⊗ b) ⊗ y') y ≫
          (((α_ x (x' ⊗ b) y').inv ≫ (α_ x x' b).inv ▷ y') ▷ y ≫ (α_ _ y' y).hom) ▷
            (forget C).obj Z := by
  simp only [centerCrossing]
  rw [halfBraiding_tensor]
  monoidal

/-- The trivial string passes `Z` by unit constraints. -/
theorem centerCrossing_unit (b : C) :
    centerCrossing Z (𝟙_ C) b (𝟙_ C) =
      (ρ_ _).hom ≫ (λ_ _).hom ≫ ((λ_ b).inv ≫ (ρ_ _).inv) ▷ (forget C).obj Z := by
  have h : (halfBraiding Z (𝟙_ C)).hom = _ :=
    HalfBraiding.β_tensorUnit_hom_eq (Sigma.snd (show Center C from Z))
  rw [centerCrossing, h]
  change (_ ≫ _ ≫ _ ◁ ((ρ_ ((forget C).obj Z)).hom ≫ (λ_ ((forget C).obj Z)).inv) ≫ _) = _
  monoidal

end Crossing

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsLocallyFinite k C]

/-- The **bulk excitation of an object of the Drinfeld centre**: the excitation on the trivial
domain wall `C` whose states with the label `a` before and `b` after it are the morphisms
`a ⟶ b ⊗ Z`, for an object `Z` of the centre.  The strings `x` from the left and `y` from the right
act on a state by tensoring it with `x` and `y`, after which `y` passes `Z` by the half-braiding
`Z ⊗ y ≅ y ⊗ Z`.

See more: kitaev-kong-models-gapped-boundaries p.14; kitaev-kong-models-gapped-boundaries p.17; egno-tensor-categories p.180
Convention: the excitation of the module functor `b ↦ b ⊗ Z`, whose structure as a functor of bimodules is the half-braiding of `Z`; no inner product is part of it, and `C` is any locally finite linear monoidal category where Kitaev and Kong have a unitary fusion category. -/
def centerExcitation (Z : DrinfeldCenter C) : BoundaryExcitation k (C × Cᴹᵒᵖ) C where
  obj a b := ModuleCat.of k (a ⟶ b ⊗ (forget C).obj Z)
  finite a b := IsLocallyFinite.finite_hom a _
  mapLeft {a a'} b := Linear.comp a' a (b ⊗ (forget C).obj Z)
  mapRight a {b b'} :=
    LinearMap.mk₂ k (fun (f : b ⟶ b') (e : a ⟶ b ⊗ (forget C).obj Z) => e ≫ f ▷ _) (by simp)
      (by simp) (by simp) (by simp)
  strip x a b :=
    { toFun := fun e : a ⟶ b ⊗ (forget C).obj Z =>
        (x.1 ◁ e) ▷ x.2.unmop ≫ centerCrossing Z x.1 b x.2.unmop
      map_add' := fun e e' => by simp
      map_smul' := fun r e => by simp }
  mapLeft_id a b e := Category.id_comp (X := a) (Y := b ⊗ (forget C).obj Z) e
  mapLeft_comp b f g e := Category.assoc f g (Z := b ⊗ (forget C).obj Z) e
  mapRight_id a b (e : a ⟶ b ⊗ (forget C).obj Z) := by
    change e ≫ 𝟙 b ▷ _ = e
    simp
  mapRight_comp a _ _ _ f g (e : a ⟶ _ ⊗ (forget C).obj Z) := by
    change e ≫ (f ≫ g) ▷ _ = (e ≫ f ▷ _) ≫ g ▷ _
    simp
  mapRight_mapLeft f g e := Category.assoc f (Z := _ ⊗ (forget C).obj Z) e _
  strip_mapLeft x _ _ b f (e : _ ⟶ b ⊗ (forget C).obj Z) := by
    change (x.1 ◁ (f ≫ e)) ▷ x.2.unmop ≫ _ = (x.1 ◁ f) ▷ x.2.unmop ≫ (x.1 ◁ e) ▷ x.2.unmop ≫ _
    simp
  strip_mapRight x a _ _ f (e : a ⟶ _ ⊗ (forget C).obj Z) := by
    change (x.1 ◁ (e ≫ f ▷ _)) ▷ x.2.unmop ≫ _ =
      ((x.1 ◁ e) ▷ x.2.unmop ≫ _) ≫ ((x.1 ◁ f) ▷ x.2.unmop) ▷ _
    have h := centerCrossing_naturality Z (𝟙 x.1) f (𝟙 x.2.unmop)
    simp only [id_tensorHom, tensorHom_id] at h
    rw [Category.assoc, ← h]
    simp
  strip_slide {x y} g a b (e : a ⟶ b ⊗ (forget C).obj Z) := by
    change ((x.1 ◁ e) ▷ x.2.unmop ≫ _) ≫ ((g.1 ▷ b) ⊗ₘ g.2.unmop) ▷ _ =
      ((g.1 ▷ a) ⊗ₘ g.2.unmop) ≫ (y.1 ◁ e) ▷ y.2.unmop ≫ _
    have h := centerCrossing_naturality Z g.1 (𝟙 b) g.2.unmop
    rw [tensorHom_id] at h
    rw [Category.assoc, ← h, id_whiskerRight, tensorHom_id, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, ← tensorHom_id _ y.2.unmop,
      tensorHom_comp_tensorHom_assoc, Category.comp_id, whisker_exchange]
  strip_tensor x y a b (e : a ⟶ b ⊗ (forget C).obj Z) := by
    change ((x.1 ⊗ y.1) ◁ e) ▷ (y.2.unmop ⊗ x.2.unmop) ≫
        centerCrossing Z (x.1 ⊗ y.1) b (y.2.unmop ⊗ x.2.unmop) =
      ((α_ _ _ _).inv ≫ ((α_ _ _ _).hom ▷ _ ≫ (α_ _ _ _).hom) ▷ _) ≫
        ((x.1 ◁ ((y.1 ◁ e) ▷ y.2.unmop ≫ centerCrossing Z _ _ _)) ▷ x.2.unmop ≫
          centerCrossing Z _ _ _) ≫
          (((α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ _) ▷ _ ≫ (α_ _ _ _).hom) ▷ (forget C).obj Z
    rw [centerCrossing_tensor]
    monoidal
  strip_unit a b (e : a ⟶ b ⊗ (forget C).obj Z) := by
    change (𝟙_ C ◁ e) ▷ 𝟙_ C ≫ centerCrossing Z (𝟙_ C) b (𝟙_ C) =
      ((ρ_ _).hom ≫ (λ_ _).hom) ≫ e ≫ ((λ_ _).inv ≫ (ρ_ _).inv) ▷ (forget C).obj Z
    rw [centerCrossing_unit]
    simp

end Published3
