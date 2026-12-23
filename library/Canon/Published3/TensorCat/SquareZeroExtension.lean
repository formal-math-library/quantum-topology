/-
The trivial square-zero extension of a braided tensor category by itself.
-/
import Canon.CategoryTheory.Monoidal.Functor.Strong
import Canon.Lemmas.Links3.TensorCat.PresentableBiproducts
import Canon.Lemmas.Links3.TensorCat.ProductColimits
import Canon.Lemmas.Links3.TensorCat.SquareZeroAssociator
import Canon.PrTensor.Cells

/-!
# The trivial square-zero extension of a braided tensor category

For a commutative ring `A` and an `A`-module `M`, the direct sum `A ⊕ M` is a commutative ring with
`(a, m) (b, n) = (a b, a n + m b)`, in which `M` has square zero.  The same formula, with `⊗` and
`⊕`, makes `C ⊕ C` a braided monoidal category when `C` is an additive one.

## Main definitions

* `Published3.squareZeroExtension X`: the trivial square-zero extension `X ⊕ X` of a braided tensor
  category `X` in the presentable setting, on the category `Published3.SquareZeroExtension`.
* `Published3.squareZeroInclusion C`: the braided functor `a ↦ (a, 0)`.
* `Published3.squareZeroAugmentation C`: the braided functor `(a, m) ↦ a`.
-/

noncomputable section

universe w v u

namespace Published3

open CategoryTheory Limits MonoidalCategory ZeroObject
open Links.BiproductWhisker Links.ProductColimits Links.SquareZero

/-- The category `C ⊕ C` underlying the square-zero extension of `C` by itself. An object `(a, m)`
has a part `a` of degree zero and a part `m` of degree one. -/
def SquareZeroExtension (C : Type u) : Type u :=
  C × C

namespace SquareZeroExtension

variable {C : Type u} [Category.{v} C]

instance category : Category.{v} (SquareZeroExtension C) :=
  inferInstanceAs (Category.{v} (C × C))

section Category

variable {X Y Z : SquareZeroExtension C}

@[simp]
theorem id_fst : Prod.fst (𝟙 X : X ⟶ X) = 𝟙 X.1 :=
  rfl

@[simp]
theorem id_snd : Prod.snd (𝟙 X : X ⟶ X) = 𝟙 X.2 :=
  rfl

@[simp]
theorem comp_fst (f : X ⟶ Y) (g : Y ⟶ Z) : Prod.fst (f ≫ g) = f.1 ≫ g.1 :=
  rfl

@[simp]
theorem comp_snd (f : X ⟶ Y) (g : Y ⟶ Z) : Prod.snd (f ≫ g) = f.2 ≫ g.2 :=
  rfl

theorem hom_ext {f g : X ⟶ Y} (h : f.1 = g.1) (h' : f.2 = g.2) : f = g :=
  Prod.ext h h'

/-- The isomorphism of two pairs given by isomorphisms in degrees zero and one. -/
def isoMk (e : X.1 ≅ Y.1) (e' : X.2 ≅ Y.2) : X ≅ Y :=
  Iso.prod e e'

@[simp]
theorem isoMk_hom_fst (e : X.1 ≅ Y.1) (e' : X.2 ≅ Y.2) : Prod.fst (isoMk e e').hom = e.hom :=
  rfl

@[simp]
theorem isoMk_hom_snd (e : X.1 ≅ Y.1) (e' : X.2 ≅ Y.2) : Prod.snd (isoMk e e').hom = e'.hom :=
  rfl

@[simp]
theorem isoMk_inv_snd (e : X.1 ≅ Y.1) (e' : X.2 ≅ Y.2) : Prod.snd (isoMk e e').inv = e'.inv :=
  rfl

end Category

section Linear

variable [Preadditive C]

instance preadditive : Preadditive (SquareZeroExtension C) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  add_comp _ _ _ _ _ _ := hom_ext (Preadditive.add_comp _ _ _ _ _ _)
    (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := hom_ext (Preadditive.comp_add _ _ _ _ _ _)
    (Preadditive.comp_add _ _ _ _ _ _)

instance linear (k : Type w) [Semiring k] [Linear k C] : Linear k (SquareZeroExtension C) where
  homModule X Y := inferInstanceAs (Module k ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  smul_comp _ _ _ _ _ _ := hom_ext (Linear.smul_comp _ _ _ _ _ _) (Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := hom_ext (Linear.comp_smul _ _ _ _ _ _) (Linear.comp_smul _ _ _ _ _ _)

section Components

variable {X Y : SquareZeroExtension C}

@[simp]
theorem zero_fst : Prod.fst (0 : X ⟶ Y) = 0 :=
  rfl

@[simp]
theorem zero_snd : Prod.snd (0 : X ⟶ Y) = 0 :=
  rfl

@[simp]
theorem add_fst (f g : X ⟶ Y) : Prod.fst (f + g) = f.1 + g.1 :=
  rfl

@[simp]
theorem add_snd (f g : X ⟶ Y) : Prod.snd (f + g) = f.2 + g.2 :=
  rfl

@[simp]
theorem smul_fst {k : Type w} [Semiring k] [Linear k C] (r : k) (f : X ⟶ Y) :
    Prod.fst (r • f) = r • f.1 :=
  rfl

@[simp]
theorem smul_snd {k : Type w} [Semiring k] [Linear k C] (r : k) (f : X ⟶ Y) :
    Prod.snd (r • f) = r • f.2 :=
  rfl

end Components

end Linear

variable [Preadditive C] [HasBinaryBiproducts C] [HasZeroObject C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The tensor product `(a, m) ⊗ (b, n) = (a ⊗ b, a ⊗ n ⊕ m ⊗ b)`, with unit `(𝟙, 0)`. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (SquareZeroExtension C) where
  tensorObj X Y := (X.1 ⊗ Y.1, X.1 ⊗ Y.2 ⊞ X.2 ⊗ Y.1)
  whiskerLeft X _ _ f := (X.1 ◁ f.1, biprod.map (X.1 ◁ f.2) (X.2 ◁ f.1))
  whiskerRight f Y := (f.1 ▷ Y.1, biprod.map (f.1 ▷ Y.2) (f.2 ▷ Y.1))
  tensorHom f g := (f.1 ⊗ₘ g.1, biprod.map (f.1 ⊗ₘ g.2) (f.2 ⊗ₘ g.1))
  tensorUnit := (𝟙_ C, 0)
  associator X Y Z := isoMk (α_ X.1 Y.1 Z.1) (associatorOne X.1 X.2 Y.1 Y.2 Z.1 Z.2)
  leftUnitor X := isoMk (λ_ X.1)
    { hom := biprod.fst ≫ (λ_ X.2).hom
      inv := (λ_ X.2).inv ≫ biprod.inl
      hom_inv_id := biprod.hom_ext' _ _ (by simp)
        ((isZero_tensor_left (isZero_zero C) X.1).eq_of_src _ _) }
  rightUnitor X := isoMk (ρ_ X.1)
    { hom := biprod.snd ≫ (ρ_ X.2).hom
      inv := (ρ_ X.2).inv ≫ biprod.inr
      hom_inv_id := biprod.hom_ext' _ _
        ((isZero_tensor_right (isZero_zero C) X.1).eq_of_src _ _) (by simp) }

section Components

variable (X Y Z : SquareZeroExtension C) {X' Y' : SquareZeroExtension C}

@[simp]
theorem tensorObj_fst : (X ⊗ Y).1 = X.1 ⊗ Y.1 :=
  rfl

@[simp]
theorem tensorObj_snd : (X ⊗ Y).2 = (X.1 ⊗ Y.2 ⊞ X.2 ⊗ Y.1) :=
  rfl

@[simp]
theorem tensorUnit_fst : (𝟙_ (SquareZeroExtension C)).1 = 𝟙_ C :=
  rfl

@[simp]
theorem tensorUnit_snd : (𝟙_ (SquareZeroExtension C)).2 = 0 :=
  rfl

@[simp]
theorem whiskerLeft_fst (f : Y ⟶ Z) : Prod.fst (X ◁ f) = X.1 ◁ f.1 :=
  rfl

@[simp]
theorem whiskerLeft_snd (f : Y ⟶ Z) : Prod.snd (X ◁ f) = biprod.map (X.1 ◁ f.2) (X.2 ◁ f.1) :=
  rfl

@[simp]
theorem whiskerRight_fst (f : X ⟶ Y) : Prod.fst (f ▷ Z) = f.1 ▷ Z.1 :=
  rfl

@[simp]
theorem whiskerRight_snd (f : X ⟶ Y) : Prod.snd (f ▷ Z) = biprod.map (f.1 ▷ Z.2) (f.2 ▷ Z.1) :=
  rfl

@[simp]
theorem tensorHom_fst (f : X ⟶ X') (g : Y ⟶ Y') : Prod.fst (f ⊗ₘ g) = f.1 ⊗ₘ g.1 :=
  rfl

@[simp]
theorem tensorHom_snd (f : X ⟶ X') (g : Y ⟶ Y') :
    Prod.snd (f ⊗ₘ g) = biprod.map (f.1 ⊗ₘ g.2) (f.2 ⊗ₘ g.1) :=
  rfl

@[simp]
theorem associator_hom_fst : Prod.fst (α_ X Y Z).hom = (α_ X.1 Y.1 Z.1).hom :=
  rfl

@[simp]
theorem associator_hom_snd :
    Prod.snd (α_ X Y Z).hom = (associatorOne X.1 X.2 Y.1 Y.2 Z.1 Z.2).hom :=
  rfl

@[simp]
theorem associator_inv_snd :
    Prod.snd (α_ X Y Z).inv = (associatorOne X.1 X.2 Y.1 Y.2 Z.1 Z.2).inv :=
  rfl

@[simp]
theorem leftUnitor_hom_fst : Prod.fst (λ_ X).hom = (λ_ X.1).hom :=
  rfl

@[simp]
theorem leftUnitor_hom_snd : Prod.snd (λ_ X).hom = biprod.fst ≫ (λ_ X.2).hom :=
  rfl

@[simp]
theorem rightUnitor_hom_fst : Prod.fst (ρ_ X).hom = (ρ_ X.1).hom :=
  rfl

@[simp]
theorem rightUnitor_hom_snd : Prod.snd (ρ_ X).hom = biprod.snd ≫ (ρ_ X.2).hom :=
  rfl

end Components

instance monoidalCategory : MonoidalCategory (SquareZeroExtension C) where
  tensorHom_def f g := hom_ext (tensorHom_def f.1 g.1)
    (biprod.hom_ext' _ _ (by simp [tensorHom_def]) (by simp [tensorHom_def]))
  id_tensorHom_id X Y := hom_ext (id_tensorHom_id X.1 Y.1)
    (biprod.hom_ext' _ _ (by simp) (by simp))
  tensorHom_comp_tensorHom f f' g g' := hom_ext (tensorHom_comp_tensorHom f.1 f'.1 g.1 g'.1)
    (biprod.hom_ext' _ _ (by simp) (by simp))
  whiskerLeft_id X Y := hom_ext (whiskerLeft_id X.1 Y.1) (biprod.hom_ext' _ _ (by simp) (by simp))
  id_whiskerRight X Y := hom_ext (id_whiskerRight X.1 Y.1)
    (biprod.hom_ext' _ _ (by simp) (by simp))
  associator_naturality f g h := hom_ext (associator_naturality f.1 g.1 h.1)
    (biprod.hom_ext' _ _ (by simp [tensorHom_def])
      (whiskerRight_biprod_ext (by simp [tensorHom_def]) (by simp [tensorHom_def])))
  leftUnitor_naturality f := hom_ext (leftUnitor_naturality f.1)
    (biprod.hom_ext' _ _ (by simp) (by simp))
  rightUnitor_naturality f := hom_ext (rightUnitor_naturality f.1)
    (biprod.hom_ext' _ _ (by simp) (by simp))
  pentagon W X Y Z := hom_ext (pentagon W.1 X.1 Y.1 Z.1)
    (biprod.hom_ext' _ _ (by simp) (whiskerRight_biprod_ext (by simp)
      (whiskerRight_whiskerRight_hom_ext
        (by simp [associator_naturality_left_assoc, -whiskerRight_tensor])
        (by simp [associator_naturality_left_assoc, -whiskerRight_tensor]))))
  triangle X Y := hom_ext (triangle X.1 Y.1)
    (biprod.hom_ext' _ _ (by simp) (whiskerRight_biprod_ext (by simp) (by simp)))

/-- The braiding `(a, m) ⊗ (b, n) ≅ (b, n) ⊗ (a, m)`: that of `C` on each summand. -/
instance braidedCategory [BraidedCategory C] : BraidedCategory (SquareZeroExtension C) where
  braiding X Y := isoMk (β_ X.1 Y.1) (braidingOne X.1 X.2 Y.1 Y.2)
  braiding_naturality_right X _ _ f := hom_ext (BraidedCategory.braiding_naturality_right X.1 f.1)
    (biprod.hom_ext' _ _ (by simp) (by simp))
  braiding_naturality_left f Z := hom_ext (BraidedCategory.braiding_naturality_left f.1 Z.1)
    (biprod.hom_ext' _ _ (by simp) (by simp))
  hexagon_forward X Y Z := hom_ext (BraidedCategory.hexagon_forward X.1 Y.1 Z.1)
    (biprod.hom_ext' _ _ (by simp) (whiskerRight_biprod_ext (by simp) (by simp)))
  hexagon_reverse X Y Z := hom_ext (BraidedCategory.hexagon_reverse X.1 Y.1 Z.1)
    (biprod.hom_ext' _ _ (whiskerLeft_biprod_ext (by simp) (by simp)) (by simp))

/-- The tensor product is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive (SquareZeroExtension C) where
  whiskerLeft_zero := hom_ext (by simp) (biprod.hom_ext' _ _ (by simp) (by simp))
  zero_whiskerRight := hom_ext (by simp) (biprod.hom_ext' _ _ (by simp) (by simp))
  whiskerLeft_add _ _ := hom_ext (by simp) (biprod.hom_ext' _ _ (by simp) (by simp))
  add_whiskerRight _ _ := hom_ext (by simp) (biprod.hom_ext' _ _ (by simp) (by simp))

/-- The tensor product is linear in each variable. -/
instance monoidalLinear (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C] :
    MonoidalLinear k (SquareZeroExtension C) where
  whiskerLeft_smul _ _ _ _ _ := hom_ext (by simp) (biprod.hom_ext' _ _ (by simp) (by simp))
  smul_whiskerRight _ _ _ _ _ := hom_ext (by simp) (biprod.hom_ext' _ _ (by simp) (by simp))

/-- The tensor product with a fixed object on the left preserves colimits when it does in `C`. -/
theorem preservesColimits_tensorLeft [HasColimitsOfSize.{w, w} C]
    [∀ a : C, PreservesColimitsOfSize.{w, w} (tensorLeft a)] (X : SquareZeroExtension C) :
    PreservesColimitsOfSize.{w, w} (tensorLeft X) :=
  ⟨⟨fun {_} => preservesColimit_of_preserves_colimit_cocone
    (isColimitPairCocone (colimit.isColimit _) (colimit.isColimit _))
    (isColimit (isColimitOfPreserves (tensorLeft X.1) (colimit.isColimit _))
      (isColimitBiprod (isColimitOfPreserves (tensorLeft X.1) (colimit.isColimit _))
        (isColimitOfPreserves (tensorLeft X.2) (colimit.isColimit _))))⟩⟩

/-- The tensor product with a fixed object on the right preserves colimits when it does in `C`. -/
theorem preservesColimits_tensorRight [HasColimitsOfSize.{w, w} C]
    [∀ a : C, PreservesColimitsOfSize.{w, w} (tensorRight a)] (X : SquareZeroExtension C) :
    PreservesColimitsOfSize.{w, w} (tensorRight X) :=
  ⟨⟨fun {_} => preservesColimit_of_preserves_colimit_cocone
    (isColimitPairCocone (colimit.isColimit _) (colimit.isColimit _))
    (isColimit (isColimitOfPreserves (tensorRight X.1) (colimit.isColimit _))
      (isColimitBiprod (isColimitOfPreserves (tensorRight X.2) (colimit.isColimit _))
        (isColimitOfPreserves (tensorRight X.1) (colimit.isColimit _))))⟩⟩

/-- The functor `a ↦ (a, 0)`. -/
def ofDegreeZero (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C] :
    C ⥤ SquareZeroExtension C where
  obj a := (a, 0)
  map f := (f, 0)
  map_id _ := hom_ext rfl ((isZero_zero C).eq_of_src _ _)
  map_comp _ _ := hom_ext rfl ((isZero_zero C).eq_of_src _ _)

/-- The isomorphisms `(a, 0) ⊗ (b, 0) ≅ (a ⊗ b, 0)`, which are the identity in degree zero. -/
instance ofDegreeZeroMonoidal : (ofDegreeZero C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun a b => isoMk (Iso.refl (a ⊗ b)) (((biprod_isZero_iff _ _).2
        ⟨isZero_tensor_right (isZero_zero C) a, isZero_tensor_left (isZero_zero C) b⟩).iso
          (isZero_zero C))
      μIso_hom_natural_left := fun _ _ => hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm) ((isZero_zero C).eq_of_tgt _ _)
      μIso_hom_natural_right := fun _ _ => hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm) ((isZero_zero C).eq_of_tgt _ _)
      associativity := fun a b c => hom_ext (associator_id a b c) ((isZero_zero C).eq_of_tgt _ _)
      left_unitality := fun a => hom_ext (leftUnitor_id a) ((isZero_zero C).eq_of_tgt _ _)
      right_unitality := fun a => hom_ext (rightUnitor_id a) ((isZero_zero C).eq_of_tgt _ _) }

/-- The functor `(a, m) ↦ a`. -/
def degreeZero (C : Type u) [Category.{v} C] : SquareZeroExtension C ⥤ C :=
  CategoryTheory.Prod.fst C C

/-- The functor `(a, m) ↦ a` preserves tensor products on the nose. -/
instance degreeZeroMonoidal : (degreeZero C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun X Y => Iso.refl (X.1 ⊗ Y.1)
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun X Y Z => associator_id X.1 Y.1 Z.1
      left_unitality := fun X => leftUnitor_id X.1
      right_unitality := fun X => rightUnitor_id X.1 }

end SquareZeroExtension

section Functors

open SquareZeroExtension

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C] [HasZeroObject C]
  [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]

/-- The **inclusion** of a braided monoidal category `C` in degree zero of its trivial square-zero
extension `C ⊕ C`: the braided monoidal functor `a ↦ (a, 0)`. It is the map `A → A ⊕ M` of algebras
for the algebra `A = C` and its module `M = C`.

See more: lurie-ha p.1309
See more: standard notion (the inclusion `A → A ⊕ M` of an algebra in its square-zero extension)
Convention: rings are replaced by braided monoidal categories and `+` by `⊕`; the module is `C` itself. -/
def squareZeroInclusion : BraidedFunctor C (SquareZeroExtension C) where
  toFunctor := ofDegreeZero C
  braided :=
    { braided := fun _ _ => hom_ext ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((isZero_zero C).eq_of_tgt _ _) }

/-- The **augmentation** of the trivial square-zero extension `C ⊕ C` of a braided monoidal category
`C`: the braided monoidal functor `(a, m) ↦ a`. It is the projection `A ⊕ M → A` of algebras for the
algebra `A = C` and its module `M = C`.

See more: lurie-ha p.1309
See more: standard notion (the projection `A ⊕ M → A` of a square-zero extension to the algebra)
Convention: rings are replaced by braided monoidal categories and `+` by `⊕`; the module is `C` itself. -/
def squareZeroAugmentation : BraidedFunctor (SquareZeroExtension C) C where
  toFunctor := degreeZero C
  braided := { braided := fun _ _ => (Category.id_comp _).trans (Category.comp_id _).symm }

end Functors

section Presentable

open Links.PresentableBiproducts PrTensor

variable {k : Type u} [Field k]

/-- The **trivial square-zero extension** `X ⊕ X` of a braided tensor category `X` in the
presentable setting: the braided tensor category of pairs `(a, m)` of objects of `X` with the tensor
product `(a, m) ⊗ (b, n) = (a ⊗ b, a ⊗ n ⊕ m ⊗ b)`, the unit `(𝟙, 0)` and, on each summand, the
associator and the braiding of `X`. It is the square-zero extension `A ⊕ M` of the commutative
algebra `A` by the module `M`, where `A` is `X` and `M` is `X` as a module over itself.

See more: lurie-ha p.1309
See more: standard notion (the square-zero extension `A ⊕ M` of an algebra `A` in a symmetric monoidal 2-category with direct sums)
Convention: rings are replaced by braided tensor categories and `+` by `⊕`; the module is `X` itself. -/
def squareZeroExtension (X : BrTensCat k) : BrTensCat k where
  carrier := SquareZeroExtension X.carrier
  isPrTensor :=
    { locallyPresentable := Links.ProductColimits.isLocallyPresentable X.carrier
      monoidalPreadditiveB := inferInstance
      monoidalLinear := inferInstance
      preservesColimits_tensorLeft := SquareZeroExtension.preservesColimits_tensorLeft
      preservesColimits_tensorRight := SquareZeroExtension.preservesColimits_tensorRight }

end Presentable

end Published3
