import Canon.AlgebraicGeometry.Prestack.Descent
import Canon.AlgebraicGeometry.Prestack.Descent.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.SingleObj


universe u v

open CategoryTheory MonoidalCategory Opposite CategoryTheory.Pseudofunctor.DescentSanity
open scoped CategoryTheory.Bicategory

namespace RT.Witnesses.AlgebraicGeometry.Prestack.Descent

noncomputable section

section Constant

variable {I : Type u} [Category.{v} I] {M : Type (u + 1)} [Category.{u} M]

def secObj (K : Pseudofunctor.Tot (constDiagram I M)) (i : I) : M := K.obj.obj i

def secMap (K : Pseudofunctor.Tot (constDiagram I M)) {i j : I} (f : i ⟶ j) :
    secObj K i ⟶ secObj K j := K.obj.map f

def secHom {K L : Pseudofunctor.Tot (constDiagram I M)} (α : K ⟶ L) (i : I) :
    secObj K i ⟶ secObj L i := α.hom.app i

theorem secMap_id (K : Pseudofunctor.Tot (constDiagram I M)) (i : I) :
    secMap K (𝟙 i) = 𝟙 _ := by
  have := K.obj.map_id i
  simp [constDiagram] at this
  exact this

theorem secMap_comp (K : Pseudofunctor.Tot (constDiagram I M)) {i j k : I} (f : i ⟶ j)
    (g : j ⟶ k) : secMap K (f ≫ g) = secMap K f ≫ secMap K g := by
  refine (K.obj.map_comp f g).trans ?_
  simp [constDiagram, secMap]
  exact Category.id_comp (obj := M) _

instance secMap_isIso (K : Pseudofunctor.Tot (constDiagram I M)) {i j : I} (f : i ⟶ j) :
    IsIso (secMap K f) :=
  K.property f

@[reassoc]
theorem secHom_naturality {K L : Pseudofunctor.Tot (constDiagram I M)} (α : K ⟶ L) {i j : I}
    (f : i ⟶ j) : secMap K f ≫ secHom α j = secHom α i ≫ secMap L f :=
  α.hom.naturality f

def mkSec (X : I → M) (φ : ∀ {i j : I}, (i ⟶ j) → (X i ⟶ X j)) (hid : ∀ i, φ (𝟙 i) = 𝟙 _)
    (hcomp : ∀ {i j k : I} (f : i ⟶ j) (g : j ⟶ k), φ (f ≫ g) = φ f ≫ φ g)
    (hiso : ∀ {i j : I} (f : i ⟶ j), IsIso (φ f)) : Pseudofunctor.Tot (constDiagram I M) where
  obj :=
    { obj := X
      map := φ
      map_id i := by
        rw [hid]
        simp [constDiagram]
        rfl
      map_comp f g := by
        rw [hcomp]
        simp [constDiagram]
        exact (Category.id_comp (obj := M) _).symm }
  property _ _ f := hiso f

def homOfSec {K L : Pseudofunctor.Tot (constDiagram I M)} (φ : ∀ i, secObj K i ⟶ secObj L i)
    (h : ∀ {i j : I} (f : i ⟶ j), secMap K f ≫ φ j = φ i ≫ secMap L f) : K ⟶ L :=
  ObjectProperty.homMk { app := φ, naturality := h }

theorem sec_hom_ext {K L : Pseudofunctor.Tot (constDiagram I M)} {α β : K ⟶ L}
    (h : ∀ i, secHom α i = secHom β i) : α = β :=
  ObjectProperty.hom_ext _ (Pseudofunctor.LaxSection.Hom.ext (funext h))

variable [MonoidalCategory M]

def tensorLocalAction : Pseudofunctor.LocalAction (constDiagram I M) (constDiagram I M) where
  naturality _ := Iso.refl _
  naturality_id _ F c := by
    change 𝟙 _ ≫ (𝟙 F ▷ c) ≫ (F ◁ 𝟙 c) = 𝟙 _
    simp
  naturality_comp _ _ F c := by
    change 𝟙 _ ≫ (𝟙 F ▷ c) ≫ (F ◁ 𝟙 c) = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp
  naturality_unit _ c :=
    (show ∀ c : M, (λ_ c).hom = 𝟙 _ ≫ (𝟙 (𝟙_ M) ▷ c) ≫ (λ_ c).hom by simp) c
  naturality_assoc _ F G c := by
    change (α_ F G c).hom ≫ 𝟙 _ ≫ (F ◁ 𝟙 (G ⊗ c)) = 𝟙 _ ≫ (𝟙 (F ⊗ G) ▷ c) ≫ (α_ F G c).hom
    simp

def isoOfSec {K L : Pseudofunctor.Tot (constDiagram I M)} (e : ∀ i, secObj K i ≅ secObj L i)
    (h : ∀ {i j : I} (f : i ⟶ j), secMap K f ≫ (e j).hom = (e i).hom ≫ secMap L f) : K ≅ L where
  hom := homOfSec (fun i => (e i).hom) h
  inv := homOfSec (fun i => (e i).inv) fun {i j} f => by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h f, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  hom_inv_id := sec_hom_ext fun i => (e i).hom_inv_id
  inv_hom_id := sec_hom_ext fun i => (e i).inv_hom_id

def tensorSection (K L : Pseudofunctor.Tot (constDiagram I M)) :
    Pseudofunctor.Tot (constDiagram I M) :=
  mkSec (fun i => secObj K i ⊗ secObj L i) (fun f => secMap K f ⊗ₘ secMap L f)
    (fun i => by simp [secMap_id])
    (fun f g => by simp [secMap_comp, tensorHom_comp_tensorHom])
    (fun f => inferInstance)

def tensorAct :
    Pseudofunctor.Tot (constDiagram I M) ⥤ Pseudofunctor.Tot (constDiagram I M) ⥤
      Pseudofunctor.Tot (constDiagram I M) where
  obj K :=
    { obj L := tensorSection K L
      map β := homOfSec (fun i => secObj K i ◁ secHom β i) fun f => by
        change (secMap K f ⊗ₘ secMap _ f) ≫ _ = _ ≫ (secMap K f ⊗ₘ secMap _ f)
        simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
          Category.comp_id, secHom_naturality]
      map_id L := sec_hom_ext fun i => whiskerLeft_id _ _
      map_comp β γ := sec_hom_ext fun i => whiskerLeft_comp _ _ _ }
  map α :=
    { app L := homOfSec (fun i => secHom α i ▷ secObj L i) fun f => by
        change (secMap _ f ⊗ₘ secMap L f) ≫ _ = _ ≫ (secMap _ f ⊗ₘ secMap L f)
        simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
          Category.comp_id, secHom_naturality]
      naturality L L' β := sec_hom_ext fun i => whisker_exchange (secHom α i) (secHom β i) }
  map_id K := by
    ext L : 2
    exact sec_hom_ext fun i => id_whiskerRight _ _
  map_comp α α' := by
    ext L : 2
    exact sec_hom_ext fun i => comp_whiskerRight _ _ _

def tensorEnhancedSections :
    Pseudofunctor.EnhancedSections (constDiagram I M) (constDiagram I M) tensorLocalAction where
  act := tensorAct
  act_eval _ := NatIso.ofComponents
    (fun K => NatIso.ofComponents (fun L => Iso.refl _) fun β => by
      simp only [Iso.refl_hom]
      exact (Category.comp_id (obj := M) _).trans (Category.id_comp (obj := M) _).symm)
    fun α => by
      ext L
      exact (Category.comp_id (obj := M) _).trans (Category.id_comp (obj := M) _).symm
  act_eval_trans f K L := by
    change (secMap K f ⊗ₘ secMap L f) ≫ 𝟙 _ =
      𝟙 _ ≫ 𝟙 _ ≫ (secMap K f ▷ secObj L _) ≫ (_ ◁ secMap L f)
    simp [tensorHom_def]
  unitIso := NatIso.ofComponents
    (fun L => isoOfSec (fun i => λ_ (secObj L i)) fun f => by
      change (𝟙 (𝟙_ M) ⊗ₘ secMap L f) ≫ _ = _
      simp
      rfl)
    fun β => sec_hom_ext fun i => by
      change (𝟙_ M ◁ secHom β i) ≫ (leftUnitor _).hom = (leftUnitor _).hom ≫ secHom β i
      simp
  unitIso_eval _ L := by
    change (λ_ (secObj L _)).hom = 𝟙 _ ≫ (λ_ (secObj L _)).hom
    simp
  assocIso K K' := NatIso.ofComponents
    (fun L => isoOfSec (fun i => α_ (secObj K i) (secObj K' i) (secObj L i)) fun f => by
      change ((𝟙 _ ≫ (secMap K f ⊗ₘ secMap K' f)) ⊗ₘ secMap L f) ≫ _ =
        _ ≫ (secMap K f ⊗ₘ (secMap K' f ⊗ₘ secMap L f))
      simp)
    fun β => sec_hom_ext fun i => by
      change ((secObj K i ⊗ secObj K' i) ◁ secHom β i) ≫ (MonoidalCategory.associator _ _ _).hom =
        (MonoidalCategory.associator _ _ _).hom ≫ (secObj K i ◁ secObj K' i ◁ secHom β i)
      simp
  assocIso_eval K K' _ L := by
    change (α_ (secObj K _) (secObj K' _) (secObj L _)).hom =
      𝟙 _ ≫ (α_ (secObj K _) (secObj K' _) (secObj L _)).hom ≫ (secObj K _ ◁ 𝟙 _) ≫ 𝟙 _
    simp

end Constant

def repZ2Act :
    Pseudofunctor.LocalAction
      (constDiagram (SingleObj (Multiplicative (ZMod 2))) (ModuleCat.{0} ℚ))
      (constDiagram (SingleObj (Multiplicative (ZMod 2))) (ModuleCat.{0} ℚ)) :=
  tensorLocalAction

def repZ2 :
    Pseudofunctor.EnhancedSections
      (constDiagram (SingleObj (Multiplicative (ZMod 2))) (ModuleCat.{0} ℚ))
      (constDiagram (SingleObj (Multiplicative (ZMod 2))) (ModuleCat.{0} ℚ)) repZ2Act :=
  tensorEnhancedSections

end

end RT.Witnesses.AlgebraicGeometry.Prestack.Descent
