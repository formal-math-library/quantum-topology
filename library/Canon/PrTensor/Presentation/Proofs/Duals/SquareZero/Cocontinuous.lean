import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.ContinuousFunctors
import Canon.Lemmas.PrTensor.Family
import Canon.PrTensor.Presentation.Proofs.Duals.SquareZero.Monoidal

/-!
# Colimits of square-zero extensions

Colimits of pairs are formed in each degree: the two parts are left adjoints, and so are the two
inclusions of objects in one degree. The square-zero extension of a locally presentable category
is locally presentable, and its tensor product preserves colimits in each variable when that of
the category does.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open ZeroObject

namespace BraidedDualizability.BrTensModel.Duals

universe v u w w' u'

variable {C : Type u} [Category.{v} C]

namespace SquareZero

variable {M : Type u'} [Category.{v} M]

/-- A cocone of pairs is a colimit if it is one in both degrees. -/
def isColimitOfDegrees {J : Type w} [Category.{w'} J] {K : J ⥤ SquareZero C} {c : Cocone K}
    (h₀ : IsColimit ((degZero C).mapCocone c)) (h₁ : IsColimit ((degOne C).mapCocone c)) :
    IsColimit c where
  desc s := ⟨h₀.desc ((degZero C).mapCocone s), h₁.desc ((degOne C).mapCocone s)⟩
  fac s j := hom_ext (h₀.fac ((degZero C).mapCocone s) j) (h₁.fac ((degOne C).mapCocone s) j)
  uniq s m hm := hom_ext
    (h₀.uniq ((degZero C).mapCocone s) m.zero' fun j ↦ congrArg Hom.zero' (hm j))
    (h₁.uniq ((degOne C).mapCocone s) m.one' fun j ↦ congrArg Hom.one' (hm j))

/-- A functor into pairs preserves colimits if both of its parts do. -/
theorem preservesColimits_of_degrees (F : M ⥤ SquareZero C)
    [PreservesColimitsOfSize.{w, w'} (F ⋙ degZero C)]
    [PreservesColimitsOfSize.{w, w'} (F ⋙ degOne C)] : PreservesColimitsOfSize.{w, w'} F where
  preservesColimitsOfShape :=
    { preservesColimit :=
        { preserves := fun h ↦ ⟨isColimitOfDegrees (isColimitOfPreserves (F ⋙ degZero C) h)
            (isColimitOfPreserves (F ⋙ degOne C) h)⟩ } }

section Sum

variable [Preadditive C] [HasBinaryBiproducts C] (F G : M ⥤ C)

/-- The sum of two functors, object by object. -/
@[simps]
def sumFunctor : M ⥤ C where
  obj x := F.obj x ⊞ G.obj x
  map f := biprod.map (F.map f) (G.map f)

/-- The sum of two functors preserving colimits preserves them. -/
theorem preservesColimits_sumFunctor [PreservesColimitsOfSize.{w, w'} F]
    [PreservesColimitsOfSize.{w, w'} G] : PreservesColimitsOfSize.{w, w'} (sumFunctor F G) where
  preservesColimitsOfShape :=
    { preservesColimit :=
        { preserves := fun {c} hc ↦ by
            have h₁ := isColimitOfPreserves F hc
            have h₂ := isColimitOfPreserves G hc
            refine ⟨{
              desc := fun s ↦ biprod.desc
                (h₁.desc ⟨s.pt,
                  { app := fun j ↦ biprod.inl ≫ s.ι.app j
                    naturality := fun i j f ↦ ((biprod.inl_map_assoc _ _ _).symm.trans
                      (congrArg (biprod.inl ≫ ·) (s.w f))).trans (Category.comp_id _).symm }⟩)
                (h₂.desc ⟨s.pt,
                  { app := fun j ↦ biprod.inr ≫ s.ι.app j
                    naturality := fun i j f ↦ ((biprod.inr_map_assoc _ _ _).symm.trans
                      (congrArg (biprod.inr ≫ ·) (s.w f))).trans (Category.comp_id _).symm }⟩)
              fac := fun s j ↦ ?_
              uniq := fun s m hm ↦ ?_ }⟩
            · refine biprod.hom_ext' _ _ ?_ ?_
              · exact (biprod.inl_map_assoc _ _ _).trans
                  ((congrArg (_ ≫ ·) (biprod.inl_desc _ _)).trans (h₁.fac _ j))
              · exact (biprod.inr_map_assoc _ _ _).trans
                  ((congrArg (_ ≫ ·) (biprod.inr_desc _ _)).trans (h₂.fac _ j))
            · refine biprod.hom_ext' _ _ (h₁.hom_ext fun j ↦ ?_) (h₂.hom_ext fun j ↦ ?_)
              · rw [biprod.inl_desc, h₁.fac]
                exact (biprod.inl_map_assoc _ _ _).symm.trans (congrArg (_ ≫ ·) (hm j))
              · rw [biprod.inr_desc, h₂.fac]
                exact (biprod.inr_map_assoc _ _ _).symm.trans (congrArg (_ ≫ ·) (hm j)) } }

end Sum

section Adjunctions

variable [Preadditive C] [HasZeroObject C]

/-- The part of degree zero is left adjoint to the inclusion. -/
def degZeroAdjunction : degZero C ⊣ inZero C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun x a ↦
        { toFun := fun f ↦ (⟨f, 0⟩ : x ⟶ (inZero C).obj a)
          invFun := fun f ↦ f.zero'
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ hom_ext rfl ((isZero_zero C).eq_of_tgt _ _) }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ hom_ext rfl ((isZero_zero C).eq_of_tgt _ _) }

/-- The part of degree one is left adjoint to the inclusion. -/
def degOneAdjunction : degOne C ⊣ inOne C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun x a ↦
        { toFun := fun f ↦ (⟨0, f⟩ : x ⟶ (inOne C).obj a)
          invFun := fun f ↦ f.one'
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ hom_ext ((isZero_zero C).eq_of_tgt _ _) rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ hom_ext ((isZero_zero C).eq_of_tgt _ _) rfl }

/-- The inclusion in degree zero is left adjoint to that part. -/
def inZeroAdjunction : inZero C ⊣ degZero C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun a x ↦
        { toFun := fun f ↦ (Hom.zero' f : a ⟶ x.zero')
          invFun := fun f ↦ (⟨f, 0⟩ : (inZero C).obj a ⟶ x)
          left_inv := fun _ ↦ hom_ext rfl ((isZero_zero C).eq_of_src _ _)
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ hom_ext rfl ((isZero_zero C).eq_of_src _ _)
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- The inclusion in degree one is left adjoint to that part. -/
def inOneAdjunction : inOne C ⊣ degOne C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun a x ↦
        { toFun := fun f ↦ (Hom.one' f : a ⟶ x.one')
          invFun := fun f ↦ (⟨0, f⟩ : (inOne C).obj a ⟶ x)
          left_inv := fun _ ↦ hom_ext ((isZero_zero C).eq_of_src _ _) rfl
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ hom_ext ((isZero_zero C).eq_of_src _ _) rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

instance : PreservesColimitsOfSize.{w, w'} (degZero C) :=
  degZeroAdjunction.leftAdjoint_preservesColimits

instance : PreservesColimitsOfSize.{w, w'} (degOne C) :=
  degOneAdjunction.leftAdjoint_preservesColimits

instance : PreservesColimitsOfSize.{w, w'} (inZero C) :=
  inZeroAdjunction.leftAdjoint_preservesColimits

instance : PreservesColimitsOfSize.{w, w'} (inOne C) :=
  inOneAdjunction.leftAdjoint_preservesColimits

instance : (inZero C).Additive := inZeroAdjunction.left_adjoint_additive

instance : (inOne C).Additive := inOneAdjunction.left_adjoint_additive

variable {R : Type w} [Semiring R] [Linear R C]

instance : (inZero C).Linear R where
  map_smul _ _ := hom_ext rfl ((isZero_zero C).eq_of_src _ _)

instance : (inOne C).Linear R where
  map_smul _ _ := hom_ext ((isZero_zero C).eq_of_src _ _) rfl

section Tensor

variable [MonoidalCategory C] [MonoidalPreadditive C] [HasBinaryBiproducts C]

/-- Tensoring pairs on the left preserves colimits. -/
theorem preservesColimits_tensorLeft [∀ a : C, PreservesColimitsOfSize.{w', w'} (tensorLeft a)]
    (z : SquareZero C) :
    PreservesColimitsOfSize.{w', w'} (tensorLeft z) := by
  have : PreservesColimitsOfSize.{w', w'} (tensorLeft z ⋙ degZero C) :=
    preservesColimits_of_natIso (NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm) :
      degZero C ⋙ tensorLeft z.zero' ≅ tensorLeft z ⋙ degZero C)
  have := preservesColimits_sumFunctor.{v, u, w', w'} (degOne C ⋙ tensorLeft z.zero')
    (degZero C ⋙ tensorLeft z.one')
  have : PreservesColimitsOfSize.{w', w'} (tensorLeft z ⋙ degOne C) :=
    preservesColimits_of_natIso (NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm) :
      sumFunctor (degOne C ⋙ tensorLeft z.zero') (degZero C ⋙ tensorLeft z.one') ≅
        tensorLeft z ⋙ degOne C)
  exact preservesColimits_of_degrees _

/-- Tensoring pairs on the right preserves colimits. -/
theorem preservesColimits_tensorRight
    [∀ a : C, PreservesColimitsOfSize.{w', w'} (tensorRight a)] (z : SquareZero C) :
    PreservesColimitsOfSize.{w', w'} (tensorRight z) := by
  have : PreservesColimitsOfSize.{w', w'} (tensorRight z ⋙ degZero C) :=
    preservesColimits_of_natIso (NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm) :
      degZero C ⋙ tensorRight z.zero' ≅ tensorRight z ⋙ degZero C)
  have := preservesColimits_sumFunctor.{v, u, w', w'} (degZero C ⋙ tensorRight z.one')
    (degOne C ⋙ tensorRight z.zero')
  have : PreservesColimitsOfSize.{w', w'} (tensorRight z ⋙ degOne C) :=
    preservesColimits_of_natIso (NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm) :
      sumFunctor (degZero C ⋙ tensorRight z.one') (degOne C ⋙ tensorRight z.zero') ≅
        tensorRight z ⋙ degOne C)
  exact preservesColimits_of_degrees _

end Tensor

end Adjunctions

variable (C) in
/-- Pairs are the families indexed by two degrees. -/
def toFamily : SquareZero C ≌ (Discrete (ULift.{w} Bool) ⥤ C) where
  functor :=
    { obj := fun x ↦ Discrete.functor fun b ↦ if b.down then x.one' else x.zero'
      map := fun {x y} f ↦ Discrete.natTrans fun b ↦ match b with
        | ⟨⟨false⟩⟩ => f.zero'
        | ⟨⟨true⟩⟩ => f.one'
      map_id := fun x ↦ by ext ⟨⟨_ | _⟩⟩ <;> rfl
      map_comp := fun f g ↦ by ext ⟨⟨_ | _⟩⟩ <;> rfl }
  inverse :=
    { obj := fun F ↦ ⟨F.obj ⟨⟨false⟩⟩, F.obj ⟨⟨true⟩⟩⟩
      map := fun η ↦ ⟨η.app _, η.app _⟩ }
  unitIso := NatIso.ofComponents (fun x ↦ Iso.refl _)
    fun f ↦ by ext <;> exact (Category.comp_id _).trans (Category.id_comp _).symm
  counitIso := NatIso.ofComponents
    (fun F ↦ Discrete.natIso fun b ↦ match b with
      | ⟨⟨false⟩⟩ => Iso.refl _
      | ⟨⟨true⟩⟩ => Iso.refl _)
    fun η ↦ by ext ⟨⟨_ | _⟩⟩ <;> exact (Category.comp_id _).trans (Category.id_comp _).symm
  functor_unitIso_comp x := by ext ⟨⟨_ | _⟩⟩ <;> exact Category.id_comp _

/-- The pairs of objects of a locally presentable category form one. -/
theorem isLocallyPresentable [IsLocallyPresentable.{v} C] :
    IsLocallyPresentable.{v} (SquareZero C) := by
  have := Canon.hasLimitsOfSize_of_isLocallyPresentable C
  have : HasLimitsOfSize.{0, 0} C := hasLimitsOfSizeShrink.{0, 0, v, v} C
  have := PrTensorLemmas.isLocallyPresentable_discrete_functor (ULift.{v} Bool) C
  exact (toFamily C).symm.isLocallyPresentable

end SquareZero

end BraidedDualizability.BrTensModel.Duals

end
