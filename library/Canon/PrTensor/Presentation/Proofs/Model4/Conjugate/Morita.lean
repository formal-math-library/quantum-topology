import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Comparison
import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso
import Canon.PrTensor.Presentation.Proofs.Model.CollageInverse
import Canon.PrTensor.Presentation.Proofs.Model.BalancedTransport
import Canon.PrTensor.Presentation.Proofs.Model.Level

/-!
# Morita diagrams along equivalences of collages

A collage with a morphism to a Morita diagram all of whose functors are equivalences is a Morita
diagram, and so is one with such a morphism out of a Morita diagram.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear

namespace BraidedDualizability.BrTensModel

open Canon BraidedDualizability.TensModel

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] {B B' : Collage k P}

attribute [local instance] Collage.monoidal Collage.leftAction Collage.rightAction

variable (F : CollageHom B B')

/-- A morphism of collages is monoidal over each point. -/
@[implicit_reducible]
def pointMonoidal (j : P) : (F.app j j le_rfl).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := F.ε j
      μIso := fun X Y ↦ F.μ (le_refl j) (le_refl j) X Y
      μIso_hom_natural_left := fun f Y ↦ F.μ_naturality_left le_rfl le_rfl f Y
      μIso_hom_natural_right := fun X g ↦ F.μ_naturality_right le_rfl le_rfl X g
      associativity := fun X Y Z ↦ F.μ_assoc le_rfl le_rfl le_rfl X Y Z
      left_unitality := fun X ↦ (F.μ_lu le_rfl X).symm
      right_unitality := fun X ↦ (F.μ_ru le_rfl X).symm }

attribute [local instance] pointMonoidal

variable {i j l : P}

/-- The functors of a morphism are linear for the right action restricted along the morphism. -/
@[implicit_reducible]
def homRightLinear (h : i ≤ j) :
    letI := restrictRightAction (F.app j j le_rfl) (B'.Cell i j h)
    (F.app i j h).RightLinear (B.Cell j j le_rfl) :=
  letI := restrictRightAction (F.app j j le_rfl) (B'.Cell i j h)
  rightLinearOfIso (C := B.Cell j j le_rfl) (fun m d ↦ F.μ h le_rfl m d)
    (fun m {_ _} f ↦ F.μ_naturality_right h le_rfl m f)
    (fun f c ↦ F.μ_naturality_left h le_rfl f c)
    (fun m c c' ↦ by
      change (F.μ h le_rfl m (B.mul le_rfl le_rfl c c')).hom ≫
          (F.app i j h).map (B.assoc h le_rfl le_rfl m c c').inv =
        (B'.mulLeft h le_rfl ((F.app i j h).obj m) (F.μ le_rfl le_rfl c c').inv ≫
            (B'.assoc h le_rfl le_rfl _ _ _).inv) ≫
          B'.mulRight h le_rfl (F.μ h le_rfl m c).hom ((F.app j j le_rfl).obj c') ≫
            (F.μ h le_rfl (B.mul h le_rfl m c) c').hom
      rw [← cancel_mono ((F.app i j h).map (B.assoc h le_rfl le_rfl m c c').hom)]
      simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
        Category.comp_id]
      rw [F.μ_assoc h le_rfl le_rfl m c c', Iso.inv_hom_id_assoc, ← Collage.mulLeft_comp_assoc,
        Iso.inv_hom_id]
      simp [Collage.mulLeft])
    (fun m ↦ by
      change B'.mulLeft h le_rfl ((F.app i j h).obj m) (F.ε j).inv ≫
          (B'.ru h ((F.app i j h).obj m)).hom =
        (F.μ h le_rfl m (B.unit j)).hom ≫ (F.app i j h).map (B.ru h m).hom
      rw [← F.μ_ru h m, ← Collage.mulLeft_comp_assoc, Iso.inv_hom_id]
      simp [Collage.mulLeft])

/-- The functors of a morphism are linear for the left action restricted along the morphism. -/
@[implicit_reducible]
def homLeftLinear (h : j ≤ l) :
    letI := restrictLeftAction (F.app j j le_rfl) (B'.Cell j l h)
    (F.app j l h).LeftLinear (B.Cell j j le_rfl) :=
  letI := restrictLeftAction (F.app j j le_rfl) (B'.Cell j l h)
  leftLinearOfIso (C := B.Cell j j le_rfl) (fun d m ↦ F.μ le_rfl h d m)
    (fun f m ↦ F.μ_naturality_left le_rfl h f m)
    (fun c {_ _} f ↦ F.μ_naturality_right le_rfl h c f)
    (fun c c' m ↦ by
      change (F.μ le_rfl h (B.mul le_rfl le_rfl c c') m).hom ≫
          (F.app j l h).map (B.assoc le_rfl le_rfl h c c' m).hom =
        (B'.mulRight le_rfl h (F.μ le_rfl le_rfl c c').inv ((F.app j l h).obj m) ≫
            (B'.assoc le_rfl le_rfl h _ _ _).hom) ≫
          B'.mulLeft le_rfl h ((F.app j j le_rfl).obj c) (F.μ le_rfl h c' m).hom ≫
            (F.μ le_rfl h c (B.mul le_rfl h c' m)).hom
      rw [Category.assoc, ← F.μ_assoc le_rfl le_rfl h c c' m, ← Collage.mulRight_comp_assoc,
        Iso.inv_hom_id]
      simp [Collage.mulRight])
    (fun m ↦ by
      change B'.mulRight le_rfl h (F.ε j).inv ((F.app j l h).obj m) ≫
          (B'.lu h ((F.app j l h).obj m)).hom =
        (F.μ le_rfl h (B.unit j) m).hom ≫ (F.app j l h).map (B.lu h m).hom
      rw [← F.μ_lu h m, ← Collage.mulRight_comp_assoc, Iso.inv_hom_id]
      simp [Collage.mulRight])

variable [∀ i j h, (F.app i j h).IsEquivalence]

/-- The unit of the equivalence at a pair of points. -/
abbrev unitAt {i j : P} (h : i ≤ j) (X : B.Cell i j h) :
    (F.inverse.app i j h).obj ((F.app i j h).obj X) ≅ X :=
  (F.app i j h).asEquivalence.unitIso.symm.app X

/-- The comparisons of a morphism and of its inverse compose to those of the identity. -/
theorem inverse_μ_unitAt (h : i ≤ j) (h' : j ≤ l) (X : B.Cell i j h) (Y : B.Cell j l h') :
    (F.inverse.μ h h' ((F.app i j h).obj X) ((F.app j l h').obj Y)).hom ≫
        (F.inverse.app i l (h.trans h')).map (F.μ h h' X Y).hom ≫
          (unitAt F (h.trans h') (B.mul h h' X Y)).hom =
      B.mulHom h h' (unitAt F h X).hom (unitAt F h' Y).hom := by
  have e := F.compInverse.hom.μ_comm h h' X Y
  exact ((Category.assoc _ _ _).symm.trans e).trans
    (congrArg (_ ≫ ·) (Category.comp_id _))

/-- The comparisons of units of a morphism and of its inverse compose to that of the identity. -/
theorem inverse_ε_unitAt (j : P) :
    (F.inverse.ε j).hom ≫ (F.inverse.app j j le_rfl).map (F.ε j).hom ≫
        (unitAt F (le_refl j) (B.unit j)).hom = 𝟙 _ :=
  (Category.assoc _ _ _).symm.trans (F.compInverse.hom.ε_comm j)

/-- The inverse of the unit at a composite, after the image of the comparison. -/
theorem unitAt_inv_map_μ_inv (h : i ≤ j) (h' : j ≤ l) (X : B.Cell i j h) (Y : B.Cell j l h') :
    (unitAt F (h.trans h') (B.mul h h' X Y)).inv ≫
        (F.inverse.app i l (h.trans h')).map (F.μ h h' X Y).inv =
      B.mulHom h h' (unitAt F h X).inv (unitAt F h' Y).inv ≫
        (F.inverse.μ h h' ((F.app i j h).obj X) ((F.app j l h').obj Y)).hom := by
  rw [← cancel_epi (B.mulIso h h' (unitAt F h X) (unitAt F h' Y)).hom, Collage.mulIso_hom,
    Collage.mulHom_comp_assoc, Iso.hom_inv_id, Iso.hom_inv_id, Collage.mulHom_id,
    Category.id_comp, ← inverse_μ_unitAt F h h' X Y]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- The inverse of the unit at a unit cell, after the image of the comparison. -/
theorem unitAt_inv_map_ε_inv (j : P) :
    (unitAt F (le_refl j) (B.unit j)).inv ≫ (F.inverse.app j j le_rfl).map (F.ε j).inv =
      (F.inverse.ε j).hom := by
  rw [← Category.id_comp (unitAt F (le_refl j) (B.unit j)).inv, ← inverse_ε_unitAt F j]
  simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- The counit after the image of the inverse of the unit. -/
theorem map_unitAt_counitAt (h : i ≤ j) (X : B.Cell i j h) :
    (F.app i j h).map (unitAt F h X).inv ≫ (F.counitAt h ((F.app i j h).obj X)).hom = 𝟙 _ :=
  (F.app i j h).asEquivalence.functor_unitIso_comp X

/-- The inverse functors are linear for the right action restricted along the morphism. -/
@[implicit_reducible]
def inverseRightLinear (h : i ≤ j) :
    letI := restrictRightAction (F.app j j le_rfl) (B'.Cell i j h)
    (F.inverse.app i j h).RightLinear (B.Cell j j le_rfl) :=
  letI := restrictRightAction (F.app j j le_rfl) (B'.Cell i j h)
  rightLinearOfIso (C := B.Cell j j le_rfl)
    (fun x d ↦ B.mulIso h le_rfl (Iso.refl _) (unitAt F le_rfl d).symm ≪≫
      F.inverse.μ h le_rfl x ((F.app j j le_rfl).obj d))
    (fun x {c c'} f ↦ by
      change B.mulLeft h le_rfl ((F.inverse.app i j h).obj x) f ≫
          B.mulHom h le_rfl (𝟙 _) (unitAt F le_rfl c').inv ≫ (F.inverse.μ h le_rfl x _).hom =
        (B.mulHom h le_rfl (𝟙 _) (unitAt F le_rfl c).inv ≫ (F.inverse.μ h le_rfl x _).hom) ≫
          (F.inverse.app i j h).map (B'.mulLeft h le_rfl x ((F.app j j le_rfl).map f))
      rw [Category.assoc, ← F.inverse.μ_naturality_right h le_rfl x,
        ← Collage.mulHom_id_left B, ← Collage.mulHom_id_left B, Collage.mulHom_comp_assoc,
        Collage.mulHom_comp_assoc]
      congr 2
      exact (F.app j j le_rfl).asEquivalence.unitIso.hom.naturality f)
    (fun {x x'} f c ↦ by
      change B.mulRight h le_rfl ((F.inverse.app i j h).map f) c ≫
          B.mulHom h le_rfl (𝟙 _) (unitAt F le_rfl c).inv ≫ (F.inverse.μ h le_rfl x' _).hom =
        (B.mulHom h le_rfl (𝟙 _) (unitAt F le_rfl c).inv ≫ (F.inverse.μ h le_rfl x _).hom) ≫
          (F.inverse.app i j h).map (B'.mulRight h le_rfl f _)
      rw [Category.assoc, ← F.inverse.μ_naturality_left h le_rfl f,
        ← Collage.mulHom_id_right B, ← Collage.mulHom_id_right B, Collage.mulHom_comp_assoc,
        Collage.mulHom_comp_assoc]
      congr 2
      all_goals first
        | exact (Category.id_comp _).trans (Category.comp_id _).symm
        | exact (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun x c c' ↦ by
      change (B.mulHom h le_rfl (𝟙 _) (unitAt F le_rfl (B.mul le_rfl le_rfl c c')).inv ≫
            (F.inverse.μ h le_rfl x _).hom) ≫ (F.inverse.app i j h).map
          (B'.mulLeft h le_rfl x (F.μ le_rfl le_rfl c c').inv ≫
            (B'.assoc h le_rfl le_rfl _ _ _).inv) =
        (B.assoc h le_rfl le_rfl _ c c').inv ≫
          B.mulRight h le_rfl (B.mulHom h le_rfl (𝟙 _) (unitAt F le_rfl c).inv ≫
              (F.inverse.μ h le_rfl x _).hom) c' ≫
            B.mulHom h le_rfl (𝟙 _) (unitAt F le_rfl c').inv ≫ (F.inverse.μ h le_rfl _ _).hom
      have key := unitAt_inv_map_μ_inv F le_rfl le_rfl c c'
      rw [← cancel_mono ((F.inverse.app i j h).map (B'.assoc h le_rfl le_rfl x _ _).hom)]
      simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Category.comp_id]
      rw [← F.inverse.μ_naturality_right h le_rfl x, ← Collage.mulHom_id_left B,
        Collage.mulHom_comp_assoc, Category.id_comp, key, ← Category.comp_id (𝟙 _),
        ← Collage.mulHom_comp_assoc, Collage.mulHom_id_left B _ _ _
          (F.inverse.μ le_rfl le_rfl _ _).hom, Iso.eq_inv_comp,
        ← reassoc_of% (B.assoc_naturality h le_rfl le_rfl (𝟙 _) (unitAt F le_rfl c).inv
          (unitAt F le_rfl c').inv), ← F.inverse.μ_assoc h le_rfl le_rfl x _ _,
        ← Collage.mulHom_id_right B, ← Collage.mulHom_id_right B]
      simp only [Collage.mulHom_comp_assoc, Category.id_comp, Category.comp_id])
    (fun x ↦ by
      change (B.ru h ((F.inverse.app i j h).obj x)).hom =
        (B.mulHom h le_rfl (𝟙 _) (unitAt F le_rfl (B.unit j)).inv ≫
            (F.inverse.μ h le_rfl x _).hom) ≫
          (F.inverse.app i j h).map
            (B'.mulLeft h le_rfl x (F.ε j).inv ≫ (B'.ru h x).hom)
      have key := unitAt_inv_map_ε_inv F j
      rw [Functor.map_comp, Category.assoc, ← reassoc_of% (F.inverse.μ_naturality_right h le_rfl x),
        ← Collage.mulHom_id_left B, Collage.mulHom_comp_assoc, Category.id_comp, key,
        Collage.mulHom_id_left, F.inverse.μ_ru h x])

/-- The inverse functors are linear for the left action restricted along the morphism. -/
@[implicit_reducible]
def inverseLeftLinear (h : j ≤ l) :
    letI := restrictLeftAction (F.app j j le_rfl) (B'.Cell j l h)
    (F.inverse.app j l h).LeftLinear (B.Cell j j le_rfl) :=
  letI := restrictLeftAction (F.app j j le_rfl) (B'.Cell j l h)
  leftLinearOfIso (C := B.Cell j j le_rfl)
    (fun d x ↦ B.mulIso le_rfl h (unitAt F le_rfl d).symm (Iso.refl _) ≪≫
      F.inverse.μ le_rfl h ((F.app j j le_rfl).obj d) x)
    (fun {c c'} f x ↦ by
      change B.mulRight le_rfl h f ((F.inverse.app j l h).obj x) ≫
          B.mulHom le_rfl h (unitAt F le_rfl c').inv (𝟙 _) ≫ (F.inverse.μ le_rfl h _ x).hom =
        (B.mulHom le_rfl h (unitAt F le_rfl c).inv (𝟙 _) ≫ (F.inverse.μ le_rfl h _ x).hom) ≫
          (F.inverse.app j l h).map (B'.mulRight le_rfl h ((F.app j j le_rfl).map f) x)
      rw [Category.assoc, ← F.inverse.μ_naturality_left le_rfl h,
        ← Collage.mulHom_id_right B, ← Collage.mulHom_id_right B, Collage.mulHom_comp_assoc,
        Collage.mulHom_comp_assoc]
      congr 2
      exact (F.app j j le_rfl).asEquivalence.unitIso.hom.naturality f)
    (fun c {x x'} f ↦ by
      change B.mulLeft le_rfl h c ((F.inverse.app j l h).map f) ≫
          B.mulHom le_rfl h (unitAt F le_rfl c).inv (𝟙 _) ≫ (F.inverse.μ le_rfl h _ x').hom =
        (B.mulHom le_rfl h (unitAt F le_rfl c).inv (𝟙 _) ≫ (F.inverse.μ le_rfl h _ x).hom) ≫
          (F.inverse.app j l h).map (B'.mulLeft le_rfl h _ f)
      rw [Category.assoc, ← F.inverse.μ_naturality_right le_rfl h,
        ← Collage.mulHom_id_left B, ← Collage.mulHom_id_left B, Collage.mulHom_comp_assoc,
        Collage.mulHom_comp_assoc]
      congr 2
      all_goals first
        | exact (Category.id_comp _).trans (Category.comp_id _).symm
        | exact (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun c c' x ↦ by
      change (B.mulHom le_rfl h (unitAt F le_rfl (B.mul le_rfl le_rfl c c')).inv (𝟙 _) ≫
            (F.inverse.μ le_rfl h _ x).hom) ≫ (F.inverse.app j l h).map
          (B'.mulRight le_rfl h (F.μ le_rfl le_rfl c c').inv x ≫
            (B'.assoc le_rfl le_rfl h _ _ _).hom) =
        (B.assoc le_rfl le_rfl h c c' _).hom ≫
          B.mulLeft le_rfl h c (B.mulHom le_rfl h (unitAt F le_rfl c').inv (𝟙 _) ≫
              (F.inverse.μ le_rfl h _ x).hom) ≫
            B.mulHom le_rfl h (unitAt F le_rfl c).inv (𝟙 _) ≫ (F.inverse.μ le_rfl h _ _).hom
      have key := unitAt_inv_map_μ_inv F le_rfl le_rfl c c'
      rw [Functor.map_comp, Category.assoc,
        ← reassoc_of% (F.inverse.μ_naturality_left le_rfl h),
        ← Collage.mulHom_id_right B, Collage.mulHom_comp_assoc, Category.id_comp, key,
        ← Category.comp_id (𝟙 _), ← Collage.mulHom_comp_assoc,
        Collage.mulHom_id_right B _ _ (F.inverse.μ le_rfl le_rfl _ _).hom,
        F.inverse.μ_assoc le_rfl le_rfl h _ _ x,
        reassoc_of% (B.assoc_naturality le_rfl le_rfl h (unitAt F le_rfl c).inv
          (unitAt F le_rfl c').inv (𝟙 _)),
        ← Collage.mulHom_id_left B, ← Collage.mulHom_id_left B]
      simp only [Collage.mulHom_comp_assoc, Category.id_comp, Category.comp_id])
    (fun x ↦ by
      change (B.lu h ((F.inverse.app j l h).obj x)).hom =
        (B.mulHom le_rfl h (unitAt F le_rfl (B.unit j)).inv (𝟙 _) ≫
            (F.inverse.μ le_rfl h _ x).hom) ≫
          (F.inverse.app j l h).map
            (B'.mulRight le_rfl h (F.ε j).inv x ≫ (B'.lu h x).hom)
      have key := unitAt_inv_map_ε_inv F j
      rw [Functor.map_comp, Category.assoc, ← reassoc_of% (F.inverse.μ_naturality_left le_rfl h),
        ← Collage.mulHom_id_right B, Collage.mulHom_comp_assoc, Category.id_comp, key,
        Collage.mulHom_id_right, F.inverse.μ_lu h x])

/-- A natural isomorphism that commutes with balancings is an isomorphism of balanced functors. -/
def balancedIsoOfNatIso {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
    {M N L : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction C M] [Category.{u} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction C N] [Category.{u} L] [Preadditive L] [Linear k L]
    {S T : BalancedFunctor k C M N L} (e : S.toFunctor ≅ T.toFunctor)
    (he : ∀ m c n, (S.balance m c n).hom ≫ (e.hom.app m).app (c ⊙ₗ n) =
      (e.hom.app (m ⊙ᵣ c)).app n ≫ (T.balance m c n).hom) : S ≅ T where
  hom := { toNatTrans := e.hom, comm := he }
  inv :=
    { toNatTrans := e.inv
      comm := fun m c n ↦ by
        rw [← cancel_epi ((e.app (m ⊙ᵣ c)).app n).hom]
        change (e.hom.app (m ⊙ᵣ c)).app n ≫ _ ≫ _ = (e.hom.app (m ⊙ᵣ c)).app n ≫ _ ≫ _
        rw [← reassoc_of% (he m c n), ← NatTrans.comp_app_assoc, Iso.hom_inv_id_app,
          ← NatTrans.comp_app, Iso.hom_inv_id_app]
        simp }
  hom_inv_id := BalancedFunctor.hom_ext e.hom_inv_id
  inv_hom_id := BalancedFunctor.hom_ext e.inv_hom_id

attribute [local instance] homRightLinear homLeftLinear inverseRightLinear inverseLeftLinear

include F in
/-- A collage with an equivalence to a Morita diagram is one. -/
theorem isMoritaDiagram_of_equivalence (hB' : B'.IsMoritaDiagram) : B.IsMoritaDiagram where
  universal {i j l} h h' := by
    let J := F.app j j le_rfl
    let := restrictRightAction J (B'.Cell i j h)
    let := restrictLeftAction J (B'.Cell j l h')
    let Q := F.inverse.app i j h
    let R := F.inverse.app j l h'
    have h₁ := isBalancedDeligneKellyProduct_restrict J (hB'.universal h h')
    let τ := (F.app i j h).asEquivalence.unitIso.symm
    let τ' := (F.app i j h).asEquivalence.counitIso
    let σ := (F.app j l h').asEquivalence.unitIso.symm
    let σ' := (F.app j l h').asEquivalence.counitIso
    have h₂ := isBalancedDeligneKellyProduct_pullback (F.app i j h) Q (F.app j l h') R
      (F.cocontinuous i j h) (F.inverse.cocontinuous i j h)
      (F.cocontinuous j l h') (F.inverse.cocontinuous j l h') τ τ' σ σ'
      (fun m d ↦ by
        change (B.mulHom h le_rfl (𝟙 _) (unitAt F le_rfl d).inv ≫
              (F.inverse.μ h le_rfl _ _).hom) ≫
            Q.map (F.μ h le_rfl m d).hom ≫ (unitAt F h _).hom =
          B.mulRight h le_rfl (unitAt F h m).hom d
        rw [Category.assoc, inverse_μ_unitAt F h le_rfl m d, Collage.mulHom_comp,
          Category.id_comp, Iso.inv_hom_id, Collage.mulHom_id_right])
      (fun x d ↦ by
        change (F.μ h le_rfl _ d).hom ≫ (F.app i j h).map (B.mulHom h le_rfl (𝟙 _)
              (unitAt F le_rfl d).inv ≫ (F.inverse.μ h le_rfl x _).hom) ≫
            (F.counitAt h _).hom =
          B'.mulRight h le_rfl (F.counitAt h x).hom ((F.app j j le_rfl).obj d)
        erw [Functor.map_comp, Category.assoc, ← reassoc_of% (F.μ_naturality h le_rfl (𝟙 _))]
        rw [CategoryTheory.Functor.map_id]
        erw [F.map_invμ h le_rfl x ((F.app j j le_rfl).obj d)]
        erw [Iso.hom_inv_id_assoc]
        change _ ≫ B'.mulHom h le_rfl (F.counitAt h x).hom (F.counitAt le_rfl _).hom = _
        erw [Collage.mulHom_comp, Category.id_comp, map_unitAt_counitAt,
          Collage.mulHom_id_right]
        rfl)
      (fun d n ↦ by
        change (B.mulHom le_rfl h' (unitAt F le_rfl d).inv (𝟙 _) ≫
              (F.inverse.μ le_rfl h' _ _).hom) ≫
            R.map (F.μ le_rfl h' d n).hom ≫ (unitAt F h' _).hom =
          B.mulLeft le_rfl h' d (unitAt F h' n).hom
        rw [Category.assoc, inverse_μ_unitAt F le_rfl h' d n, Collage.mulHom_comp,
          Category.id_comp, Iso.inv_hom_id, Collage.mulHom_id_left])
      (fun d x ↦ by
        change (F.μ le_rfl h' d _).hom ≫ (F.app j l h').map (B.mulHom le_rfl h'
              (unitAt F le_rfl d).inv (𝟙 _) ≫ (F.inverse.μ le_rfl h' _ x).hom) ≫
            (F.counitAt h' _).hom =
          B'.mulLeft le_rfl h' ((F.app j j le_rfl).obj d) (F.counitAt h' x).hom
        erw [Functor.map_comp, Category.assoc,
          ← reassoc_of% (F.μ_naturality le_rfl h' (unitAt F le_rfl d).inv)]
        rw [CategoryTheory.Functor.map_id]
        erw [F.map_invμ le_rfl h' ((F.app j j le_rfl).obj d) x]
        erw [Iso.hom_inv_id_assoc]
        change _ ≫ B'.mulHom le_rfl h' (F.counitAt le_rfl _).hom (F.counitAt h' x).hom = _
        erw [Collage.mulHom_comp, Category.id_comp, map_unitAt_counitAt,
          Collage.mulHom_id_left]
        rfl) h₁
    let G : CocontinuousLinearFunctor k (B'.Cell i l (h.trans h')) (B.Cell i l (h.trans h')) :=
      ⟨F.inverse.app i l (h.trans h'), F.inverse.cocontinuous i l (h.trans h')⟩
    have : G.obj.IsEquivalence := inferInstanceAs (F.app i l (h.trans h')).inv.IsEquivalence
    let c (m : B.Cell i j h) (n : B.Cell j l h') :
        G.obj.obj (B'.mul h h' ((F.app i j h).obj m) ((F.app j l h').obj n)) ≅ B.mul h h' m n :=
      G.obj.mapIso (F.μ h h' m n) ≪≫ unitAt F (h.trans h') _
    have hnat : ∀ {m m' : B.Cell i j h} (f : m ⟶ m') {n n' : B.Cell j l h'} (g : n ⟶ n'),
        G.obj.map (B'.mulHom h h' ((F.app i j h).map f) ((F.app j l h').map g)) ≫ (c m' n').hom =
          (c m n).hom ≫ B.mulHom h h' f g := fun {m m'} f {n n'} g ↦ by
      simp only [c, Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← Functor.map_comp_assoc,
        F.μ_naturality]
      rw [Functor.map_comp, Category.assoc]
      exact congrArg (_ ≫ ·)
        ((F.app i l (h.trans h')).asEquivalence.unitIso.inv.naturality _)
    have hl : ∀ (m : B.Cell i j h) {n n' : B.Cell j l h'} (g : n ⟶ n'),
        G.obj.map (B'.mulLeft h h' ((F.app i j h).obj m) ((F.app j l h').map g)) ≫ (c m n').hom =
          (c m n).hom ≫ B.mulLeft h h' m g := fun m _ _ g ↦ by
      have := hnat (𝟙 m) g
      simp only [CategoryTheory.Functor.map_id, Collage.mulHom_id_left] at this
      exact this
    have hr : ∀ {m m' : B.Cell i j h} (f : m ⟶ m') (n : B.Cell j l h'),
        G.obj.map (B'.mulRight h h' ((F.app i j h).map f) ((F.app j l h').obj n)) ≫ (c m' n).hom =
          (c m n).hom ≫ B.mulRight h h' f n := fun f n ↦ by
      have := hnat f (𝟙 n)
      simp only [CategoryTheory.Functor.map_id, Collage.mulHom_id_right] at this
      exact this
    refine (h₂.postcompObj G).of_iso
      (balancedIsoOfNatIso (NatIso.ofComponents (fun m ↦ NatIso.ofComponents (c m) (hl m))
        fun f ↦ NatTrans.ext (funext fun n ↦ hr f n)) fun m d n ↦ ?_)
      ⟨B.cocontinuous_left h h', B.cocontinuous_right h h'⟩
    change G.obj.map (B'.mulRight h h' (F.μ h le_rfl m d).inv ((F.app j l h').obj n) ≫
            (B'.assoc h le_rfl h' _ _ _).hom ≫
              B'.mulLeft h h' ((F.app i j h).obj m) (F.μ le_rfl h' d n).hom) ≫
          G.obj.map (F.μ h h' m (B.mul le_rfl h' d n)).hom ≫ (unitAt F (h.trans h') _).hom =
        (G.obj.map (F.μ h h' (B.mul h le_rfl m d) n).hom ≫ (unitAt F (h.trans h') _).hom) ≫
          (B.assoc h le_rfl h' m d n).hom
    simp only [← Functor.map_comp_assoc, Category.assoc]
    rw [← F.μ_assoc h le_rfl h' m d n, ← Collage.mulRight_comp_assoc, Iso.inv_hom_id]
    simp only [Collage.mulRight, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    rw [Functor.map_comp, Category.assoc]
    exact congrArg (_ ≫ ·) ((F.app i l (h.trans h')).asEquivalence.unitIso.inv.naturality _)

include F in
/-- A collage with an equivalence from a Morita diagram is one. -/
theorem isMoritaDiagram_of_equivalence_from (hB : B.IsMoritaDiagram) : B'.IsMoritaDiagram :=
  have : ∀ i j h, (F.inverse.app i j h).IsEquivalence := fun i j h ↦
    inferInstanceAs (F.app i j h).inv.IsEquivalence
  isMoritaDiagram_of_equivalence F.inverse hB

end BraidedDualizability.BrTensModel

end
