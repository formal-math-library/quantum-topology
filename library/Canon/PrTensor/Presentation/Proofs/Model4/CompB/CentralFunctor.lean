import Canon.PrTensor.Presentation.Proofs.Model.CollageBundled
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CentralSystem
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.CollageBicategory
import Canon.PrTensor.Presentation.Proofs.Model4.CompB.MiddleExchange

/-!
# The monoidal functors and the crossings of a central system

At each point a central system is a monoidal functor to the diagonal category. Its crossings are
trivial at the unit of the acting category and at the units of the collage.

## Main definitions

* `BraidedDualizability.BrTensModel.CentralSystem.objMonoidal`: the monoidal structure at a point.
* `BraidedDualizability.BrTensModel.cellArrow`: a cell as an arrow of the bicategory of the
  collage.

## Main results

* `BraidedDualizability.BrTensModel.CentralSystem.cross_tensorUnit`,
  `BraidedDualizability.BrTensModel.CentralSystem.cross_unit`: crossings at units are trivial.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q]

/-- A point of a collage as an object of its bicategory. -/
abbrev pointObj (B : Collage k Q) (q : Q) : CollagePoints B := ⟨q⟩

/-- A cell as an arrow of the bicategory of its collage. -/
abbrev cellArrow {B : Collage k Q} {p q : Q} {g : p ≤ q} (X : B.Cell p q g) :
    pointObj B p ⟶ pointObj B q :=
  CollageArrow.mk g X

section Bicategory

open Bicategory

variable {W : Type*} [Bicategory W] {a b : W}

/-- A crossing over a cell that is multiplicative at the unit is the crossing of unitors. -/
theorem crossing_eq_of_idem {E : a ⟶ a} {F : b ⟶ b} {m : a ⟶ b} (e : 𝟙 a ≅ E) (f : 𝟙 b ≅ F)
    (c : E ≫ m ≅ m ≫ F)
    (h : (λ_ E).hom ▷ m ≫ c.hom =
      e.hom ▷ E ▷ m ≫ (α_ E E m).hom ≫ E ◁ c.hom ≫ (α_ E m F).inv ≫ c.hom ▷ F ≫
        (α_ m F F).hom ≫ m ◁ (f.inv ▷ F ≫ (λ_ F).hom)) :
    e.hom ▷ m ≫ c.hom = (λ_ m).hom ≫ (ρ_ m).inv ≫ m ◁ f.hom := by
  let d := (λ_ m).inv ≫ e.hom ▷ m ≫ c.hom ≫ m ◁ f.inv ≫ (ρ_ m).hom
  have hd : e.hom ▷ m ≫ c.hom = (λ_ m).hom ≫ d ≫ (ρ_ m).inv ≫ m ◁ f.hom := by
    simp [d, ← whiskerLeft_comp, reassoc_of% Iso.hom_inv_id]
  suffices d = 𝟙 m by rw [hd, this, Category.id_comp]
  have key : d ▷ F = 𝟙 _ := by
    have h' : (λ_ E).hom ▷ m ≫ c.hom = (λ_ E).hom ▷ m ≫ c.hom ≫ 𝟙 _ := by simp
    have := h
    rw [← cancel_epi ((λ_ E).hom ▷ m ≫ c.hom), Category.assoc]
    calc (λ_ E).hom ▷ m ≫ c.hom ≫ d ▷ F
        = 𝟙 _ ⊗≫ c.hom ⊗≫ ((e.hom ▷ m ≫ c.hom) ▷ F) ⊗≫ m ◁ f.inv ▷ F ⊗≫ 𝟙 _ := by
          simp only [d]; bicategory
      _ = (λ_ E).hom ▷ m ≫ c.hom := by
          rw [h]
          have ex := whisker_exchange e.hom c.hom
          calc _ = 𝟙 _ ⊗≫ ((𝟙 a) ◁ c.hom ≫ e.hom ▷ (m ≫ F)) ⊗≫ c.hom ▷ F ⊗≫
                  m ◁ f.inv ▷ F ⊗≫ 𝟙 _ := by bicategory
            _ = _ := by rw [ex]; bicategory
      _ = _ := by simp
  calc d = 𝟙 _ ⊗≫ d ▷ 𝟙 b ⊗≫ m ◁ (f.hom ≫ f.inv) ⊗≫ 𝟙 _ := by rw [f.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ (d ▷ 𝟙 b ≫ m ◁ f.hom) ⊗≫ m ◁ f.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (m ◁ f.hom ≫ d ▷ F) ⊗≫ m ◁ f.inv ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ m ◁ (f.hom ≫ f.inv) ⊗≫ 𝟙 _ := by rw [key]; bicategory
    _ = 𝟙 m := by rw [f.hom_inv_id]; bicategory

/-- A crossing that is multiplicative at a unit cell is the crossing of unitors. -/
theorem crossing_unit_eq_of_idem {v : a ⟶ a} (c : v ≫ 𝟙 a ≅ 𝟙 a ≫ v)
    (h : v ◁ (λ_ (𝟙 a)).hom ≫ c.hom =
      (α_ v (𝟙 a) (𝟙 a)).inv ≫ c.hom ▷ 𝟙 a ≫ (α_ (𝟙 a) v (𝟙 a)).hom ≫ 𝟙 a ◁ c.hom ≫
        (α_ (𝟙 a) (𝟙 a) v).inv ≫ (λ_ (𝟙 a)).hom ▷ v) :
    c.hom = (ρ_ v).hom ≫ (λ_ v).inv := by
  let d := (ρ_ v).inv ≫ c.hom ≫ (λ_ v).hom
  suffices d = 𝟙 v by
    calc c.hom = (ρ_ v).hom ≫ d ≫ (λ_ v).inv := by simp [d]
      _ = _ := by rw [this, Category.id_comp]
  have hd : d = d ≫ d := by
    calc d = (ρ_ v).inv ≫ ((ρ_ v).inv ▷ 𝟙 a ≫ (α_ v (𝟙 a) (𝟙 a)).hom) ≫
          (v ◁ (λ_ (𝟙 a)).hom ≫ c.hom) ≫ (λ_ v).hom := by simp [d]
      _ = 𝟙 _ ⊗≫ c.hom ⊗≫ c.hom ⊗≫ 𝟙 _ := by rw [h]; bicategory
      _ = d ≫ d := by simp only [d]; bicategory
  have : IsIso d := by simp only [d]; infer_instance
  exact ((cancel_epi d).mp ((Category.comp_id d).trans hd)).symm

end Bicategory

namespace CentralSystem

open MonoidalCategory

variable {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  [Preadditive A] [Linear k A] {br : ∀ a a' : A, a ⊗ a' ≅ a' ⊗ a}
  {B : Collage k Q} (S : CentralSystem B A br)

/-- The functor of a central system at a point is monoidal. -/
@[implicit_reducible]
def objMonoidal (q : Q) : letI := B.monoidal q; (S.obj q).Monoidal :=
  letI := B.monoidal q
  Functor.CoreMonoidal.toMonoidal
    { εIso := S.ε q
      μIso := S.μ q
      μIso_hom_natural_left := fun f a ↦ S.μ_naturality_left q f a
      μIso_hom_natural_right := fun a f ↦ S.μ_naturality_right q a f
      associativity := fun a a' a'' ↦ S.μ_assoc q a a' a''
      left_unitality := fun a ↦ (S.μ_lu q a).symm
      right_unitality := fun a ↦ (S.μ_ru q a).symm }

open Bicategory in
/-- The crossing of the unit of the acting category is that of the unitors. -/
theorem cross_tensorUnit {p q : Q} (g : p ≤ q) (X : B.Cell p q g) :
    B.mulRight le_rfl g (S.ε p).hom X ≫ (S.cross g (𝟙_ A) X).hom =
      (B.lu g X).hom ≫ (B.ru g X).inv ≫ B.mulLeft g le_rfl X (S.ε q).hom := by
  let E : pointObj B p ⟶ pointObj B p := cellArrow ((S.obj p).obj (𝟙_ A))
  let F : pointObj B q ⟶ pointObj B q := cellArrow ((S.obj q).obj (𝟙_ A))
  let m : pointObj B p ⟶ pointObj B q := cellArrow X
  let e : 𝟙 (pointObj B p) ≅ E := ⟨(S.ε p).hom, (S.ε p).inv, (S.ε p).hom_inv_id,
    (S.ε p).inv_hom_id⟩
  let f : 𝟙 (pointObj B q) ≅ F := ⟨(S.ε q).hom, (S.ε q).inv, (S.ε q).hom_inv_id,
    (S.ε q).inv_hom_id⟩
  let c : E ≫ m ≅ m ≫ F := ⟨(S.cross g _ X).hom, (S.cross g _ X).inv,
    (S.cross g _ X).hom_inv_id, (S.cross g _ X).inv_hom_id⟩
  refine crossing_eq_of_idem e f c ?_
  have hq : B.mulRight le_rfl le_rfl (S.ε q).inv ((S.obj q).obj (𝟙_ A)) ≫
      (B.lu le_rfl ((S.obj q).obj (𝟙_ A))).hom =
      (S.μ q (𝟙_ A) (𝟙_ A)).hom ≫ (S.obj q).map (λ_ (𝟙_ A)).hom := by
    rw [← S.μ_lu, ← Category.assoc, ← B.mulRight_comp, Iso.inv_hom_id]
    simp [Collage.mulRight]
  change B.mulRight le_rfl g (B.lu le_rfl _).hom X ≫ (S.cross g _ X).hom = B.mulRight _ _
    (B.mulRight le_rfl le_rfl (S.ε p).hom _) X ≫ (B.assoc _ _ _ _ _ _).hom ≫ B.mulLeft _ _ _ _ ≫
    (B.assoc _ _ _ _ _ _).inv ≫ B.mulRight _ _ _ _ ≫ (B.assoc _ _ _ _ _ _).hom ≫
      B.mulLeft g le_rfl X (B.mulRight le_rfl le_rfl (S.ε q).inv _ ≫ (B.lu le_rfl _).hom)
  rw [hq, B.mulLeft_comp, ← S.μ_lu, B.mulRight_comp, B.mulRight_comp]
  simp only [Category.assoc]
  rw [S.cross_naturality_left, reassoc_of% (S.cross_tensor g (𝟙_ A) (𝟙_ A) X)]

open Bicategory in
/-- The crossing at a unit of the collage is that of the unitors. -/
theorem cross_unit (q : Q) (a : A) :
    (S.cross (le_refl q) a (B.unit q)).hom =
      (B.ru le_rfl ((S.obj q).obj a)).hom ≫ (B.lu le_rfl ((S.obj q).obj a)).inv := by
  let v : pointObj B q ⟶ pointObj B q := cellArrow ((S.obj q).obj a)
  let c : v ≫ 𝟙 (pointObj B q) ≅ 𝟙 (pointObj B q) ≫ v := ⟨(S.cross le_rfl a (B.unit q)).hom,
    (S.cross le_rfl a (B.unit q)).inv, (S.cross le_rfl a (B.unit q)).hom_inv_id,
    (S.cross le_rfl a (B.unit q)).inv_hom_id⟩
  refine crossing_unit_eq_of_idem c ?_
  change B.mulLeft le_rfl le_rfl _ (B.lu le_rfl (B.unit q)).hom ≫ (S.cross le_rfl a _).hom = _
  rw [S.cross_naturality_right, S.cross_comp]
  simp only [Category.assoc]
  rfl

end CentralSystem

end BraidedDualizability.BrTensModel

end
