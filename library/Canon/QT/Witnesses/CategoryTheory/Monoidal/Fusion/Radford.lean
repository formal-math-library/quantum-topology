import Canon.CategoryTheory.Monoidal.Fusion.Radford
import Canon.CategoryTheory.Monoidal.Fusion.Radford.Sanity
import Mathlib.CategoryTheory.SingleObj

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.Radford

/-- `Perm Bool` is commutative. -/
theorem permBool_mul_comm (a b : Equiv.Perm Bool) : a * b = b * a := by
  revert a b; decide

/-- The objects of the monoidal 2-group on `ℤ`: the integers. -/
structure ZTwoGroup where
  /-- The integer. -/
  n : ℤ

/-- The object `1`, the generator. -/
def gen : ZTwoGroup := ⟨1⟩

/-- The object `-1`, the dual of the generator. -/
def genInv : ZTwoGroup := ⟨-1⟩

/-- The object `0`, the tensor unit. -/
def zero : ZTwoGroup := ⟨0⟩

/-- One 1-cell between any two objects; 2-cells `Perm Bool` under multiplication; identity
structure cells. -/
instance : Bicategory.{0, 0} ZTwoGroup where
  Hom _ _ := SingleObj (Equiv.Perm Bool)
  id _ := SingleObj.star _
  comp _ _ := SingleObj.star _
  homCategory _ _ := inferInstance
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; rfl
  comp_whiskerLeft := by intros; rfl
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; rfl
  whiskerRight_comp := by intros; rfl
  whisker_assoc := by intros; rfl
  whisker_exchange := by intros; exact permBool_mul_comm _ _
  pentagon := by intros; rfl
  triangle := by intros; rfl

/-- The tensor `(m, n) ↦ m + n` on objects, `(η, θ) ↦ ηθ` on 2-cells. -/
def T₀ : ZTwoGroup × ZTwoGroup ⥤ᵖ ZTwoGroup where
  obj p := ⟨p.1.n + p.2.n⟩
  map _ := SingleObj.star _
  map₂ η := (show Equiv.Perm Bool from η.1) * (show Equiv.Perm Bool from η.2)
  map₂_id _ := rfl
  map₂_comp η θ := congrArg
    (fun x => (show Equiv.Perm Bool from θ.1) * x * (show Equiv.Perm Bool from η.2))
    (permBool_mul_comm η.1 θ.2)
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by intros; rfl
  map₂_whisker_right := by intros; rfl
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

/-- The strong transformation with identity components and cells. -/
def trivTrans {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ ZTwoGroup)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : Equiv.Perm Bool) = G.map₂ η)
    (hI : ∀ a : C, ((F.mapId a).hom : Equiv.Perm Bool) = (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : Equiv.Perm Bool) = (G.mapComp f g).hom) :
    Pseudofunctor.StrongTrans F G where
  app _ := SingleObj.star _
  naturality _ := Iso.refl _
  naturality_naturality η := h₂ η
  naturality_id a := (hI a).symm
  naturality_comp f g := (hC f g).symm

/-- The adjoint equivalence built from `trivTrans`. -/
def trivEquiv {C : Type} [Bicategory.{0, 0} C] (F G : C ⥤ᵖ ZTwoGroup)
    (h₂ : ∀ {a b : C} {f g : a ⟶ b} (η : f ⟶ g), (F.map₂ η : Equiv.Perm Bool) = G.map₂ η)
    (hI : ∀ a : C, ((F.mapId a).hom : Equiv.Perm Bool) = (G.mapId a).hom)
    (hC : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c),
      ((F.mapComp f g).hom : Equiv.Perm Bool) = (G.mapComp f g).hom) :
    Bicategory.Equivalence F G :=
  Equivalence.mkOfAdjointifyCounit (f := trivTrans F G h₂ hI hC)
    (g := trivTrans G F (fun η => (h₂ η).symm) (fun a => (hI a).symm) fun f g => (hC f g).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) fun _ => rfl)

/-- Tensor and associator of the 2-group. -/
def S₀ : TensorAssociator ZTwoGroup :=
  ⟨T₀, trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl⟩

/-- Unit `0` and unitors of the 2-group. -/
def U₀ : TensorUnit S₀ :=
  ⟨zero, trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl),
    trivEquiv _ _ (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl⟩

/-- The monoidal bicategory structure of the 2-group on `ℤ`, with identity structure cells. -/
def zMB : MonoidalBicategory ZTwoGroup where
  toTensorAssociator := S₀
  pentagonator := ⟨fun _ _ _ _ => Iso.refl _, fun _ _ _ _ => rfl⟩
  associahedron _ _ _ _ _ := rfl
  tensorUnit := U₀
  twoUnitors := ⟨fun _ _ => Iso.refl _, fun _ _ => rfl, fun _ _ => Iso.refl _, fun _ _ => rfl,
    fun _ _ => Iso.refl _, fun _ _ => rfl⟩
  unitPrism₂ _ _ _ := rfl
  unitPrism₃ _ _ _ := rfl

/-- The swap, a non-identity 2-cell. -/
def sw : Equiv.Perm Bool := Equiv.swap false true

/-- The identity 2-cell, as an element of `Perm Bool`. -/
def one : Equiv.Perm Bool := 1

/-- The unique 1-cell `ev : 1 ⊗ (-1) → 0`. -/
def evCell : zMB.tensorObj gen genInv ⟶ zMB.tensorUnit.unit := SingleObj.star _

/-- The unique 1-cell `0 → 1 ⊗ (-1)`, serving as `ev^R` and as `ev^L`. -/
def evAdjCell : zMB.tensorUnit.unit ⟶ zMB.tensorObj gen genInv := SingleObj.star _

/-- The adjunction `ev ⊣ ev^R` with identity unit and counit. -/
def evAdjR : evCell ⊣ evAdjCell where
  unit := one
  counit := one
  left_triangle := by
    show @Eq (Equiv.Perm Bool) _ _
    decide
  right_triangle := by
    show @Eq (Equiv.Perm Bool) _ _
    decide

/-- The adjunction `ev^L ⊣ ev` with identity unit and counit. -/
def evAdjL : evAdjCell ⊣ evCell where
  unit := one
  counit := one
  left_triangle := by
    show @Eq (Equiv.Perm Bool) _ _
    decide
  right_triangle := by
    show @Eq (Equiv.Perm Bool) _ _
    decide

/-- The adjunction `ev^R ⊣ ev` of Lemma 20.1 with unit and counit the swap. -/
def evAmbidex : evAdjCell ⊣ evCell where
  unit := sw
  counit := sw
  left_triangle := by
    show @Eq (Equiv.Perm Bool) _ _
    decide
  right_triangle := by
    show @Eq (Equiv.Perm Bool) _ _
    decide

/-- The Radford datum of the invertible object `gen = 1` of the monoidal 2-group on `ℤ`: dual
`-1`, the unique 1-cells as `ev`, `coev`, `ev^R`, `ev^L`, the adjunctions `ev ⊣ ev^R` and
`ev^L ⊣ ev` with identity unit and counit, and the adjunction `ev^R ⊣ ev` of Lemma 20.1 with
unit and counit the swap; the canonical `ev^R ≅ ev^L` is then the swap (`ambidexIso_hom_ne_id`).
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, p. 41, prose
(naming remark after Corollary 20.2).
Catalogue: qt-def-radford-isomorphism. -/
def radInt : zMB.RadfordData gen where
  dual := genInv
  ev := evCell
  coev := SingleObj.star _
  zigzagLeft := Iso.refl _
  zigzagRight := Iso.refl _
  evR := evAdjCell
  adjR := evAdjR
  evL := evAdjCell
  adjL := evAdjL
  ambidex := evAmbidex

/-- The unit of the adjunction `ev^R ⊣ ev` of `radInt` is the swap, not the identity. -/
theorem ambidex_unit_ne_id : radInt.ambidex.unit ≠ 𝟙 _ := by
  show @Ne (Equiv.Perm Bool) sw 1
  decide

/-- The canonical identification `ev^R ≅ ev^L` of `radInt` (Lemma 20.1) is the swap,
not the identity 2-cell. -/
theorem ambidexIso_hom_ne_id : radInt.ambidexIso.hom ≠ 𝟙 _ := by
  show @Ne (Equiv.Perm Bool) _ _
  decide

/-- The dual of the generator is `-1`. -/
theorem radInt_dual : radInt.dual = genInv := rfl

end QT.Witnesses.CategoryTheory.Monoidal.Fusion.Radford
