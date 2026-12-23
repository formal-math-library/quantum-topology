/-
Tests for the delooping of the homotopy 2-category of a dicategory object.
-/
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory.Delooping
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory.Tensor.Sanity

/-!
# Tests for the delooping of the homotopy 2-category

The delooping has exactly one object. Its 1-morphisms are composed by tensor products: conformal
nets by the spatial one, and elements of a monoid by multiplication, where those of different
degrees are not equivalent. The delooping is the tricategory that the homotopy 2-category gives as a
monoidal bicategory, and every tricategory with one object whose identity pseudofunctor is constant
comes from a monoidal bicategory in this way.
-/

noncomputable section

namespace StatementNotions.DeloopingSanity

open CategoryTheory Bicategory AlgebraicTricategory HomotopyTwoCategory FieldTheoryResults
  FieldTheoryResults.ConcreteTwoCategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

section Cells

universe u v

variable (C : Dicategory smc.{u, v})

/-- **The delooping has exactly one object.** -/
theorem existsUnique_obj : ∃! _ : (delooping C).Obj, True :=
  ⟨PUnit.unit, trivial, fun _ _ => rfl⟩

/-- **The delooping is the homotopy 2-category, as a monoidal bicategory.** -/
theorem eq_indiscreteTricategory :
    delooping C = indiscreteTricategory PUnit (monoidalBicategory C) :=
  rfl

variable (a b c : (delooping C).Obj)

/-- The composite of 1-morphisms is their tensor product as 0-cells. -/
theorem compObj_cell (X Y : HomotopyTwoCategory C) :
    (compObj (delooping C).comp (a := a) (b := b) (c := c) X Y : HomotopyTwoCategory C).cell =
      MonoidalCategory.tensorObj X.cell Y.cell :=
  rfl

/-- The identity 1-morphism is the unit 0-cell. -/
theorem idObj_cell :
    (idObj (delooping C).id a : HomotopyTwoCategory C).cell =
      MonoidalCategory.tensorUnit C.C₀.carrier :=
  rfl

end Cells

/-! ### Conformal nets -/

/-- **Conformal nets are composed by their spatial tensor product.** -/
theorem compObj_net {T : ConformalNets.SpatialTensor} {C : Dicategory smc.{1, 0}}
    (h : ConformalNets.HasNetTensorCells T C.toCells) {A B : ConformalNets.FiniteNet}
    {X Y : HomotopyTwoCategory C} (hX : HEq X.cell A) (hY : HEq Y.cell B)
    (a b c : (delooping C).Obj) :
    HEq (compObj (delooping C).comp (a := a) (b := b) (c := c) X Y : HomotopyTwoCategory C).cell
      (T.monoidalNet.tensorObj A B) :=
  HomotopyTwoCategoryTensorSanity.tensor_obj_net h hX hY

/-! ### Elements with a degree -/

section Graded

open Graded HoCatSanity

variable {N Q M : Type} [Monoid N] [CommMonoid Q] [CommMonoid M] (d : N →* Q) (r : Con M)
  (a b c : (delooping (Graded.dicategory d r)).Obj) (m n : N)

/-- An element as a 1-morphism of the delooping. -/
def element : (delooping (Graded.dicategory d r)).Hom a b :=
  (⟨(⟨n⟩ : DegreeCategory d)⟩ : HomotopyTwoCategory (Graded.dicategory d r))

/-- **Elements are composed by multiplication**, in their order. -/
theorem compObj_element : compObj (delooping (Graded.dicategory d r)).comp (element d r a b m)
    (element d r b c n) = element d r a c (m * n) :=
  rfl

/-- **Elements are equivalent 1-morphisms exactly if they have the same degree.** So no two elements
are equivalent when the degree is the element itself. -/
theorem equivalent_element_iff :
    Equivalent _ (element d r a b m) (element d r a b n) ↔ d m = d n := by
  let X (k : N) : HomotopyTwoCategory (Graded.dicategory d r) := element d r a b k
  constructor
  · rintro ⟨f, -⟩
    exact (exists_oneClass_eq (HoCat.oneClass (f : X m ⟶ X n).as)).choose
  · intro h
    have e {k l : N} (h : d k = d l) :
        HoCat.oneClass (arrow r h 1) ≫ HoCat.oneClass (arrow r h.symm 1) = 𝟙 _ := by
      rw [(oneClass_arrow_comp h h.symm 1 1).1, mul_one]
      rfl
    exact HomotopyOneCategory.nonempty_iso_iff_equivalent.1
      ⟨(toHomotopyOneCategory _).mapIso ⟨_, _, e h, e h.symm⟩⟩

end Graded

/-! ### Labelled 2-cells -/

/-- **Composition along the object multiplies the labels of 3-morphisms.** -/
theorem label_comp_map₂ {N A : Type} [CommMonoid N] [CommMonoid A]
    (a b c : (delooping (LabelledCells.dicategory N A)).Obj)
    {X Y X' Y' : HomotopyTwoCategory (LabelledCells.dicategory N A)} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'}
    (η : f ⟶ g) (θ : f' ⟶ g') :
    label (((delooping (LabelledCells.dicategory N A)).comp a b c).map₂
      (η ×ₘ θ : f ×ₘ f' ⟶ g ×ₘ g')) = label η * label θ :=
  HomotopyTwoCategoryTensorSanity.label_map₂ η θ

/-! ### Tricategories with one object -/

section Copies

universe w₁ w₂ v₁ v₂ u₁ u₂ w v u

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Adjoint equivalences out of a pseudofunctor are the same as adjoint equivalences out of a copy
of it with equal constraints. -/
theorem copyEquivalence_bijective {F G : B ⥤ᵖ C} {mapId' : ∀ a : B, F.map (𝟙 a) ≅ 𝟙 (F.obj a)}
    {mapComp' : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), F.map (f ≫ g) ≅ F.map f ≫ F.map g}
    (hId : ∀ a, mapId' a = F.mapId a)
    (hComp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), mapComp' f g = F.mapComp f g) :
    Function.Bijective (Pseudofunctor.copyEquivalence (G := G) hId hComp) := by
  obtain rfl : mapId' = F.mapId := funext hId
  obtain rfl : @mapComp' = @F.mapComp := by
    funext a b c f g
    exact hComp f g
  exact Function.bijective_id

variable {A : Type u} [Bicategory.{w, v} A]

/-- Every adjoint equivalence out of `throughLeft T x` comes from one out of `y ↦ T (x, y)`. -/
theorem constantLeft_bijective {T : A × B ⥤ᵖ C} {x : A} {G : B ⥤ᵖ C} :
    Function.Bijective (constantLeft (T := T) (x := x) (G := G)) :=
  copyEquivalence_bijective (throughLeft_mapId T x) (throughLeft_mapComp T x)

/-- Every adjoint equivalence out of `throughRight T x` comes from one out of `y ↦ T (y, x)`. -/
theorem constantRight_bijective {T : B × A ⥤ᵖ C} {x : A} {G : B ⥤ᵖ C} :
    Function.Bijective (constantRight (T := T) (x := x) (G := G)) :=
  copyEquivalence_bijective (throughRight_mapId T x) (throughRight_mapComp T x)

end Copies

section OneObject

universe w v u

/-- Every tricategory with one object, whose identity pseudofunctor is constant, comes from a
monoidal bicategory. -/
theorem exists_eq_indiscreteTricategory (T : AlgebraicTricategory.{w, v, u, 0}) (hT : T.Obj = PUnit)
    (hid : ∀ a, ∃ x, T.id a = Pseudofunctor.constPt x) :
    ∃ (B : Type u) (_ : Bicategory.{w, v} B) (M : MonoidalBicategory B),
      T = indiscreteTricategory PUnit M := by
  obtain ⟨Obj, Hom, comp, id, assoc, l, r, π, hπ, μ, hμ, lam, hlam, ρ, hρ, ha, hu⟩ := T
  dsimp only at hT hid
  subst hT
  choose x hx using hid
  obtain rfl : id = fun a => Pseudofunctor.constPt (x a) := funext hx
  choose l' hl using fun a b => constantLeft_bijective.2 (l a b)
  obtain rfl : (fun a b => constantLeft (l' a b)) = l := funext fun a => funext fun b => hl a b
  choose r' hr using fun a b => constantRight_bijective.2 (r a b)
  obtain rfl : (fun a b => constantRight (r' a b)) = r := funext fun a => funext fun b => hr a b
  exact ⟨Hom PUnit.unit PUnit.unit, inferInstance,
    { tensor := comp _ _ _
      associator := assoc _ _ _ _
      pentagonator := ⟨π, hπ⟩
      associahedron := fun A B C D E => ha A B C D E
      tensorUnit := ⟨x _, l' _ _, r' _ _⟩
      twoUnitors := TwoUnitors.ofInverse lam hlam μ hμ ρ hρ
      unitPrism₂ := fun A C D => hu.1 A C D
      unitPrism₃ := fun A A' D => hu.2 A A' D }, rfl⟩

end OneObject

end StatementNotions.DeloopingSanity

end
