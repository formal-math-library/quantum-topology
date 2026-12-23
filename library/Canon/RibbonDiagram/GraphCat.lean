/-
The category of coloured ribbon graphs of Reshetikhin and Turaev, in the form used by Blanchet,
Costantino, Geer and Patureau-Mirand.
-/
import Canon.RibbonDiagram.Basic

/-!
# The category of coloured ribbon graphs

Let `C` be a monoidal category with duals, in use the category of representations of a ribbon
Hopf algebra.  The `C`-coloured ribbon graphs between rows of signed colours, taken up to
isotopy, are the morphisms of a category: graphs are composed by stacking, and the tensor
product puts rows and graphs side by side.  The ribbon graphs without coupons are the ribbon
tangles.

A ribbon graph is presented by a diagram `RibbonDiagramB`, an expression in elementary graphs,
and isotopy is `RibbonDiagramB.IsotopicB`, a relation given by moves. Every coloured ribbon graph in
`ℝ² × [0, 1]` is isotopic to one drawn by such an expression, and two expressions are related by the
moves exactly when the ribbon graphs that they draw are isotopic
(`RibbonDiagramB.GraphCat.exists_homEquiv_stripClasses`).

## Main definitions

* `RibbonDiagramB.GraphCat C`: the rows of signed colours, as the objects of the category.
* `RibbonDiagramB.GraphCat.Hom X Y`: the diagrams from the row `X` to the row `Y` modulo
  isotopy.
* `RibbonDiagramB.GraphCat.category`: stacking makes the rows and these classes a category.
* `RibbonDiagramB.GraphCat.homMk T`: the morphism that the diagram `T` presents.
* `RibbonDiagramB.GraphCat.monoidalCategory`: the category of `C`-coloured ribbon graphs with
  its tensor product.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The objects of the category of `C`-coloured ribbon graphs: the rows of signed colours, an
entry `(V, true)` being an end of a ribbon coloured `V` that is directed upwards and
`(V, false)` one that is directed downwards. -/
def GraphCat : Type u :=
  FreeMonoidalCategory (C × Bool)

namespace GraphCat

variable {C}

/-- Isotopy of the diagrams of ribbon graphs from the row `X` to the row `Y`, as an equivalence
relation. -/
def isotopy (X Y : GraphCat C) : Setoid (RibbonDiagramB C X Y) where
  r := IsotopicB
  iseqv := ⟨IsotopicB.refl, IsotopicB.symm, IsotopicB.trans⟩

/-- The morphisms of the category of `C`-coloured ribbon graphs from the row `X` to the row
`Y`: the isotopy classes of the diagrams of ribbon graphs from `X` to `Y`. -/
def Hom (X Y : GraphCat C) : Type (max u v) :=
  Quotient (isotopy X Y)

namespace Hom

variable {X Y Z X₁ Y₁ X₂ Y₂ : GraphCat C}

/-- The isotopy class of a diagram of a ribbon graph. -/
def mk (T : RibbonDiagramB C X Y) : Hom X Y :=
  Quotient.mk (isotopy X Y) T

/-- Isotopic diagrams have the same class. -/
theorem sound {T T' : RibbonDiagramB C X Y} (h : IsotopicB T T') : mk T = mk T' :=
  Quotient.sound h

/-- Every class is the class of a diagram. -/
theorem mk_surjective : Function.Surjective (mk : RibbonDiagramB C X Y → Hom X Y) :=
  Quotient.mk_surjective

/-- The class of a stack of two diagrams depends only on their classes. -/
theorem comp_sound {T₁ T₂ : RibbonDiagramB C X Y} {T₁' T₂' : RibbonDiagramB C Y Z}
    (h : (isotopy X Y).r T₁ T₂) (h' : (isotopy Y Z).r T₁' T₂') :
    mk (T₁.comp T₁') = mk (T₂.comp T₂') :=
  sound (IsotopicB.comp h h')

/-- The class of two diagrams side by side depends only on their classes. -/
theorem tensor_sound {T₁ T₂ : RibbonDiagramB C X₁ Y₁} {T₁' T₂' : RibbonDiagramB C X₂ Y₂}
    (h : (isotopy X₁ Y₁).r T₁ T₂) (h' : (isotopy X₂ Y₂).r T₁' T₂') :
    mk (T₁.tensor T₁') = mk (T₂.tensor T₂') :=
  sound (IsotopicB.tensor h h')

/-- The composite of two classes of ribbon graphs: the class of the second graph stacked on the
first. -/
def comp (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  Quotient.liftOn₂ (s₁ := isotopy X Y) (s₂ := isotopy Y Z) f g (fun T T' => mk (T.comp T'))
    fun _ _ _ _ h h' => comp_sound h h'

/-- The tensor product of two classes of ribbon graphs: the class of the two graphs side by
side, the second on the right of the first. -/
def tensor (f : Hom X₁ Y₁) (g : Hom X₂ Y₂) :
    Hom (FreeMonoidalCategory.tensor X₁ X₂) (FreeMonoidalCategory.tensor Y₁ Y₂) :=
  Quotient.liftOn₂ (s₁ := isotopy X₁ Y₁) (s₂ := isotopy X₂ Y₂) f g
    (fun T T' => mk (T.tensor T')) fun _ _ _ _ h h' => tensor_sound h h'

/-- Parallel strands below a graph do not change its class. -/
theorem id_comp (f : Hom X Y) : comp (mk (RibbonDiagramB.id X)) f = f := by
  obtain ⟨T, rfl⟩ := mk_surjective f
  exact sound (IsotopicB.id_comp T)

/-- Parallel strands on top of a graph do not change its class. -/
theorem comp_id (f : Hom X Y) : comp f (mk (RibbonDiagramB.id Y)) = f := by
  obtain ⟨T, rfl⟩ := mk_surjective f
  exact sound (IsotopicB.comp_id T)

/-- Stacking of classes is associative. -/
theorem assoc {W : GraphCat C} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z) :
    comp (comp f g) h = comp f (comp g h) := by
  obtain ⟨T, rfl⟩ := mk_surjective f
  obtain ⟨T', rfl⟩ := mk_surjective g
  obtain ⟨T'', rfl⟩ := mk_surjective h
  exact sound (IsotopicB.assoc T T' T'')

end Hom

/-- The category of `C`-coloured ribbon graphs, without its tensor product: the objects are the
rows of signed colours, the morphisms are the isotopy classes of diagrams of ribbon graphs, the
composite `f ≫ g` is the class of a graph of `g` stacked on a graph of `f`, and the identity of a
row is the class of parallel strands. -/
instance category : Category.{max u v} (GraphCat C) where
  Hom := Hom
  id X := Hom.mk (RibbonDiagramB.id X)
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc

/-- The morphism of the category of `C`-coloured ribbon graphs that a diagram presents: its
isotopy class. -/
def homMk {X Y : GraphCat C} (T : RibbonDiagramB C X Y) : X ⟶ Y :=
  Hom.mk T

/-- The class of a rebracketing of a row: parallel strands between two bracketings of the same
row of signed colours. -/
def rebracket {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    @Quiver.Hom (GraphCat C) _ X Y :=
  homMk (RibbonDiagramB.struct s)

/-- The rebracketing that changes nothing is the identity. -/
theorem rebracket_id (X : FreeMonoidalCategory (C × Bool)) :
    rebracket (C := C) (𝟙 X) = @CategoryStruct.id (GraphCat C) _ X :=
  Hom.sound (IsotopicB.struct_id X)

/-- Rebracketings compose. -/
theorem rebracket_comp {X Y Z : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) (s' : Y ⟶ Z) :
    rebracket (C := C) (s ≫ s') = rebracket s ≫ rebracket s' :=
  Hom.sound (IsotopicB.struct_comp s s')

/-- A rebracketing of a row, as an isomorphism of the category of ribbon graphs. -/
def rebracketIso {X Y : FreeMonoidalCategory (C × Bool)} (s : X ≅ Y) :
    @Iso (GraphCat C) _ X Y where
  hom := rebracket s.hom
  inv := rebracket s.inv
  hom_inv_id := by rw [← rebracket_comp, s.hom_inv_id, rebracket_id]
  inv_hom_id := by rw [← rebracket_comp, s.inv_hom_id, rebracket_id]

/-- The tensor product of the category of `C`-coloured ribbon graphs, as data: rows are
concatenated and graphs are put side by side, the second on the right of the first; the unit is
the empty row, and the associator and the unitors are the rebracketings of rows. -/
abbrev monoidalCategoryStruct : MonoidalCategoryStruct (GraphCat C) where
  tensorObj X Y := FreeMonoidalCategory.tensor X Y
  tensorHom f g := Hom.tensor f g
  whiskerLeft X _ _ f := Hom.tensor (Hom.mk (RibbonDiagramB.id X)) f
  whiskerRight f Y := Hom.tensor f (Hom.mk (RibbonDiagramB.id Y))
  tensorUnit := FreeMonoidalCategory.unit
  associator X Y Z := rebracketIso (@MonoidalCategoryStruct.associator
    (FreeMonoidalCategory (C × Bool)) _ _ X Y Z)
  leftUnitor X := rebracketIso (@MonoidalCategoryStruct.leftUnitor
    (FreeMonoidalCategory (C × Bool)) _ _ X)
  rightUnitor X := rebracketIso (@MonoidalCategoryStruct.rightUnitor
    (FreeMonoidalCategory (C × Bool)) _ _ X)

attribute [local instance] monoidalCategoryStruct

/-- Parallel strands beside parallel strands are parallel strands. -/
theorem id_tensorHom_id (X Y : GraphCat C) : 𝟙 X ⊗ₘ 𝟙 Y = 𝟙 (X ⊗ Y) :=
  Hom.sound (IsotopicB.tensor_id X Y)

/-- Stacking and putting side by side commute. -/
theorem tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : GraphCat C} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂) := by
  obtain ⟨T₁, rfl⟩ := Hom.mk_surjective f₁
  obtain ⟨T₂, rfl⟩ := Hom.mk_surjective f₂
  obtain ⟨T₁', rfl⟩ := Hom.mk_surjective g₁
  obtain ⟨T₂', rfl⟩ := Hom.mk_surjective g₂
  exact Hom.sound (IsotopicB.tensor_comp T₁ T₁' T₂ T₂').symm

/-- Three graphs side by side slide through the rebracketing of their rows. -/
theorem associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : GraphCat C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)
    (f₃ : X₃ ⟶ Y₃) :
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (α_ Y₁ Y₂ Y₃).hom = (α_ X₁ X₂ X₃).hom ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) := by
  obtain ⟨T₁, rfl⟩ := Hom.mk_surjective f₁
  obtain ⟨T₂, rfl⟩ := Hom.mk_surjective f₂
  obtain ⟨T₃, rfl⟩ := Hom.mk_surjective f₃
  exact Hom.sound (IsotopicB.alpha_naturality T₁ T₂ T₃)

/-- A graph slides through the removal of the empty row on its left. -/
theorem leftUnitor_naturality {X Y : GraphCat C} (f : X ⟶ Y) :
    (𝟙 (𝟙_ (GraphCat C)) ⊗ₘ f) ≫ (λ_ Y).hom = (λ_ X).hom ≫ f := by
  obtain ⟨T, rfl⟩ := Hom.mk_surjective f
  exact Hom.sound (IsotopicB.lambda_naturality T)

/-- A graph slides through the removal of the empty row on its right. -/
theorem rightUnitor_naturality {X Y : GraphCat C} (f : X ⟶ Y) :
    (f ⊗ₘ 𝟙 (𝟙_ (GraphCat C))) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ f := by
  obtain ⟨T, rfl⟩ := Hom.mk_surjective f
  exact Hom.sound (IsotopicB.rho_naturality T)

/-- The class of two rebracketings side by side. -/
theorem rebracket_tensorHom {X₁ Y₁ X₂ Y₂ : FreeMonoidalCategory (C × Bool)} (s : X₁ ⟶ Y₁)
    (s' : X₂ ⟶ Y₂) :
    rebracket (C := C) (s ⊗ₘ s') =
      Hom.tensor (X₁ := X₁) (Y₁ := Y₁) (X₂ := X₂) (Y₂ := Y₂) (rebracket s) (rebracket s') :=
  Hom.sound (IsotopicB.struct_tensor s s')

/-- The class of a rebracketing beside parallel strands on its right. -/
theorem rebracket_whiskerRight {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y)
    (Z : FreeMonoidalCategory (C × Bool)) :
    rebracket (C := C) (s ▷ Z) =
      Hom.tensor (X₁ := X) (Y₁ := Y) (X₂ := Z) (Y₂ := Z) (rebracket s)
        (Hom.mk (RibbonDiagramB.id Z)) := by
  rw [← tensorHom_id, rebracket_tensorHom, rebracket_id]
  rfl

/-- The class of a rebracketing beside parallel strands on its left. -/
theorem rebracket_whiskerLeft (Z : FreeMonoidalCategory (C × Bool))
    {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    rebracket (C := C) (Z ◁ s) =
      Hom.tensor (X₁ := Z) (Y₁ := Z) (X₂ := X) (Y₂ := Y) (Hom.mk (RibbonDiagramB.id Z))
        (rebracket s) := by
  rw [← id_tensorHom, rebracket_tensorHom, rebracket_id]
  rfl

/-- The pentagon of the rebracketings of four rows. -/
theorem pentagon (W X Y Z : FreeMonoidalCategory (C × Bool)) :
    Hom.tensor (X₁ := (W.tensor X).tensor Y) (Y₁ := W.tensor (X.tensor Y)) (X₂ := Z) (Y₂ := Z)
          (rebracket (α_ W X Y).hom) (Hom.mk (RibbonDiagramB.id Z)) ≫
        rebracket (α_ W (X ⊗ Y) Z).hom ≫
          Hom.tensor (X₁ := W) (Y₁ := W) (X₂ := (X.tensor Y).tensor Z)
            (Y₂ := X.tensor (Y.tensor Z)) (Hom.mk (RibbonDiagramB.id W))
            (rebracket (α_ X Y Z).hom) =
      rebracket (C := C) (α_ (W ⊗ X) Y Z).hom ≫ rebracket (α_ W X (Y ⊗ Z)).hom := by
  have h := congrArg (rebracket (C := C)) (MonoidalCategory.pentagon W X Y Z)
  rw [rebracket_comp, rebracket_comp, rebracket_comp, rebracket_whiskerRight,
    rebracket_whiskerLeft] at h
  exact h

/-- The triangle of the rebracketings of two rows and the empty row. -/
theorem triangle (X Y : FreeMonoidalCategory (C × Bool)) :
    rebracket (C := C) (α_ X (𝟙_ _) Y).hom ≫
        Hom.tensor (X₁ := X) (Y₁ := X) (X₂ := FreeMonoidalCategory.unit.tensor Y) (Y₂ := Y)
          (Hom.mk (RibbonDiagramB.id X)) (rebracket (λ_ Y).hom) =
      Hom.tensor (X₁ := X.tensor FreeMonoidalCategory.unit) (Y₁ := X) (X₂ := Y) (Y₂ := Y)
        (rebracket (ρ_ X).hom) (Hom.mk (RibbonDiagramB.id Y)) := by
  have h := congrArg (rebracket (C := C)) (MonoidalCategory.triangle X Y)
  rw [rebracket_comp, rebracket_whiskerRight, rebracket_whiskerLeft] at h
  exact h

/-- The category of `C`-coloured ribbon graphs, with its tensor product. Its morphisms from `X` to
`Y` are in bijection with the isotopy classes of `C`-coloured ribbon graphs in `ℝ² × [0, 1]` with
the ends `X` below and `Y` above; stacks are composites and graphs side by side are tensor products
(`RibbonDiagramB.GraphCat.exists_homEquiv_stripClasses`).

Its objects are the finite rows of signed colours: sequences of objects of `C`, each with a
direction. A morphism from the row `X` to the row `Y` is an isotopy class of `C`-coloured
ribbon graphs whose ends below are those of `X` and whose ends above are those of `Y`: the
ribbons are coloured by objects of `C` and the coupons by morphisms of `C`, from the tensor
product of the colours of the ribbons on the bottom side of the coupon to the one for its top
side, with the dual colour for a ribbon directed downwards. The composite `f ≫ g` is the class
of a graph of `g` stacked on a graph of `f`, and the identity of a row is the class of parallel
strands. The tensor product concatenates rows and puts graphs side by side, the second on the
right of the first; its unit is the empty row. The ribbon tangles are the graphs without
coupons.

Convention: ribbon graphs up to isotopy are given as expressions in elementary graphs up to moves, an equivalent form; isotopy classes alone, as in the passage and the second source, without the first source's formal linear combinations; any monoidal `C` with right duals, not only representations of a ribbon Hopf algebra; rows are bracketed, Mathlib's tensor products not being strict.
See more: standard textbooks
See more: bcgp-non-semisimple-tqft p.7
See more: costantino-geer-patureau-surgery-non-semisimple p.22 -/
instance monoidalCategory : MonoidalCategory (GraphCat C) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := id_tensorHom_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := tensorHom_comp_tensorHom)
    (associator_naturality := associator_naturality)
    (leftUnitor_naturality := leftUnitor_naturality)
    (rightUnitor_naturality := rightUnitor_naturality)
    (pentagon := fun W X Y Z => pentagon W X Y Z)
    (triangle := fun X Y => triangle X Y)

end GraphCat

end RibbonDiagramB
