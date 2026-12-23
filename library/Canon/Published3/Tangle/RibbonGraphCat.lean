/-
The category of coloured ribbon graphs, presented by sliced diagrams.
-/
import Canon.Lemmas.Links3.Tangle.CurlPair
import Canon.Published3.Tangle.CouponIsotopy
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The category of coloured ribbon graphs

A ribbon graph is a framed tangle with coupons.  Its strands have colours in a type `I` and
directions, and its coupons are named by a type `K`, where the coupon `k` has the row of ends
`bot k` below and the row of ends `top k` above.  The rows of ends and the isotopy classes of ribbon
graphs between them form a monoidal category.  Ribbon graphs are given by their sliced diagrams.

## Main definitions

* `Published3.RibbonGraphCat bot top`: the objects of the category, the rows of ends.
* `RibbonGraphCat.category`: stacking makes the isotopy classes of ribbon graphs the morphisms of a
  category.
* `RibbonGraphCat.homMk`: the morphism that a sliced diagram presents.
* `RibbonGraphCat.monoidalCategory`: the category of coloured ribbon graphs with its tensor product.
-/

universe u v

namespace Published3

open CategoryTheory MonoidalCategory Diagram.Layered

variable {I : Type u} {K : Type v}

/-- The objects of the category of coloured ribbon graphs: the finite rows of ends, from left to
right, each with a colour and a direction.

See more: bbc-spin-modular-categories p.12
See more: bcgp-non-semisimple-tqft p.7
Convention: the colours and the coupons form any types; in the sources they are the objects and the morphisms of a ribbon category.  The morphisms are isotopy classes alone, as in the first source; the formal linear combinations of the second one are not taken. -/
@[ext]
structure RibbonGraphCat (bot top : K → List (TangleEnd I)) : Type u where
  /-- The ends of the row. -/
  ends : List (TangleEnd I)

namespace RibbonGraphCat

variable {bot top : K → List (TangleEnd I)}

/-- Isotopy of sliced diagrams from the row `s` to the row `t`, as an equivalence relation. -/
def isotopy (bot top : K → List (TangleEnd I)) (s t : List (TangleEnd I)) :
    Setoid (SlicedTangle bot top s t) where
  r := SlicedTangle.Isotopic
  iseqv := ⟨SlicedTangle.LocallyEquivalent.refl, SlicedTangle.LocallyEquivalent.symm,
    SlicedTangle.LocallyEquivalent.trans⟩

/-- The morphisms of the category of coloured ribbon graphs from the row `X` to the row `Y`: the
isotopy classes of the sliced diagrams from `X` to `Y`. -/
def Hom (X Y : RibbonGraphCat bot top) : Type (max u v) :=
  Quotient (isotopy bot top X.ends Y.ends)

/-- The composite of two isotopy classes: the class of a diagram of the second one stacked on a
diagram of the first one. -/
def Hom.comp {X Y Z : RibbonGraphCat bot top} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  Quotient.map₂ SlicedTangle.comp (fun _ _ h _ _ h' => SlicedTangle.LocallyEquivalent.comp h h') f g

/-- The category of coloured ribbon graphs, without its tensor product: the objects are the rows of
ends, the morphisms are the isotopy classes of ribbon graphs, the composite `f ≫ g` is the class of
a diagram of `g` stacked on a diagram of `f`, and the identities are vertical strands. -/
instance category : Category.{max u v} (RibbonGraphCat bot top) where
  Hom := Hom
  id X := Quotient.mk (isotopy bot top X.ends X.ends) (SlicedTangle.id X.ends)
  comp := Hom.comp
  id_comp f := by
    induction f using Quotient.inductionOn
    rfl
  comp_id f := by
    induction f using Quotient.inductionOn with
    | h T => exact congrArg (Quotient.mk _) (Subtype.ext (List.append_nil T.1))
  assoc f g h := by
    induction f using Quotient.inductionOn with
    | h T =>
      induction g using Quotient.inductionOn with
      | h T' =>
        induction h using Quotient.inductionOn with
        | h T'' => exact congrArg (Quotient.mk _) (Subtype.ext (List.append_assoc T.1 T'.1 T''.1))

/-- The morphism of the category of coloured ribbon graphs that a sliced diagram presents: its
isotopy class. -/
def homMk {X Y : RibbonGraphCat bot top} (T : SlicedTangle bot top X.ends Y.ends) : X ⟶ Y :=
  Quotient.mk (isotopy bot top X.ends Y.ends) T

variable {W X Y Z X' Y' Z' : RibbonGraphCat bot top}

/-- Every morphism is presented by a sliced diagram. -/
theorem homMk_surjective (f : X ⟶ Y) : ∃ T : SlicedTangle bot top X.ends Y.ends, homMk T = f :=
  Quotient.exists_rep f

/-- Isotopic diagrams present the same morphism. -/
theorem homMk_eq {T T' : SlicedTangle bot top X.ends Y.ends}
    (h : (isotopy bot top X.ends Y.ends).r T T') : homMk T = homMk T' :=
  Quotient.sound h

/-- Diagrams with the same simple tangles present the same morphism. -/
theorem homMk_eq_of_word {T T' : SlicedTangle bot top X.ends Y.ends} (h : T.1 = T'.1) :
    homMk T = homMk T' :=
  congrArg homMk (Subtype.ext h)

/-- Vertical strands between two rows with the same ends. -/
def strands (h : X.ends = Y.ends) : X ≅ Y where
  hom := homMk ⟨[], h⟩
  inv := homMk ⟨[], h.symm⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The tensor product of the category of coloured ribbon graphs, as data: rows are concatenated and
graphs are put side by side, the second one on the right of the first one.  The unit is the empty
row, and the associators and unitors are vertical strands. -/
abbrev monoidalCategoryStruct : MonoidalCategoryStruct (RibbonGraphCat bot top) where
  tensorObj X Y := ⟨X.ends ++ Y.ends⟩
  tensorUnit := ⟨[]⟩
  tensorHom f g := Quotient.map₂ SlicedTangle.tensor
    (fun _ _ h _ _ h' => SlicedTangle.LocallyEquivalent.tensor h h') f g
  whiskerLeft X _ _ f := Quotient.map (SlicedTangle.whiskerLeft X.ends)
    (fun _ _ h => SlicedTangle.LocallyEquivalent.whiskerLeft X.ends h) f
  whiskerRight f Y := Quotient.map (fun T => SlicedTangle.whiskerRight T Y.ends)
    (fun _ _ h => SlicedTangle.LocallyEquivalent.whiskerRight h Y.ends) f
  associator X Y Z := strands (List.append_assoc X.ends Y.ends Z.ends)
  leftUnitor _ := strands rfl
  rightUnitor X := strands (List.append_nil X.ends)

attribute [local instance] monoidalCategoryStruct

/-- A ribbon graph on the left and another one on the right are met in either order. -/
theorem whisker_exchange (f : X ⟶ Y) (g : X' ⟶ Y') :
    f ▷ X' ≫ Y ◁ g = X ◁ g ≫ f ▷ Y' := by
  obtain ⟨T, rfl⟩ := homMk_surjective f
  obtain ⟨T', rfl⟩ := homMk_surjective g
  exact homMk_eq (WordEquivalent.interchange
    (fun g h m => by simp only [IsotopyMove, FramedMove.interchange, true_or]) T.2 T'.2).2.2

/-- Two graphs side by side: the first one beside vertical strands, and above it the second one
beside vertical strands. -/
theorem tensorHom_def (f : X ⟶ Y) (g : X' ⟶ Y') : f ⊗ₘ g = f ▷ X' ≫ Y ◁ g := by
  obtain ⟨T, rfl⟩ := homMk_surjective f
  obtain ⟨T', rfl⟩ := homMk_surjective g
  rfl

/-- Vertical strands on the left of a stack of two graphs. -/
theorem whiskerLeft_comp (W : RibbonGraphCat bot top) (f : X ⟶ Y) (g : Y ⟶ Z) :
    W ◁ (f ≫ g) = W ◁ f ≫ W ◁ g := by
  obtain ⟨T, rfl⟩ := homMk_surjective f
  obtain ⟨T', rfl⟩ := homMk_surjective g
  exact homMk_eq_of_word (List.map_append ..)

/-- Vertical strands on the right of a stack of two graphs. -/
theorem comp_whiskerRight (f : X ⟶ Y) (g : Y ⟶ Z) (W : RibbonGraphCat bot top) :
    (f ≫ g) ▷ W = f ▷ W ≫ g ▷ W := by
  obtain ⟨T, rfl⟩ := homMk_surjective f
  obtain ⟨T', rfl⟩ := homMk_surjective g
  exact homMk_eq_of_word (List.map_append ..)

/-- Three diagrams side by side have the same simple tangles in both bracketings. -/
theorem tensor_assoc_word {s t s' t' s'' t'' : List (TangleEnd I)} (T : SlicedTangle bot top s t)
    (T' : SlicedTangle bot top s' t') (T'' : SlicedTangle bot top s'' t'') :
    ((T.tensor T').tensor T'').1 = (T.tensor (T'.tensor T'')).1 := by
  simp [SlicedTangle.tensor, SlicedTangle.comp, SlicedTangle.whiskerLeft,
    SlicedTangle.whiskerRight, SlicedWord.map_whisker_map_whisker, -List.map_map]

/-- The category of coloured ribbon graphs, with its tensor product.

Its objects are the finite rows of coloured and directed ends.  A morphism from the row `X` to the
row `Y` is an isotopy class of ribbon graphs whose ends below are those of `X` and whose ends above
are those of `Y`, presented by sliced diagrams.  The composite `f ≫ g` is the class of a graph of
`g` stacked on a graph of `f`, and the identity of a row is the class of vertical strands.  The
tensor product concatenates rows and puts graphs side by side, the second one on the right of the
first one, and its unit is the empty row.

See more: bbc-spin-modular-categories p.12
See more: bcgp-non-semisimple-tqft p.7
Convention: morphisms are isotopy classes alone, as in the first source; the formal linear combinations of the second one are not taken.  Ribbon graphs are given by sliced diagrams, up to the moves of `SlicedTangle.Isotopic`; the colours and the coupons form any types. -/
instance monoidalCategory : MonoidalCategory (RibbonGraphCat bot top) where
  tensorHom_def := tensorHom_def
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    rw [tensorHom_def, tensorHom_def, tensorHom_def, comp_whiskerRight, whiskerLeft_comp,
      Category.assoc, Category.assoc, ← Category.assoc (_ ◁ f₂), ← whisker_exchange,
      Category.assoc]
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f g h := by
    obtain ⟨T, rfl⟩ := homMk_surjective f
    obtain ⟨T', rfl⟩ := homMk_surjective g
    obtain ⟨T'', rfl⟩ := homMk_surjective h
    exact homMk_eq_of_word ((List.append_nil _).trans (tensor_assoc_word T T' T''))
  leftUnitor_naturality f := by
    obtain ⟨T, rfl⟩ := homMk_surjective f
    exact homMk_eq_of_word ((List.append_nil _).trans (SlicedWord.map_whisker_nil T.1))
  rightUnitor_naturality f := by
    obtain ⟨T, rfl⟩ := homMk_surjective f
    exact homMk_eq_of_word ((List.append_nil _).trans (SlicedWord.map_whisker_nil T.1))
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

end RibbonGraphCat

end Published3
