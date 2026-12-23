import Mathlib.CategoryTheory.Monoidal.Free.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Diagrams of coloured ribbon graphs and the Reshetikhin–Turaev evaluation

Let `C` be a monoidal category with duals.  A `C`-coloured ribbon graph between two rows of
signed colours is presented here by a diagram: an expression built by composition and
juxtaposition from the elementary graphs (strands, crossings, twists, cups, caps and coupons).
Two diagrams present isotopic graphs when they are related by the moves of
`RibbonDiagramB.IsotopicB`.  This is the description of the category of `C`-coloured ribbon
graphs by generators and relations (Reshetikhin–Turaev; Turaev, *Quantum invariants of knots
and 3-manifolds*, Chapter I, Sections 3 and 4), on which the Reshetikhin–Turaev functor is
defined by recursion.

Since a monoidal category of Mathlib is not strict, a row of signed colours carries a
bracketing: it is an object of Mathlib's free monoidal category `FreeMonoidalCategory (C × Bool)`
on the signed colours, and the morphisms of that category (the rebracketings, unique when they
exist) are diagrams.

## Main definitions

* `RibbonDiagramB.obj`: the object of `C` attached to a bracketed row of signed colours.
* `RibbonDiagramB C X Y`: diagrams of `C`-coloured ribbon graphs from the row `X` to the row `Y`.
* `RibbonDiagramB.IsotopicB`: the diagrams present isotopic ribbon graphs.
* `RibbonDiagramB.eval θ`: the Reshetikhin–Turaev functor, for a braided `C` and a twist `θ`.
* `RibbonDiagramB.closure`: the closure, or trace, of a graph from a row to the same row.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The object of `C` attached to a signed colour: `(V, true)`, the colour `V` with the sign
`+`, gives `V` itself, and `(V, false)`, the colour `V` with the sign `-`, gives the dual of
`V`. -/
def signedObj : C × Bool → C
  | (V, true) => V
  | (V, false) => Vᘁ

/-- The object of `C` attached to a bracketed row of signed colours: the tensor product, with
the same bracketing, of the objects `V` for the entries `(V, +)` and of the duals `V^*` for the
entries `(V, -)`; the empty row gives the unit object.  The sign `+` is `true` and the sign
`-` is `false`.

Convention: a row of signed colours is an object of Mathlib's free monoidal category on `C × Bool`, that is, a finite sequence together with a bracketing and possibly with units inserted; the dual `V^*` is Mathlib's right dual `Vᘁ`.

See more: geer-patureau-virelizier-traces-ideals p.11 -/
def obj (X : FreeMonoidalCategory (C × Bool)) : C :=
  (FreeMonoidalCategory.project signedObj).obj X

end RibbonDiagramB

/-- A diagram of a `C`-coloured ribbon graph from the row of signed colours `X` to the row `Y`:
an expression in the elementary graphs.  The rows are the sequences of colours and
orientations of the ends of the graph on the two boundary lines, an entry `(V, true)` being an
end of an edge coloured `V` that contributes `V` to the source or target object, and
`(V, false)` an end that contributes the dual of `V` (the edge runs the other way).

* `id X`: parallel strands;
* `comp f g`: the graph `f` followed by the graph `g`, glued along the row `Y`;
* `tensor f g`: the graphs `f` and `g` side by side;
* `struct s`: parallel strands again, for a morphism `s` of the free monoidal category, which
  only changes the bracketing of the row;
* `crossing X Y`: the strands of `X` cross the strands of `Y`, the positive crossing which the
  Reshetikhin–Turaev functor sends to the braiding `c_{X,Y}`; `crossingInv X Y` is the
  opposite crossing, from `Y ⊗ X` back to `X ⊗ Y`;
* `twist X`: a full twist of the strands of `X`, sent to the twist `θ_X`; `twistInv X` is the
  opposite full twist;
* `cup V`: an arc with both ends on the target line, of type `∅ → (V, +) ⊗ (V, -)`, sent to
  the coevaluation; `cap V`: an arc with both ends on the source line, of type
  `(V, -) ⊗ (V, +) → ∅`, sent to the evaluation;
* `coupon X Y f`: a coupon with legs `X` on its source side and `Y` on its target side,
  coloured by the morphism `f` of `C` between the objects attached to `X` and `Y`.

Convention: a ribbon graph is given by a presentation in elementary graphs (generators of the category of coloured ribbon graphs) and isotopy by `RibbonDiagramB.IsotopicB`, instead of a surface embedded in space; rows are bracketed because Mathlib's monoidal categories are not strict.

See more: bcgp-non-semisimple-tqft p.7
See more: costantino-geer-patureau-surgery-non-semisimple p.22
See more: cdm-vassiliev-book p.31 -/
inductive RibbonDiagramB (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] :
    FreeMonoidalCategory (C × Bool) → FreeMonoidalCategory (C × Bool) → Type (max u v)
  | id (X : FreeMonoidalCategory (C × Bool)) : RibbonDiagramB C X X
  | comp {X Y Z : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y)
      (g : RibbonDiagramB C Y Z) : RibbonDiagramB C X Z
  | tensor {X₁ Y₁ X₂ Y₂ : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X₁ Y₁)
      (g : RibbonDiagramB C X₂ Y₂) : RibbonDiagramB C (X₁.tensor X₂) (Y₁.tensor Y₂)
  | struct {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) : RibbonDiagramB C X Y
  | crossing (X Y : FreeMonoidalCategory (C × Bool)) :
      RibbonDiagramB C (X.tensor Y) (Y.tensor X)
  | crossingInv (X Y : FreeMonoidalCategory (C × Bool)) :
      RibbonDiagramB C (Y.tensor X) (X.tensor Y)
  | twist (X : FreeMonoidalCategory (C × Bool)) : RibbonDiagramB C X X
  | twistInv (X : FreeMonoidalCategory (C × Bool)) : RibbonDiagramB C X X
  | cup (V : C) : RibbonDiagramB C FreeMonoidalCategory.unit
      ((FreeMonoidalCategory.of (V, true)).tensor (FreeMonoidalCategory.of (V, false)))
  | cap (V : C) : RibbonDiagramB C
      ((FreeMonoidalCategory.of (V, false)).tensor (FreeMonoidalCategory.of (V, true)))
      FreeMonoidalCategory.unit
  | coupon (X Y : FreeMonoidalCategory (C × Bool))
      (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) : RibbonDiagramB C X Y

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Two diagrams with the same source and target rows present isotopic `C`-coloured ribbon
graphs: the smallest equivalence relation compatible with composition and juxtaposition that
contains the following moves.

* Planar moves: composition is associative with the parallel strands as units, juxtaposition
  is compatible with composition and with parallel strands (`tensor_id`, `tensor_comp`), and
  rebracketings are parallel strands: they compose and juxtapose as such, every graph slides
  through them (`alpha_naturality`, `lambda_naturality`, `rho_naturality`), and a coupon does
  not see the bracketing of its legs (`coupon_struct`).
* Moves of crossings: the two crossings are inverse to each other (second Reidemeister
  move), every graph slides through a crossing (`crossing_naturality`, which contains the
  third Reidemeister move and the sliding of coupons), and a crossing with a juxtaposition of
  rows is the composite of the two crossings (`hexagon_forward`, `hexagon_reverse`).
* Moves of twists: the two full twists are inverse to each other, every graph slides through
  a full twist, and a full twist of a juxtaposition of two rows is the double crossing of the
  two rows followed by their full twists (`twist_tensor`).
* Moves of cups and caps: a zigzag is straightened (`cup_cap`, `cap_cup`), and a full twist
  slides round a cup from one end of the arc to the other (`twist_cup`).

These are the defining relations of a ribbon category, so that the diagrams modulo this
relation form the ribbon category freely generated by the colours and the coupons.

Convention: isotopy of ribbon graphs in space is taken in its combinatorial form, the equivalence generated by these moves on presentations (the ribbon graph form of the Reidemeister and Turaev moves); the two agree by the presentation theorem of Reshetikhin and Turaev for coloured ribbon graphs.

See more: bcgp-non-semisimple-tqft p.7
See more: cdm-vassiliev-book p.31
See more: cooke-excision-skein-categories p.6 -/
inductive IsotopicB : {X Y : FreeMonoidalCategory (C × Bool)} →
    RibbonDiagramB C X Y → RibbonDiagramB C X Y → Prop
  | refl {X Y : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y) : IsotopicB f f
  | symm {X Y : FreeMonoidalCategory (C × Bool)} {f g : RibbonDiagramB C X Y} :
      IsotopicB f g → IsotopicB g f
  | trans {X Y : FreeMonoidalCategory (C × Bool)} {f g h : RibbonDiagramB C X Y} :
      IsotopicB f g → IsotopicB g h → IsotopicB f h
  | comp {X Y Z : FreeMonoidalCategory (C × Bool)} {f f' : RibbonDiagramB C X Y}
      {g g' : RibbonDiagramB C Y Z} :
      IsotopicB f f' → IsotopicB g g' → IsotopicB (f.comp g) (f'.comp g')
  | tensor {X₁ Y₁ X₂ Y₂ : FreeMonoidalCategory (C × Bool)} {f f' : RibbonDiagramB C X₁ Y₁}
      {g g' : RibbonDiagramB C X₂ Y₂} :
      IsotopicB f f' → IsotopicB g g' → IsotopicB (f.tensor g) (f'.tensor g')
  | id_comp {X Y : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y) :
      IsotopicB ((RibbonDiagramB.id X).comp f) f
  | comp_id {X Y : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y) :
      IsotopicB (f.comp (RibbonDiagramB.id Y)) f
  | assoc {W X Y Z : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C W X)
      (g : RibbonDiagramB C X Y) (h : RibbonDiagramB C Y Z) :
      IsotopicB ((f.comp g).comp h) (f.comp (g.comp h))
  | tensor_id (X Y : FreeMonoidalCategory (C × Bool)) :
      IsotopicB ((RibbonDiagramB.id X).tensor (RibbonDiagramB.id Y))
        (RibbonDiagramB.id (X.tensor Y))
  | tensor_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : FreeMonoidalCategory (C × Bool)}
      (f₁ : RibbonDiagramB C X₁ Y₁) (g₁ : RibbonDiagramB C Y₁ Z₁)
      (f₂ : RibbonDiagramB C X₂ Y₂) (g₂ : RibbonDiagramB C Y₂ Z₂) :
      IsotopicB ((f₁.comp g₁).tensor (f₂.comp g₂)) ((f₁.tensor f₂).comp (g₁.tensor g₂))
  | struct_id (X : FreeMonoidalCategory (C × Bool)) :
      IsotopicB (RibbonDiagramB.struct (𝟙 X)) (RibbonDiagramB.id X)
  | struct_comp {X Y Z : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) (s' : Y ⟶ Z) :
      IsotopicB (RibbonDiagramB.struct (s ≫ s'))
        ((RibbonDiagramB.struct s).comp (RibbonDiagramB.struct s'))
  | struct_tensor {X₁ Y₁ X₂ Y₂ : FreeMonoidalCategory (C × Bool)} (s : X₁ ⟶ Y₁)
      (s' : X₂ ⟶ Y₂) :
      IsotopicB (RibbonDiagramB.struct (s ⊗ₘ s'))
        ((RibbonDiagramB.struct s).tensor (RibbonDiagramB.struct s'))
  | alpha_naturality {X₁ Y₁ X₂ Y₂ X₃ Y₃ : FreeMonoidalCategory (C × Bool)}
      (f : RibbonDiagramB C X₁ Y₁) (g : RibbonDiagramB C X₂ Y₂) (h : RibbonDiagramB C X₃ Y₃) :
      IsotopicB (((f.tensor g).tensor h).comp (RibbonDiagramB.struct (α_ Y₁ Y₂ Y₃).hom))
        ((RibbonDiagramB.struct (α_ X₁ X₂ X₃).hom).comp (f.tensor (g.tensor h)))
  | lambda_naturality {X Y : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y) :
      IsotopicB (((RibbonDiagramB.id FreeMonoidalCategory.unit).tensor f).comp
          (RibbonDiagramB.struct (λ_ Y).hom))
        ((RibbonDiagramB.struct (λ_ X).hom).comp f)
  | rho_naturality {X Y : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y) :
      IsotopicB ((f.tensor (RibbonDiagramB.id FreeMonoidalCategory.unit)).comp
          (RibbonDiagramB.struct (ρ_ Y).hom))
        ((RibbonDiagramB.struct (ρ_ X).hom).comp f)
  | coupon_struct {X X' Y Y' : FreeMonoidalCategory (C × Bool)} (s : X' ⟶ X)
      (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) (s' : Y ⟶ Y') :
      IsotopicB
        ((RibbonDiagramB.struct s).comp ((RibbonDiagramB.coupon X Y f).comp
          (RibbonDiagramB.struct s')))
        (RibbonDiagramB.coupon X' Y'
          ((FreeMonoidalCategory.project signedObj).map s ≫ f ≫
            (FreeMonoidalCategory.project signedObj).map s'))
  | crossing_crossingInv (X Y : FreeMonoidalCategory (C × Bool)) :
      IsotopicB ((RibbonDiagramB.crossing X Y).comp (RibbonDiagramB.crossingInv X Y))
        (RibbonDiagramB.id (X.tensor Y))
  | crossingInv_crossing (X Y : FreeMonoidalCategory (C × Bool)) :
      IsotopicB ((RibbonDiagramB.crossingInv X Y).comp (RibbonDiagramB.crossing X Y))
        (RibbonDiagramB.id (Y.tensor X))
  | crossing_naturality {X₁ Y₁ X₂ Y₂ : FreeMonoidalCategory (C × Bool)}
      (f : RibbonDiagramB C X₁ Y₁) (g : RibbonDiagramB C X₂ Y₂) :
      IsotopicB ((f.tensor g).comp (RibbonDiagramB.crossing Y₁ Y₂))
        ((RibbonDiagramB.crossing X₁ X₂).comp (g.tensor f))
  | hexagon_forward (X Y Z : FreeMonoidalCategory (C × Bool)) :
      IsotopicB
        ((RibbonDiagramB.struct (α_ X Y Z).hom).comp
          ((RibbonDiagramB.crossing X (Y.tensor Z)).comp (RibbonDiagramB.struct (α_ Y Z X).hom)))
        (((RibbonDiagramB.crossing X Y).tensor (RibbonDiagramB.id Z)).comp
          ((RibbonDiagramB.struct (α_ Y X Z).hom).comp
            ((RibbonDiagramB.id Y).tensor (RibbonDiagramB.crossing X Z))))
  | hexagon_reverse (X Y Z : FreeMonoidalCategory (C × Bool)) :
      IsotopicB
        ((RibbonDiagramB.struct (α_ X Y Z).inv).comp
          ((RibbonDiagramB.crossing (X.tensor Y) Z).comp
            (RibbonDiagramB.struct (α_ Z X Y).inv)))
        (((RibbonDiagramB.id X).tensor (RibbonDiagramB.crossing Y Z)).comp
          ((RibbonDiagramB.struct (α_ X Z Y).inv).comp
            ((RibbonDiagramB.crossing X Z).tensor (RibbonDiagramB.id Y))))
  | twist_twistInv (X : FreeMonoidalCategory (C × Bool)) :
      IsotopicB ((RibbonDiagramB.twist X).comp (RibbonDiagramB.twistInv X)) (RibbonDiagramB.id X)
  | twistInv_twist (X : FreeMonoidalCategory (C × Bool)) :
      IsotopicB ((RibbonDiagramB.twistInv X).comp (RibbonDiagramB.twist X)) (RibbonDiagramB.id X)
  | twist_naturality {X Y : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y) :
      IsotopicB (f.comp (RibbonDiagramB.twist Y)) ((RibbonDiagramB.twist X).comp f)
  | twist_tensor (X Y : FreeMonoidalCategory (C × Bool)) :
      IsotopicB (RibbonDiagramB.twist (X.tensor Y))
        ((RibbonDiagramB.crossing X Y).comp ((RibbonDiagramB.crossing Y X).comp
          ((RibbonDiagramB.twist X).tensor (RibbonDiagramB.twist Y))))
  | cup_cap (V : C) :
      IsotopicB
        (((RibbonDiagramB.cup V).tensor (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true)))).comp
          ((RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of (V, true))
              (FreeMonoidalCategory.of (V, false)) (FreeMonoidalCategory.of (V, true))).hom).comp
            ((RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))).tensor (RibbonDiagramB.cap V))))
        (RibbonDiagramB.struct ((λ_ (FreeMonoidalCategory.of (V, true))).hom ≫
          (ρ_ (FreeMonoidalCategory.of (V, true))).inv))
  | cap_cup (V : C) :
      IsotopicB
        (((RibbonDiagramB.id (FreeMonoidalCategory.of (V, false))).tensor (RibbonDiagramB.cup V)).comp
          ((RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of (V, false))
              (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, false))).inv).comp
            ((RibbonDiagramB.cap V).tensor
              (RibbonDiagramB.id (FreeMonoidalCategory.of (V, false))))))
        (RibbonDiagramB.struct ((ρ_ (FreeMonoidalCategory.of (V, false))).hom ≫
          (λ_ (FreeMonoidalCategory.of (V, false))).inv))
  | twist_cup (V : C) :
      IsotopicB
        ((RibbonDiagramB.cup V).comp
          ((RibbonDiagramB.twist (FreeMonoidalCategory.of (V, true))).tensor
            (RibbonDiagramB.id (FreeMonoidalCategory.of (V, false)))))
        ((RibbonDiagramB.cup V).comp
          ((RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))).tensor
            (RibbonDiagramB.twist (FreeMonoidalCategory.of (V, false)))))

variable [BraidedCategory C]

/-- The Reshetikhin–Turaev functor `F` on diagrams, for a braided monoidal category `C` with
duals and an automorphism `θ` of the identity functor (in use: the twist of a ribbon category).
It sends a diagram from the row `X` to the row `Y` to a morphism of `C` between the objects
attached to the rows, by recursion: composition to composition, juxtaposition to the tensor
product, parallel strands to the identity, a rebracketing to the corresponding composite of
associators and unitors of `C`, the positive crossing of `X` and `Y` to the braiding
`c_{X,Y}` and the opposite crossing to its inverse, the full twists to `θ` and its inverse, the
cup to the coevaluation `𝟙 ⟶ V ⊗ V^*`, the cap to the evaluation `V^* ⊗ V ⟶ 𝟙`, and a coupon to
its colour.

Convention: defined for every automorphism `θ` of the identity functor; it is invariant under `RibbonDiagramB.IsotopicB` when `θ` is a ribbon structure (`TensorCat.IsRibbon`), which is the case of the sources.

See more: bcgp-non-semisimple-tqft p.7
See more: costantino-geer-patureau-surgery-non-semisimple p.23
See more: cooke-excision-skein-categories p.6 -/
def eval (θ : 𝟭 C ≅ 𝟭 C) : {X Y : FreeMonoidalCategory (C × Bool)} →
    RibbonDiagramB C X Y → (obj X ⟶ obj Y)
  | _, _, RibbonDiagramB.id X => 𝟙 (obj X)
  | _, _, RibbonDiagramB.comp f g => eval θ f ≫ eval θ g
  | _, _, RibbonDiagramB.tensor f g => eval θ f ⊗ₘ eval θ g
  | _, _, RibbonDiagramB.struct s => (FreeMonoidalCategory.project signedObj).map s
  | _, _, RibbonDiagramB.crossing X Y => (β_ (obj X) (obj Y)).hom
  | _, _, RibbonDiagramB.crossingInv X Y => (β_ (obj X) (obj Y)).inv
  | _, _, RibbonDiagramB.twist X => θ.hom.app (obj X)
  | _, _, RibbonDiagramB.twistInv X => θ.inv.app (obj X)
  | _, _, RibbonDiagramB.cup V => η_ V Vᘁ
  | _, _, RibbonDiagramB.cap V => ε_ V Vᘁ
  | _, _, RibbonDiagramB.coupon _ _ f => f

omit [BraidedCategory C]

/-- The dual of a row of signed colours: the row read from right to left with all signs
changed. -/
def dualRow : FreeMonoidalCategory (C × Bool) → FreeMonoidalCategory (C × Bool)
  | .of (V, true) => .of (V, false)
  | .of (V, false) => .of (V, true)
  | .unit => .unit
  | .tensor X Y => .tensor (dualRow Y) (dualRow X)

/-- The nested cups over a row `X`, from the empty row to `X` followed by its dual row: the end
of `X` at the far right is joined to the first end of the dual row.  Over `(V, +)` it is the
elementary cup; over `(V, -)` it is the cup of the other side, that is, the cup, the negative
crossing of its two ends and the opposite full twist of `(V, +)`. -/
def nestedCup : (X : FreeMonoidalCategory (C × Bool)) →
    RibbonDiagramB C FreeMonoidalCategory.unit (X.tensor (dualRow X))
  | .of (V, true) => RibbonDiagramB.cup V
  | .of (V, false) =>
    ((RibbonDiagramB.cup V).comp (RibbonDiagramB.crossingInv (FreeMonoidalCategory.of (V, false))
        (FreeMonoidalCategory.of (V, true)))).comp
      ((RibbonDiagramB.id (FreeMonoidalCategory.of (V, false))).tensor
        (RibbonDiagramB.twistInv (FreeMonoidalCategory.of (V, true))))
  | .unit => RibbonDiagramB.struct (λ_ FreeMonoidalCategory.unit).inv
  | .tensor X Y =>
    (nestedCup X).comp
      ((((RibbonDiagramB.struct (ρ_ X).inv).comp
            (((RibbonDiagramB.id X).tensor (nestedCup Y)).comp
              (RibbonDiagramB.struct (α_ X Y (dualRow Y)).inv))).tensor
          (RibbonDiagramB.id (dualRow X))).comp
        (RibbonDiagramB.struct (α_ (X.tensor Y) (dualRow Y) (dualRow X)).hom))

/-- The nested caps over a row `X`, from its dual row followed by `X` to the empty row: the last
end of the dual row is joined to the first end of `X`.  Over `(V, +)` it is the elementary cap;
over `(V, -)` it is the cap of the other side, that is, the full twist of `(V, +)`, the positive
crossing of `(V, +)` over `(V, -)` and the cap. -/
def nestedCap : (X : FreeMonoidalCategory (C × Bool)) →
    RibbonDiagramB C ((dualRow X).tensor X) FreeMonoidalCategory.unit
  | .of (V, true) => RibbonDiagramB.cap V
  | .of (V, false) =>
    ((RibbonDiagramB.twist (FreeMonoidalCategory.of (V, true))).tensor
        (RibbonDiagramB.id (FreeMonoidalCategory.of (V, false)))).comp
      ((RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (V, false))).comp (RibbonDiagramB.cap V))
  | .unit => RibbonDiagramB.struct (λ_ FreeMonoidalCategory.unit).hom
  | .tensor X Y =>
    ((RibbonDiagramB.struct (α_ (dualRow Y) (dualRow X) (X.tensor Y)).hom).comp
      ((RibbonDiagramB.id (dualRow Y)).tensor
        ((RibbonDiagramB.struct (α_ (dualRow X) X Y).inv).comp
          (((nestedCap X).tensor (RibbonDiagramB.id Y)).comp
            (RibbonDiagramB.struct (λ_ Y).hom))))).comp (nestedCap Y)

/-- The closure of a diagram `T` from a row `X` to the same row, its trace in the category of
coloured ribbon graphs: the closed diagram in which the ends of `T` on the top line are joined
to those on the bottom line, in their order, by nested arcs that run on the right of `T` and do
not cross each other.  In elementary graphs: nested cups create the row `X` with the dual row on
its right, `T` acts on `X`, and the two rows are joined by the nested caps of the other side,
which are the full twist of the whole row `X`, the positive crossing of `X` over the dual row
and the nested caps.  If `T` has one end `(V, +)` on each line, this is the closure of a graph
that has been cut open at a point of an edge coloured `V`.

Convention: the closing arcs run on the right of `T`; their caps on `X` followed by its dual row are not elementary graphs: they are the full twist of the row and the crossing followed by nested caps, as in the formula `ev ∘ c ∘ (θ ⊗ id)` for the other evaluation of a ribbon category; the framing is that of the plane.

See more: bcgp-non-semisimple-tqft p.7
See more: costantino-geer-patureau-surgery-non-semisimple p.23
See more: costantino-geer-patureau-surgery-non-semisimple p.31 -/
def closure {X : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X X) :
    RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  (nestedCup X).comp
    (((T.comp (RibbonDiagramB.twist X)).tensor (RibbonDiagramB.id (dualRow X))).comp
      ((RibbonDiagramB.crossing X (dualRow X)).comp (nestedCap X)))

end RibbonDiagramB
