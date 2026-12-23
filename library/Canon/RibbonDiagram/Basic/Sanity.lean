/-
Tests of the diagrams of coloured ribbon graphs, of their isotopy and of the
Reshetikhin–Turaev evaluation.
-/
import Canon.RibbonDiagram.Basic
import Canon.Lemmas.CategoryTheory.BraidedPairing
import Canon.Lemmas.CategoryTheory.DiscreteGroupCat
import Canon.Lemmas.RibbonDiagram.AdmissibleCut
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.RibbonDiagram.GraphCategory
import Canon.Lemmas.RibbonDiagram.RowDuality
import Canon.Lemmas.ModifiedTrace.PointedExample
import Canon.Lemmas.ModifiedTrace.Ribbon
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.VecTrace
import Mathlib.CategoryTheory.Monoidal.Free.Coherence
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Tests for diagrams of coloured ribbon graphs

The diagrams used throughout are the unknot, the positive curl, a strand encircled by a loop and
the Hopf link, all built from the generators in `unknot`, `capOp`, `closeRight`, `curl`,
`encircle` and `hopf` below.  The isotopies that are not moves themselves (the third
Reidemeister move, the curl and the full twist, the zigzags of the other orientation, a strand
sliding across a cap, the place of the cut of a closure) are proved in the category of ribbon
graphs, the diagrams modulo isotopy, which the moves make a braided monoidal category with a
twist and duals.  A coupon with rebracketed legs is isotopic to the coupon of the rebracketed
row, coloured by the same morphism after the associator, and a coupon with the empty row beside
it is isotopic to the coupon on the rows with the empty row added.

Three kinds of categories are used, and in the discrete category of a group the object of a row
is computed for every row: the product of the signed colours from left to right.

* Any braided monoidal category with duals: functoriality, fullness and uniqueness of the
  evaluation (every morphism between the objects of two rows is the value of a diagram, so
  that there is a diagram between two rows exactly when there is such a morphism), its
  invariance under isotopy for a ribbon structure, and its values on the closure
  (the trace), the unknot (the dimension), the curl (the twist) and the Hopf link (the entry of
  the S-matrix).
* Finite-dimensional vector spaces with the trivial twist: the closure of a coupon evaluates to
  the trace of the linear map.
* The pointed braided category of a bicharacter `b` on an abelian group, with the automorphism
  of scalars `t`: there the crossing of the objects of degrees `x` and `y` is the scalar
  `b(x, y)`, the twist is `t(x)`, and every evaluation is an explicit scalar.  In the example
  `b(x, y) = 2^(xy)` on `ℤ/4` with values in `(ℤ/5)ˣ`, with the ribbon structure `signTwist` of
  values `1, 3, 1, 3`, the braiding is not symmetric and the twist is not trivial, so the two
  crossings, the full twist and the framing are visible in numbers, and diagrams with different
  values are not isotopic.  A theta graph, two coupons with three legs each joined by three
  edges, is evaluated there.

The closure of a diagram on a row of several strands of either sign is tested as the trace of
the category of ribbon graphs: it is cyclic, it takes diagrams side by side to the closures one
above the other, and for a ribbon structure its value is the trace of the value.  A closed graph
with an edge coloured `V` is the closure of the graph cut open at a point of that edge.

Isotopy is finer than the equality of values: the number of coupons, the signed colours of the
legs of each coupon and the set of the colours of the edges are invariants of isotopy.  So coupons
are not merged, a coupon swallows neither a strand beside it nor a crossing of its legs, and
unknots of different colours are not isotopic.
-/

namespace RibbonDiagramB

universe v u

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed ModifiedTrace.Example

section Fixtures

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The unknot coloured by `V`: the closure of one strand. -/
def unknot (V : C) : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  closure (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true)))

/-- The cap of the other side, of type `(V, +) ⊗ (V, -) → ∅`: the full twist of `(V, +)`, the
crossing of `(V, +)` over `(V, -)` and the generating cap. -/
def capOp (V : C) : RibbonDiagramB C
    ((FreeMonoidalCategory.of (V, true)).tensor (FreeMonoidalCategory.of (V, false)))
    FreeMonoidalCategory.unit :=
  ((RibbonDiagramB.twist (FreeMonoidalCategory.of (V, true))).tensor
      (RibbonDiagramB.id (FreeMonoidalCategory.of (V, false)))).comp
    ((RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
      (FreeMonoidalCategory.of (V, false))).comp (RibbonDiagramB.cap V))

/-- The diagram `T` from `X ⊗ (W, +)` to `Y ⊗ (W, +)` closed on the right along its last
strand: a cup creates the strands `(W, +)` and `(W, -)` on the right of `X`, then `T` acts on
`X ⊗ (W, +)`, and the cap of the other side joins the two strands. -/
def closeRight {X Y : FreeMonoidalCategory (C × Bool)} (W : C)
    (T : RibbonDiagramB C (X.tensor (FreeMonoidalCategory.of (W, true)))
      (Y.tensor (FreeMonoidalCategory.of (W, true)))) : RibbonDiagramB C X Y :=
  (RibbonDiagramB.struct (ρ_ X).inv).comp
    (((RibbonDiagramB.id X).tensor (RibbonDiagramB.cup W)).comp
      ((RibbonDiagramB.struct (α_ X (FreeMonoidalCategory.of (W, true))
          (FreeMonoidalCategory.of (W, false))).inv).comp
        ((T.tensor (RibbonDiagramB.id (FreeMonoidalCategory.of (W, false)))).comp
          ((RibbonDiagramB.struct (α_ Y (FreeMonoidalCategory.of (W, true))
              (FreeMonoidalCategory.of (W, false))).hom).comp
            (((RibbonDiagramB.id Y).tensor (capOp W)).comp (RibbonDiagramB.struct (ρ_ Y).hom))))))

/-- The positive curl of a strand coloured `V`: the crossing of two strands `(V, +)` closed on
the right. -/
def curl (V : C) : RibbonDiagramB C (FreeMonoidalCategory.of (V, true))
    (FreeMonoidalCategory.of (V, true)) :=
  closeRight V (RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
    (FreeMonoidalCategory.of (V, true)))

/-- A strand coloured `V` encircled by a loop coloured `W`: the double crossing of `(V, +)` and
`(W, +)` closed on the right. -/
def encircle (V W : C) : RibbonDiagramB C (FreeMonoidalCategory.of (V, true))
    (FreeMonoidalCategory.of (V, true)) :=
  closeRight W ((RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
    (FreeMonoidalCategory.of (W, true))).comp (RibbonDiagramB.crossing
      (FreeMonoidalCategory.of (W, true)) (FreeMonoidalCategory.of (V, true))))

/-- The Hopf link with components coloured `V` and `W`: the closure of the strand coloured `V`
encircled by a loop coloured `W`. -/
def hopf (V W : C) : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  closure (encircle V W)

/-- The cup of the other side, of type `∅ → (V, -) ⊗ (V, +)`: the generating cup, the negative
crossing of `(V, +)` and `(V, -)` and the opposite full twist of `(V, +)`. -/
def cupOp (V : C) : RibbonDiagramB C FreeMonoidalCategory.unit
    ((FreeMonoidalCategory.of (V, false)).tensor (FreeMonoidalCategory.of (V, true))) :=
  ((RibbonDiagramB.cup V).comp (RibbonDiagramB.crossingInv (FreeMonoidalCategory.of (V, false))
      (FreeMonoidalCategory.of (V, true)))).comp
    ((RibbonDiagramB.id (FreeMonoidalCategory.of (V, false))).tensor
      (RibbonDiagramB.twistInv (FreeMonoidalCategory.of (V, true))))

/-- Three rows of strands change places by three crossings, the first two rows crossing
first. -/
def braidLeft (X Y Z : FreeMonoidalCategory (C × Bool)) :
    RibbonDiagramB C (X.tensor (Y.tensor Z)) (Z.tensor (Y.tensor X)) :=
  (RibbonDiagramB.struct (α_ X Y Z).inv).comp
    (((RibbonDiagramB.crossing X Y).tensor (RibbonDiagramB.id Z)).comp
      ((RibbonDiagramB.struct (α_ Y X Z).hom).comp
        (((RibbonDiagramB.id Y).tensor (RibbonDiagramB.crossing X Z)).comp
          ((RibbonDiagramB.struct (α_ Y Z X).inv).comp
            (((RibbonDiagramB.crossing Y Z).tensor (RibbonDiagramB.id X)).comp
              (RibbonDiagramB.struct (α_ Z Y X).hom))))))

/-- Three rows of strands change places by three crossings, the last two rows crossing
first. -/
def braidRight (X Y Z : FreeMonoidalCategory (C × Bool)) :
    RibbonDiagramB C (X.tensor (Y.tensor Z)) (Z.tensor (Y.tensor X)) :=
  ((RibbonDiagramB.id X).tensor (RibbonDiagramB.crossing Y Z)).comp
    ((RibbonDiagramB.struct (α_ X Z Y).inv).comp
      (((RibbonDiagramB.crossing X Z).tensor (RibbonDiagramB.id Y)).comp
        ((RibbonDiagramB.struct (α_ Z X Y).hom).comp
          ((RibbonDiagramB.id Z).tensor (RibbonDiagramB.crossing X Y)))))

end Fixtures

/-! ### The object of a row of signed colours -/

section Objects

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A positive colour gives the colour itself. -/
theorem obj_of_pos_eq (V : C) : obj (FreeMonoidalCategory.of (V, true)) = V := rfl

/-- A negative colour gives the dual of the colour. -/
theorem obj_of_neg_eq (V : C) : obj (FreeMonoidalCategory.of (V, false)) = Vᘁ := rfl

/-- The empty row gives the unit object. -/
theorem obj_unit_eq : obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) = 𝟙_ C :=
  rfl

/-- A juxtaposition of rows gives the tensor product of their objects. -/
theorem obj_tensor_eq (X Y : FreeMonoidalCategory (C × Bool)) :
    obj (X.tensor Y) = obj X ⊗ obj Y := rfl

/-- Rows that differ by a rebracketing have isomorphic objects. -/
theorem nonempty_iso_obj_of_hom {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    Nonempty (obj X ≅ obj Y) :=
  ⟨(FreeMonoidalCategory.project signedObj).mapIso (asIso s)⟩

/-- In the pointed example, the row `(1, +), (2, -), ∅` gives an object of degree
`1 - 2 + 0 = 3` in `ℤ/4`. -/
theorem deg_obj_row_pointed :
    (obj ((FreeMonoidalCategory.of (ob 1, true)).tensor
      ((FreeMonoidalCategory.of (ob 2, false)).tensor FreeMonoidalCategory.unit))).deg = 3 := by
  decide

/-- In the discrete category of a group, the row `(a, +), (b, -)` gives `a b⁻¹`: the objects of
a row are multiplied from left to right, and a negative colour is inverted. -/
theorem val_obj_pair_discreteGroupCat {G : Type} [Group G] (a b : DiscreteGroupCat G) :
    (obj ((FreeMonoidalCategory.of (a, true)).tensor (FreeMonoidalCategory.of (b, false)))).val =
      a.val * b.val⁻¹ :=
  rfl

/-- In the discrete category of a group, the bracketed row `((a, -), ∅), ((b, +), (c, -))`
gives `a⁻¹ b c⁻¹`: the units in a row contribute the unit object and the signs are read entry
by entry. -/
theorem val_obj_row_discreteGroupCat {G : Type} [Group G] (a b c : DiscreteGroupCat G) :
    (obj (((FreeMonoidalCategory.of (a, false)).tensor FreeMonoidalCategory.unit).tensor
      ((FreeMonoidalCategory.of (b, true)).tensor (FreeMonoidalCategory.of (c, false))))).val =
      a.val⁻¹ * b.val * c.val⁻¹ := by
  show a.val⁻¹ * 1 * (b.val * c.val⁻¹) = _
  rw [mul_one, mul_assoc]

/-- The signed colours of a row, from left to right. -/
def signedColours : FreeMonoidalCategory (C × Bool) → List (C × Bool)
  | FreeMonoidalCategory.of a => [a]
  | FreeMonoidalCategory.unit => []
  | FreeMonoidalCategory.tensor X Y => signedColours X ++ signedColours Y

/-- In the discrete category of a group, the object of any row is the product, from left to
right, of its colours with exponent `1` for the sign `+` and `-1` for the sign `-`: bracketing
and inserted units play no part. -/
theorem val_obj_discreteGroupCat {G : Type} [Group G] :
    ∀ X : FreeMonoidalCategory (DiscreteGroupCat G × Bool),
      (obj X).val = ((signedColours X).map fun a => if a.2 then a.1.val else a.1.val⁻¹).prod
  | .of (V, true) => (List.prod_singleton).symm
  | .of (V, false) => (List.prod_singleton).symm
  | .unit => rfl
  | .tensor X Y => by
    change (obj X).val * (obj Y).val = _
    rw [val_obj_discreteGroupCat X, val_obj_discreteGroupCat Y, signedColours, List.map_append,
      List.prod_append]

/-- In the discrete category of a group, the row read backwards with all signs changed gives the
inverse object. -/
theorem val_obj_dualRow_discreteGroupCat {G : Type} [Group G] :
    ∀ X : FreeMonoidalCategory (DiscreteGroupCat G × Bool), (obj (dualRow X)).val = (obj X).val⁻¹
  | .of (V, true) => rfl
  | .of (V, false) => (inv_inv V.val).symm
  | .unit => inv_one.symm
  | .tensor X Y => by
    change (obj (dualRow Y)).val * (obj (dualRow X)).val = ((obj X).val * (obj Y).val)⁻¹
    rw [val_obj_dualRow_discreteGroupCat X, val_obj_dualRow_discreteGroupCat Y, mul_inv_rev]

/-- In finite-dimensional vector spaces the object of the row `(V, +), (W, -), ∅` has the
dimension `dim V * dim W`. -/
theorem finrank_obj_row (K : Type) [Field K] (V W : FGModuleCat K) :
    Module.finrank K (obj (C := FGModuleCat K) ((FreeMonoidalCategory.of (V, true)).tensor
      ((FreeMonoidalCategory.of (W, false)).tensor FreeMonoidalCategory.unit))) =
      Module.finrank K V * Module.finrank K W := by
  change Module.finrank K (TensorProduct K V (TensorProduct K (Module.Dual K W) K)) = _
  rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, Subspace.dual_finrank_eq,
    Module.finrank_self, mul_one]

/-- In the discrete category of the permutations of three letters, the rows `(σ, +), (τ, -)` and
`(τ, -), (σ, +)` give objects between which there is no morphism, for two transpositions `σ`
and `τ`. -/
theorem isEmpty_hom_obj_pair_perm :
    IsEmpty
      (obj ((FreeMonoidalCategory.of ((⟨Equiv.swap 0 1⟩ : DiscreteGroupCat (Equiv.Perm (Fin 3))),
          true)).tensor (FreeMonoidalCategory.of (⟨Equiv.swap 1 2⟩, false))) ⟶
        obj ((FreeMonoidalCategory.of ((⟨Equiv.swap 1 2⟩ : DiscreteGroupCat (Equiv.Perm (Fin 3))),
          false)).tensor (FreeMonoidalCategory.of (⟨Equiv.swap 0 1⟩, true)))) :=
  ⟨fun f => absurd (DiscreteGroupCat.eq_of_hom f)
    (show ¬ (Equiv.swap (0 : Fin 3) 1 * (Equiv.swap (1 : Fin 3) 2)⁻¹ =
      (Equiv.swap (1 : Fin 3) 2)⁻¹ * Equiv.swap (0 : Fin 3) 1) by decide)⟩

/-- In the pointed example, the two signs of the colour of degree `1` give different objects,
of degrees `1` and `3`. -/
theorem obj_of_neg_ne_obj_of_pos_pointed :
    obj (FreeMonoidalCategory.of (ob 1, false)) ≠ obj (FreeMonoidalCategory.of (ob 1, true)) :=
  fun h => absurd (congrArg Pointed.deg h) (by decide)

end Objects

/-! ### The evaluation: functoriality, fullness, uniqueness -/

section Evaluation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C]

/-- The evaluation sends the composite of two diagrams to the composite of their values. -/
theorem eval_comp_eq (θ : 𝟭 C ≅ 𝟭 C) {X Y Z : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB C X Y) (g : RibbonDiagramB C Y Z) :
    eval θ (f.comp g) = eval θ f ≫ eval θ g := rfl

/-- The evaluation sends the juxtaposition of two diagrams to the tensor product of their
values. -/
theorem eval_tensor_eq (θ : 𝟭 C ≅ 𝟭 C) {X₁ Y₁ X₂ Y₂ : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB C X₁ Y₁) (g : RibbonDiagramB C X₂ Y₂) :
    eval θ (f.tensor g) = (eval θ f ⊗ₘ eval θ g : obj X₁ ⊗ obj X₂ ⟶ obj Y₁ ⊗ obj Y₂) := rfl

/-- Every morphism of `C` between the objects of two rows is the value of a diagram: the coupon
that it colours. -/
theorem eval_coupon_eq (θ : 𝟭 C ≅ 𝟭 C) (X Y : FreeMonoidalCategory (C × Bool))
    (f : obj X ⟶ obj Y) : eval θ (RibbonDiagramB.coupon X Y f) = f := rfl

/-- A coupon with one leg `(U, +)` below and two legs `(V, +)`, `(W, -)` above is coloured by a
morphism `U ⟶ V ⊗ W^*`, which is its value. -/
theorem eval_coupon_three_legs (θ : 𝟭 C ≅ 𝟭 C) (U V W : C) (h : U ⟶ V ⊗ Wᘁ) :
    eval θ (RibbonDiagramB.coupon (FreeMonoidalCategory.of (U, true))
      ((FreeMonoidalCategory.of (V, true)).tensor (FreeMonoidalCategory.of (W, false))) h) = h :=
  rfl

/-- There is no diagram between two rows whose objects admit no morphism of `C`. -/
theorem isEmpty_of_isEmpty_hom {X Y : FreeMonoidalCategory (C × Bool)}
    (h : IsEmpty (obj X ⟶ obj Y)) : IsEmpty (RibbonDiagramB C X Y) :=
  ⟨fun D => h.false (eval (Iso.refl _) D)⟩

/-- The evaluation is full: every morphism of `C` between the objects of two rows, with any
numbers of entries of both signs, is the value of a diagram between the two rows. -/
theorem exists_eval_eq (θ : 𝟭 C ≅ 𝟭 C) (X Y : FreeMonoidalCategory (C × Bool))
    (f : obj X ⟶ obj Y) : ∃ D : RibbonDiagramB C X Y, eval θ D = f :=
  ⟨RibbonDiagramB.coupon X Y f, rfl⟩

/-- There is a diagram between two rows if and only if there is a morphism of `C` between their
objects. -/
theorem nonempty_iff_nonempty_hom (X Y : FreeMonoidalCategory (C × Bool)) :
    Nonempty (RibbonDiagramB C X Y) ↔ Nonempty (obj X ⟶ obj Y) :=
  ⟨fun ⟨D⟩ => ⟨eval (Iso.refl _) D⟩, fun ⟨f⟩ => ⟨RibbonDiagramB.coupon X Y f⟩⟩

/-- The evaluation is determined by its values on the elementary graphs: an assignment of
morphisms to diagrams that respects composition and juxtaposition and takes the values of the
evaluation on strands, rebracketings, crossings, twists, cups, caps and coupons is the
evaluation.  In particular every diagram is built from these elementary graphs. -/
theorem eval_unique (θ : 𝟭 C ≅ 𝟭 C)
    (Φ : ∀ {X Y : FreeMonoidalCategory (C × Bool)}, RibbonDiagramB C X Y → (obj X ⟶ obj Y))
    (h_comp : ∀ {X Y Z : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y)
      (g : RibbonDiagramB C Y Z), Φ (f.comp g) = Φ f ≫ Φ g)
    (h_tensor : ∀ {X₁ Y₁ X₂ Y₂ : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X₁ Y₁)
      (g : RibbonDiagramB C X₂ Y₂),
      Φ (f.tensor g) = (Φ f ⊗ₘ Φ g : obj X₁ ⊗ obj X₂ ⟶ obj Y₁ ⊗ obj Y₂))
    (h_struct : ∀ {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y),
      Φ (RibbonDiagramB.struct s) = eval θ (RibbonDiagramB.struct s))
    (h_strand : ∀ X : FreeMonoidalCategory (C × Bool),
      Φ (RibbonDiagramB.id X) = 𝟙 (obj X) ∧ Φ (RibbonDiagramB.twist X) = θ.hom.app (obj X) ∧
        Φ (RibbonDiagramB.twistInv X) = θ.inv.app (obj X))
    (h_rows : ∀ X Y : FreeMonoidalCategory (C × Bool),
      Φ (RibbonDiagramB.crossing X Y) = (β_ (obj X) (obj Y)).hom ∧
        Φ (RibbonDiagramB.crossingInv X Y) = (β_ (obj X) (obj Y)).inv ∧
        ∀ f : obj X ⟶ obj Y, Φ (RibbonDiagramB.coupon X Y f) = f)
    (h_dual : ∀ V : C, Φ (RibbonDiagramB.cup V) = η_ V Vᘁ ∧ Φ (RibbonDiagramB.cap V) = ε_ V Vᘁ)
    {X Y : FreeMonoidalCategory (C × Bool)} (D : RibbonDiagramB C X Y) : Φ D = eval θ D := by
  induction D with
  | id X => exact (h_strand X).1
  | comp f g ihf ihg => rw [h_comp, ihf, ihg]; rfl
  | tensor f g ihf ihg => rw [h_tensor, ihf, ihg]; rfl
  | struct s => exact h_struct s
  | crossing X Y => exact (h_rows X Y).1
  | crossingInv X Y => exact (h_rows X Y).2.1
  | twist X => exact (h_strand X).2.1
  | twistInv X => exact (h_strand X).2.2
  | cup V => exact (h_dual V).1
  | cap V => exact (h_dual V).2
  | coupon X Y f => exact (h_rows X Y).2.2 f

/-- For a ribbon structure, isotopic diagrams have the same value. -/
theorem eval_eq_of_isotopic_ribbon {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    {X Y : FreeMonoidalCategory (C × Bool)} {D D' : RibbonDiagramB C X Y} (h : IsotopicB D D') :
    eval θ D = eval θ D' :=
  eval_eq_of_isotopic hθ h

/-- The value of the closure of a diagram is the trace of its value, for the trace of the
braided category with duals and the automorphism `θ`. -/
theorem eval_closure_eq_ribbonTrace (θ : 𝟭 C ≅ 𝟭 C) {V : C}
    (T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true))) :
    eval θ (closure T) = ribbonTrace θ (eval θ T) := by
  rw [eval_closure, ribbonTrace_eq_braiding_comp_evaluation]
  rfl

/-- The value of the unknot coloured by `V` is the dimension of `V`. -/
theorem eval_unknot_eq_ribbonDim (θ : 𝟭 C ≅ 𝟭 C) (V : C) :
    eval θ (unknot V) = ribbonDim θ V :=
  eval_closure_eq_ribbonTrace θ _

/-- The value of the closure does not depend on the place where the closed strand is cut: the
closures of `T` followed by `T'` and of `T'` followed by `T` have the same value. -/
theorem eval_closure_comp_comm (θ : 𝟭 C ≅ 𝟭 C) {V W : C}
    (T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (W, true)))
    (T' : RibbonDiagramB C (FreeMonoidalCategory.of (W, true))
      (FreeMonoidalCategory.of (V, true))) :
    eval θ (closure (T.comp T')) = eval θ (closure (T'.comp T)) := by
  rw [eval_closure_eq_ribbonTrace, eval_closure_eq_ribbonTrace]
  exact ribbonTrace_comm θ (eval θ T) (eval θ T')

/-- The value of a diagram closed on the right along its last strand is the right partial trace
of its value. -/
theorem eval_closeRight_eq_rightPartialTrace (θ : 𝟭 C ≅ 𝟭 C)
    {X Y : FreeMonoidalCategory (C × Bool)} (W : C)
    (T : RibbonDiagramB C (X.tensor (FreeMonoidalCategory.of (W, true)))
      (Y.tensor (FreeMonoidalCategory.of (W, true)))) :
    eval θ (closeRight W T) = ModifiedTrace.rightPartialTrace θ W (eval θ T) := by
  have key : ∀ (A B : C) (f : A ⊗ W ⟶ B ⊗ W),
      (ρ_ A).inv ≫ (𝟙 A ⊗ₘ η_ W Wᘁ) ≫ (α_ A W Wᘁ).inv ≫ (f ⊗ₘ 𝟙 Wᘁ) ≫ (α_ B W Wᘁ).hom ≫
        (𝟙 B ⊗ₘ ((θ.hom.app W ⊗ₘ 𝟙 Wᘁ) ≫ (β_ W Wᘁ).hom ≫ ε_ W Wᘁ)) ≫ (ρ_ B).hom =
      ModifiedTrace.rightPartialTrace θ W f := by
    intro A B f
    simp only [id_tensorHom, tensorHom_id]
    rfl
  exact key (obj X) (obj Y) (eval θ T)

/-- The value of the positive curl is the twist. -/
theorem eval_curl_eq_twist (θ : 𝟭 C ≅ 𝟭 C) (V : C) : eval θ (curl V) = θ.hom.app V := by
  rw [curl, eval_closeRight_eq_rightPartialTrace]
  exact ModifiedTrace.rightPartialTrace_braiding θ V

/-- For a twist, the value of the Hopf link is the entry of the S-matrix: the trace of the
double braiding. -/
theorem eval_hopf_eq_sPairing {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (V W : C) :
    eval θ (hopf V W) = sPairing θ V W := by
  rw [hopf, eval_closure_eq_ribbonTrace, encircle, eval_closeRight_eq_rightPartialTrace, sPairing]
  exact (ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ ((β_ V W).hom ≫ (β_ W V).hom)).symm

/-- For a ribbon structure, the closure of a diagram on any row evaluates to the trace of its
value, as the Reshetikhin–Turaev functor preserves traces. -/
theorem eval_closure_row_eq_ribbonTrace {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    {X : FreeMonoidalCategory (C × Bool)} (T : RibbonDiagramB C X X) :
    eval θ (closure T) = ribbonTrace θ (eval θ T) :=
  eval_closure_row hθ T

/-- For a ribbon structure, the parallel strands of a row close up to the dimension of the object
of the row, whatever their signs. -/
theorem eval_closure_id_eq_ribbonDim {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    (X : FreeMonoidalCategory (C × Bool)) :
    eval θ (closure (RibbonDiagramB.id X)) = ribbonDim θ (obj X) :=
  eval_closure_row hθ _

/-- For a ribbon structure, the closure of the double crossing of two strands is the Hopf link:
its value is the entry of the S-matrix. -/
theorem eval_closure_double_crossing_eq_sPairing {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (V W : C) :
    eval θ (closure ((RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (W, true))).comp (RibbonDiagramB.crossing
          (FreeMonoidalCategory.of (W, true)) (FreeMonoidalCategory.of (V, true))))) =
      sPairing θ V W :=
  eval_closure_row hθ _

end Evaluation

/-! ### Finite-dimensional vector spaces -/

section VectorSpaces

/-- In finite-dimensional vector spaces with the trivial twist, the closure of a coupon coloured
by an endomorphism `f` of `V` evaluates to the trace of `f`. -/
theorem eval_closure_coupon_fgModuleCat (K : Type u) [Field K] (V : FGModuleCat K) (f : V ⟶ V) :
    eval (Iso.refl (𝟭 (FGModuleCat K)))
        (closure (RibbonDiagramB.coupon (FreeMonoidalCategory.of (V, true))
          (FreeMonoidalCategory.of (V, true)) f)) =
      LinearMap.trace K V f.hom.hom • 𝟙 (𝟙_ (FGModuleCat K)) := by
  rw [eval_closure]
  simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj]
  exact (congrArg (fun g => η_ V Vᘁ ≫ g ▷ Vᘁ ≫ (β_ V Vᘁ).hom ≫ ε_ V Vᘁ)
    (Category.comp_id f)).trans (TensorCat.fgModuleCat_loop_braiding K V f)

/-- In finite-dimensional vector spaces with the trivial twist, the unknot coloured by `V`
evaluates to the dimension of `V`. -/
theorem eval_unknot_fgModuleCat (K : Type u) [Field K] (V : FGModuleCat K) :
    eval (Iso.refl (𝟭 (FGModuleCat K))) (unknot V) =
      (Module.finrank K V : K) • 𝟙 (𝟙_ (FGModuleCat K)) := by
  have h : eval (Iso.refl (𝟭 (FGModuleCat K))) (unknot V) =
      eval (Iso.refl (𝟭 (FGModuleCat K)))
        (closure (RibbonDiagramB.coupon (FreeMonoidalCategory.of (V, true))
          (FreeMonoidalCategory.of (V, true)) (𝟙 V))) := rfl
  rw [h, eval_closure_coupon_fgModuleCat]
  exact congrArg (· • 𝟙 (𝟙_ (FGModuleCat K))) (LinearMap.trace_id K V)

end VectorSpaces

/-! ### Values in the pointed category of a bicharacter -/

section PointedValues

variable {G : Type} {R : Type} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- In the pointed category of the bicharacter `b`, the crossing of the objects of degrees `x`
and `y` evaluates to the scalar `b(x, y)`. -/
theorem scalar_eval_crossing_pointed (t : G → Rˣ) (x y : Pointed b) :
    scalar (eval (autOfUnits t) (RibbonDiagramB.crossing (FreeMonoidalCategory.of (x, true))
      (FreeMonoidalCategory.of (y, true)))) = b.toFun x.deg y.deg := rfl

/-- In the pointed category, the opposite crossing evaluates to the inverse scalar. -/
theorem scalar_eval_crossingInv_pointed (t : G → Rˣ) (x y : Pointed b) :
    scalar (eval (autOfUnits t) (RibbonDiagramB.crossingInv (FreeMonoidalCategory.of (x, true))
      (FreeMonoidalCategory.of (y, true)))) = ↑(b.toFun x.deg y.deg)⁻¹ := rfl

/-- In the pointed category with the automorphism of scalars `t`, the full twist of the object
of degree `x` evaluates to `t(x)`. -/
theorem scalar_eval_twist_pointed (t : G → Rˣ) (x : Pointed b) :
    scalar (eval (autOfUnits t) (RibbonDiagramB.twist (FreeMonoidalCategory.of (x, true)))) =
      t x.deg := rfl

/-- In the pointed category, the unknot coloured by the object of degree `x` evaluates to its
dimension `t(x) b(x, -x)`. -/
theorem scalar_eval_unknot_pointed (t : G → Rˣ) (x : Pointed b) :
    scalar (eval (autOfUnits t) (unknot x)) = t x.deg * b.toFun x.deg (-x.deg) := by
  simp only [unknot, closure, nestedCup, nestedCap, dualRow, eval_comp, eval_tensor, eval_id,
    eval_cup, eval_cap, eval_crossing, eval_twist]
  dsimp only [obj_of_true, obj_of_false, obj_unit, obj_tensor]
  simp
  ring

/-- In the pointed category, the Hopf link coloured by the objects of degrees `x` and `y`
evaluates to the double braiding `b(x, y) b(y, x)` times the dimensions of the two objects. -/
theorem scalar_eval_hopf_pointed (t : G → Rˣ) (x y : Pointed b) :
    scalar (eval (autOfUnits t) (hopf x y)) =
      b.toFun x.deg y.deg * b.toFun y.deg x.deg * (t x.deg * b.toFun x.deg (-x.deg)) *
        (t y.deg * b.toFun y.deg (-y.deg)) := by
  have key : ∀ f : x ⊗ y ⟶ x ⊗ y, scalar (ModifiedTrace.rightPartialTrace (autOfUnits t) y f) =
      scalar f * (t y.deg * b.toFun y.deg (-y.deg)) := by
    intro f
    simp [ModifiedTrace.rightPartialTrace, ModifiedTrace.twistedEvaluation]
    ring
  rw [hopf, eval_closure, encircle, eval_closeRight_eq_rightPartialTrace]
  show scalar (η_ x xᘁ ≫ (ModifiedTrace.rightPartialTrace (autOfUnits t) y
    ((β_ x y).hom ≫ (β_ y x).hom) ≫ (autOfUnits t).hom.app x) ▷ xᘁ ≫ (β_ x xᘁ).hom ≫
      ε_ x xᘁ) = _
  simp [key]
  ring

end PointedValues

section Numbers

/-- In the example, the crossing of the object of degree `1` with itself is the scalar `2`. -/
theorem scalar_eval_crossing_signTwist :
    scalar (eval signTwist (RibbonDiagramB.crossing (FreeMonoidalCategory.of (ob 1, true))
      (FreeMonoidalCategory.of (ob 1, true)))) = 2 := by
  decide

/-- In the example, the opposite crossing of the object of degree `1` with itself is the
scalar `3`, the inverse of `2` modulo `5`. -/
theorem scalar_eval_crossingInv_signTwist :
    scalar (eval signTwist (RibbonDiagramB.crossingInv (FreeMonoidalCategory.of (ob 1, true))
      (FreeMonoidalCategory.of (ob 1, true)))) = 3 := by
  decide

/-- In the example, the full twist of the object of degree `1` is the scalar `3` and the
opposite full twist is its inverse `2`. -/
theorem scalar_eval_twist_signTwist :
    scalar (eval signTwist (RibbonDiagramB.twist (FreeMonoidalCategory.of (ob 1, true)))) = 3 ∧
      scalar (eval signTwist (RibbonDiagramB.twistInv (FreeMonoidalCategory.of (ob 1, true)))) =
        2 := by
  decide

/-- In the example, the unknot coloured by the object of degree `1` evaluates to `4 = -1`. -/
theorem scalar_eval_unknot_signTwist : scalar (eval signTwist (unknot (ob 1))) = 4 := by
  decide

/-- In the example, the unknots coloured by the four objects evaluate to `1, -1, 1, -1`. -/
theorem scalar_eval_unknot_all_signTwist :
    scalar (eval signTwist (unknot (ob 0))) = 1 ∧ scalar (eval signTwist (unknot (ob 1))) = 4 ∧
      scalar (eval signTwist (unknot (ob 2))) = 1 ∧
        scalar (eval signTwist (unknot (ob 3))) = 4 := by
  decide

/-- In the example, the positive curl of the object of degree `1` is the scalar `3`, the value
of the twist. -/
theorem scalar_eval_curl_signTwist : scalar (eval signTwist (curl (ob 1))) = 3 := by
  decide

/-- In the example, the Hopf link with both components coloured by the object of degree `1`
evaluates to `4`. -/
theorem scalar_eval_hopf_signTwist : scalar (eval signTwist (hopf (ob 1) (ob 1))) = 4 := by
  decide

/-- In the example, two unlinked unknots coloured by the object of degree `1` evaluate to
`(-1)^2 = 1`. -/
theorem scalar_eval_unlink_signTwist :
    scalar (eval signTwist ((unknot (ob 1)).comp (unknot (ob 1)))) = 1 := by
  decide

/-- In the example, the theta graph evaluates to `3 = -2`: a coupon with one leg `(3, +)` below
and two legs `(1, +)`, `(2, +)` above, coloured by the scalar `2`, is followed by a coupon with
these two legs below and one leg `(3, +)` above, coloured by the scalar `1`, and the strand of
degree `3` is closed; the value is the dimension `-1` of the object of degree `3` times `2`. -/
theorem scalar_eval_theta_signTwist :
    scalar (eval signTwist (closure
      ((RibbonDiagramB.coupon (FreeMonoidalCategory.of (ob 3, true))
          ((FreeMonoidalCategory.of (ob 1, true)).tensor (FreeMonoidalCategory.of (ob 2, true)))
          (ofScalar 2 rfl)).comp
        (RibbonDiagramB.coupon
          ((FreeMonoidalCategory.of (ob 1, true)).tensor (FreeMonoidalCategory.of (ob 2, true)))
          (FreeMonoidalCategory.of (ob 3, true)) (ofScalar 1 rfl))))) = 3 := by
  decide

/-- In the example, a strand `(1, -)` closes up to `-1`, the dimension of the dual object of
degree `3`. -/
theorem scalar_eval_closure_neg_signTwist :
    scalar (eval signTwist
      (closure (RibbonDiagramB.id (FreeMonoidalCategory.of (ob 1, false))))) = 4 := by
  decide

/-- In the example, a crossing of two strands of degree `1` closes up to one circle with one
positive kink, of value `3 * 4 = 2`, and the negative crossing to one of value `2 * 4 = 3`. -/
theorem scalar_eval_closure_crossing_signTwist :
    scalar (eval signTwist (closure (RibbonDiagramB.crossing (FreeMonoidalCategory.of (ob 1, true))
        (FreeMonoidalCategory.of (ob 1, true))))) = 2 ∧
      scalar (eval signTwist (closure (RibbonDiagramB.crossingInv
        (FreeMonoidalCategory.of (ob 1, true)) (FreeMonoidalCategory.of (ob 1, true))))) = 3 := by
  decide

/-- In the example, the parallel strands of the row `(1, +) (1, -)` close up to two circles, of
value `(-1) ^ 2 = 1`. -/
theorem scalar_eval_closure_pair_signTwist :
    scalar (eval signTwist (closure (RibbonDiagramB.id
      ((FreeMonoidalCategory.of (ob 1, true)).tensor
        (FreeMonoidalCategory.of (ob 1, false)))))) = 1 := by
  decide

/-- For the twist `skewTwist`, which is not a ribbon structure, the evaluation is not invariant
under isotopy: it separates the two sides of the move that slides a full twist round a cup. -/
theorem eval_not_invariant_skewTwist :
    ¬ ∀ D D' : RibbonDiagramB (Pointed b45) FreeMonoidalCategory.unit
        ((FreeMonoidalCategory.of (ob 1, true)).tensor (FreeMonoidalCategory.of (ob 1, false))),
      IsotopicB D D' → eval skewTwist D = eval skewTwist D' :=
  fun h => absurd (congrArg scalar (h _ _ (IsotopicB.twist_cup (ob 1)))) (by decide)

end Numbers

/-! ### Isotopy -/

section Isotopy

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Isotopy is an equivalence relation on the diagrams between two rows. -/
theorem isotopic_equivalence (X Y : FreeMonoidalCategory (C × Bool)) :
    Equivalence (IsotopicB : RibbonDiagramB C X Y → RibbonDiagramB C X Y → Prop) :=
  ⟨IsotopicB.refl, IsotopicB.symm, IsotopicB.trans⟩

/-- Graphs on disjoint strands slide past each other. -/
theorem isotopic_interchange {X₁ Y₁ X₂ Y₂ : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB C X₁ Y₁) (g : RibbonDiagramB C X₂ Y₂) :
    IsotopicB ((f.tensor (RibbonDiagramB.id X₂)).comp ((RibbonDiagramB.id Y₁).tensor g))
      (((RibbonDiagramB.id X₁).tensor g).comp (f.tensor (RibbonDiagramB.id Y₂))) :=
  ((IsotopicB.tensor_comp f (RibbonDiagramB.id Y₁) (RibbonDiagramB.id X₂) g).symm.trans
    (IsotopicB.tensor (IsotopicB.comp_id f) (IsotopicB.id_comp g))).trans
    ((IsotopicB.tensor_comp (RibbonDiagramB.id X₁) f g (RibbonDiagramB.id Y₂)).symm.trans
      (IsotopicB.tensor (IsotopicB.id_comp f) (IsotopicB.comp_id g))).symm

/-- The closures of isotopic diagrams are isotopic. -/
theorem isotopic_closure {X : FreeMonoidalCategory (C × Bool)}
    {T T' : RibbonDiagramB C X X} (h : IsotopicB T T') :
    IsotopicB (closure T) (closure T') :=
  IsotopicB.comp (IsotopicB.refl _) (IsotopicB.comp
    (IsotopicB.tensor (IsotopicB.comp h (IsotopicB.refl _)) (IsotopicB.refl _)) (IsotopicB.refl _))

/-- The closure of `T` is the cup, then `T` on the first strand, then the cap of the other
side. -/
theorem isotopic_closure_capOp {V : C}
    (T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true))
      (FreeMonoidalCategory.of (V, true))) :
    IsotopicB (closure T)
      ((RibbonDiagramB.cup V).comp
        ((T.tensor (RibbonDiagramB.id (FreeMonoidalCategory.of (V, false)))).comp (capOp V))) :=
  IsotopicB.comp (IsotopicB.refl _) ((IsotopicB.comp
    ((IsotopicB.tensor (IsotopicB.refl _) (IsotopicB.id_comp _).symm).trans
      (IsotopicB.tensor_comp T _ _ _)) (IsotopicB.refl _)).trans (IsotopicB.assoc _ _ _))

/-- The third Reidemeister move (the Yang–Baxter equation): the two ways in which three rows of
strands change places by three crossings are isotopic. -/
theorem isotopic_braidLeft_braidRight (X Y Z : FreeMonoidalCategory (C × Bool)) :
    IsotopicB (braidLeft (C := C) X Y Z) (braidRight X Y Z) :=
  Row.isotopic (BraidedCategory.yang_baxter (C := Row C) X Y Z)

/-- The framed first Reidemeister move: the positive curl is isotopic to the full twist. -/
theorem isotopic_curl_twist (V : C) :
    IsotopicB (curl V) (RibbonDiagramB.twist (FreeMonoidalCategory.of (V, true))) :=
  Row.isotopic (Pivotal.rightPartialTrace_braiding (Row.pos V) (Row.neg V)
    (Row.twist.app (Row.pos V)))

/-- The zigzag of the other orientation on a strand `(V, +)`: the cup of the other side on the
right of the strand, followed by the cap of the other side on the left, is straightened. -/
theorem isotopic_cupOp_capOp (V : C) :
    IsotopicB
      (((RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))).tensor (cupOp V)).comp
        ((RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of (V, true))
            (FreeMonoidalCategory.of (V, false)) (FreeMonoidalCategory.of (V, true))).inv).comp
          ((capOp V).tensor (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))))))
      ((RibbonDiagramB.struct (ρ_ (FreeMonoidalCategory.of (V, true))).hom).comp
        (RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.of (V, true))).inv)) :=
  Row.isotopic (@ExactPairing.coevaluation_evaluation' (Row C) _ _ (Row.neg V) (Row.pos V)
    (Pivotal.twistedSwap (Row.pos V) (Row.neg V) (Row.twist.app (Row.pos V))))

/-- The zigzag of the other orientation on a strand `(V, -)`. -/
theorem isotopic_capOp_cupOp (V : C) :
    IsotopicB
      (((cupOp V).tensor (RibbonDiagramB.id (FreeMonoidalCategory.of (V, false)))).comp
        ((RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of (V, false))
            (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, false))).hom).comp
          ((RibbonDiagramB.id (FreeMonoidalCategory.of (V, false))).tensor (capOp V))))
      ((RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.of (V, false))).hom).comp
        (RibbonDiagramB.struct (ρ_ (FreeMonoidalCategory.of (V, false))).inv)) :=
  Row.isotopic (@ExactPairing.evaluation_coevaluation' (Row C) _ _ (Row.neg V) (Row.pos V)
    (Pivotal.twistedSwap (Row.pos V) (Row.neg V) (Row.twist.app (Row.pos V))))

/-- The full twist of the empty row is isotopic to the empty diagram. -/
theorem isotopic_twist_unit :
    IsotopicB (RibbonDiagramB.twist (C := C) FreeMonoidalCategory.unit)
      (RibbonDiagramB.id FreeMonoidalCategory.unit) :=
  Row.isotopic (ModifiedTrace.twist_app_tensorUnit (Row.isTwist (C := C)))

/-- The cup of the other side has a second form, as in a ribbon category: the generating cup,
the positive crossing of `(V, +)` over `(V, -)` and the full twist of `(V, +)`. -/
theorem isotopic_cupOp (V : C) :
    IsotopicB (cupOp V)
      ((RibbonDiagramB.cup V).comp
        ((RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
            (FreeMonoidalCategory.of (V, false))).comp
          ((RibbonDiagramB.id (FreeMonoidalCategory.of (V, false))).tensor
            (RibbonDiagramB.twist (FreeMonoidalCategory.of (V, true)))))) :=
  Row.isotopic (Pivotal.twistedSwap_coevaluation_eq (Row.pos V) (Row.neg V)
    (Row.twist.app (Row.pos V))
    (Pivotal.coevaluation_comp_monodromy_comp_sq (Row.pos V) (Row.neg V)
      (Row.twist.hom.app (Row.pos V)) (Row.twist.hom.app (Row.neg V))
      (Row.coevaluation_comp_monodromy_comp_twist V) (Row.coevaluation_comp_twist V).symm))

/-- The closure does not depend on the place where the closed strands are cut, up to isotopy:
for two rows `X` and `Y` the closures of `T` followed by `T'` and of `T'` followed by `T` are
isotopic, as the trace of a composite is that of the composite in the other order. -/
theorem isotopic_closure_comp_comm {X Y : FreeMonoidalCategory (C × Bool)}
    (T : RibbonDiagramB C X Y) (T' : RibbonDiagramB C Y X) :
    IsotopicB (closure (T.comp T')) (closure (T'.comp T)) :=
  let _ := Row.rightRigid (C := C)
  Row.isotopic ((Row.mk_closure (T.comp T')).trans
    ((TensorCat.ribbonTrace_comm (Row.twist (C := C)) (Row.mk T) (Row.mk T')).trans
      (Row.mk_closure (T'.comp T)).symm))

/-- The closure of two diagrams side by side, on the juxtaposition of their rows, is isotopic to
the two closures one above the other. -/
theorem isotopic_closure_tensor {X Y : FreeMonoidalCategory (C × Bool)}
    (T : RibbonDiagramB C X X) (T' : RibbonDiagramB C Y Y) :
    IsotopicB (closure (T.tensor T')) ((closure T).comp (closure T')) :=
  let _ := Row.rightRigid (C := C)
  Row.isotopic ((Row.mk_closure (T.tensor T')).trans
    ((TensorCat.ribbonTrace_tensorHom (Row.isTwist (C := C)) (Row.mk T) (Row.mk T')).trans
      (congrArg₂ (· ≫ ·) (Row.mk_closure T).symm (Row.mk_closure T').symm)))

/-- The closing arcs are nested, the last strand innermost: the closure of a diagram on a row
followed by `(W, +)` is isotopic to the closure of the diagram closed on the right along that
strand. -/
theorem isotopic_closure_closeRight {X : FreeMonoidalCategory (C × Bool)} (W : C)
    (T : RibbonDiagramB C (X.tensor (FreeMonoidalCategory.of (W, true)))
      (X.tensor (FreeMonoidalCategory.of (W, true)))) :
    IsotopicB (closure T) (closure (closeRight W T)) :=
  let _ := Row.rightRigid (C := C)
  Row.isotopic ((Row.mk_closure T).trans
    ((TensorCat.ribbonTrace_eq_ribbonTrace_rightPartialTrace (Row.isTwist (C := C))
      (V := (X : Row C)) (X := Row.pos W) (Row.mk T)).trans
        (Row.mk_closure (closeRight W T)).symm))

/-- A coupon does not see the bracketing of its legs: the coupon with three groups of legs
below bracketed to the left, after the rebracketing, is isotopic to the coupon with the legs
bracketed to the right, coloured by the same morphism after the associator of `C`. -/
theorem isotopic_coupon_rebracket (X₁ X₂ X₃ Y : FreeMonoidalCategory (C × Bool))
    (f : (obj X₁ ⊗ obj X₂) ⊗ obj X₃ ⟶ obj Y) :
    IsotopicB
      ((RibbonDiagramB.struct (α_ X₁ X₂ X₃).inv).comp
        (RibbonDiagramB.coupon ((X₁.tensor X₂).tensor X₃) Y f))
      (RibbonDiagramB.coupon (X₁.tensor (X₂.tensor X₃)) Y
        ((α_ (obj X₁) (obj X₂) (obj X₃)).inv ≫ f)) := by
  have h := IsotopicB.coupon_struct (C := C) (α_ X₁ X₂ X₃).inv
    (X := (X₁.tensor X₂).tensor X₃) (Y := Y) f (𝟙 Y)
  have e : (FreeMonoidalCategory.project signedObj).map (α_ X₁ X₂ X₃).inv ≫ f ≫
      (FreeMonoidalCategory.project signedObj).map (𝟙 Y) =
      (α_ (obj X₁) (obj X₂) (obj X₃)).inv ≫ f := by
    have h1 : f ≫ (FreeMonoidalCategory.project signedObj).map (𝟙 Y) = f :=
      (congrArg (f ≫ ·) (CategoryTheory.Functor.map_id _ Y)).trans (Category.comp_id f)
    exact congrArg ((α_ (obj X₁) (obj X₂) (obj X₃)).inv ≫ ·) h1
  have hc := congrArg (RibbonDiagramB.coupon (X₁.tensor (X₂.tensor X₃)) Y) e
  exact (IsotopicB.comp (IsotopicB.refl _)
    ((IsotopicB.comp_id _).symm.trans
      (IsotopicB.comp (IsotopicB.refl _) (IsotopicB.struct_id Y).symm))).trans (hc ▸ h)

/-- A coupon does not see an empty group of legs: the coupon coloured by `f` with the empty row
on its right is isotopic to the coupon on the two rows with the empty row added, coloured by
`f` tensored with the identity of the unit object. -/
theorem isotopic_coupon_tensor_unit (X Y : FreeMonoidalCategory (C × Bool))
    (f : obj X ⟶ obj Y) :
    IsotopicB
      ((RibbonDiagramB.coupon X Y f).tensor (RibbonDiagramB.id FreeMonoidalCategory.unit))
      (RibbonDiagramB.coupon (X.tensor FreeMonoidalCategory.unit)
        (Y.tensor FreeMonoidalCategory.unit) (f ⊗ₘ 𝟙 (𝟙_ C))) := by
  have h := IsotopicB.coupon_struct (C := C) (ρ_ X).hom f (ρ_ Y).inv
  have e : (FreeMonoidalCategory.project signedObj).map (ρ_ X).hom ≫ f ≫
      (FreeMonoidalCategory.project signedObj).map (ρ_ Y).inv = f ⊗ₘ 𝟙 (𝟙_ C) := by
    have h2 : (ρ_ (obj X)).hom ≫ f ≫ (ρ_ (obj Y)).inv = f ⊗ₘ 𝟙 (𝟙_ C) := by
      rw [tensorHom_id, ← rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
    exact h2
  have hc := congrArg (RibbonDiagramB.coupon (X.tensor FreeMonoidalCategory.unit)
    (Y.tensor FreeMonoidalCategory.unit)) e
  have hs : IsotopicB (RibbonDiagramB.id (Y.tensor FreeMonoidalCategory.unit) : RibbonDiagramB C _ _)
      ((RibbonDiagramB.struct (ρ_ Y).hom).comp (RibbonDiagramB.struct (ρ_ Y).inv)) :=
    (IsotopicB.struct_id _).symm.trans
      ((congrArg (fun s => IsotopicB (RibbonDiagramB.struct (𝟙 (Y.tensor FreeMonoidalCategory.unit)))
          (RibbonDiagramB.struct s : RibbonDiagramB C _ _)) (Iso.hom_inv_id (ρ_ Y)).symm ▸
        IsotopicB.refl _).trans (IsotopicB.struct_comp (ρ_ Y).hom (ρ_ Y).inv))
  have h1 : IsotopicB
      ((RibbonDiagramB.coupon X Y f).tensor (RibbonDiagramB.id FreeMonoidalCategory.unit))
      ((RibbonDiagramB.struct (ρ_ X).hom).comp ((RibbonDiagramB.coupon X Y f).comp
          (RibbonDiagramB.struct (ρ_ Y).inv))) :=
    (IsotopicB.comp_id _).symm.trans
      ((IsotopicB.comp (IsotopicB.refl _) hs).trans
        ((IsotopicB.assoc _ _ _).symm.trans
          ((IsotopicB.comp (IsotopicB.rho_naturality (RibbonDiagramB.coupon X Y f))
            (IsotopicB.refl _)).trans (IsotopicB.assoc _ _ _))))
  exact h1.trans (hc ▸ h)

/-- A strand slides across a cap (the Turaev move (T5)): the row `Z` standing between the two
ends of the cap leaves it on the right by a positive crossing with the end `(V, -)`, or on the
left by the opposite crossing with the end `(V, +)`, and the two diagrams are isotopic. -/
theorem isotopic_slide_cap (V : C) (Z : FreeMonoidalCategory (C × Bool)) :
    IsotopicB
      (((RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, false)) Z).tensor
          (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true)))).comp
        ((RibbonDiagramB.struct (α_ Z (FreeMonoidalCategory.of (V, false))
            (FreeMonoidalCategory.of (V, true))).hom).comp
          (((RibbonDiagramB.id Z).tensor (RibbonDiagramB.cap V)).comp
            ((RibbonDiagramB.struct (ρ_ Z).hom).comp (RibbonDiagramB.struct (λ_ Z).inv)))))
      ((RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of (V, false)) Z
          (FreeMonoidalCategory.of (V, true))).hom).comp
        (((RibbonDiagramB.id (FreeMonoidalCategory.of (V, false))).tensor
            (RibbonDiagramB.crossingInv (FreeMonoidalCategory.of (V, true)) Z)).comp
          ((RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of (V, false))
              (FreeMonoidalCategory.of (V, true)) Z).inv).comp
            ((RibbonDiagramB.cap V).tensor (RibbonDiagramB.id Z))))) :=
  Row.isotopic (braiding_whiskerRight_comp_pairing (D := Row C)
    (X := Row.neg V) (Y := Row.pos V) (Row.mk (RibbonDiagramB.cap V)) Z)

/-- The Turaev move (T5'): a strand slides across a cap with the crossings of the other sign. -/
theorem isotopic_slide_cap' (V : C) (Z : FreeMonoidalCategory (C × Bool)) :
    IsotopicB
      (((RibbonDiagramB.crossingInv Z (FreeMonoidalCategory.of (V, false))).tensor
          (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true)))).comp
        ((RibbonDiagramB.struct (α_ Z (FreeMonoidalCategory.of (V, false))
            (FreeMonoidalCategory.of (V, true))).hom).comp
          (((RibbonDiagramB.id Z).tensor (RibbonDiagramB.cap V)).comp
            ((RibbonDiagramB.struct (ρ_ Z).hom).comp (RibbonDiagramB.struct (λ_ Z).inv)))))
      ((RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of (V, false)) Z
          (FreeMonoidalCategory.of (V, true))).hom).comp
        (((RibbonDiagramB.id (FreeMonoidalCategory.of (V, false))).tensor
            (RibbonDiagramB.crossing Z (FreeMonoidalCategory.of (V, true)))).comp
          ((RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of (V, false))
              (FreeMonoidalCategory.of (V, true)) Z).inv).comp
            ((RibbonDiagramB.cap V).tensor (RibbonDiagramB.id Z))))) :=
  Row.isotopic (braiding_inv_whiskerRight_comp_pairing (D := Row C)
    (X := Row.neg V) (Y := Row.pos V) (Row.mk (RibbonDiagramB.cap V)) Z)

/-- The number of coupons of a diagram. -/
def numCoupons : {X Y : FreeMonoidalCategory (C × Bool)} → RibbonDiagramB C X Y → ℕ
  | _, _, RibbonDiagramB.comp f g => numCoupons f + numCoupons g
  | _, _, RibbonDiagramB.tensor f g => numCoupons f + numCoupons g
  | _, _, RibbonDiagramB.coupon _ _ _ => 1
  | _, _, _ => 0

/-- Isotopic diagrams have the same number of coupons. -/
theorem numCoupons_eq_of_isotopic {X Y : FreeMonoidalCategory (C × Bool)}
    {f g : RibbonDiagramB C X Y} (h : IsotopicB f g) : numCoupons f = numCoupons g := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => simp only [numCoupons, ih₁, ih₂]
  | tensor _ _ ih₁ ih₂ => simp only [numCoupons, ih₁, ih₂]
  | _ => simp only [numCoupons] <;> omega

/-- Isotopy does not merge coupons: two coupons one above the other are not isotopic to the
single coupon coloured by the composite of their colours, although the Reshetikhin–Turaev functor
sends both diagrams to this composite.  So isotopy is finer than the equality of values. -/
theorem not_isotopic_coupon_comp (X Y Z : FreeMonoidalCategory (C × Bool))
    (f : obj X ⟶ obj Y) (g : obj Y ⟶ obj Z) :
    ¬ IsotopicB ((RibbonDiagramB.coupon X Y f).comp (RibbonDiagramB.coupon Y Z g))
      (RibbonDiagramB.coupon X Z (f ≫ g)) :=
  fun h => absurd (numCoupons_eq_of_isotopic h) (by simp [numCoupons])

/-- A coupon coloured by the identity is not isotopic to parallel strands. -/
theorem not_isotopic_coupon_id (X : FreeMonoidalCategory (C × Bool)) :
    ¬ IsotopicB (RibbonDiagramB.coupon X X (𝟙 (obj X))) (RibbonDiagramB.id X) :=
  fun h => absurd (numCoupons_eq_of_isotopic h) (by simp [numCoupons])

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Rows that differ by a rebracketing have the same signed colours, in the same order. -/
theorem signedColours_eq_of_hom {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    signedColours X = signedColours Y := by
  induction s using Quotient.inductionOn with
  | _ s =>
    induction s with
    | id => rfl
    | α_hom => simp only [signedColours, List.append_assoc]
    | α_inv => simp only [signedColours, List.append_assoc]
    | l_hom => simp only [signedColours, List.nil_append]
    | l_inv => simp only [signedColours, List.nil_append]
    | ρ_hom => simp only [signedColours, List.append_nil]
    | ρ_inv => simp only [signedColours, List.append_nil]
    | comp _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | whiskerLeft _ _ ih => simp only [signedColours, ih]
    | whiskerRight _ _ ih => simp only [signedColours, ih]
    | tensor _ _ ih₁ ih₂ => simp only [signedColours, ih₁, ih₂]

/-- The coupons of a diagram, each recorded by the signed colours of its legs: the list of those
on its source side and the list of those on its target side, from left to right. -/
def legs : {X Y : FreeMonoidalCategory (C × Bool)} → RibbonDiagramB C X Y →
    Multiset (List (C × Bool) × List (C × Bool))
  | _, _, RibbonDiagramB.comp f g => legs f + legs g
  | _, _, RibbonDiagramB.tensor f g => legs f + legs g
  | _, _, RibbonDiagramB.coupon X Y _ => {(signedColours X, signedColours Y)}
  | _, _, _ => 0

/-- Isotopic diagrams have the same coupons with the same legs: an isotopy moves a coupon, but
does not change the number, the order, the colours or the directions of its legs. -/
theorem legs_eq_of_isotopic {X Y : FreeMonoidalCategory (C × Bool)}
    {f g : RibbonDiagramB C X Y} (h : IsotopicB f g) : legs f = legs g := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => simp only [legs, ih₁, ih₂]
  | tensor _ _ ih₁ ih₂ => simp only [legs, ih₁, ih₂]
  | coupon_struct s f s' =>
    simp only [legs, zero_add, add_zero, signedColours_eq_of_hom s, signedColours_eq_of_hom s']
  | _ => simp only [legs] <;> abel

/-- A coupon does not swallow a strand that runs beside it: the coupon coloured by `f` with the
strand `(V, +)` on its right is not isotopic to the single coupon coloured by `f ⊗ 𝟙`, although
the Reshetikhin–Turaev functor sends both diagrams to this morphism. -/
theorem not_isotopic_coupon_tensor_id (X Y : FreeMonoidalCategory (C × Bool)) (V : C)
    (f : obj X ⟶ obj Y) :
    ¬ IsotopicB
      ((RibbonDiagramB.coupon X Y f).tensor (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))))
      (RibbonDiagramB.coupon (X.tensor (FreeMonoidalCategory.of (V, true)))
        (Y.tensor (FreeMonoidalCategory.of (V, true))) (f ⊗ₘ 𝟙 V)) :=
  fun h => absurd (legs_eq_of_isotopic h) (by simp [legs, signedColours])

/-- A coupon does not swallow a crossing of its legs: for two colours `V` and `W`, the crossing of
the strands `(V, +)` and `(W, +)` followed by a coupon with the legs `(W, +), (V, +)` is not
isotopic to a coupon with the legs `(V, +), (W, +)`, whatever the colours of the two coupons. -/
theorem not_isotopic_crossing_comp_coupon {V W : C} (h : V ≠ W)
    (Z : FreeMonoidalCategory (C × Bool)) (f : W ⊗ V ⟶ obj Z) (g : V ⊗ W ⟶ obj Z) :
    ¬ IsotopicB
      ((RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
          (FreeMonoidalCategory.of (W, true))).comp
        (RibbonDiagramB.coupon ((FreeMonoidalCategory.of (W, true)).tensor
          (FreeMonoidalCategory.of (V, true))) Z f))
      (RibbonDiagramB.coupon ((FreeMonoidalCategory.of (V, true)).tensor
        (FreeMonoidalCategory.of (W, true))) Z g) :=
  fun hi => absurd (legs_eq_of_isotopic hi) (by simp [legs, signedColours, h.symm])

/-- The set of the colours of the entries of a row. -/
def rowColours : FreeMonoidalCategory (C × Bool) → Set C
  | FreeMonoidalCategory.of (V, _) => {V}
  | FreeMonoidalCategory.unit => ∅
  | FreeMonoidalCategory.tensor X Y => rowColours X ∪ rowColours Y

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The colours of a juxtaposition of two rows are the colours of the two rows. -/
theorem rowColours_tensorObj (X Y : FreeMonoidalCategory (C × Bool)) :
    rowColours (X ⊗ Y) = rowColours X ∪ rowColours Y := rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Rows that differ by a rebracketing have the same colours. -/
theorem rowColours_eq_of_hom {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    rowColours X = rowColours Y := by
  induction s using Quotient.inductionOn with
  | _ s =>
    induction s with
    | id => rfl
    | α_hom => simp only [rowColours, Set.union_assoc]
    | α_inv => simp only [rowColours, Set.union_assoc]
    | l_hom => simp only [rowColours, Set.empty_union]
    | l_inv => simp only [rowColours, Set.empty_union]
    | ρ_hom => simp only [rowColours, Set.union_empty]
    | ρ_inv => simp only [rowColours, Set.union_empty]
    | comp _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | whiskerLeft _ _ ih => simp only [rowColours, ih]
    | whiskerRight _ _ ih => simp only [rowColours, ih]
    | tensor _ _ ih₁ ih₂ => simp only [rowColours, ih₁, ih₂]

/-- The set of the colours of the edges of a diagram: the colours of the strands of its
elementary graphs and of the legs of its coupons. -/
def colours : {X Y : FreeMonoidalCategory (C × Bool)} → RibbonDiagramB C X Y → Set C
  | X, _, RibbonDiagramB.id _ => rowColours X
  | _, _, RibbonDiagramB.comp f g => colours f ∪ colours g
  | _, _, RibbonDiagramB.tensor f g => colours f ∪ colours g
  | X, _, RibbonDiagramB.struct _ => rowColours X
  | _, _, RibbonDiagramB.crossing X Y => rowColours X ∪ rowColours Y
  | _, _, RibbonDiagramB.crossingInv X Y => rowColours X ∪ rowColours Y
  | X, _, RibbonDiagramB.twist _ => rowColours X
  | X, _, RibbonDiagramB.twistInv _ => rowColours X
  | _, _, RibbonDiagramB.cup V => {V}
  | _, _, RibbonDiagramB.cap V => {V}
  | X, Y, RibbonDiagramB.coupon _ _ _ => rowColours X ∪ rowColours Y

/-- The colours of the two rows of a diagram are colours of the diagram. -/
theorem rowColours_subset_colours {X Y : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB C X Y) : rowColours X ⊆ colours f ∧ rowColours Y ⊆ colours f := by
  induction f with
  | id X => exact ⟨subset_rfl, subset_rfl⟩
  | comp f g ihf ihg =>
    exact ⟨ihf.1.trans Set.subset_union_left, ihg.2.trans Set.subset_union_right⟩
  | tensor f g ihf ihg =>
    exact ⟨Set.union_subset_union ihf.1 ihg.1, Set.union_subset_union ihf.2 ihg.2⟩
  | struct s => exact ⟨subset_rfl, (rowColours_eq_of_hom s).ge⟩
  | crossing X Y => exact ⟨subset_rfl, (Set.union_comm _ _).le⟩
  | crossingInv X Y => exact ⟨(Set.union_comm _ _).le, subset_rfl⟩
  | twist X => exact ⟨subset_rfl, subset_rfl⟩
  | twistInv X => exact ⟨subset_rfl, subset_rfl⟩
  | cup V => exact ⟨Set.empty_subset _, by simp [rowColours, colours]⟩
  | cap V => exact ⟨by simp [rowColours, colours], Set.empty_subset _⟩
  | coupon X Y f => exact ⟨Set.subset_union_left, Set.subset_union_right⟩

/-- Isotopic diagrams have the same colours: an isotopy does not change the colour of an
edge. -/
theorem colours_eq_of_isotopic {X Y : FreeMonoidalCategory (C × Bool)}
    {f g : RibbonDiagramB C X Y} (h : IsotopicB f g) : colours f = colours g := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => simp only [colours, ih₁, ih₂]
  | tensor _ _ ih₁ ih₂ => simp only [colours, ih₁, ih₂]
  | id_comp f => exact Set.union_eq_self_of_subset_left (rowColours_subset_colours f).1
  | comp_id f => exact Set.union_eq_self_of_subset_right (rowColours_subset_colours f).2
  | assoc f g h => exact Set.union_assoc _ _ _
  | tensor_id X Y => rfl
  | tensor_comp f₁ g₁ f₂ g₂ => exact Set.union_union_union_comm _ _ _ _
  | struct_id X => rfl
  | struct_comp s s' => simp only [colours, ← rowColours_eq_of_hom s, Set.union_self]
  | struct_tensor s s' => rfl
  | alpha_naturality f g h =>
    have hf := rowColours_subset_colours f
    have hg := rowColours_subset_colours g
    have hh := rowColours_subset_colours h
    simp only [colours, rowColours]
    grind
  | lambda_naturality f =>
    have hf := rowColours_subset_colours f
    simp only [colours, rowColours, Set.empty_union]
    grind
  | rho_naturality f =>
    have hf := rowColours_subset_colours f
    simp only [colours, rowColours, Set.union_empty]
    grind
  | coupon_struct s f s' =>
    simp only [colours, rowColours_eq_of_hom s, ← rowColours_eq_of_hom s']
    grind
  | crossing_crossingInv X Y => simp only [colours, rowColours, Set.union_self]
  | crossingInv_crossing X Y => simp only [colours, rowColours, Set.union_self, Set.union_comm]
  | crossing_naturality f g =>
    have hf := rowColours_subset_colours f
    have hg := rowColours_subset_colours g
    simp only [colours]
    grind
  | hexagon_forward X Y Z =>
    simp only [colours, rowColours, rowColours_tensorObj]
    grind
  | hexagon_reverse X Y Z =>
    simp only [colours, rowColours, rowColours_tensorObj]
    grind
  | twist_twistInv X => simp only [colours, Set.union_self]
  | twistInv_twist X => simp only [colours, Set.union_self]
  | twist_naturality f =>
    have hf := rowColours_subset_colours f
    simp only [colours]
    grind
  | twist_tensor X Y =>
    simp only [colours, rowColours]
    grind
  | cup_cap V => simp only [colours, rowColours, Set.empty_union, Set.union_self]
  | cap_cup V => simp only [colours, rowColours, Set.union_empty, Set.union_self]
  | twist_cup V => simp only [colours, rowColours, Set.union_self]

/-- A closed graph has an edge coloured `V` exactly when it is the closure of a graph with one end
`(V, +)` on each line, namely of the graph cut open at a point of such an edge. -/
theorem mem_colours_iff_exists_closure (V : C)
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    V ∈ colours L ↔ ∃ T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true))
      (FreeMonoidalCategory.of (V, true)), IsotopicB (closure T) L := by
  have hrow : ∀ X : FreeMonoidalCategory (C × Bool), V ∈ rowColours X → Adm (· = V) X := by
    intro X
    induction X with
    | of p => exact fun h => h.symm
    | unit => exact fun h => h
    | tensor X Y ihX ihY => exact Or.imp ihX ihY
  have hadm : ∀ {X Y : FreeMonoidalCategory (C × Bool)} (f : RibbonDiagramB C X Y),
      V ∈ colours f → HasAdm (· = V) f := by
    intro X Y f
    induction f with
    | comp f g ihf ihg => exact Or.imp ihf ihg
    | tensor f g ihf ihg => exact Or.imp ihf ihg
    | crossing X Y => exact fun h => Or.inl (hrow (X.tensor Y) h)
    | crossingInv X Y => exact fun h => Or.inr (hrow (X.tensor Y) h)
    | cup W => exact fun h => Or.inr (Or.inl h.symm)
    | cap W => exact fun h => Or.inl (Or.inl h.symm)
    | coupon X Y f => exact Or.imp (hrow X) (hrow Y)
    | _ => exact fun h => Or.inl (hrow _ h)
  constructor
  · intro h
    obtain ⟨W, rfl, T, hT⟩ := exists_closure_isotopic_of_hasAdm L (hadm L h)
    exact ⟨T, hT⟩
  · rintro ⟨T, hT⟩
    rw [← colours_eq_of_isotopic hT]
    exact Or.inr (Or.inl (Or.inl (Or.inl ((rowColours_subset_colours T).1 rfl))))

/-- Unknots of different colours are not isotopic, whatever their values: the colour of a
component is kept by isotopy. -/
theorem not_isotopic_unknot_of_ne {V W : C} (h : V ≠ W) : ¬ IsotopicB (unknot V) (unknot W) :=
  fun hi => h (by
    have h1 := colours_eq_of_isotopic hi
    have h2 : V ∈ colours (unknot V) := by
      simp [unknot, RibbonDiagramB.closure, nestedCup, colours, rowColours]
    rw [h1] at h2
    simpa [unknot, RibbonDiagramB.closure, nestedCup, nestedCap, dualRow, colours, rowColours]
      using h2)

/-- The two crossings are not isotopic: in the example their values are `2` and `3`. -/
theorem not_isotopic_crossing_crossingInv :
    ¬ IsotopicB (RibbonDiagramB.crossing (FreeMonoidalCategory.of (ob 1, true))
        (FreeMonoidalCategory.of (ob 1, true)))
      (RibbonDiagramB.crossingInv (FreeMonoidalCategory.of (ob 1, true))
        (FreeMonoidalCategory.of (ob 1, true))) :=
  fun h => absurd (congrArg scalar (eval_eq_of_isotopic isRibbon_signTwist h)) (by decide)

/-- A full twist is not isotopic to the straight strand: the framing matters. -/
theorem not_isotopic_twist_id :
    ¬ IsotopicB (RibbonDiagramB.twist (FreeMonoidalCategory.of (ob 1, true)))
      (RibbonDiagramB.id (FreeMonoidalCategory.of (ob 1, true))) :=
  fun h => absurd (congrArg scalar (eval_eq_of_isotopic isRibbon_signTwist h)) (by decide)

/-- A positive curl is not isotopic to the straight strand. -/
theorem not_isotopic_curl_id :
    ¬ IsotopicB (curl (ob 1)) (RibbonDiagramB.id (FreeMonoidalCategory.of (ob 1, true))) :=
  fun h => absurd (congrArg scalar (eval_eq_of_isotopic isRibbon_signTwist h)) (by decide)

/-- The full twist of two parallel strands is not isotopic to the two full twists side by side:
the two strands also wind round each other. -/
theorem not_isotopic_twist_tensor :
    ¬ IsotopicB
      (RibbonDiagramB.twist ((FreeMonoidalCategory.of (ob 1, true)).tensor
        (FreeMonoidalCategory.of (ob 1, true))))
      ((RibbonDiagramB.twist (FreeMonoidalCategory.of (ob 1, true))).tensor
        (RibbonDiagramB.twist (FreeMonoidalCategory.of (ob 1, true)))) :=
  fun h => absurd (congrArg scalar (eval_eq_of_isotopic isRibbon_signTwist h)) (by decide)

/-- The unknot coloured by the object of degree `1` is not isotopic to the empty diagram. -/
theorem not_isotopic_unknot_empty :
    ¬ IsotopicB (unknot (ob 1)) (RibbonDiagramB.id FreeMonoidalCategory.unit) :=
  fun h => absurd (congrArg scalar (eval_eq_of_isotopic isRibbon_signTwist h)) (by decide)

/-- The closure of a crossing of two strands is not isotopic to the closure of the two strands
parallel: one is a kinked circle, the other two circles. -/
theorem not_isotopic_closure_crossing :
    ¬ IsotopicB
      (closure (RibbonDiagramB.crossing (FreeMonoidalCategory.of (ob 1, true))
        (FreeMonoidalCategory.of (ob 1, true))))
      (closure (RibbonDiagramB.id ((FreeMonoidalCategory.of (ob 1, true)).tensor
        (FreeMonoidalCategory.of (ob 1, true))))) :=
  fun h => absurd (congrArg scalar (eval_eq_of_isotopic isRibbon_signTwist h)) (by decide)

/-- The Hopf link is not isotopic to two unlinked unknots of the same colours. -/
theorem not_isotopic_hopf_unlink :
    ¬ IsotopicB (hopf (ob 1) (ob 1)) ((unknot (ob 1)).comp (unknot (ob 1))) :=
  fun h => absurd (congrArg scalar (eval_eq_of_isotopic isRibbon_signTwist h)) (by decide)

end Isotopy

end RibbonDiagramB
