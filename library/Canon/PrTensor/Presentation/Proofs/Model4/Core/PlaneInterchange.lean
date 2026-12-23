import Canon.PrTensor.Presentation.Proofs.Model4.Core.Plane

/-!
# The interchange of the two compositions of a plane

Forms of the laws of the interchange, of the associator and of the unitors along `Q` that rewriting
uses: naturality in a single variable and on pairs of morphisms.

## Main results

* `BraidedDualizability.BrTensModel.Plane.interchange_naturality`: naturality in four variables.
* `BraidedDualizability.BrTensModel.Plane.vassoc_naturality`: naturality in three variables.
-/

noncomputable section

open CategoryTheory Limits

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

namespace Plane

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] (A : Plane k P Q)

/-- The interchange: composing along `P` two composites along `Q` is composing along `Q` the two
composites along `P`. -/
abbrev interchange {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : A.Cell i j h p q g) (Y : A.Cell i j h q r g') (X' : A.Cell j l h' p q g)
    (Y' : A.Cell j l h' q r g') :
    (A.row p r (g.trans g')).mul h h' (A.vmul g g' h X Y) (A.vmul g g' h' X' Y') ≅
      A.vmul g g' (h.trans h') ((A.row p q g).mul h h' X X') ((A.row q r g').mul h h' Y Y') :=
  (A.vprod g g').interchange h h' X Y X' Y'

/-- The interchange is natural in all four variables. -/
@[reassoc]
theorem interchange_naturality {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j l : P} (h : i ≤ j)
    (h' : j ≤ l) {X₁ X₂ : A.Cell i j h p q g} (f : X₁ ⟶ X₂) {Y₁ Y₂ : A.Cell i j h q r g'}
    (f₁ : Y₁ ⟶ Y₂) {X₁' X₂' : A.Cell j l h' p q g} (f' : X₁' ⟶ X₂')
    {Y₁' Y₂' : A.Cell j l h' q r g'} (f₁' : Y₁' ⟶ Y₂') :
    (A.row p r (g.trans g')).mulHom h h' ((A.vprod g g').map h f f₁)
          ((A.vprod g g').map h' f' f₁') ≫
        (A.interchange g g' h h' X₂ Y₂ X₂' Y₂').hom =
      (A.interchange g g' h h' X₁ Y₁ X₁' Y₁').hom ≫
        (A.vprod g g').map (h.trans h') ((A.row p q g).mulHom h h' f f')
          ((A.row q r g').mulHom h h' f₁ f₁') :=
  (A.vprod g g').interchange_naturality h h' f f₁ f' f₁'

/-- The inverse of the interchange is natural. -/
@[reassoc]
theorem interchange_inv_naturality {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j l : P} (h : i ≤ j)
    (h' : j ≤ l) {X₁ X₂ : A.Cell i j h p q g} (f : X₁ ⟶ X₂) {Y₁ Y₂ : A.Cell i j h q r g'}
    (f₁ : Y₁ ⟶ Y₂) {X₁' X₂' : A.Cell j l h' p q g} (f' : X₁' ⟶ X₂')
    {Y₁' Y₂' : A.Cell j l h' q r g'} (f₁' : Y₁' ⟶ Y₂') :
    (A.vprod g g').map (h.trans h') ((A.row p q g).mulHom h h' f f')
          ((A.row q r g').mulHom h h' f₁ f₁') ≫
        (A.interchange g g' h h' X₂ Y₂ X₂' Y₂').inv =
      (A.interchange g g' h h' X₁ Y₁ X₁' Y₁').inv ≫
        (A.row p r (g.trans g')).mulHom h h' ((A.vprod g g').map h f f₁)
          ((A.vprod g g').map h' f' f₁') := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (A.interchange_naturality g g' h h' f f₁ f' f₁').symm

/-- The associator along `Q` is natural in all three variables. -/
@[reassoc]
theorem vassoc_naturality {p q r s : Q} (g : p ≤ q) (g' : q ≤ r) (g'' : r ≤ s) {i j : P}
    (h : i ≤ j) {X X' : A.Cell i j h p q g} (f : X ⟶ X') {Y Y' : A.Cell i j h q r g'}
    (f' : Y ⟶ Y') {Z Z' : A.Cell i j h r s g''} (f'' : Z ⟶ Z') :
    (A.vprod (g.trans g') g'').map h ((A.vprod g g').map h f f') f'' ≫
        (A.vassoc g g' g'' h X' Y' Z').hom =
      (A.vassoc g g' g'' h X Y Z).hom ≫
        (A.vprod g (g'.trans g'')).map h f ((A.vprod g' g'').map h f' f'') :=
  (A.col i j h).assoc_naturality g g' g'' f f' f''

/-- The left unitor along `Q` is natural, with composition as a product of collages. -/
@[reassoc]
theorem vleftUnitor_naturality {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)
    {X X' : A.Cell i j h p q g} (f : X ⟶ X') :
    (A.vprod le_rfl g).map h (𝟙 ((A.vpoint p).cell i j h)) f ≫
        (A.vleftUnitor g h).hom.app X' =
      (A.vleftUnitor g h).hom.app X ≫ f := by
  refine Eq.trans ?_ ((A.vleftUnitor g h).hom.naturality f)
  simp [bimap]

/-- The right unitor along `Q` is natural, with composition as a product of collages. -/
@[reassoc]
theorem vrightUnitor_naturality {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)
    {X X' : A.Cell i j h p q g} (f : X ⟶ X') :
    (A.vprod g le_rfl).map h f (𝟙 ((A.vpoint q).cell i j h)) ≫
        (A.vrightUnitor g h).hom.app X' =
      (A.vrightUnitor g h).hom.app X ≫ f := by
  refine Eq.trans ?_ ((A.vrightUnitor g h).hom.naturality f)
  simp [bimap]

end Plane

end BraidedDualizability.BrTensModel

end
