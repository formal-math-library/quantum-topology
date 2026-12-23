/-
The dot on a downward strand.
-/
import Canon.KacMoody.TwoCategory

/-!
# The dot on a downward strand

In the 2-categories of Rouquier and of Khovanov and Lauda the dots are endomorphisms of the upward
strands `E_i`.  The downward strands `F_i` are their right duals, so they have dots as well.

* `Published3.KacMoody.downwardDot i lam`: the dot on the strand `F_i` with the region `lam` on its
  left.
-/

universe u v w w'

open CategoryTheory Bicategory PresentedBicategory

namespace Published3.KacMoody

open _root_.KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}

/-- The **dot on a downward strand** `F_i` with the region `lam` on its left: the right mate of the
dot on the upward strand `E_i`.  A cup beside the strand makes `F_i` into `F_i E_i F_i`, the dot is
put on the strand `E_i`, and a cap joins this strand to the given one.

See more: cautis-lauda-implicit-structure p.20
Convention: in any 2-category with the generators of Rouquier's, among them the 2-category of Khovanov and Lauda; a strand runs from the region on its right to the region on its left. -/
noncomputable def downwardDot (i : I) (lam : X) :
    (Presented.F i lam : (mk (lam + α i) : PresentedBicategory k (act α) (Gen.reg regEx)
      (Gen.dom domEx) (Gen.cod codEx) R) ⟶ mk lam) ⟶ Presented.F i lam :=
  (ρ_ _).inv ≫ Presented.F i lam ◁ Presented.unit i lam ≫
    Presented.F i lam ◁ Presented.dot i lam ▷ Presented.F i lam ≫ (α_ _ _ _).inv ≫
      Presented.counit i lam ▷ Presented.F i lam ≫ (λ_ _).hom

end Published3.KacMoody
