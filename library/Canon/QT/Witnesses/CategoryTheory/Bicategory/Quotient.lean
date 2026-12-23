import Canon.CategoryTheory.Bicategory.Quotient
import Canon.CategoryTheory.Bicategory.Quotient.Sanity
import Mathlib.CategoryTheory.Category.Preorder

namespace QT.Witnesses.CategoryTheory.Bicategory.Quotient

open _root_.CategoryTheory _root_.CategoryTheory.Bicategory
open _root_.CategoryTheory.Bicategory.QuotientSanity (homotopyCategory_homMk_eq_of_iso)

/-- A twin flag: an integer charge `n` and a flag `b`. A morphism `(n, b) ⟶ (n', b')` exists
iff `n = n'`, so `(n, false)` and `(n, true)` are isomorphic but distinct.
Catalogue: qt-def-homotopy-category-of-a-bicategory. -/
@[ext]
structure Twin where
  /-- The integer charge. -/
  n : ℤ
  /-- The flag. -/
  b : Bool

/-- Twin flags are preordered by equality of charges (an equivalence relation: every morphism of
the associated thin category is invertible). -/
instance : Preorder Twin where
  le x y := x.n = y.n
  le_refl _ := rfl
  le_trans _ _ _ h h' := h.trans h'

/-- The tensor product of twin flags: charges add, flags are `or`-ed. -/
def Twin.tensor (x y : Twin) : Twin :=
  ⟨x.n + y.n, x.b || y.b⟩

/-- The tensor product of twin flags is monotone in both arguments. -/
theorem Twin.tensor_le {x x' y y' : Twin} (h : x ≤ x') (h' : y ≤ y') :
    x.tensor y ≤ x'.tensor y' :=
  show x.n + y.n = x'.n + y'.n from congrArg₂ (· + ·) h h'

/-- The monoidal structure on twin flags: tensor product `Twin.tensor`, unit `(0, false)`, and
the structure isomorphisms `eqToIso` (every hom-set is a subsingleton). -/
instance : MonoidalCategory Twin where
  tensorObj := Twin.tensor
  whiskerLeft _ _ _ f := homOfLE (Twin.tensor_le le_rfl (leOfHom f))
  whiskerRight f _ := homOfLE (Twin.tensor_le (leOfHom f) le_rfl)
  tensorHom f g := homOfLE (Twin.tensor_le (leOfHom f) (leOfHom g))
  tensorUnit := ⟨0, false⟩
  associator _ _ _ := eqToIso (by ext <;> simp only [Twin.tensor, add_assoc, Bool.or_assoc])
  leftUnitor _ := eqToIso (by ext <;> simp only [Twin.tensor, zero_add, Bool.false_or])
  rightUnitor _ := eqToIso (by ext <;> simp only [Twin.tensor, add_zero, Bool.or_false])
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- The one-object bicategory whose 1-cells are twin flags: every 1-cell `(n, b)` is joined to
`(n, b')` by an invertible 2-cell, and to no 1-cell of another charge.
Catalogue: qt-def-homotopy-category-of-a-bicategory. -/
abbrev BTwin : Type :=
  MonoidalSingleObj Twin

/-- `BTwin` has at most one 2-cell between two 1-cells. -/
instance (a b : BTwin) (f g : a ⟶ b) : Subsingleton (f ⟶ g) :=
  inferInstanceAs (Subsingleton (@Quiver.Hom Twin _ f g))

/-- A twin flag, seen as a 1-cell of `BTwin`. -/
abbrev twinOne (x : Twin) : MonoidalSingleObj.star Twin ⟶ MonoidalSingleObj.star Twin :=
  x

/-- The invertible 2-cell of `BTwin` between two 1-cells of the same charge. -/
def twinIso {x y : Twin} (h : x.n = y.n) : twinOne x ≅ twinOne y where
  hom := @homOfLE Twin _ x y h
  inv := @homOfLE Twin _ y x h.symm
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

/-- The 2-cell `(n, false) ⟶ (n, true)` of `BTwin` is not an identity: its source and target
are distinct 1-cells. -/
theorem twinOne_false_ne_true (n : ℤ) : twinOne ⟨n, false⟩ ≠ twinOne ⟨n, true⟩ :=
  fun h => Bool.false_ne_true (congrArg Twin.b h)

/-- The object of the homotopy category `Ho(BTwin)` of the one-object bicategory `BTwin`:
the model of `Ho` on a bicategory with non-identity invertible 2-cells (`Ho(BTwin)` is the
group `ℤ` as a one-object category, `hoBTwinHomEquivInt`, while `BTwin` has the 1-cells
`ℤ × Bool`).
Catalogue: qt-def-homotopy-category-of-a-bicategory. -/
def hoBTwin : Ho BTwin :=
  ⟨MonoidalSingleObj.star Twin⟩

/-- In `Ho(BTwin)` the distinct 1-cells `(n, false)` and `(n, true)` have the same
class — `Ho` identifies isomorphic 1-cells. -/
theorem hoBTwin_homMk_false_eq_true (n : ℤ) :
    Ho.homMk (twinOne ⟨n, false⟩) = Ho.homMk (twinOne ⟨n, true⟩) :=
  homotopyCategory_homMk_eq_of_iso (twinIso rfl)

/-- The endomorphisms of the object of `Ho(BTwin)` are the integers — the class of a
1-cell is its charge, so `Ho(BTwin)` is the group `ℤ` as a one-object category. -/
def hoBTwinHomEquivInt : (hoBTwin ⟶ hoBTwin) ≃ ℤ where
  toFun := Quotient.lift (fun x : Twin => x.n) fun x y ⟨i⟩ => @leOfHom Twin _ x y i.hom
  invFun n := Ho.homMk (twinOne ⟨n, false⟩)
  left_inv q := Quotient.inductionOn q fun x =>
    homotopyCategory_homMk_eq_of_iso (f := twinOne ⟨x.n, false⟩) (g := twinOne x) (twinIso rfl)
  right_inv _ := rfl

/-- `Ho(BTwin)` has fewer morphisms than `BTwin` has 1-cells — the class map on 1-cells
is not injective. -/
theorem hoBTwin_homMk_not_injective :
    ¬ Function.Injective (fun x : Twin => Ho.homMk (twinOne x)) :=
  fun h => twinOne_false_ne_true 0 (h (hoBTwin_homMk_false_eq_true 0))

end QT.Witnesses.CategoryTheory.Bicategory.Quotient
