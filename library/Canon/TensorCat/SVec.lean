import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.Data.Complex.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Canon.Lemmas.TensorCat.SignTwist

/-!
# The symmetric category of super vector spaces

A complex super vector space is a finite dimensional complex vector space with an action of
the group with two elements; the generator acts by the parity involution, whose eigenspaces
for `1` and `-1` are the even and the odd part.  Super vector spaces form the category
`TensorCat.SVec`, with the tensor product of representations, and with the braiding that
exchanges the two factors of a tensor product up to the Koszul sign: two odd vectors pick up
the sign `-1`.

`SVec` is the whole category: the tuple of the type of representations of `ℤ/2`, its category,
linear and monoidal structures, and the symmetric braiding with the Koszul sign.  Its type of
objects is `SVec.1`, whose instances are the further components of the tuple.

## Main definitions

* `TensorCat.SVec`: the category of finite dimensional complex super vector spaces; its
  braiding `β_ X Y` is the exchange of tensor factors with the Koszul sign.
* `TensorCat.SVec.fermion`: the odd line, the complex line placed in odd degree.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

namespace SVec

/-- The finite dimensional complex representations of the group `ℤ/2`: a finite dimensional
complex vector space with a linear action of `ℤ/2`.  Morphisms are the linear maps commuting
with the actions, and the tensor product is that of representations. -/
abbrev Rep : Type 1 :=
  Action (FGModuleCat ℂ) (Multiplicative (ZMod 2))

namespace Rep

/-- The parity involution of a representation `X` of `ℤ/2`, as an endomorphism of `X`: the
action of the generator. -/
def parity (X : Rep) : X ⟶ X where
  hom := X.ρ (Multiplicative.ofAdd 1)
  comm g := by
    rw [← End.mul_def, ← End.mul_def, ← map_mul, ← map_mul, mul_comm]

theorem parity_comp_parity (X : Rep) : parity X ≫ parity X = 𝟙 X := by
  apply Action.Hom.ext
  change X.ρ (Multiplicative.ofAdd 1) ≫ X.ρ (Multiplicative.ofAdd 1) = 𝟙 X.V
  rw [← End.mul_def, ← map_mul]
  exact map_one X.ρ

theorem parity_naturality {X Y : Rep} (f : X ⟶ Y) : parity X ≫ f = f ≫ parity Y :=
  Action.Hom.ext (f.comm _)

/-- The exchange `x ⊗ y ↦ y ⊗ x` of the factors of a tensor product of representations of
`ℤ/2`, without sign. -/
def swap (X Y : Rep) : X ⊗ Y ≅ Y ⊗ X :=
  β_ X Y

/-- The exchange of the factors of a tensor product of representations of `ℤ/2` with the
Koszul sign, `x ⊗ y ↦ (-1)^{|x||y|} y ⊗ x` on vectors of parities `|x|` and `|y|`: the
exchange of the two factors composed with the sign operator
`(1 + z ⊗ 1 + 1 ⊗ z - z ⊗ z) / 2` of the two parity involutions, which is `-1` on the tensor
product of the odd parts and `1` on the three other summands of `X ⊗ Y`. -/
def braiding (X Y : Rep) : X ⊗ Y ≅ Y ⊗ X where
  hom := signTwist ℂ (parity X) (parity Y) ≫ (swap X Y).hom
  inv := (swap X Y).inv ≫ signTwist ℂ (parity X) (parity Y)
  hom_inv_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc,
      signTwist_comp_self _ _ (parity_comp_parity X) (parity_comp_parity Y)]
  inv_hom_id := by
    rw [Category.assoc, reassoc_of% signTwist_comp_self (k := ℂ) _ _ (parity_comp_parity X)
      (parity_comp_parity Y), Iso.inv_hom_id]

theorem braiding_naturality_right (X : Rep) {Y Z : Rep} (f : Y ⟶ Z) :
    X ◁ f ≫ (braiding X Z).hom = (braiding X Y).hom ≫ f ▷ X := by
  have h := signTwist_comp_tensorHom (k := ℂ) (s := parity X) (s' := parity X) (𝟙 X) f
    (by rw [Category.comp_id, Category.id_comp]) (parity_naturality f)
  rw [id_tensorHom] at h
  change X ◁ f ≫ signTwist ℂ (parity X) (parity Z) ≫ (swap X Z).hom =
    (signTwist ℂ (parity X) (parity Y) ≫ (swap X Y).hom) ≫ f ▷ X
  rw [← reassoc_of% h, Category.assoc]
  congr 1
  exact BraidedCategory.braiding_naturality_right X f

theorem braiding_naturality_left {X Y : Rep} (f : X ⟶ Y) (Z : Rep) :
    f ▷ Z ≫ (braiding Y Z).hom = (braiding X Z).hom ≫ Z ◁ f := by
  have h := signTwist_comp_tensorHom (k := ℂ) (t := parity Z) (t' := parity Z) f (𝟙 Z)
    (parity_naturality f) (by rw [Category.comp_id, Category.id_comp])
  rw [tensorHom_id] at h
  change f ▷ Z ≫ signTwist ℂ (parity Y) (parity Z) ≫ (swap Y Z).hom =
    (signTwist ℂ (parity X) (parity Z) ≫ (swap X Z).hom) ≫ Z ◁ f
  rw [← reassoc_of% h, Category.assoc]
  congr 1
  exact BraidedCategory.braiding_naturality_left f Z

theorem hexagon_forward (X Y Z : Rep) :
    (α_ X Y Z).hom ≫ (braiding X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      (braiding X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (braiding X Z).hom :=
  signTwist_hexagon_forward (k := ℂ) (parity X) (parity Y) (parity Z) (parity_comp_parity X)

theorem hexagon_reverse (X Y Z : Rep) :
    (α_ X Y Z).inv ≫ (braiding (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      X ◁ (braiding Y Z).hom ≫ (α_ X Z Y).inv ≫ (braiding X Z).hom ▷ Y :=
  signTwist_hexagon_reverse (k := ℂ) (parity X) (parity Y) (parity Z) (parity_comp_parity Z)

/-- The exchange with the Koszul sign is symmetric: exchanging twice is the identity. -/
theorem braiding_symmetry (X Y : Rep) :
    (braiding X Y).hom ≫ (braiding Y X).hom = 𝟙 (X ⊗ Y) := by
  have h : signTwist ℂ (parity X) (parity Y) ≫ (swap X Y).hom =
      (swap X Y).hom ≫ signTwist ℂ (parity Y) (parity X) :=
    signTwist_comp_braiding (k := ℂ) (parity X) (parity Y)
  have h' : (swap X Y).hom ≫ (swap Y X).hom = 𝟙 (X ⊗ Y) :=
    SymmetricCategory.symmetry X Y
  change (signTwist ℂ (parity X) (parity Y) ≫ (swap X Y).hom) ≫
    signTwist ℂ (parity Y) (parity X) ≫ (swap Y X).hom = 𝟙 (X ⊗ Y)
  rw [Category.assoc, ← reassoc_of% h, h', Category.comp_id,
    signTwist_comp_self _ _ (parity_comp_parity X) (parity_comp_parity Y)]

end Rep

end SVec

/-- The category `sVec` of finite dimensional complex super vector spaces, in the form
`Rep(ℤ/2, z)`, with all its structure.  The first component is the type of objects: an object
is a finite dimensional complex vector space with a linear action of the group `ℤ/2`, whose
generator `z` acts by the parity involution.  The further components are the category
structure, in which a morphism is a linear map commuting with the actions, that is an even
linear map; the additive and the `ℂ`-linear structure on morphisms; the monoidal structure,
the tensor product of representations; and the symmetric braided structure, whose braiding is
the exchange of the two factors with the Koszul sign, `x ⊗ y ↦ (-1)^{|x||y|} y ⊗ x`, and is its
own inverse after exchanging the factors back.

Convention: the category is the whole tuple; its type of objects is written `SVec.1`, and the category, linear, monoidal and symmetric braided structures of `SVec.1` are by definition the further components of the tuple.

See more: lan-kong-wen-modular-extensions p.11, lan-kong-wen-modular-extensions p.12 -/
def SVec :
    (C : Type 1) × (_ : Category.{0} C) × (_ : Preadditive C) × (_ : Linear ℂ C) ×
      (_ : MonoidalCategory C) × SymmetricCategory C :=
  ⟨SVec.Rep, inferInstance, inferInstance, inferInstance, inferInstance,
    { braiding := SVec.Rep.braiding
      braiding_naturality_right := SVec.Rep.braiding_naturality_right
      braiding_naturality_left := SVec.Rep.braiding_naturality_left
      hexagon_forward := SVec.Rep.hexagon_forward
      hexagon_reverse := SVec.Rep.hexagon_reverse
      symmetry := SVec.Rep.braiding_symmetry }⟩

namespace SVec

instance instCategory : Category SVec.1 := SVec.2.1

instance instPreadditive : Preadditive SVec.1 := SVec.2.2.1

instance instLinear : Linear ℂ SVec.1 := SVec.2.2.2.1

instance instMonoidalCategory : MonoidalCategory SVec.1 := SVec.2.2.2.2.1

instance instSymmetricCategory : SymmetricCategory SVec.1 := SVec.2.2.2.2.2

instance instMonoidalPreadditive : MonoidalPreadditive SVec.1 :=
  inferInstanceAs (MonoidalPreadditive (Action _ _))

instance instMonoidalLinear : MonoidalLinear ℂ SVec.1 :=
  Action.instMonoidalLinear _ _

/-- The parity involution of a super vector space `X`, as an endomorphism of `X`: the action
of the generator of `ℤ/2`.  It is the identity on the even part of `X` and `-1` on the odd
part. -/
def parity (X : SVec.1) : X ⟶ X :=
  Rep.parity X

theorem parity_comp_parity (X : SVec.1) : parity X ≫ parity X = 𝟙 X :=
  Rep.parity_comp_parity X

theorem parity_naturality {X Y : SVec.1} (f : X ⟶ Y) : parity X ≫ f = f ≫ parity Y :=
  Rep.parity_naturality f

theorem parity_tensor (X Y : SVec.1) : parity (X ⊗ Y) = parity X ⊗ₘ parity Y :=
  rfl

/-- The exchange `x ⊗ y ↦ y ⊗ x` of the factors of a tensor product of super vector spaces,
without sign: the symmetric braiding of representations of `ℤ/2`. -/
def swap (X Y : SVec.1) : X ⊗ Y ≅ Y ⊗ X :=
  Rep.swap X Y

/-- The braiding of super vector spaces is symmetric. -/
theorem braiding_symmetry (X Y : SVec.1) : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  SymmetricCategory.symmetry X Y

/-- The odd line of `sVec`, the fermion, written `f`, `u` or `ψ`: the complex line `ℂ` on
which the parity involution acts by `-1`; an element `a` of `ℤ/2` acts by the scalar
`(-1)^a`.  It is the simple super vector space that is not isomorphic to the unit object.

See more: lan-kong-wen-modular-extensions p.20 -/
def fermion : SVec.1 :=
  Action.mk (FGModuleCat.of ℂ ℂ)
    ((algebraMap ℂ (End (FGModuleCat.of ℂ ℂ))).toMonoidHom.comp
      (AddChar.zmodChar 2 (ζ := (-1 : ℂ)) (by norm_num)).toMonoidHom)

end SVec

end TensorCat

end
