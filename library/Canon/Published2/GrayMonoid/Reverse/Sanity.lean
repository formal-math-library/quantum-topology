/-
Tests for the monoidal opposite of a semistrict monoidal 2-category.
-/
import Canon.Lemmas.Bicategory.BandedDeloop
import Canon.Lemmas.Bicategory.OrderedMonoidSemistrict
import Canon.Published2.GrayMonoid.NudgedTensor
import Canon.Published2.GrayMonoid.Reverse

/-!
# Tests for `Published2.GrayMonoid.reverse`

* The monoidal opposite of the monoidal opposite is the 2-category itself.
* For the 2-category of an ordered monoid the tensor product of the monoidal opposite is the
  multiplication of the opposite monoid. It differs from the one at the start for the monotone maps
  of the natural numbers.
* In the 2-category of lines with a braiding the interchange 2-isomorphism of `f` and `g` in the
  monoidal opposite is the inverse of the one of `g` and `f`.
* The tensor product of `f` and `g` in the monoidal opposite is isomorphic to the one of `g` and
  `f`.
-/

namespace Published2.GrayMonoid.ReverseSanity

open CategoryTheory Bicategory

universe w v u

section General

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- The monoidal opposite of the monoidal opposite is the semistrict monoidal 2-category itself. -/
theorem reverse_reverse (M : SemistrictMonoidal B) : reverse (reverse M) = M :=
  rfl

/-- The tensor product of two 1-morphisms in the monoidal opposite is, up to a 2-isomorphism, the
tensor product in the other order. -/
theorem nonempty_nudgedTensor_iso (M : SemistrictMonoidal B) {A A' X X' : B} (f : A ⟶ A') (g : X ⟶ X') :
    Nonempty ((nudgedTensor (reverse M) A A' X X').obj (f, g) ≅ (nudgedTensor M X X' A A').obj (g, f)) :=
  ⟨(reverse M).interchange f g⟩

end General

open OrderedMonoidGray in
/-- For the 2-category of an ordered monoid the tensor product of the monoidal opposite is the
multiplication of the opposite monoid. -/
theorem semistrict_tensorObj (M : Type) [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M] (a b : M) :
    (reverse (semistrict M)).tensorObj ⟨a⟩ ⟨b⟩ = ⟨(MulOpposite.op a * MulOpposite.op b).unop⟩ :=
  rfl

open OrderedMonoidGray in
/-- For the monotone maps of the natural numbers the monoidal opposite is a different monoidal
structure. -/
theorem reverse_ne : reverse (semistrict (ℕ →o ℕ)) ≠ semistrict (ℕ →o ℕ) := by
  intro h
  have h1 := congrArg (fun M => (M.tensorObj ⟨double⟩ ⟨half⟩).as 1) h
  revert h1
  decide

open BandedDeloop in
/-- In the 2-category of lines the interchange 2-isomorphisms of the monoidal opposite are inverse
to those of the monoidal structure, with the arguments in the other order. -/
theorem interchange_elt {A G K : Type} [AddCommMonoid A] [AddCommMonoid G] [CommMonoid K] (p : A →+ G)
    (M : SemistrictMonoidal (Obj p K)) {x x' y y' : Obj p K} (f : x ⟶ x') (g : y ⟶ y') :
    Hom₂.elt ((reverse M).interchange f g).hom * Hom₂.elt (M.interchange g f).hom = 1 := by
  rw [mul_comm]
  exact hom_elt_mul_inv_elt (M.interchange g f)

end Published2.GrayMonoid.ReverseSanity
