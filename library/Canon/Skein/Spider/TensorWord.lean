/-
Tensor products along words, and the values of monoidal functors on words of colours.
-/
import Canon.Skein.Spider.PlanarWeb
import Canon.Skein.Spider.WordProduct
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Tensor products along words

An assignment of an object to every colour gives an object to every word, the ordered tensor
product, and a monoidal functor from planar webs takes a word to the tensor product of the values
of its colours.

## Main definitions

* `Skein.PlanarWebCategory.wordIso`: the value of a monoidal functor on a word.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace PlanarWebCategory

variable {K : Type*} [CommRing K] {S : PlanarWebSignature} {rel : S.Relations K}
  (F : PlanarWebCategory S rel ⥤ C) [F.Monoidal] {f : S.Colour → C}

/-- A monoidal functor takes a word to the tensor product of the values of its colours. -/
def wordIso (e : ∀ c, F.obj (ofColour rel c) ≅ f c) :
    ∀ s, F.obj ⟨s⟩ ≅ tensorWord f s
  | [] => (Functor.Monoidal.εIso F).symm
  | c :: s => (Functor.Monoidal.μIso F (ofColour rel c) ⟨s⟩).symm ≪≫ (e c ⊗ᵢ wordIso e s)

end PlanarWebCategory

end Skein
