/-
The components of the unit object of a monoidal category: the images of the primitive
idempotents of its ring of endomorphisms.
-/
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Components of the unit object

In a multiring category the ring of endomorphisms of the unit object `𝟙` is a finite product of
copies of the ground field; its primitive idempotents `p_i` cut the unit object into the
subobjects `𝟙_i`, the images of the `p_i`, and `𝟙` is the direct sum of the `𝟙_i`.

* `TensorCat.UnitComponent C`: a component `𝟙_i` of the unit object of `C`, that is a primitive
  idempotent `p_i` of the endomorphisms of the unit object with its image.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u

/-- A component `𝟙_i` of the unit object `𝟙` of a monoidal category `C` in which the morphisms
between two objects form an abelian group: a primitive idempotent `idem` of the ring of
endomorphisms of `𝟙`, and the image of `idem` as a subobject of `𝟙`, which consists of an
object `obj`, a monomorphism `ι` from `obj` to `𝟙` and an epimorphism `π` from `𝟙` to `obj`
such that `π` followed by `ι` is `idem`.

The terms of `UnitComponent C` with a given idempotent are the images of this idempotent; the
components of the unit object are indexed by the primitive idempotents. The source takes `C`
to be a multiring category over an algebraically closed field; there the primitive idempotents
are finitely many and the unit object is the direct sum of the objects `𝟙_i`.

Convention: an idempotent `p` is primitive when it is not zero and is not the sum `e + f` of two idempotents `e` and `f`, both different from zero, with `e ≫ f = 0` and `f ≫ e = 0`; the image of `p` is given by a factorisation of `p` as an epimorphism followed by a monomorphism, and no hypothesis is made on `C` beyond the abelian groups of morphisms.

See more: egno-tensor-categories p.86; egno-tensor-categories p.86 -/
structure UnitComponent (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C] where
  /-- The primitive idempotent `p_i` of the endomorphisms of the unit object. -/
  idem : 𝟙_ C ⟶ 𝟙_ C
  /-- The endomorphism `idem` is idempotent. -/
  idem_comp_idem : idem ≫ idem = idem
  /-- The idempotent `idem` is not zero. -/
  idem_ne_zero : idem ≠ 0
  /-- The idempotent `idem` is not the sum of two orthogonal idempotents different from zero. -/
  eq_zero_or_eq_zero : ∀ e f : 𝟙_ C ⟶ 𝟙_ C, e ≫ e = e → f ≫ f = f → e ≫ f = 0 → f ≫ e = 0 →
    e + f = idem → e = 0 ∨ f = 0
  /-- The object `𝟙_i`, the image of `idem`. -/
  obj : C
  /-- The projection of the unit object onto the image of `idem`. -/
  π : 𝟙_ C ⟶ obj
  /-- The inclusion of the image of `idem` into the unit object. -/
  ι : obj ⟶ 𝟙_ C
  /-- The projection onto the image is an epimorphism. -/
  epi_π : Epi π
  /-- The inclusion of the image is a monomorphism. -/
  mono_ι : Mono ι
  /-- The idempotent is the projection onto its image followed by the inclusion. -/
  π_comp_ι : π ≫ ι = idem

end TensorCat
