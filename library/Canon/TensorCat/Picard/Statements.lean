/-
The Picard categorical group of a non-degenerate braided fusion category.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.Centralizer
import Canon.TensorCat.Picard.AutoequivalenceGroup
import Canon.TensorCat.Picard.PicardGroupoid

/-!
# `Pic(C)` and `Aut^br(C)`

* `TensorCat.picard_equivalent_braidedAutGroupoid`: for a non-degenerate braided fusion category
  the Picard categorical group is monoidally equivalent to the categorical group of braided
  autoequivalences, and on isomorphism classes this is an isomorphism of groups.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory FurtherTheory

universe w

/-- Let `k` be algebraically closed of characteristic zero and let `C` be a non-degenerate
braided fusion category over `k`. The Picard categorical group of `C` is equivalent, by a monoidal
functor, to the categorical group of braided autoequivalences of `C`. Passing to isomorphism
classes of objects gives an isomorphism from the Picard group of `C` to the group of classes of
braided autoequivalences.

Convention: products of module categories are given by their universal property, so the Picard categorical group is formed with a choice of them; any other presentation of it is monoidally equivalent.

Catalogue: qt-thm-w-picard-group-of-a-nondegenerate-braided-fusion-c
First proved or stated (we believe): Etingof, Nikshych, Ostrik (2010), Fusion categories and homotopy theory; Davydov, Nikshych (2013), The Picard crossed module of a braided tensor category. -/
theorem picard_equivalent_braidedAutGroupoid {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    (C : FinTensorCat.{w, w, w + 1} k) [BraidedCategory C.carrier] [IsFusion k C.carrier]
    (hC : HasTrivialMugerCenter C.carrier) :
    ∃ (e : PicardGroupoid k C ≌ BraidedAutGroupoid k C.carrier) (_ : e.functor.Monoidal)
      (φ : PicardGroup k C ≃* BraidedAutGroup k C.carrier),
      ∀ M : PicardGroupoid k C, φ (toSkeleton M) = toSkeleton (e.functor.obj M) :=
  sorry

end TensorCat
