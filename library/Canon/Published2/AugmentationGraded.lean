/-
The graded pieces and the associated graded algebra of the filtration of a group algebra by the
powers of its augmentation ideal.
-/
import Canon.Lemmas.GroupAlgebra.AssociatedGraded

/-!
# The associated graded algebra of a group algebra

Let `k` be a commutative ring, `G` a group and `I` the augmentation ideal of the group algebra
`k[G]` (`MonoidAlgebra.augmentationIdealB k G`).  The powers of `I` filter the group algebra:
`k[G] = I⁰ ⊇ I¹ ⊇ I² ⊇ ⋯`, and the product takes `Iᵃ × Iᵇ` to `Iᵃ⁺ᵇ`.

## Main definitions

* `Published2.AugmentationGraded.Piece k G n`: the module `Iⁿ / Iⁿ⁺¹`.
* `Published2.AugmentationGraded.CompletedAlgebra k G`: the completed associated graded algebra, the
  product of the modules `Iⁿ / Iⁿ⁺¹` with the multiplication induced by that of `k[G]`.

The class in the algebra of an element of `Iⁿ` is `GroupAlgebra.cls k G n`.
-/

namespace Published2.AugmentationGraded

open MonoidAlgebra

variable (k : Type*) [CommRing k] (G : Type*) [Group G]

/-- The **`n`-th augmentation quotient** `Iⁿ / Iⁿ⁺¹` of the group algebra `k[G]`, where `I` is the
augmentation ideal: the piece of degree `n` of the associated graded algebra, a module over `k`.

See more: bar-natan-dancso-w-knotted-i p.15
Convention: the coefficients lie in any commutative ring, where the source takes the rational numbers. -/
abbrev Piece (n : ℕ) : Type _ :=
  ↥((augmentationIdealB k G ^ n).restrictScalars k) ⧸
    ((augmentationIdealB k G ^ (n + 1)).restrictScalars k).submoduleOf
      ((augmentationIdealB k G ^ n).restrictScalars k)

/-- The **completed associated graded algebra** of the group algebra `k[G]` for the filtration by
the powers of the augmentation ideal `I`.  Its elements are the formal series of classes, one in
`Iⁿ / Iⁿ⁺¹` for every `n`, and the product of the classes of `x ∈ Iᵃ` and `y ∈ Iᵇ` is the class of
`x y` in degree `a + b`.

See more: bar-natan-dancso-w-knotted-i p.16
See more: bar-natan-dancso-w-knotted-i p.15
Convention: this is the degree completion in which the source works, so the product of the quotients and not their direct sum; the coefficients lie in any commutative ring, where the source takes the rational numbers. -/
abbrev CompletedAlgebra : Type _ :=
  GroupAlgebra.Gr k G

end Published2.AugmentationGraded
