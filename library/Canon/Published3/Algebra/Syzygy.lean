import Canon.RepresentationTheory.Modular.ProjectiveCover

/-!
# Syzygies

The projective cover of a module `M` is the smallest projective module that maps onto `M`. Its
kernel `Ω M` measures how far `M` is from being projective, and `M ↦ Ω M` is Heller's operator, the
inverse of the shift of the stable module category. The kernel of any other map from a projective
module onto `M` is `Ω M` plus a projective module.

## Main definitions

* `Published3.IsSyzygy M N`: the object `N` is the syzygy `Ω M` of `M`.
-/

universe v u

open CategoryTheory

namespace Published3

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The object `N` is the *syzygy* of `M`, the value `Ω M` of Heller's operator: it is isomorphic to
the kernel of the projective cover `P ⟶ M`.

See more: webb-finite-group-rep-theory p.223
Convention: `Ω M` is given up to isomorphism, as a relation between `M` and `N`; the objects lie in any abelian category, where the source has modules over the group ring of a finite group, and an object without a projective cover has no syzygy. -/
def IsSyzygy (M N : C) : Prop :=
  ∃ c : ProjectiveCover M, Nonempty (N ≅ c.heller)

end Published3
