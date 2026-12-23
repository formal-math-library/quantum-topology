import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.RepresentationTheory.Tannaka

/-!
# The regular algebra of a group

For a group `G` and a commutative ring `k`, the functions `G → k` form a commutative `k`-algebra
under pointwise operations, and `G` acts on it by left translation, `(g • f) x = f (g⁻¹ x)`. The
product and the unit are maps of representations, so this is a monoid object of the monoidal
category `Rep k G`.

## Main definitions

* `Rep.regularAlgebra k G`: the algebra of functions on `G` as a monoid object of `Rep k G`.
-/

universe u

open CategoryTheory MonoidalCategory

namespace Rep

variable (k : Type u) [CommRing k] (G : Type u) [Group G]

/-- The regular algebra `Fun(G)` of a group `G` over a commutative ring `k`: the representation of
`G` on the functions `G → k` by left translation, `(g • f) x = f (g⁻¹ * x)`, with the pointwise
product `Fun(G) ⊗ Fun(G) → Fun(G)` and the unit `k → Fun(G)`, `c ↦ (x ↦ c)`, as a monoid object of
the monoidal category `Rep k G` of `k`-linear representations of `G`.

The source takes `G` finite and `k` an algebraically closed field of characteristic `0`, and works
in the category of finite-dimensional representations; there the underlying module `G → k` is
finite-dimensional, of dimension the order of `G`. For an infinite group this is the algebra of
all functions, which is not finite over `k`.

See more: dgno-braided-fusion-i p.35
See more: dgno-braided-fusion-i p.20 -/
noncomputable abbrev regularAlgebra : Mon (Rep.{u} k G) :=
  @Mon.mk _ _ _ (Rep.of (TannakaDuality.FiniteGroup.leftRegular (k := k) (G := G)))
    { one := Rep.ofHom ⟨Algebra.linearMap k (G → k), fun g => by
        ext
        simp [Representation.trivial]⟩
      mul := Rep.ofHom ⟨LinearMap.mul' k (G → k), fun g => by
        ext x y t
        simp⟩
      one_mul := by
        refine Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun x y => ?_))
        funext t
        simp
      mul_one := by
        refine Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' fun x y => ?_))
        funext t
        simp [mul_comm]
      mul_assoc := by
        refine Rep.hom_ext (Representation.IntertwiningMap.ext
          (TensorProduct.ext_threefold fun x y z => ?_))
        funext t
        simp [mul_assoc] }

/-- The monoid structure of the regular algebra on its underlying representation, the functions
on `G` under left translation; use it as a local instance. -/
noncomputable abbrev regularAlgebraMonObj :
    MonObj (Rep.of (TannakaDuality.FiniteGroup.leftRegular (k := k) (G := G))) :=
  (regularAlgebra k G).mon

end Rep
