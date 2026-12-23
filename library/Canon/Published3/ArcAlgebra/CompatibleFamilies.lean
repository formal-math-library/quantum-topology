/-
Families of elements of the summands of Khovanov's arc algebra that agree on common summands.
-/
import Canon.Lemmas.Links3.Khovanov.SummandProduct
import Mathlib.Algebra.Ring.Subring.Defs

/-!
# Compatible families in the arc algebra

For crossingless matchings `a` and `b` the rings `_a(Hⁿ)_a` and `_b(Hⁿ)_b` map to the ring
`_a(Hⁿ)_b`, by multiplication with its unit `_a1_b` from the right and from the left.  The families
with one element in each ring `_a(Hⁿ)_a` that agree under all these maps form a ring, which Khovanov
identifies with the centre of `Hⁿ`.

## Main definitions

* `Published3.ArcAlgebra.restrictLeft a b`, `Published3.ArcAlgebra.restrictRight a b`: the ring
  homomorphisms from `_a(Hⁿ)_a` and from `_b(Hⁿ)_b` to `_a(Hⁿ)_b`.
* `Published3.ArcAlgebra.compatibleFamilies n`: their equaliser, a ring of families.
-/

open KhovanovArc

noncomputable section

namespace Published3.ArcAlgebra

variable {n : ℕ}

/-- The ring homomorphism `γ_{a;a,b} : _a(Hⁿ)_a → _a(Hⁿ)_b`, `x ↦ x · _a1_b`: the multiplication in
the arc algebra by the unit `_a1_b` of the ring `_a(Hⁿ)_b`.

See more: khovanov-crossingless-matchings-cohomology p.5 -/
def restrictLeft (a b : Matching n) : summand a a →+* summand a b where
  toFun x := ⟨x * (1 : summand a b), mul_mem_summand x.2 (1 : summand a b).2⟩
  map_one' := Subtype.ext (coe_one_mul 1)
  map_mul' x y := (tensorEquiv a b).injective (by
    simp only [tensorEquiv_mul_of_left, tensorEquiv_mul, tensorEquiv_one, map_mul, mul_one])
  map_zero' := Subtype.ext (zero_mul _)
  map_add' x y := Subtype.ext (add_mul _ _ _)

/-- The ring homomorphism `γ_{b;a,b} : _b(Hⁿ)_b → _a(Hⁿ)_b`, `x ↦ _a1_b · x`: the multiplication in
the arc algebra by the unit `_a1_b` of the ring `_a(Hⁿ)_b`.

See more: khovanov-crossingless-matchings-cohomology p.5 -/
def restrictRight (a b : Matching n) : summand b b →+* summand a b where
  toFun x := ⟨(1 : summand a b) * x, mul_mem_summand (1 : summand a b).2 x.2⟩
  map_one' := Subtype.ext (mul_coe_one 1)
  map_mul' x y := (tensorEquiv a b).injective (by
    simp only [tensorEquiv_mul_of_right, tensorEquiv_mul, tensorEquiv_one, map_mul, one_mul])
  map_zero' := Subtype.ext (mul_zero _)
  map_add' x y := Subtype.ext (mul_add _ _ _)

/-- The equaliser `Eq(γ)` of the homomorphisms `γ_{a;a,b}` and `γ_{b;a,b}`: the ring of the families
of elements `z_a` of the rings `_a(Hⁿ)_a`, one for every crossingless matching `a`, for which
`z_a · _a1_b = _a1_b · z_b` for all `a ≠ b`.

See more: khovanov-crossingless-matchings-cohomology p.5
See more: khovanov-crossingless-matchings-cohomology p.6 -/
def compatibleFamilies (n : ℕ) : Subring (∀ a : Matching n, summand a a) where
  carrier := {z | ∀ a b, a ≠ b → restrictLeft a b (z a) = restrictRight a b (z b)}
  zero_mem' a b _ := by simp only [Pi.zero_apply, map_zero]
  one_mem' a b _ := by simp only [Pi.one_apply, map_one]
  add_mem' hx hy a b h := by simp only [Pi.add_apply, map_add, hx a b h, hy a b h]
  mul_mem' hx hy a b h := by simp only [Pi.mul_apply, map_mul, hx a b h, hy a b h]
  neg_mem' hx a b h := by simp only [Pi.neg_apply, map_neg, hx a b h]

end Published3.ArcAlgebra
