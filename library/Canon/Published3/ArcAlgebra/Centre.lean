/-
The centre of Khovanov's arc algebra as the ring of compatible families.
-/
import Canon.Published3.ArcAlgebra.CompatibleFamilies
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# The centre of the arc algebra

A central element of the arc algebra `Hⁿ` is the sum of its parts `z_a` in the rings `_a(Hⁿ)_a`, one
for every crossingless matching `a`.  Such a sum is central exactly when the parts form a compatible
family.

## Main definition

* `Published3.ArcAlgebra.centreEquiv n`: the isomorphism of the centre of `Hⁿ` with the ring of
  compatible families.
-/

open KhovanovArc

noncomputable section

namespace Published3.ArcAlgebra

variable {n : ℕ}

/-- The part `_bz_a = 1_b z 1_a` of an element `z` of `Hⁿ` in the summand `_b(Hⁿ)_a`. -/
def part (b a : Matching n) (z : ArcAlgebra n) : summand b a :=
  ⟨(1 : summand b b) * z * (1 : summand a a), coe_one_mul_mul_coe_one_mem b a z⟩

/-- Khovanov's isomorphism of the centre of the arc algebra `Hⁿ` with the ring `Eq(γ)` of compatible
families: a central element `z` goes to the family of its parts `z_a = 1_a z 1_a`, and a family goes
to the sum of its members.

See more: khovanov-crossingless-matchings-cohomology p.6 -/
def centreEquiv (n : ℕ) : Subring.center (ArcAlgebra n) ≃+* compatibleFamilies n where
  toFun z := ⟨fun a => part a a z, fun a b _ => Subtype.ext (parts_mul_coe_one z.2 a b)⟩
  invFun z := ⟨∑ a, (z.1 a : ArcAlgebra n),
    sum_coe_mem_center fun a b h => congrArg Subtype.val (z.2 a b h)⟩
  left_inv z := Subtype.ext (sum_diagonal_of_mem_center z.2)
  right_inv z := Subtype.ext (funext fun a => Subtype.ext (coe_one_mul_sum_mul_coe_one z.1 a))
  map_add' x y := Subtype.ext (funext fun a => Subtype.ext (by
    show _ * ((x : ArcAlgebra n) + y) * _ = _ * (x : ArcAlgebra n) * _ + _ * (y : ArcAlgebra n) * _
    rw [mul_add, add_mul]))
  map_mul' x y := Subtype.ext (funext fun a => Subtype.ext
    ((coe_one_mul_mul_mul_coe_one (y : ArcAlgebra n) x.2 a).trans
      (coe_mul (part a a x) (part a a y)).symm))

end Published3.ArcAlgebra
