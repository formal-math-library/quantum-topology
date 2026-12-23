import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# Normal elements of a ring

Normal elements are a substitute for central ones in noncommutative rings: the left, the right and
the two-sided ideal that a normal element generates are the same.

## Main definitions

* `Published3.IsNormalElement z`: the element `z` is normal.
* `Published3.IsLeftRegularNormalizingSequence l`: each member of the list `l` is normal and left
  regular modulo the earlier ones.
* `Published3.IsLeftRegularNormalFamily z`: the members of the family `z` are such a sequence in
  every order.
-/

namespace Published3

variable {A : Type*} [Ring A]

/-- The element `z` of the ring `A` is normal: the right multiples and the left multiples of `z` are
the same elements, `z A = A z`.

See more: le-yu-quantum-traces-sl p.13
Convention: the case of the source where the subalgebra is the whole algebra; any ring is allowed. -/
def IsNormalElement (z : A) : Prop :=
  Set.range (fun a => z * a) = Set.range fun a => a * z

/-- The list `l` of elements of a ring is a left regular normalizing sequence: every member is
normal and left regular in the quotient by the ideal that the earlier members generate.

Original citation: McConnell, Robson, Noncommutative Noetherian rings.
See more: standard notion (regular normalizing sequences; Kirkman, Kuzmanovich and Zhang, Noncommutative
complete intersections, arXiv:1302.6209, §1)
Convention: the ideals are two-sided; only left regularity is asked for, `z a = 0` implies `a = 0`, which is weaker than regularity in rings that are not Noetherian; a quotient that is zero is allowed. -/
structure IsLeftRegularNormalizingSequence (l : List A) : Prop where
  /-- Each member is normal modulo the earlier ones. -/
  isNormalElement (i : ℕ) (hi : i < l.length) :
    IsNormalElement ((TwoSidedIdeal.span {a | a ∈ l.take i}).ringCon.mk' l[i])
  /-- Each member is left regular modulo the earlier ones. -/
  regular (i : ℕ) (hi : i < l.length) :
    IsLeftRegular ((TwoSidedIdeal.span {a | a ∈ l.take i}).ringCon.mk' l[i])

/-- The family `z` of elements of a ring is a left regular family of normal elements: any finite
number of members with different indices is a left regular normalizing sequence in every order.
Each member is then normal in the ring itself.

Original citation: McConnell, Robson, Noncommutative Noetherian rings.
See more: standard notion (regular normalizing sequences; Kirkman, Kuzmanovich, Zhang, Noncommutative complete
intersections, arXiv:1302.6209, §1; Jordan, Skew derivations of quantum tori and quantum affine
spaces, arXiv:2405.10848)
Convention: the ideals are two-sided; only left regularity is asked for, `z a = 0` implies `a = 0`, which is weaker than regularity in rings that are not Noetherian; a quotient that is zero is allowed. -/
structure IsLeftRegularNormalFamily {ι : Type*} (z : ι → A) : Prop where
  /-- Members with different indices are a sequence. -/
  isSequence (l : List ι) (hl : l.Nodup) : IsLeftRegularNormalizingSequence (l.map z)

end Published3
