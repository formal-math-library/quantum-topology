/-
Balanced intervals of a group with a length function, and their germs.
-/
import Canon.Published3.Garside.Germ
import Canon.Published3.Garside.LengthOrder
import Mathlib.Algebra.Order.Monoid.Defs

/-!
# Balanced intervals

In a group with a length, the interval `[1, w]` consists of the elements with which a shortest
product for `w` can begin. It is balanced when these are also the elements with which such a product
can end. The elements of a balanced interval form a germ: two of them are multiplied when the length
is additive on the product and the product lies in the interval again. When the interval is a
lattice, this is the Garside germ of a Garside group.

## Main definitions

* `Published3.IsBalancedInterval l w`: the interval `[1, w]` is balanced.
* `Published3.IsBalancedLattice l w`: the interval `[1, w]` is a balanced lattice.
* `Published3.intervalGerm l w h1 hl hb`: the germ of the balanced interval `[1, w]`.
-/

namespace Published3

variable {G R : Type*} [Group G]

section Interval

variable [AddMonoid R]

/-- The interval `[1, w]` of a group with the length `l` is **balanced**: an element `x` is a
beginning of `w`, with `l x + l (x⁻¹ * w) = l w`, exactly when it is an end of `w`, with
`l (w * x⁻¹) + l x = l w`.

See more: paolini-salvetti-proof-k-i p.11
Convention: any function `l` is allowed as length. -/
def IsBalancedInterval (l : G → R) (w : G) : Prop :=
  ∀ x, PrefixLE l x w ↔ l (w * x⁻¹) + l x = l w

/-- The interval `[1, w]` of a group with the length `l` is a **balanced lattice**: it is balanced,
and any two of its elements have a greatest lower bound and a least upper bound in it.

See more: paolini-salvetti-proof-k-i p.11
Convention: any function `l` is allowed as length. -/
structure IsBalancedLattice (l : G → R) (w : G) : Prop where
  /-- The interval is balanced. -/
  isBalancedInterval : IsBalancedInterval l w
  /-- Two elements have a greatest lower bound. -/
  exists_meet {x y : G} (hx : PrefixLE l x w) (hy : PrefixLE l y w) :
    ∃ d, PrefixLE l d x ∧ PrefixLE l d y ∧ ∀ c, PrefixLE l c x → PrefixLE l c y → PrefixLE l c d
  /-- Two elements have a least upper bound. -/
  exists_join {x y : G} (hx : PrefixLE l x w) (hy : PrefixLE l y w) :
    ∃ m, PrefixLE l m w ∧ PrefixLE l x m ∧ PrefixLE l y m ∧
      ∀ c, PrefixLE l c w → PrefixLE l x c → PrefixLE l y c → PrefixLE l m c

end Interval

section Germ

variable [AddCommMonoid R] [PartialOrder R] [IsOrderedCancelAddMonoid R] {l : G → R} {w : G}

theorem length_mul_of_length_mul_mul (hl : ∀ x y, l (x * y) ≤ l x + l y) {x y z : G}
    (h : l (x * y * z) = l x + l y + l z) : l (x * y) = l x + l y ∧ l (y * z) = l y + l z := by
  constructor
  · exact le_antisymm (hl x y) (le_of_add_le_add_right (h ▸ hl (x * y) z))
  · refine le_antisymm (hl y z) (le_of_add_le_add_left (a := l x) ?_)
    rw [← add_assoc, ← h, mul_assoc]
    exact hl x (y * z)

theorem PrefixLE.of_mul_left (hl : ∀ x y, l (x * y) ≤ l x + l y) {x y : G}
    (h : l (x * y) = l x + l y) (hw : PrefixLE l (x * y) w) : PrefixLE l x w := by
  have h1 := hl y ((x * y)⁻¹ * w)
  have h2 := hl x (x⁻¹ * w)
  rw [mul_inv_cancel_left] at h2
  rw [mul_inv_rev, mul_assoc, mul_inv_cancel_left] at h1
  refine le_antisymm ?_ h2
  rw [← hw, h, add_assoc, mul_inv_rev, mul_assoc]
  exact add_le_add_right h1 (l x)

theorem PrefixLE.of_mul_right (hl : ∀ x y, l (x * y) ≤ l x + l y) (hb : IsBalancedInterval l w) {x y : G}
    (h : l (x * y) = l x + l y) (hw : PrefixLE l (x * y) w) : PrefixLE l y w := by
  have h0 := (hb _).1 hw
  have h1 := hl (w * (x * y)⁻¹) x
  have h2 := hl (w * y⁻¹) y
  rw [inv_mul_cancel_right] at h2
  rw [mul_inv_rev, ← mul_assoc, inv_mul_cancel_right] at h1
  refine (hb _).2 (le_antisymm ?_ h2)
  rw [← h0, h, ← add_assoc, mul_inv_rev, ← mul_assoc]
  exact add_le_add_left h1 (l y)

open Classical in
/-- The **germ of a balanced interval** `[1, w]` of a group with the length `l`, which vanishes at
`1` and satisfies the triangle inequality: the elements are those of the interval, and the product
of `x` and `y` is `x * y` when `l (x * y) = l x + l y` and `x * y` lies in the interval, and is not
defined otherwise.

See more: standard notion (Dehornoy, Digne, Godelle, Krammer, Michel, Foundations of Garside Theory, VI.2: germs derived from a groupoid)
Convention: the length has values in any ordered cancellative monoid, such as the natural or the real numbers. -/
noncomputable def intervalGerm (l : G → R) (w : G) (h1 : l 1 = 0) (hl : ∀ x y, l (x * y) ≤ l x + l y)
    (hb : IsBalancedInterval l w) : Germ {x // PrefixLE l x w} where
  one := ⟨1, by rw [PrefixLE, h1, inv_one, one_mul, zero_add]⟩
  mul x y := if h : l (x.1 * y.1) = l x.1 + l y.1 ∧ PrefixLE l (x.1 * y.1) w then
    some ⟨x.1 * y.1, h.2⟩ else none
  one_mul x := by simp [h1, x.2]
  mul_one x := by simp [h1, x.2]
  mul_assoc x y z := by
    have key (x y t : {x // PrefixLE l x w}) :
        (if h : l (x.1 * y.1) = l x.1 + l y.1 ∧ PrefixLE l (x.1 * y.1) w then
          some (⟨x.1 * y.1, h.2⟩ : {x // PrefixLE l x w}) else none) = some t ↔
          l (x.1 * y.1) = l x.1 + l y.1 ∧ x.1 * y.1 = t.1 := by
      rw [Option.dite_none_right_eq_some]
      exact ⟨fun ⟨h, ht⟩ => ⟨h.1, congrArg Subtype.val (Option.some.inj ht)⟩,
        fun ⟨h, ht⟩ => ⟨⟨h, ht ▸ t.2⟩, congrArg some (Subtype.ext ht)⟩⟩
    ext t
    simp only [Option.bind_eq_some_iff, key]
    constructor
    · rintro ⟨e, ⟨h2, he⟩, h3, ht⟩
      rw [← he] at h3 ht
      rw [h2] at h3
      have h4 := (length_mul_of_length_mul_mul hl h3).2
      rw [mul_assoc] at h3 ht
      rw [add_assoc, ← h4] at h3
      exact ⟨⟨y.1 * z.1, PrefixLE.of_mul_right hl hb h3 (ht ▸ t.2)⟩, ⟨h4, rfl⟩, h3, ht⟩
    · rintro ⟨e, ⟨h2, he⟩, h3, ht⟩
      rw [← he] at h3 ht
      rw [h2, ← add_assoc, ← mul_assoc] at h3
      have h4 := (length_mul_of_length_mul_mul hl h3).1
      rw [← mul_assoc] at ht
      rw [← h4] at h3
      exact ⟨⟨x.1 * y.1, PrefixLE.of_mul_left hl h3 (ht ▸ t.2)⟩, ⟨h4, rfl⟩, h3, ht⟩

end Germ

end Published3
