import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.Tactic.Group

/-!
# Free products of cyclic groups of one order

The quotient of a free group by the `k`-th powers of its free generators is a free product of cyclic
groups of order `k`. For `k = 2` its generators are involutions. The Hurwitz move of two factors is
the automorphism by which a generator of the braid group acts.

## Main definitions

* `Published3.CyclicProduct ι k`: the free product of cyclic groups of order `k`, one for each
  element of `ι`.
* `Published3.CyclicProduct.twist a b`: the Hurwitz move of the factors `a` and `b`.

The braid group acts in `Canon.Published3.Braid.CyclicProductAction`.
-/

namespace Published3

/-- The free product of cyclic groups of order `k`, one for each element of `ι`.

See more: margalit-winarski-birman-hilden-theory p.9
Convention: `k = 0` stands for infinite cyclic groups. -/
abbrev CyclicProduct (ι : Type*) (k : ℕ) : Type _ :=
  Monoid.CoprodI fun _ : ι => Multiplicative (ZMod k)

namespace CyclicProduct

variable {ι : Type*} {k : ℕ}

/-- The inclusion of the factor with index `a`. -/
abbrev incl (a : ι) :=
  (Monoid.CoprodI.of (i := a) : _ →* CyclicProduct ι k)

/-- The generator `x_a` of the factor with index `a`. -/
def gen (a : ι) : CyclicProduct ι k :=
  incl a (Multiplicative.ofAdd 1)

/-- Two homomorphisms that agree on the generators `x_a` are equal. -/
theorem hom_ext {G : Type*} [Group G] {f g : CyclicProduct ι k →* G}
    (h : ∀ a, f (gen a) = g (gen a)) : f = g := by
  refine Monoid.CoprodI.ext_hom _ _ fun a => MonoidHom.ext fun x => ?_
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
  have hx : x = Multiplicative.ofAdd 1 ^ m := by
    rw [← ofAdd_zsmul, zsmul_one, hm, ofAdd_toAdd]
  rw [hx, map_zpow, map_zpow]
  exact congrArg (· ^ m) (h a)

variable [DecidableEq ι]

/-- The endomorphism with `x_a ↦ x_a x_b x_a⁻¹` and `x_b ↦ x_a` that fixes the other generators. -/
def twistHom (a b : ι) : CyclicProduct ι k →* CyclicProduct ι k :=
  Monoid.CoprodI.lift fun c =>
    if c = a then (MulAut.conj (gen a)).toMonoidHom.comp (incl b)
    else if c = b then incl a else incl c

/-- The endomorphism with `x_a ↦ x_b` and `x_b ↦ x_b⁻¹ x_a x_b` that fixes the other generators. -/
def untwistHom (a b : ι) : CyclicProduct ι k →* CyclicProduct ι k :=
  Monoid.CoprodI.lift fun c =>
    if c = b then (MulAut.conj (gen b)⁻¹).toMonoidHom.comp (incl a)
    else if c = a then incl b else incl c

theorem twistHom_gen_left (a b : ι) :
    twistHom a b (gen a : CyclicProduct ι k) = gen a * gen b * (gen a)⁻¹ := by
  rw [gen, twistHom, Monoid.CoprodI.lift_of, if_pos rfl]
  rfl

theorem twistHom_gen_right (a b : ι) : twistHom a b (gen b : CyclicProduct ι k) = gen a := by
  by_cases h : b = a
  · rw [h, twistHom_gen_left, mul_inv_cancel_right]
  · rw [gen, twistHom, Monoid.CoprodI.lift_of, if_neg h, if_pos rfl]
    rfl

theorem twistHom_gen_of_ne {a b c : ι} (ha : c ≠ a) (hb : c ≠ b) :
    twistHom a b (gen c : CyclicProduct ι k) = gen c := by
  rw [gen, twistHom, Monoid.CoprodI.lift_of, if_neg ha, if_neg hb]

theorem untwistHom_gen_right (a b : ι) :
    untwistHom a b (gen b : CyclicProduct ι k) = (gen b)⁻¹ * gen a * gen b := by
  rw [gen, untwistHom, Monoid.CoprodI.lift_of, if_pos rfl, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  rfl

theorem untwistHom_gen_left (a b : ι) : untwistHom a b (gen a : CyclicProduct ι k) = gen b := by
  by_cases h : a = b
  · rw [h, untwistHom_gen_right, inv_mul_cancel, one_mul]
  · rw [gen, untwistHom, Monoid.CoprodI.lift_of, if_neg h, if_pos rfl]
    rfl

theorem untwistHom_gen_of_ne {a b c : ι} (ha : c ≠ a) (hb : c ≠ b) :
    untwistHom a b (gen c : CyclicProduct ι k) = gen c := by
  rw [gen, untwistHom, Monoid.CoprodI.lift_of, if_neg hb, if_neg ha]

/-- `untwistHom a b` is a left inverse of `twistHom a b`. -/
theorem untwistHom_comp_twistHom (a b : ι) :
    (untwistHom a b).comp (twistHom a b) = MonoidHom.id (CyclicProduct ι k) :=
  hom_ext fun c => by
    rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    by_cases ha : c = a
    · rw [ha, twistHom_gen_left, map_mul, map_mul, map_inv, untwistHom_gen_left,
        untwistHom_gen_right]
      group
    by_cases hb : c = b
    · rw [hb, twistHom_gen_right, untwistHom_gen_left]
    · rw [twistHom_gen_of_ne ha hb, untwistHom_gen_of_ne ha hb]

/-- `untwistHom a b` is a right inverse of `twistHom a b`. -/
theorem twistHom_comp_untwistHom (a b : ι) :
    (twistHom a b).comp (untwistHom a b) = MonoidHom.id (CyclicProduct ι k) :=
  hom_ext fun c => by
    rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    by_cases hb : c = b
    · rw [hb, untwistHom_gen_right, map_mul, map_mul, map_inv, twistHom_gen_left,
        twistHom_gen_right]
      group
    by_cases ha : c = a
    · rw [ha, untwistHom_gen_left, twistHom_gen_right]
    · rw [untwistHom_gen_of_ne ha hb, twistHom_gen_of_ne ha hb]

/-- The Hurwitz move of the factors `a` and `b` of a free product of cyclic groups: the
automorphism with `x_a ↦ x_a x_b x_a⁻¹` and `x_b ↦ x_a` that fixes the other generators. When the
factors have order two, `x_a` goes to `x_a x_b x_a`.

See more: margalit-winarski-birman-hilden-theory p.9
See more: shpilrain-representing-braids-automorphisms p.1
Convention: the move is the one by which Artin's generator acts in the second source; for `a = b` it is the identity. -/
def twist (a b : ι) : MulAut (CyclicProduct ι k) :=
  (twistHom a b).toMulEquiv (untwistHom a b) (untwistHom_comp_twistHom a b)
    (twistHom_comp_untwistHom a b)

end CyclicProduct

end Published3
