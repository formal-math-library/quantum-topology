import Canon.RingTheory.Ideal.Elementary
import Mathlib.Algebra.Ring.Equiv
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.RingTheory.TwoSidedIdeal.Instances
import Mathlib.Data.ZMod.Defs

namespace IdealElementaryWidening

/-- On the non-unital ring `2ℤ` (the kernel of `ℤ → ℤ/2`), the ring isomorphism that
`RingEquiv.ofBijective` makes of the identity is the identity automorphism; and `2ℤ` has no
multiplicative identity: no `e ∈ 2ℤ` has `e x = x` for all `x ∈ 2ℤ`. -/
theorem ringAut_evenIntegers :
    (RingEquiv.ofBijective (NonUnitalRingHom.id (TwoSidedIdeal.ker (Int.castRingHom (ZMod 2))))
        Function.bijective_id : RingAut (TwoSidedIdeal.ker (Int.castRingHom (ZMod 2)))) =
      RingEquiv.refl _ ∧
      ¬ ∃ e : TwoSidedIdeal.ker (Int.castRingHom (ZMod 2)), ∀ x, e * x = x := by
  refine ⟨RingEquiv.ext fun _ => rfl, ?_⟩
  rintro ⟨⟨e, he⟩, h⟩
  have h2 : (2 : ℤ) ∈ TwoSidedIdeal.ker (Int.castRingHom (ZMod 2)) := by
    rw [TwoSidedIdeal.mem_ker, map_ofNat]
    decide
  have h3 := congrArg Subtype.val (h ⟨2, h2⟩)
  change e * 2 = 2 at h3
  have he1 : e = 1 := by omega
  rw [TwoSidedIdeal.mem_ker, he1, map_one] at he
  exact absurd he (by decide)

end IdealElementaryWidening
