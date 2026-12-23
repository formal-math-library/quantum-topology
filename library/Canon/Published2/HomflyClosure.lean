/-
The values of closed braids in the framed HOMFLY skein of the plane.
-/
import Canon.Hecke.OcneanuTrace
import Canon.Lemmas.Homfly.SkeinAlgebra
import Canon.Published2.HeckeA.Crossing

/-!
# The values of closed braids in the framed HOMFLY skein of the plane

In the framed HOMFLY skein of the plane, with units `x`, `v`, `s` of a field as parameters, a link
diagram is a multiple of the empty one.  The relations are `x⁻¹ L₊ - x L₋ = (s - s⁻¹) L₀`, a
positive kink is a factor `x v⁻¹`, and a circle without crossings is a factor
`δ = (v⁻¹ - v) / (s - s⁻¹)`.  The value of a closed braid is computed in the Hecke algebra by the
Ocneanu trace.

## Main definitions

* `Published2.HomflyClosure.circleValue v s`: the factor `δ`.
* `Published2.HomflyClosure.toHecke x s n`: the homomorphism from the skein algebra of braids on `n`
  strands to the Hecke algebra.
* `Published2.HomflyClosure.closureValue x v s n`: the value of the closure of an element of the
  skein algebra of braids.
-/

namespace Published2.HomflyClosure

variable {K : Type*} [Field K]

/-- The factor `δ = (v⁻¹ - v) / (s - s⁻¹)` by which a link diagram is multiplied in the framed
HOMFLY skein when a circle without crossings is added.

See more: lukac-idempotents-hecke-algebra p.1
See more: blanchet-hecke-algebras-modular p.3
Convention: for `s = s⁻¹`, outside the range of the sources, the value is `0`. -/
def circleValue (v s : Kˣ) : K :=
  ((v : K)⁻¹ - v) / ((s : K) - (s : K)⁻¹)

/-- The homomorphism from the HOMFLY skein algebra of braids on `n` strands, with the relation
`x⁻¹ σ_i - x σ_i⁻¹ = s - s⁻¹`, to the Hecke algebra with `T_i² = (q - 1) T_i + q` for `q = s²`: it
sends `σ_i` to `x s⁻¹ T_i`.

See more: aiston-morton-idempotents-hecke p.5 -/
noncomputable def toHecke (x s : Kˣ) (n : ℕ) :
    Homfly.SkeinAlgebra K (x : K)⁻¹ ((s : K) - (s : K)⁻¹) n →ₐ[K]
      HeckeAlgebraB K ((s : K) ^ 2 - 1) ((s : K) ^ 2) n :=
  Homfly.SkeinAlgebra.lift _ _ ((Units.coeHom _).comp (HeckeA.crossingHom s x n)) fun i => by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, map_inv, HeckeA.crossingHom,
      Braid.BraidGroup.lift_σ, Units.coeHom_apply, Units.coeHom_apply, inv_inv]
    change (x : K)⁻¹ • (x * ↑s⁻¹ : K) • _ - (x : K) • (↑x⁻¹ : K) • (_ - _) = _
    rw [smul_smul, smul_smul, Units.mul_inv, inv_mul_cancel_left₀ x.ne_zero, one_smul,
      sub_sub_cancel, Units.val_inv_eq_inv_val]

/-- The value of the closure of an element of the skein algebra of braids on `n` strands in the
framed HOMFLY skein of the plane: `δ ^ n` times the Ocneanu trace of its image in the Hecke algebra.
The trace is the one with the value `s v⁻¹ / δ` on the generators, so that a positive kink is a
factor `x v⁻¹`.

See more: birman-brendle-braids-survey p.49
See more: lukac-idempotents-hecke-algebra p.4
Convention: unnormalised, so that the circle has the value `δ` and not `1`, and with the framing of the plane. -/
noncomputable def closureValue (x v s : Kˣ) (n : ℕ) :
    Homfly.SkeinAlgebra K (x : K)⁻¹ ((s : K) - (s : K)⁻¹) n →ₗ[K] K :=
  circleValue v s ^ n •
    (HeckeAlgebraB.ocneanuTrace _ _ (s * (v : K)⁻¹ / circleValue v s) n).comp
      (toHecke x s n).toLinearMap

end Published2.HomflyClosure
