import Canon.Lemmas.TambaraYamagami.Bicharacter
import Canon.TambaraYamagami.Datum
import Mathlib.Algebra.NeZero

/-!
# The diagonal Tambara–Yamagami datum of the Klein four-group

The Klein four-group, written as the pairs of integers modulo two, has the symmetric
non-degenerate bicharacter `χ(x, y) = (-1) ^ (x₁ y₁ + x₂ y₂)`, over every field in which `2 ≠ 0`.
With the square root `1 / 2` of `1 / 4` it is the datum of a Tambara–Yamagami category with four
invertible simple objects and one simple object of dimension two.

## Main definitions

* `Published3.TambaraYamagami.kleinDatum k`: this datum.
-/

universe v

namespace Published3.TambaraYamagami

open _root_.TambaraYamagami (Datum formBicharacter signChar signChar_eq_one_iff)

/-- The parameters `(χ, τ)` of a Tambara–Yamagami category over the Klein four-group `ℤ/2 × ℤ/2`
given by the diagonal bicharacter `χ(x, y) = (-1) ^ (x₁ y₁ + x₂ y₂)` and the scalar `τ = 1 / 2`.
The field `k` is any field in which `2 ≠ 0`.

See more: standard textbooks -/
def kleinDatum (k : Type v) [Field k] [NeZero (2 : k)] :
    Datum k (Multiplicative (ZMod 2 × ZMod 2)) where
  χ := formBicharacter (fun x y => x.1 * y.1 + x.2 * y.2)
    (fun x x' y => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun x y y' => by simp only [Prod.fst_add, Prod.snd_add]; ring) (signChar k)
  symm a b := by
    change signChar k _ = signChar k _
    congr 1
    ring
  nondegenerate a ha := by
    have h1 := (signChar_eq_one_iff two_ne_zero _).1 (ha (Multiplicative.ofAdd (1, 0)))
    have h2 := (signChar_eq_one_iff two_ne_zero _).1 (ha (Multiplicative.ofAdd (0, 1)))
    simp only [toAdd_ofAdd, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact Multiplicative.toAdd.injective (Prod.ext (by assumption) (by assumption))
  τ := 1 / 2
  tau_sq := by
    rw [Fintype.card_multiplicative, Fintype.card_prod, ZMod.card]
    have h : (2 : k) ≠ 0 := two_ne_zero
    push_cast
    field_simp
    norm_num

end Published3.TambaraYamagami
