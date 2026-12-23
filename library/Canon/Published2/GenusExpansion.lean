import Canon.LMOV.Basic

/-!
# Genus expansions with coefficients in a group

The conjecture of Labastida, Mariño, Ooguri and Vafa says that every function `P_B` of a link is a
finite sum of terms `N z ^ (2g - 2) t ^ Q` with integers `N`.  These sums form a group.

## Main definition

* `Published2.GenusExpansion.genusExpansions A`: the group of these sums for numbers `N` in `A`.
-/

namespace Published2.GenusExpansion

open Homfly LMOV

/-- The additive group of the **genus expansions** with coefficients in an additive group `A` of
rational numbers: the finite sums of terms `c * z ^ (2 * g - 2) * a ^ j` in the field `ℚ(a, q)`,
where `c` lies in `A`, `g ≥ 0` and `j` is an integer.  For a ring `A` these are the `A`-linear
combinations of the monomials `z ^ (2 * g - 2) * a ^ j`.

See more: liu-peng-proof-labastida-marino p.3
Convention: `a = t ^ (1 / 2)` and `z = q ^ (1 / 2) - q ^ (-1 / 2)` in the letters of the source, so the half-integral powers of `t` are the integral powers of `a`. -/
noncomputable def genusExpansions (A : AddSubgroup ℚ) : AddSubgroup AQField :=
  AddSubgroup.closure {x | ∃ c ∈ A, ∃ (g : ℕ) (j : ℤ),
    x = algebraMap ℚ AQField c * genusVariable ^ (2 * g - 2 : ℤ) *
      ((AQField.a ^ j : AQFieldˣ) : AQField)}

end Published2.GenusExpansion
