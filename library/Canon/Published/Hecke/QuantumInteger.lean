import Mathlib.Algebra.Field.Basic

/-!
# Quantum integers at a field element and generic parameters

The Hecke algebras of type `A` with the quadratic relation `(T - q) (T + 1) = 0` are studied with
the quantum integers `[d]_q = (q ^ d - 1) / (q - 1)`, which become the integers at `q = 1`. The
algebras behave as the group algebras of the symmetric groups in characteristic zero as long as
no quantum integer other than `[0]_q` vanishes. Such a parameter is called generic: it is not a
root of unity, or it is `1` and the field has characteristic zero.

## Main definitions

* `Published.Hecke.quantumInteger q d`: the quantum integer `[d]_q`, for every integer `d`.
* `Published.Hecke.IsGeneric q`: the parameter `q` is generic.
-/

namespace Published.Hecke

variable {K : Type*} [Field K]

open scoped Classical in
/-- The *quantum integer* `[d]_q = (q ^ d - 1) / (q - 1)` of an integer `d` at an element `q` of a
field, with the value `[d]_1 = d` at `q = 1`. For `d ≥ 0` it is the sum `1 + q + ⋯ + q ^ (d - 1)`,
and `[-d]_q = -q ^ (-d) [d]_q`.

See more: habiro-unified-wrt p.7
See more: habiro-unified-wrt p.7
See more: lyubashenko-invariants-mcg p.4
Convention: `q` is a nonzero element of any field, and the quotient is replaced at `q = 1` by the value `d` of the Laurent polynomial that it equals; at `q = 0`, outside the source's domain, the value is `0` for `d = 0` and `1` for every other `d`. -/
noncomputable def quantumInteger (q : K) (d : ℤ) : K :=
  if q = 1 then (d : K) else (q ^ d - 1) / (q - 1)

/-- An element `q` of a field is *generic*, as the parameter of the Hecke algebras of type `A`
with quadratic relation `(T - q) (T + 1) = 0`, when it is nonzero and the quantum integer `[d]_q`
vanishes for no integer `d` other than `0`. A complex number is generic exactly when it is
nonzero and no root of unity other than `1`.

See more: crampe-d-andecy-fused-braids-centralisers p.14
Convention: the parameter is that of the relation `(T - q) (T + 1) = 0`, which is the square of the parameter of the source's relation `σ² = (q - q⁻¹) σ + 1`; over a field of positive characteristic `1` is not generic. -/
def IsGeneric (q : K) : Prop :=
  q ≠ 0 ∧ ∀ d : ℤ, d ≠ 0 → quantumInteger q d ≠ 0

end Published.Hecke
