/-
The elements `x_{p,q}` of the skein module of the solid torus.
-/
import Canon.Skein.SolidTorus

/-!
# The elements `x_{p,q}` of the skein module of the solid torus

Frohman and Gelca define, in the Kauffman bracket skein module of the solid torus, elements
`x_{p,q}` for all integers `p` and `q`.  For a fixed `q` they first give elements `y_{p,q}` by
two starting values and a three-term recurrence in `p`, in which the curve `(1, 0)` of the
boundary torus acts, and then put `x_{p,q} = t^(-pq) y_{p,q}`.  They prove that `x_{p,q}` is the
class of the curve `(p, q)_T` of the torus pushed into the solid torus.

## Main definitions

* `Skein.longitudeRecurrence R A u₀ u₁`: the sequence with `u_{n+2} = α · u_{n+1} - u_n`.
* `Skein.solidTorusY R A p q`: the element `y_{p,q}`.
* `Skein.solidTorusX R A p q`: the element `x_{p,q}`.
-/

namespace Skein

open QuantumTorus

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The sequence `u₀, u₁, u₂, …` in the skein module of the solid torus with the two given
first terms and with `u_{n+2} = α · u_{n+1} - u_n` for all `n`, where `α = (1, 0)_T` is the
longitude in the skein algebra of the torus, acting from the left. -/
noncomputable def longitudeRecurrence (u₀ u₁ : SolidTorusSkein R A) : ℕ → SolidTorusSkein R A
  | 0 => u₀
  | 1 => u₁
  | n + 2 => threaded A detForm (1, 0) • longitudeRecurrence u₀ u₁ (n + 1)
      - longitudeRecurrence u₀ u₁ n

/-- The elements `y_{p,q}` of the skein module of the solid torus, for integers `p` and `q`.
The starting values are `y_{0,q} = (-A²)^q + (-A⁻²)^q`, a multiple of the empty link, and
`y_{1,q} = (-A⁻²)^q (1, 0)`, a multiple of the class of the longitude.  The recurrence
`y_{p,q} = α · y_{p-1,q} - y_{p-2,q}` holds for every integer `p`: for `p ≥ 0` the element
`y_{p,q}` is the term of index `p` of the sequence that starts with `y_{0,q}, y_{1,q}`, and for
`p < 0`, where the recurrence is run downward as `y_{p-2,q} = α · y_{p-1,q} - y_{p,q}`, it is
the term of index `1 - p` of the sequence that starts with `y_{1,q}, y_{0,q}`. -/
noncomputable def solidTorusY (p q : ℤ) : SolidTorusSkein R A :=
  if 0 ≤ p then
    longitudeRecurrence R A
      (((((-A ^ 2) ^ q : Rˣ) : R) + (((-A⁻¹ ^ 2) ^ q : Rˣ) : R)) • SolidTorusSkein.mk R A 1)
      ((((-A⁻¹ ^ 2) ^ q : Rˣ) : R) • SolidTorusSkein.mk R A (threaded A detForm (1, 0)))
      p.toNat
  else
    longitudeRecurrence R A
      ((((-A⁻¹ ^ 2) ^ q : Rˣ) : R) • SolidTorusSkein.mk R A (threaded A detForm (1, 0)))
      (((((-A ^ 2) ^ q : Rˣ) : R) + (((-A⁻¹ ^ 2) ^ q : Rˣ) : R)) • SolidTorusSkein.mk R A 1)
      (1 - p).toNat

/-- The elements `x_{p,q}` of the Kauffman bracket skein module of the solid torus, for integers
`p` and `q`.  The boundary torus is marked so that the curve `(0, 1)` bounds a meridian disc and
the curve `(1, 0)` is isotopic in the solid torus to the curve `α` that goes once around it.
The skein algebra of the torus acts from the left on the skein module of the solid torus, and
`α ·` is the action of the curve `(1, 0)`.  For a fixed `q`, elements `y_{p,q}` are given for
all integers `p` by the starting values `y_{0,q} = (-t²)^q + (-t⁻²)^q`, a multiple of the empty
link, and `y_{1,q} = (-t⁻²)^q (1, 0)`, and by the recurrence
`y_{p,q} = α · y_{p-1,q} - y_{p-2,q}` for every integer `p`, run upward for `p ≥ 2` and downward
for `p < 0`.  Then `x_{p,q} = t^(-pq) y_{p,q}`.

See more: frohman-gelca-torus p.8
Convention: any commutative ring `R` and unit `A` stand for `ℂ` and the non-zero number `t`; the skein module of the solid torus is `Skein.SolidTorusSkein`, a module over the skein algebra of the torus in which `(1, 0)_T` is the longitude and the meridian `(0, 1)_T` acts on the empty link as a scalar; `y_{1,q}` has the factor `(-t⁻²)^q`, not the `(-t⁻³)^q` printed in the source. -/
noncomputable def solidTorusX (p q : ℤ) : SolidTorusSkein R A :=
  ((A ^ (-(p * q)) : Rˣ) : R) • solidTorusY R A p q

end Skein
