/-
The generating series of the Euler characteristics of punctual Hilbert schemes of a plane curve
germ.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.PlaneCurve.NestedHilbert
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.LaurentSeries

/-!
# Generating series of punctual Hilbert schemes

Oblomkov and Shende attach to a plane curve germ two series in `q` with coefficients in
`ℤ[a, a⁻¹]`.  The first integrates `(1 - a²)^m(I)` against the Euler characteristic over the
punctual Hilbert schemes, `m(I)` being the minimal number of generators of the ideal `I`; the
second sums the Euler characteristics of the nested punctual Hilbert schemes.  The colength
`l` is counted by `q^(2l)`.

## Main definitions

* `PlaneCurve.generatorCount f I`: the dimension of `I/𝔪I`.
* `PlaneCurve.generatorStratum f l r`: the ideals of colength `l` with `r` generators.
* `PlaneCurve.hilbertSeries f`: `∑ q^(2l) ∫ (1 - a²)^m dχ`.
* `PlaneCurve.nestedHilbertSeries f`: `∑ q^(2l) (-a²)^m χ(C^{[l ≤ l+m]})`.
-/

open LaurentPolynomial (T)

namespace PlaneCurve

/-- The dimension over `ℂ` of `I/𝔪I` for an ideal `I` of the local ring of a germ: by Nakayama's
lemma, the minimal number of generators of an ideal of finite colength. -/
noncomputable def generatorCount (f : convergentSeries) (I : Ideal (LocalRing f)) : ℕ :=
  Module.finrank ℂ (I ⧸ (maximalIdeal f • ⊤ : Submodule (LocalRing f) I))

/-- The points of the punctual Hilbert scheme of `l` points, the case `m = 0` of the nested one,
whose ideal needs exactly `r` generators, with the topology of the scheme. -/
def generatorStratum (f : convergentSeries) (l r : ℕ) : Set (nestedHilbertSpace f l 0) :=
  {W | ∃ p ∈ nestedPairs f l 0,
    truncate f (l + 0) p.1 = W.1.1.toSubmodule ∧ generatorCount f p.1 = r}

/-- The series `Z_{C,p}` of the germ `C` of `f = 0`: the sum over `l` of `q^(2l)` times the
weighted Euler characteristic of `(1 - a²)^m` over the punctual Hilbert scheme of `l` points,
`m` the number of generators of the ideal.  The weighted Euler characteristic is the sum over
`r` of `(1 - a²)^r χ(m⁻¹(r))`.

See more: maulik-stable-pairs-homfly p.2
Convention: the page's variables `v`, `s` are `a`, `q`; the strata carry the classical topology and `χ` is the topological Euler characteristic, as on the page; `m` is read as `dim I/𝔪I`. -/
noncomputable def hilbertSeries (f : convergentSeries) : LaurentSeries (LaurentPolynomial ℤ) :=
  HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℤ) (PowerSeries.mk fun n =>
    if Even n then
      ∑ᶠ r : ℕ, (AlgebraicTopology.eulerCharacteristic (generatorStratum f (n / 2) r) : LaurentPolynomial ℤ)
        * (1 - T 2) ^ r
    else 0)

/-- The series of the nested punctual Hilbert schemes of the germ `C` of `f = 0`: the sum over
`l` and `m` of `q^(2l) (-a²)^m χ(C^{[l ≤ l+m]})`.

See more: ors-hilbert-scheme-plane p.3
Convention: `χ` is the topological Euler characteristic; for each `l` only finitely many `m` give a non-empty scheme, as `m` is at most the number of generators of the larger ideal. -/
noncomputable def nestedHilbertSeries (f : convergentSeries) :
    LaurentSeries (LaurentPolynomial ℤ) :=
  HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℤ) (PowerSeries.mk fun n =>
    if Even n then
      ∑ᶠ m : ℕ, (AlgebraicTopology.eulerCharacteristic (nestedHilbertSpace f (n / 2) m) : LaurentPolynomial ℤ)
        * (-T 2) ^ m
    else 0)

end PlaneCurve
