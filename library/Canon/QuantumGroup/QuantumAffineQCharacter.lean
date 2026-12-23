/-
The q-characters of finite-dimensional modules over quantum affine algebras.
-/
import Canon.Lemmas.QuantumAffine.MonomialSeries
import Canon.QuantumGroup.QuantumAffineModule
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# q-characters

A monomial in the variables `Y_{i,a}^{±1}` (`i : I`, `a ∈ ℂ^×`) is given by its exponents, a
finitely supported function on `I × ℂˣ`.  Its eigenvalue at `φ^±_{i,±n}` is the coefficient of
`u^{±n}` of the product of the series `q_i (1 - a u / q_i) / (1 - a u q_i)` of its factors.

## Main definitions

* `QuantumAffine.QCharacterRing I`: the Laurent polynomial ring `ℤ[Y_{i,a}^{±1}]`.
* `QuantumAffine.IsDominant`, `QuantumAffine.IsDominantAt`: dominant and `j`-dominant monomials.
* `QuantumAffine.aExponent`: the monomial `A_{i,a}`.
* `QuantumAffine.lWeightSpace V m`: the joint generalised eigenspace of the monomial `m`.
* `QuantumAffine.qCharacter V`: the q-character `∑ dim V_m · m`.
-/

namespace QuantumGroup

namespace QuantumAffine

/-- The ring `ℤ[Y_{i,a}^{±1} : i ∈ I, a ∈ ℂ^×]` of Laurent polynomials, as the group ring of
the exponent vectors of its monomials.

See more: frenkel-reshetikhin-q-characters-representations p.12
See more: frenkel-mukhin-combinatorics-q-characters p.20
Convention: the variables are formal; the monomial of the exponent vector `m` is `AddMonoidAlgebra.single m 1`. -/
abbrev QCharacterRing (I : Type*) : Type _ :=
  AddMonoidAlgebra ℤ (I × ℂˣ →₀ ℤ)

variable {I : Type*}

/-- A monomial, given by its exponents, is dominant when none is negative.

See more: frenkel-mukhin-combinatorics-q-characters p.12 -/
def IsDominant (m : I × ℂˣ →₀ ℤ) : Prop :=
  ∀ x, 0 ≤ m x

/-- A monomial is `j`-dominant when no variable `Y_{j,a}` has a negative exponent.

See more: frenkel-mukhin-combinatorics-q-characters p.25 -/
def IsDominantAt (j : I) (m : I × ℂˣ →₀ ℤ) : Prop :=
  ∀ a, 0 ≤ m (j, a)

variable (C : CartanDatum I) (q : ℂˣ)

/-- The exponent vector of the monomial `A_{i,a}`, with the two variables `Y_{i,a q_i^{±1}}` and,
for `j ≠ i` with `C_{ji} = -s`, the inverses of `Y_{j, a q_j^{2k+1-s}}`, `k < s`.

See more: frenkel-mukhin-combinatorics-q-characters p.12
Convention: the strings are spelled with `q_j`; for coprime symmetrisers and finite type this is the source's formula with powers of `q`, as `C_{ji} < -1` forces `q_j = q`. -/
noncomputable def aExponent [Fintype I] [DecidableEq I] (i : I) (a : ℂˣ) : I × ℂˣ →₀ ℤ :=
  _root_.QuantumAffine.rootExponent (fun i j => C.cartan i j) C.d q i a

/-- The eigenvalue of `φ^s_{i,sn}` attached to a monomial: the coefficient of `u^{sn}` in the
expansion at `u = 0` (for `s = 1`) or at `u = ∞` (for `s = -1`) of the rational function
`q_i^{deg Q_i - deg R_i} Q_i(u/q_i) R_i(u q_i) / (Q_i(u q_i) R_i(u/q_i))`, where the monomial is
`∏ Y_{i,a_{i,r}} ∏ Y_{i,b_{i,s}}⁻¹`, `Q_i = ∏ (1 - a_{i,r} u)` and `R_i = ∏ (1 - b_{i,s} u)`.

See more: frenkel-reshetikhin-q-characters-representations p.12
See more: frenkel-mukhin-combinatorics-q-characters p.20
Convention: the expansion at infinity is the one at zero for the inverted `q` and inverted points. -/
noncomputable def lWeightEigenvalue (m : I × ℂˣ →₀ ℤ) (s : ℤˣ) (i : I) (n : ℕ) : ℂ :=
  PowerSeries.coeff n ((if s = 1 then _root_.QuantumAffine.monomialSeries (qPow C q) i m
    else _root_.QuantumAffine.monomialSeriesInfty (qPow C q) i m).toMul : (PowerSeries ℂ)ˣ)

variable (V : Type*) [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V]

/-- The ℓ-weight space of a monomial `m`: the vectors `v` with a power `p`, the same for all
operators, such that `(φ^±_{i,±n} - γ)^p v = 0` for the eigenvalue `γ` attached to `m` and every
sign, `i` and `n`.

See more: frenkel-mukhin-combinatorics-q-characters p.10
See more: hernandez-kirillov-reshetikhin-conjecture p.7
See more: frenkel-reshetikhin-q-characters-representations p.12
Convention: one power for all the operators at once; on a finite-dimensional module, the setting of the sources, this is the intersection of their generalised eigenspaces. -/
noncomputable def lWeightSpace (m : I × ℂˣ →₀ ℤ) : Submodule ℂ V :=
  ⨆ p : ℕ, ⨅ (s : ℤˣ) (i : I) (n : ℕ), Module.End.genEigenspace
    (Algebra.lsmul ℂ ℂ V (phi C q s i ((s : ℤ) * n))) (lWeightEigenvalue C q m s i n) p

/-- The q-character `∑ dim V_m · m` of a module: each monomial counted with the dimension of its
joint generalised eigenspace.

See more: frenkel-reshetikhin-q-characters-representations p.12
Convention: for finite-dimensional type 1 modules and q not a root of unity, as in the sources; outside that domain an infinite sum or an infinite dimension counts as 0. -/
noncomputable def qCharacter : QCharacterRing I :=
  ∑ᶠ m : I × ℂˣ →₀ ℤ,
    AddMonoidAlgebra.single m (Module.finrank ℂ (lWeightSpace C q V m) : ℤ)

end QuantumAffine

end QuantumGroup
