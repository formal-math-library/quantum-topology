/-
The untwisted quantum affine algebra in Drinfeld's new realisation.
-/
import Canon.QuantumGroup.CartanDatum
import Canon.QuantumGroup.QNumber
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Quantum affine algebras in Drinfeld's new realisation

For a Cartan datum `C` on `I` and a nonzero complex number `q`, with `q_i = q ^ d_i`, the algebra
`QuantumGroup.QuantumAffine C q` is the complex algebra on the generators

* `x^±_{i,r}` (`i : I`, `r : ℤ`): `QuantumAffine.x C q s i r`, the sign being `s : ℤˣ`;
* `h_{i,r}` (`i : I`, `r : ℤ`, `r ≠ 0`): `QuantumAffine.h C q i r`;
* `k_i^{±1}`: `QuantumAffine.k C q s i`;
* `c^{±1/2}`: `QuantumAffine.cHalf C q s`, central;

with Drinfeld's relations, in which the elements `φ^±_{i,n}` (`QuantumAffine.phi C q s i n`) are
the coefficients of `k_i^{±1} exp (±(q_i - q_i⁻¹) ∑_{m ≥ 1} h_{i,±m} u^{±m})`.

When `C` is the Cartan datum of a simple Lie algebra `𝔤` and `q` is not a root of unity, this is the
untwisted quantum affine algebra `U_q(ĝ)` of Drinfeld and Jimbo, without derivation, with a square
root `c^{1/2}` of its central element adjoined.  The quotient by `c^{1/2} = 1` is the quantum loop
algebra.
-/

namespace QuantumGroup

namespace QuantumAffine

/-- The generators of the quantum affine algebra: `x^s_{i,r}`, `h_{i,r}` with `r ≠ 0`, `k_i^s`
and `c^{s/2}`, for a sign `s`. -/
abbrev Gen (I : Type*) : Type _ :=
  (ℤˣ × I × ℤ) ⊕ (I × {r : ℤ // r ≠ 0}) ⊕ (ℤˣ × I) ⊕ ℤˣ

variable {I : Type*} (C : CartanDatum I) (q : ℂˣ)

/-- The number `q_i = q ^ d_i`. -/
def qPow (i : I) : ℂˣ :=
  q ^ C.d i

/-- The free generator `x^s_{i,r}`. -/
def freeX (s : ℤˣ) (i : I) (r : ℤ) : FreeAlgebra ℂ (Gen I) :=
  FreeAlgebra.ι ℂ (Sum.inl (s, i, r))

/-- The free generator `h_{i,r}`. -/
def freeH (i : I) (r : {r : ℤ // r ≠ 0}) : FreeAlgebra ℂ (Gen I) :=
  FreeAlgebra.ι ℂ (Sum.inr (Sum.inl (i, r)))

/-- The free generator `k_i^s`. -/
def freeK (s : ℤˣ) (i : I) : FreeAlgebra ℂ (Gen I) :=
  FreeAlgebra.ι ℂ (Sum.inr (Sum.inr (Sum.inl (s, i))))

/-- The free generator `c^{s/2}`. -/
def freeC (s : ℤˣ) : FreeAlgebra ℂ (Gen I) :=
  FreeAlgebra.ι ℂ (Sum.inr (Sum.inr (Sum.inr s)))

/-- The power `c^{n/2}` of the free central generator, `n` an integer. -/
def freeCPow (n : ℤ) : FreeAlgebra ℂ (Gen I) :=
  if 0 ≤ n then freeC 1 ^ n.toNat else freeC (-1) ^ (-n).toNat

/-- The coefficient of `u ^ n` in `exp (∑_{m ≥ 1} a m • u ^ m)`: the sum over `l ≤ n` of `1 / l!`
times the coefficient of `u ^ n` in the `l`-th power of the series. -/
noncomputable def expCoeff {A : Type*} [Ring A] [Algebra ℂ A] (a : ℕ → A) (n : ℕ) : A :=
  ∑ l ∈ Finset.range (n + 1), (l.factorial : ℂ)⁻¹ •
    PowerSeries.coeff n ((PowerSeries.mk fun m => if m = 0 then 0 else a m) ^ l)

/-- The coefficient `φ^s_{i,n}` in the free algebra: zero for `s n < 0`, and otherwise the
coefficient of `u ^ n` in `k_i^s exp (s (q_i - q_i⁻¹) ∑_{m ≥ 1} h_{i,s m} u ^ (s m))`. -/
noncomputable def freePhi (s : ℤˣ) (i : I) (n : ℤ) : FreeAlgebra ℂ (Gen I) :=
  if 0 ≤ (s : ℤ) * n then
    freeK s i * expCoeff (fun m : ℕ =>
        if hm : m = 0 then 0
        else (((s : ℤ) : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))) •
          freeH i ⟨(s : ℤ) * m, mul_ne_zero s.ne_zero (Nat.cast_ne_zero.2 hm)⟩)
      ((s : ℤ) * n).toNat
  else 0

/-- The left side of the Drinfeld–Serre relation for `i`, `j`, a sequence `r` of length `m` and
an integer `l`: the sum over permutations `π` and over `t ≤ m` of `(-1)^t [m choose t]_{q_i}`
times `x_{i,r(π 1)} ⋯ x_{i,r(π t)} x_{j,l} x_{i,r(π (t+1))} ⋯ x_{i,r(π m)}`. -/
noncomputable def freeSerre (s : ℤˣ) (i j : I) {m : ℕ} (r : Fin m → ℤ) (l : ℤ) :
    FreeAlgebra ℂ (Gen I) :=
  ∑ π : Equiv.Perm (Fin m), ∑ t ∈ Finset.range (m + 1),
    ((-1 : ℂ) ^ t * qBinomial (qPow C q i) m t) •
      (((List.ofFn fun p => freeX s i (r (π p))).take t).prod * freeX s j l *
        ((List.ofFn fun p => freeX s i (r (π p))).drop t).prod)

/-- The defining relations of the quantum affine algebra in Drinfeld's new realisation:
`Rel C q u v` says that `u = v` is one of them. -/
def Rel (u v : FreeAlgebra ℂ (Gen I)) : Prop :=
  (∃ s : ℤˣ, u = freeC s * freeC (-s) ∧ v = 1) ∨
  (∃ g : Gen I, u = freeC 1 * FreeAlgebra.ι ℂ g ∧ v = FreeAlgebra.ι ℂ g * freeC 1) ∨
  (∃ (s : ℤˣ) (i : I), u = freeK s i * freeK (-s) i ∧ v = 1) ∨
  (∃ i j : I, u = freeK 1 i * freeK 1 j ∧ v = freeK 1 j * freeK 1 i) ∨
  (∃ (i j : I) (r : {r : ℤ // r ≠ 0}), u = freeK 1 i * freeH j r ∧
    v = freeH j r * freeK 1 i) ∨
  (∃ (s : ℤˣ) (i j : I) (r : ℤ), u = freeK 1 i * freeX s j r ∧
    v = ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (freeX s j r * freeK 1 i)) ∨
  (∃ (i j : I) (r t : {r : ℤ // r ≠ 0}), u = freeH i r * freeH j t - freeH j t * freeH i r ∧
    v = if (r : ℤ) + t = 0 then
      (((r : ℤ) : ℂ)⁻¹ * qInt (qPow C q i) ((r : ℤ) * C.cartan i j) *
          ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ))⁻¹) •
        (freeCPow (2 * (r : ℤ)) - freeCPow (-(2 * (r : ℤ))))
      else 0) ∨
  (∃ (s : ℤˣ) (i j : I) (r : {r : ℤ // r ≠ 0}) (l : ℤ),
    u = freeH i r * freeX s j l - freeX s j l * freeH i r ∧
    v = (((s : ℤ) : ℂ) * ((r : ℤ) : ℂ)⁻¹ * qInt (qPow C q i) ((r : ℤ) * C.cartan i j)) •
      (freeCPow (-((s : ℤ) * |(r : ℤ)|)) * freeX s j (r + l))) ∨
  (∃ (s : ℤˣ) (i j : I) (r l : ℤ),
    u = freeX s i (r + 1) * freeX s j l -
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (freeX s j l * freeX s i (r + 1)) ∧
    v = ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (freeX s i r * freeX s j (l + 1)) -
      freeX s j (l + 1) * freeX s i r) ∨
  (∃ (i : I) (r l : ℤ), u = freeX 1 i r * freeX (-1) i l - freeX (-1) i l * freeX 1 i r ∧
    v = ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
      (freeCPow (r - l) * freePhi C q 1 i (r + l) -
        freeCPow (l - r) * freePhi C q (-1) i (r + l))) ∨
  (∃ (i j : I) (r l : ℤ), i ≠ j ∧
    u = freeX 1 i r * freeX (-1) j l - freeX (-1) j l * freeX 1 i r ∧ v = 0) ∨
  (∃ (s : ℤˣ) (i j : I) (r : Fin (C.serreExp i j) → ℤ) (l : ℤ), i ≠ j ∧
    u = freeSerre C q s i j r l ∧ v = 0)

end QuantumAffine

/-- The untwisted quantum affine algebra of a Cartan datum, without derivation, in Drinfeld's
new realisation, with a square root `c^{1/2}` of its central element adjoined.  With
`q_i = q ^ d_i`, it is the complex algebra with generators `x^±_{i,r}` (`r : ℤ`), `h_{i,r}`
(`r ≠ 0`), `k_i^{±1}` and central `c^{±1/2}`, subject to

* `k_i`, `k_j` and all `h_{j,r}` commute, and `k_i x^±_{j,r} = q_i^{±a_ij} x^±_{j,r} k_i`;
* `[h_{i,r}, h_{j,t}] = δ_{r,-t} r⁻¹ [r a_ij]_{q_i} (c^r - c^{-r}) / (q_j - q_j⁻¹)`;
* `[h_{i,r}, x^±_{j,l}] = ± r⁻¹ [r a_ij]_{q_i} c^{∓|r|/2} x^±_{j,r+l}`;
* `x^±_{i,r+1} x^±_{j,l} - q_i^{±a_ij} x^±_{j,l} x^±_{i,r+1} =
  q_i^{±a_ij} x^±_{i,r} x^±_{j,l+1} - x^±_{j,l+1} x^±_{i,r}`;
* `[x^+_{i,r}, x^-_{j,l}] = δ_ij (c^{(r-l)/2} φ^+_{i,r+l} - c^{(l-r)/2} φ^-_{i,r+l}) /
  (q_i - q_i⁻¹)`;
* the Drinfeld–Serre relations for `i ≠ j`.

For simple `𝔤` and `q` no root of unity the algebra `U_q(ĝ)` of Drinfeld and Jimbo embeds, and `1`
and `c^{1/2}` are a basis over it.  The relation of the `h_{i,r}` with each other, not listed by
Chari and Pressley, follows.

See more: chari-a-n-pressley-quantum-affine-algebras p.7
See more: hernandez-kirillov-reshetikhin-conjecture p.6
Convention: c^{1/2} is adjoined to U_q(ĝ), as in A_q. The exponential in φ has the factor q_i - q_i⁻¹, the h-x relation [r a_ij]_{q_i}, as Chari–Pressley; Hernandez's h_{i,r} is ours times (q_i - q_i⁻¹)/(q - q⁻¹). Any Cartan datum and q (sources: finite simple type, q no root of unity); an inverse of zero is 0. -/
def QuantumAffine {I : Type*} (C : CartanDatum I) (q : ℂˣ) : Type _ :=
  RingQuot (QuantumAffine.Rel C q)
deriving Ring, Algebra ℂ

namespace QuantumAffine

variable {I : Type*} (C : CartanDatum I) (q : ℂˣ)

/-- The quotient map from the free algebra on the generators. -/
noncomputable def mk : FreeAlgebra ℂ (Gen I) →ₐ[ℂ] QuantumAffine C q :=
  RingQuot.mkAlgHom ℂ (Rel C q)

/-- The generator `x^s_{i,r}`: `x^+_{i,r}` for `s = 1` and `x^-_{i,r}` for `s = -1`. -/
noncomputable def x (s : ℤˣ) (i : I) (r : ℤ) : QuantumAffine C q :=
  mk C q (freeX s i r)

/-- The generator `h_{i,r}`, `r ≠ 0`. -/
noncomputable def h (i : I) (r : {r : ℤ // r ≠ 0}) : QuantumAffine C q :=
  mk C q (freeH i r)

/-- The generator `k_i^s`: `k_i` for `s = 1` and `k_i⁻¹` for `s = -1`. -/
noncomputable def k (s : ℤˣ) (i : I) : QuantumAffine C q :=
  mk C q (freeK s i)

/-- The central generator `c^{s/2}`. -/
noncomputable def cHalf (s : ℤˣ) : QuantumAffine C q :=
  mk C q (freeC s)

/-- The power `c^{n/2}` of the central generator, `n` an integer. -/
noncomputable def cHalfPow (n : ℤ) : QuantumAffine C q :=
  mk C q (freeCPow n)

/-- The Cartan–Drinfeld element `φ^s_{i,n}`: zero for `s n < 0`, and otherwise the coefficient of
`u ^ n` in `k_i^s exp (s (q_i - q_i⁻¹) ∑_{m ≥ 1} h_{i,s m} u ^ (s m))`.  In particular
`φ^±_{i,0} = k_i^{±1}`.

See more: chari-a-n-pressley-quantum-affine-algebras p.7
See more: hernandez-kirillov-reshetikhin-conjecture p.6 -/
noncomputable def phi (s : ℤˣ) (i : I) (n : ℤ) : QuantumAffine C q :=
  mk C q (freePhi C q s i n)

end QuantumAffine

end QuantumGroup
