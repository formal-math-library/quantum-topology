import Canon.RingTheory.WittVector.Big.ArtinHasse
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Nilpotent.Defs

noncomputable section

open MvPolynomial PowerSeries

namespace BigWittVector

/-- The universal polynomials `Δ^{(n)}(X) ∈ W(ℤ[X_1, X_2, …])` of the Witt vector comultiplication,
determined by `w_n(Δ^{(1)}(X), …, Δ^{(n)}(X)) = f_n X`: the `k`-th coordinate inverts the ghost map
twice, `ghostInv(m ↦ ghostInv(d ↦ w_{md}(X))_n)_k`, over `ℚ`, then is read in `ℤ[X]`.
See more: Hazewinkel, Formal Groups and Applications, Definition (17.6.15).
Catalogue: ht-con-the-witt-vector-comultiplication-map-a. -/
def comulPoly (n : ℕ+) : BigWittVector (MvPolynomial ℕ+ ℤ) :=
  ⟨fun k ↦ (bigWittGhostInv (fun m ↦ bigWittGhostInv
    (fun d ↦ bigWittPolynomial ℚ (m * d)) n) k).preimageCoeffs ℤ⟩

/-- The Witt vector comultiplication `Δ_A : W(A) → W(W(A))`,
`Δ_A(a_1, a_2, …) = (Δ^{(1)}(a_1, a_2, …), Δ^{(2)}(a_1, a_2, …), …)`.
See more: Hazewinkel, Formal Groups and Applications, Definition (17.6.15).
Catalogue: ht-con-the-witt-vector-comultiplication-map-a. -/
def comul {A : Type*} [CommRing A] (a : BigWittVector A) : BigWittVector (BigWittVector A) :=
  ⟨fun n ↦ ⟨fun k ↦ aeval a.coeff ((comulPoly n).coeff k)⟩⟩

end BigWittVector

/-- `S(n, m) = {p prime | α_p(m) < α_p(n)}`, the primes to be inverted for `Δ_{n,A,m}`. The source
gives a different description of this set, which agrees with it whenever no prime has
`0 < α_p(m) < α_p(n)` (so in all the source's uses); in general the proof of Lemma (17.6.20)
applies Lemma (17.6.18) with `a_ν = 0` for `ν ∉ N(m)`, which needs `p` inverted whenever
`α_p(m) < α_p(n)` (at `n = 2^∞`, `m = 4` the literal reading gives `S = ∅` and non-integral
polynomials).
See more: Hazewinkel, Formal Groups and Applications, §17.6, unnumbered (immediately after Lemma
17.6.20).
Catalogue: ht-con-universal-polynomials-for-the-relative-witt-vector-comultipl. -/
def Supernatural.primesSdiff (n m : Supernatural) : Set Nat.Primes :=
  {p | m.exponent p < n.exponent p}

/-- `ℤ_(S) = ℤ[p⁻¹ : p ∈ S] ⊆ ℚ`, the rationals whose denominators are products of primes in `S`
(`ℤ_(∅) = ℤ`): Mathlib's `S`-integers `Set.integer` of `ℚ` over `ℤ`, for the height-one primes of
`ℤ` matched with `S` by `Rat.HeightOneSpectrum.primesEquiv`, as a subring.
See more: Hazewinkel, Formal Groups and Applications, §17.6, unnumbered (immediately after Lemma
17.6.20).
Catalogue: ht-con-universal-polynomials-for-the-relative-witt-vector-comultipl. -/
def Rat.invertPrimes (S : Set Nat.Primes) : Subring ℚ :=
  ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ) ⁻¹' S).integer ℚ).toSubring

namespace SupernaturalWittVector

open scoped Classical in
/-- The universal polynomials `Δ_{n,m}(ν)(X) ∈ W_m(ℤ_(S)[X])`, `ν ∈ N(n)`, `S = S(n, m)`: the
coordinate `k ∈ N(m)` is `ghostInv(μ ↦ ghostInv(d ↦ [d ∈ N(m)] w_{μd}(X))_ν)_k` over `ℚ`, read in
`ℤ_(S)[X]`, so that `w_ν ∘ Δ_{n,A,m}` is `0` for `ν ∉ N(m)` and `f_ν` for `ν ∈ N(m)`.
See more: Hazewinkel, Formal Groups and Applications, §17.6, unnumbered (immediately after Lemma
17.6.20).
Catalogue: ht-con-universal-polynomials-for-the-relative-witt-vector-comultipl. -/
def relComulPoly (n m : Supernatural) (ν : n.divisors) :
    SupernaturalWittVector m (MvPolynomial ℕ+ (Rat.invertPrimes (n.primesSdiff m))) :=
  ⟨fun k ↦ (bigWittGhostInv (fun μ ↦ bigWittGhostInv
    (fun d ↦ if d ∈ m.divisors then bigWittPolynomial ℚ (μ * d) else 0) ν) k).preimageCoeffs _⟩

/-- The relative comultiplication `Δ_{n,A,m} : W_n(A) → W_n(W_m(A))` of a `ℤ_(S)`-algebra `A`,
`Δ_{n,A,m}(a) = (Δ_{n,m}(ν)(a))_{ν ∈ N(n)}`, `a` evaluated through its extension by zero. The
extension is invisible, and this is the source's `Δ_{n,A,m}`, exactly when `μν ∈ N(n)` for all
`μ ∈ N(m)`, `ν ∈ N(n) ∩ N(m)`. Without that condition the map defined here is not additive in
general (e.g. `n = m = 2`; `n = 1`, `m = 2`).
See more: Hazewinkel, Formal Groups and Applications, §17.6, unnumbered (immediately after Lemma
17.6.20).
Catalogue: ht-con-universal-polynomials-for-the-relative-witt-vector-comultipl. -/
def relComul (n m : Supernatural) {A : Type*} [CommRing A]
    [Algebra (Rat.invertPrimes (n.primesSdiff m)) A] (a : SupernaturalWittVector n A) :
    SupernaturalWittVector n (SupernaturalWittVector m A) :=
  ⟨fun ν ↦ ⟨fun k ↦ aeval a.lift.coeff ((relComulPoly n m ν).coeff k)⟩⟩

end SupernaturalWittVector

namespace BigWittVector

variable (B : Type*) [CommRing B]

/-- `Ŵ(B) = {(b_1, b_2, …) ∈ W(B) | b_i nilpotent for all i, b_i = 0 for almost all i}`.
See more: Hazewinkel, Formal Groups and Applications, (37.5.2).
Catalogue: ht-def-the-subfunctor-of-nilpotent-almost-everywhere-zero-witt-vect. -/
def nilpotentFinite : Set (BigWittVector B) :=
  {b | (∀ i, IsNilpotent (b.coeff i)) ∧ (Function.support b.coeff).Finite}

end BigWittVector

/-- `Â(B) ⊆ Λ(B)`, the polynomials `1 + a_1 t + ⋯ + a_s t^s` with every `a_i` nilpotent, the
counterpart of `Ŵ(B)` under `E`.
See more: Hazewinkel, Formal Groups and Applications, (37.5.2).
Catalogue: ht-def-the-subfunctor-of-nilpotent-almost-everywhere-zero-witt-vect. -/
def PowerSeries.lambdaNilpotentPoly (B : Type*) [CommRing B] : Set (Lambda B) :=
  {f | (∀ n, n ≠ 0 → IsNilpotent (coeff n ((f : B⟦X⟧ˣ) : B⟦X⟧))) ∧
    (Function.support fun n ↦ coeff n ((f : B⟦X⟧ˣ) : B⟦X⟧)).Finite}

namespace BigWittVector

variable {B : Type*} [CommRing B]

/-- The pairing `(a, b) = E(a · b; 1)` of `a ∈ W(B)` and `b ∈ Ŵ(B)`: the polynomial `E(a · b)`
evaluated at `t = 1`, i.e. the (finite) sum of its coefficients, an element `1 + x` of `G_m(B)`.
Total in `b`; it is the source's pairing for `b ∈ Ŵ(B)`.
See more: Hazewinkel, Formal Groups and Applications, (37.5.3)-(37.5.4).
Catalogue: ht-con-the-pairing-between-witt-vectors-and-the-subfunctor. -/
def pairing (a b : BigWittVector B) : B :=
  ∑ᶠ n, PowerSeries.coeff n ((exponential (a * b) : B⟦X⟧ˣ) : B⟦X⟧)

/-- The functor morphism `φ_a : Ŵ_B → G_{m,B}` of `a ∈ W(B)`: `φ_a(c) = (a, c)` for `c ∈ Ŵ(B')`,
`B'` a `B`-algebra, `a` read in `W(B')`.
See more: Hazewinkel, Formal Groups and Applications, (37.5.3)-(37.5.4).
Catalogue: ht-con-the-pairing-between-witt-vectors-and-the-subfunctor. -/
def pairingLeft (a : BigWittVector B) (B' : Type*) [CommRing B'] [Algebra B B']
    (c : nilpotentFinite B') : B' :=
  pairing ⟨fun n ↦ algebraMap B B' (a.coeff n)⟩ (c : BigWittVector B')

/-- The map `χ : Ŵ(B) → Alg_B Ab(W_B, G_{m,B})`, `χ_b(c) = (c, b)` for `c ∈ W(B')`, `B'` a
`B`-algebra, `b` read in `Ŵ(B')`.
See more: Hazewinkel, Formal Groups and Applications, (37.5.7).
Catalogue: ht-con-the-dual-pairing-map-chi-on-w. -/
def pairingRight (b : nilpotentFinite B) (B' : Type*) [CommRing B'] [Algebra B B']
    (c : BigWittVector B') : B' :=
  pairing c ⟨fun n ↦ algebraMap B B' ((b : BigWittVector B).coeff n)⟩

end BigWittVector
