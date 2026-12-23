import Canon.RingTheory.WittVector.Big.HopfAlgebra

noncomputable section

/-- A supernatural (Steinitz) number `n = ∏_p p^{α_p}`, recorded by its exponents
`α_p ∈ ℕ ∪ {∞}`, one for every prime `p`, with no finiteness condition.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.1).
Catalogue: ht-def-supernatural-number. -/
@[ext] structure Supernatural where
  /-- The exponent `α_p` of the prime `p`. -/
  exponent : Nat.Primes → ℕ∞

namespace Supernatural

/-- Divisibility of supernatural numbers: `m ∣ n` iff `α_p(m) ≤ α_p(n)` for every prime `p`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.1).
Catalogue: ht-def-supernatural-number. -/
instance : Dvd Supernatural := ⟨fun m n ↦ ∀ p, m.exponent p ≤ n.exponent p⟩

/-- A positive integer `m` regarded as a supernatural number, `α_p = v_p(m)`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.1).
Catalogue: ht-def-supernatural-number. -/
def ofPNat (m : ℕ+) : Supernatural := ⟨fun p ↦ (m : ℕ).factorization p⟩

/-- The supernatural number `p^∞`: exponent `∞` at `p` and `0` at every other prime.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.1).
Catalogue: ht-def-supernatural-number. -/
def primePowInfty (p : Nat.Primes) : Supernatural := ⟨fun q ↦ if q = p then ⊤ else 0⟩

/-- `N(n) = {m ≥ 1 | v_p(m) ≤ α_p for all primes p}`, the finite divisors of `n`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.1).
Catalogue: ht-def-supernatural-number. -/
def divisors (n : Supernatural) : Set ℕ+ :=
  {m | ∀ p : Nat.Primes, ((m : ℕ).factorization p : ℕ∞) ≤ n.exponent p}

/-- The quotient `n / m` of a supernatural number by a positive integer,
`α_p(n / m) = α_p(n) − v_p(m)` in `ℕ∞` (truncated, with `∞ − k = ∞`, so `p^∞ / p = p^∞`); it is
the source's `n/m` when `m ∣ n`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
def divPNat (n : Supernatural) (m : ℕ+) : Supernatural :=
  ⟨fun p ↦ n.exponent p - (m : ℕ).factorization p⟩

/-- `n / m` is `Supernatural.divPNat n m`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
instance : HDiv Supernatural ℕ+ Supernatural := ⟨divPNat⟩

end Supernatural

namespace BigWittVector

/-- `a_S(A) = {a ∈ W(A) | a_d = 0 for all d ∈ S}`, the Witt vectors vanishing on `S ⊆ ℕ+`.
See more: Hazewinkel, Formal Groups and Applications, (17.4.2).
Catalogue: ht-def-the-ideal-a-n-a-of-w-a. -/
def vanishingIdeal (S : Set ℕ+) (A : Type*) [Zero A] : Set (BigWittVector A) :=
  {a | ∀ d ∈ S, a.coeff d = 0}

/-- `a^n(A) = {(a_1, a_2, …) ∈ W(A) | a_d = 0 for every d ∈ N(n)}`.
See more: Hazewinkel, Formal Groups and Applications, (17.4.2).
Catalogue: ht-def-the-ideal-a-n-a-of-w-a. -/
def supernaturalIdeal (n : Supernatural) (A : Type*) [Zero A] : Set (BigWittVector A) :=
  vanishingIdeal n.divisors A

/-- `ā_n(A) = {(a_1, a_2, …) ∈ W(A) | a_i = 0 for i ≤ n}`, the kernel of truncation to length `n`.
See more: Hazewinkel, Formal Groups and Applications, Caveat (17.4.6), Remarks (17.4.7).
Catalogue: ht-def-truncated-witt-vectors. -/
def truncIdeal (n : ℕ) (A : Type*) [Zero A] : Set (BigWittVector A) :=
  vanishingIdeal {d | (d : ℕ) ≤ n} A

/-- The `S`-coordinates `(a_d)_{d ∈ S}` of Witt vectors with the operations of `W(A)` projected
along `e_S`; the common carrier of `W_n(A)` (`S = N(n)`) and `W̄_n(A)` (`S = {1, …, n}`). It is
`W(A)/a_S(A)` only for `S` closed under divisors (as `N(n)` and `{1, …, n}` are); for any other
`S` it is only the `S`-coordinates carrying the projected operations, not a quotient of `W(A)`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
@[ext] structure QuotientOn (S : Set ℕ+) (A : Type*) where
  /-- The coordinate `a_d`, `d ∈ S`. -/
  coeff : S → A

namespace QuotientOn

variable {S : Set ℕ+} {A : Type*}

/-- The canonical projection `e_S : W(A) → W(A)/a_S(A)`, `a ↦ (a_d)_{d ∈ S}` (`e_n` for `N(n)`).
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
def project (S : Set ℕ+) (a : BigWittVector A) : QuotientOn S A := ⟨fun d ↦ a.coeff d⟩

open scoped Classical in
/-- The representative in `W(A)` of `x`: its coordinates on `S`, and `0` off `S`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
def lift [Zero A] (x : QuotientOn S A) : BigWittVector A :=
  ⟨fun d ↦ if h : d ∈ S then x.coeff ⟨d, h⟩ else 0⟩

/-- The restriction `W(A)/a_S(A) → W(A)/a_T(A)` for `T ⊆ S` (`e_{n,m}` for `m ∣ n`).
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
def restrict {T : Set ℕ+} (h : T ⊆ S) (x : QuotientOn S A) : QuotientOn T A :=
  ⟨fun d ↦ x.coeff ⟨d, h d.2⟩⟩

/-- The map `W_S(φ)` induced by a ring homomorphism `φ : A → B`, coordinatewise.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
def map {B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (x : QuotientOn S A) :
    QuotientOn S B :=
  ⟨fun d ↦ φ (x.coeff d)⟩

variable [CommRing A]

/-- `0 = e_S(0)`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
instance : Zero (QuotientOn S A) := ⟨project S 0⟩

/-- `1 = e_S(1)`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
instance : One (QuotientOn S A) := ⟨project S 1⟩

/-- `x + y = e_S(ẋ + ẏ)`, the Witt sum of the representatives.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
instance : Add (QuotientOn S A) := ⟨fun x y ↦ project S (x.lift + y.lift)⟩

/-- `x · y = e_S(ẋ · ẏ)`, the Witt product of the representatives.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
instance : Mul (QuotientOn S A) := ⟨fun x y ↦ project S (x.lift * y.lift)⟩

/-- `−x = e_S(−ẋ)`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
instance : Neg (QuotientOn S A) := ⟨fun x ↦ project S (-x.lift)⟩

end QuotientOn

end BigWittVector

open BigWittVector

/-- The ring of Witt vectors `W_n(A) = W(A)/a^n(A)` of a supernatural number `n`, on its
coordinates `(a_d)_{d ∈ N(n)}`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
abbrev SupernaturalWittVector (n : Supernatural) (A : Type*) := QuotientOn n.divisors A

namespace SupernaturalWittVector

variable {A : Type*}

/-- The projection `e_{n,m} : W_n(A) → W_m(A)` for `m ∣ n`, using `N(m) ⊆ N(n)`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
def proj {m n : Supernatural} (h : m ∣ n) :
    SupernaturalWittVector n A → SupernaturalWittVector m A :=
  QuotientOn.restrict fun _ hd p ↦ (hd p).trans (h p)

/-- The Teichmüller map `τ : A → W_n(A)`, `τ(a) = (b_d)_{d ∈ N(n)}` with `b_1 = a` and `b_d = 0`
for `d ≠ 1`.
See more: Hazewinkel, Formal Groups and Applications, Teichmuller mapping (17.4.8).
Catalogue: ht-def-teichmuller-representative. -/
def teichmuller [Zero A] (n : Supernatural) (a : A) : SupernaturalWittVector n A :=
  QuotientOn.project _ ⟨fun d ↦ if d = 1 then a else 0⟩

/-- The Frobenius `f_m : W_n(A) → W_{n/m}(A)`, `x ↦ e_{n/m}(f_m ẋ)` for Hazewinkel's `f_m` on
`W(A)`. For `m ∣ n` it is the ring homomorphism induced by `f_m(a^n(A)) ⊆ a^{n/m}(A)`, an
endomorphism of `W_n(A)` when `α_p(n) = ∞` for every prime `p ∣ m`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
def frobenius [CommRing A] {n : Supernatural} (m : ℕ+) (x : SupernaturalWittVector n A) :
    SupernaturalWittVector (n / m) A :=
  QuotientOn.project _ (BigWittVector.frobenius m x.lift)

/-- The Verschiebung `V_m : W_n(A) → W_n(A)`, `x ↦ e_n(V_m ẋ)` for Hazewinkel's `V_m` on `W(A)`;
the additive endomorphism induced by `V_m(a^n(A)) ⊆ a^n(A)`, zero unless `m ∈ N(n)`.
See more: Hazewinkel, Formal Groups and Applications, Definitions (17.4.4).
Catalogue: ht-def-generalized-supernatural-witt-vectors. -/
def verschiebung [CommRing A] {n : Supernatural} (m : ℕ+) (x : SupernaturalWittVector n A) :
    SupernaturalWittVector n A :=
  QuotientOn.project _ (BigWittVector.verschiebung m x.lift)

end SupernaturalWittVector

/-- The truncated Witt vectors `W̄_n(A) = W(A)/ā_n(A)` of length `n ∈ ℕ`, on their coordinates
`(a_1, …, a_n)`; not `W_n(A)` of `n` regarded as a supernatural number.
See more: Hazewinkel, Formal Groups and Applications, Caveat (17.4.6), Remarks (17.4.7).
Catalogue: ht-def-truncated-witt-vectors. -/
abbrev TruncatedBigWittVector (n : ℕ) (A : Type*) := QuotientOn {d : ℕ+ | (d : ℕ) ≤ n} A

/-- The natural surjection `W̄_n(A) → W̄_m(A)` for `m ≤ n`.
See more: Hazewinkel, Formal Groups and Applications, Caveat (17.4.6), Remarks (17.4.7).
Catalogue: ht-def-truncated-witt-vectors. -/
def TruncatedBigWittVector.proj {A : Type*} {m n : ℕ} (h : m ≤ n) :
    TruncatedBigWittVector n A → TruncatedBigWittVector m A :=
  QuotientOn.restrict fun _ hd ↦ by simp only [Set.mem_ofPred_eq] at hd ⊢; omega

end
