import Canon.Lemmas.Links2.QuantumTorus.Mutation

/-!
# Mutation automorphisms of the skew field of fractions of a quantum torus

The automorphisms of the skew field of fractions of a quantum torus by which Berenstein and
Zelevinsky mutate toric frames and quantum seeds, and those by which Fock and Goncharov glue
quantum tori, the conjugations by the quantum dilogarithm of a generator.

## Main definitions

* `Published2.QuantumTorus.mutation`: the automorphism `ρ_{b, ε}` of a lattice vector `b` and a
  sign `ε`.
* `Published2.QuantumTorus.dilogConjugation`: the conjugation by the quantum dilogarithm of the
  generator of a lattice vector `b`.

The tests in `Canon.Published2.QuantumTorus.Mutation.Sanity` give their values on all generators
and their inverses, and the mutations of toric frames and of cluster coordinates in terms of them.
-/

namespace Published2.QuantumTorus

open Skein Skein.QuantumTorus

/-- The **mutation automorphism** `ρ_{b, ε}` of the skew field of fractions of the quantum torus of
a lattice `L` with a skew-symmetric form `ω`, for a vector `b` outside the kernel of `ω` and a
sign `ε`.  Let `d` be the least positive value of `ω b`.  Then `ρ_{b, ε}` is the automorphism that
fixes the generator `X ^ a` when `ω b a = 0` and sends it to `X ^ a + X ^ (a + ε b)` when
`ω b a = -d`.  There is exactly one such automorphism.

See more: berenstein-zelevinsky-quantum-cluster p.8
Convention: the ground ring is any commutative domain `R` with a unit `v` in the part of `q ^ (1 / 2)`, the source's case being `ℤ[q ^ (± 1 / 2)]`, and automorphisms are those of `R`-algebras; `L` is any commutative group with unique sums, the source's case being a lattice of finite rank. -/
noncomputable def mutation {R : Type*} [CommRing R] [IsDomain R] (v : Rˣ) {L : Type*}
    [AddCommGroup L] [UniqueSums L] {ω : L →+ L →+ ℤ} (hω : ∀ a c, ω a c = -ω c a) {b : L}
    (hb : ω b ≠ 0) (ε : ℤˣ) : FractionField R v ω ≃ₐ[R] FractionField R v ω :=
  Exists.choose (p := fun ρ : FractionField R v ω ≃ₐ[R] FractionField R v ω => ∀ a : L,
      (ω b a = 0 → ρ (toFractionField v ω (e v ω a)) = toFractionField v ω (e v ω a)) ∧
      (IsLeast {n : ℤ | 0 < n ∧ n ∈ Set.range (ω b)} (-ω b a) →
        ρ (toFractionField v ω (e v ω a)) =
          toFractionField v ω (e v ω a) + toFractionField v ω (e v ω (a + (ε : ℤ) • b))))
    (existsUnique_mutation hω hb ε).exists

/-- The **conjugation by the quantum dilogarithm** `Ad Ψ(X ^ b)` of the skew field of fractions of
the quantum torus of a lattice `L` with a skew-symmetric form `ω`, for a vector `b` and a positive
integer `m` that divides all values of `ω b`.  The quantum dilogarithm is the power series
`Ψ(x) = ∏ (1 + p ^ (2 k - 1) x)⁻¹`, the product over `k ≥ 1`, with the parameter `p = v ^ m`.
Conjugation by `Ψ(X ^ b)` is the automorphism that sends the generator `X ^ a` with
`ω a b = -(r m)`, `r ≥ 0`, to `X ^ a (1 + p X ^ b) (1 + p ^ 3 X ^ b) ⋯ (1 + p ^ (2 r - 1) X ^ b)`.
There is exactly one such automorphism.  For the vector `b = e k` of a seed, the quantum mutation in the direction `k`
has it as its automorphism part.

See more: fock-goncharov-cluster-ensembles p.34; fock-goncharov-cluster-ensembles p.35
Convention: given by its values on generators, as `Ψ(X ^ b)` is no element of the skew field; `ω` is `N` times the source's form `(·, ·)`, whose values are multiples of `1 / N`; the unit `v` of the commutative domain `R` is `q ^ (1 / N)`, and `m = N / d k` for the multiplier `d k`, so `p = q ^ (1 / d k)`. -/
noncomputable def dilogConjugation {R : Type*} [CommRing R] [IsDomain R] (v : Rˣ) {L : Type*}
    [AddCommGroup L] [UniqueSums L] {ω : L →+ L →+ ℤ} (hω : ∀ a c, ω a c = -ω c a) (b : L) {m : ℕ}
    (hm0 : 0 < m) (hm : ∀ a, (m : ℤ) ∣ ω b a) : FractionField R v ω ≃ₐ[R] FractionField R v ω :=
  Exists.choose (p := fun μ : FractionField R v ω ≃ₐ[R] FractionField R v ω => ∀ (a : L) (r : ℕ),
      ω a b = -(r * m) → μ (toFractionField v ω (e v ω a)) = toFractionField v ω (e v ω a) *
        ((List.range r).map fun k : ℕ => (1 : FractionField R v ω) +
          (v : R) ^ (m * (2 * k + 1)) • toFractionField v ω (e v ω b)).prod)
    (existsUnique_dilogConjugation hω b hm0 hm).exists

end Published2.QuantumTorus
