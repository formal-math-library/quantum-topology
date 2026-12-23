import Canon.RingTheory.HopfAlgebra.QuantumSLTwo

universe u

namespace QuantumSLTwo

/-- Kashiwara's canonical basis of `O_{q²}(SL(2))`, as Costantino and Lê print it: the set
`{c^l a^m b^n : l, m, n ≥ 0} ∪ {c^l d^m b^n : l, n ≥ 0, m > 0}` of monomials of
`QuantumSLTwo k q`, with `a = gen 0 0`, `b = gen 0 1`, `c = gen 1 0`, `d = gen 1 1`.

The set is the Costantino–Lê report (proof of Proposition 3.10, pdf p. 28) of
[Ka]. Identity with Kashiwara's upper global
basis is a later statement.

The print's hypothesis `R = ℤ[q^{±1/2}]` (pdf p. 19) is dropped: `k` is any commutative ring and
`q` any unit. The library's `q` is the print's `q²`. The name Kashiwara's, and the positivity in
`ℕ[q^{±1}]`, are claimed only at `k = ℤ[T;T⁻¹]`, `q = T⁴`.

The print writes a disjoint union; this is a `Set`, and disjointness, linear independence and
spanning are not claimed here.

See more: costantino-le-stated-skein, §3.9, Proposition 3.10 (proof), pdf p. 28.
Catalogue: qt-def-kashiwara-canonical-basis-of-o-q2-sl2. -/
def kashiwaraBasis (k : Type u) [CommRing k] (q : kˣ) : Set (QuantumSLTwo k q) :=
  {x | (∃ l m n : ℕ, x = gen 1 0 ^ l * gen 0 0 ^ m * gen 0 1 ^ n) ∨
    (∃ l m n : ℕ, 0 < m ∧ x = gen 1 0 ^ l * gen 1 1 ^ m * gen 0 1 ^ n)}

end QuantumSLTwo
