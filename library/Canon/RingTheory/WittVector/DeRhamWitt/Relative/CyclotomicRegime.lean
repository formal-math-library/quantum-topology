import Canon.RingTheory.WittVector.DeRhamWitt.Relative

universe u

namespace Ainf

variable {O : Type u} [CommRing O] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : O)]

/-- The regime of BMS §11.1.2 for `ε ∈ O♭`: `O` is `p`-torsion-free; there are `ζ_{p^n} ∈ O`
with `ζ_1 = 1`, `ζ_{p^{n+1}}^p = ζ_{p^n}`, `ζ_p` a root of `1 + X + ⋯ + X^{p-1}` (so primitive),
and `ε = (1, ζ_p, ζ_{p²}, …)`, i.e. the `n`-th coordinate of `ε` in `O/p` is `ζ_{p^n} mod p`;
and `μ = [ε] - 1` is a non-zero-divisor of `A_inf(O)` (the source's asserted consequence, kept
as a field).
See more: bms-integral-padic-hodge, §11.1.2, prose.
Catalogue: nt-not-the-groups-wr-n-d. -/
structure CyclotomicRegime (ε : PreTilt O p) : Prop where
  torsionFree : IsSMulRegular O (p : O)
  roots : ∃ ζ : ℕ → O, ζ 0 = 1 ∧ (∀ n, ζ (n + 1) ^ p = ζ n) ∧
    (∑ i ∈ Finset.range p, ζ 1 ^ i = 0) ∧
    ∀ n, Perfection.coeff (ModP O p) p n ε = Ideal.Quotient.mk _ (ζ n)
  muRegular : IsSMulRegular (Ainf O p) (Ainf.mu ε)

end Ainf
