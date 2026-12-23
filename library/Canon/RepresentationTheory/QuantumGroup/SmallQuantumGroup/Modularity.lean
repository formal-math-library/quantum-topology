import Canon.RepresentationTheory.QuantumGroup.SmallQuantumGroup

noncomputable section

open TensorProduct

namespace QuantumGroup

variable {k H : Type*} [Field k] [Ring H] [Algebra k H] {N : ℕ}

/-- The ribbon twist `ν = Σ_n a_n κ⁻¹ bⁿ` of a ribbon structure `κ` (a group-like with `κ² = g`,
the Drinfeld element `g`) on `(H, R)`, `R = Σ_n a_n ⊗ bⁿ`: `mul ∘ (· κ⁻¹ ⊗ id)` applied to `R`.
The source gives this element for `κ = K_{2ρ}` (p. 28); the display numbered (4.3.1) is its
result for `u_q(g)`, on p. 29.
See more: lyubashenko-invariants-mcg, §4.3, prose before formula (4.3.1) (p. 28).
Catalogue: qt-con-explicit-formula-for-the-ribbon-twist-element-in-uq-g. -/
def ribbonTwistOfRMatrix (R : H ⊗[k] H) (κ : Hˣ) : H :=
  LinearMap.mul' k H (TensorProduct.map (LinearMap.mulRight k ((κ⁻¹ : Hˣ) : H)) LinearMap.id R)

/-- The ribbon twist of `u_q(g)` in the PBW basis, formula (4.3.1):
`ν = Σ_{0 ≤ m_β < l_β} ∏_β (q_β - q_β⁻¹)^{m_β} / (m_β)_{q_β⁻²}! ·`
`(∏_β E_β^{m_β}) · R̊'_a R̊''_a K_{-2ρ} · (∏_β K_β^{m_β}) · (∏_β F_β^{m_β})`,
obtained from `ν = Σ_n a_n κ⁻¹ bⁿ`, `R = Σ_n a_n ⊗ bⁿ`, for the unique ribbon structure
`κ = K_{2ρ}` (here `mul' R̊ = Σ_a R̊'_a R̊''_a`). Products over `β` are in the convex order.
The orders `l` are an argument here, linked to `q` by no hypothesis; in the source `l_β` is the
order of `q_β²` (p. 4). Off that value the term is not an object of the page: the sum is empty
when some `l β = 0`, and a coefficient whose factorial `(m_β)_{q_β⁻²}!` vanishes is `0`
(`x / 0 = 0`).
See more: lyubashenko-invariants-mcg, §4.3, formula (4.3.1) (p. 29).
Catalogue: qt-con-explicit-formula-for-the-ribbon-twist-element-in-uq-g. -/
def ribbonTwistPBW (q : Fin N → kˣ) (l : Fin N → ℕ) (e f : Fin N → H) (K : Fin N → Hˣ)
    (R₀ : H ⊗[k] H) (κ : Hˣ) : H :=
  ∑ m : (β : Fin N) → Fin (l β),
    (∏ β, ((q β : k) - ((q β)⁻¹ : kˣ)) ^ (m β : ℕ) / qFactorial (q β ^ (-2 : ℤ)) (m β)) •
      ((List.ofFn fun β => e β ^ (m β : ℕ)).prod * LinearMap.mul' k H R₀ * ((κ⁻¹ : Hˣ) : H) *
        (List.ofFn fun β => (K β : H) ^ (m β : ℕ)).prod *
        (List.ofFn fun β => f β ^ (m β : ℕ)).prod)

variable {G : Type*} [Group G] [Fintype G]

/-- The left integral `δ₊ = Σ_{h ∈ G} h · ∏_β E_β^{l_β - 1}` of the Borel part `u_q(b₊)`.
The orders `l` are an argument here, linked to nothing; in the source `l_β` is the order of
`q_β²`, at least `2` (p. 4). The exponent `l β - 1` is truncated subtraction: at `l β = 0` it is
`0`, the exponent at `l β = 1`; neither value occurs in the source.
See more: lyubashenko-invariants-mcg, p. 32, prose (proof of Proposition 4.5.2) (p. 32).
Catalogue: qt-con-two-sided-integral-of-u-q-g-via-the-drinfeld-double. -/
def borelLeftIntegral (K : G →* Hˣ) (l : Fin N → ℕ) (e : Fin N → H) : H :=
  (∑ h, (K h : H)) * (List.ofFn fun β => e β ^ (l β - 1)).prod

/-- The right integral `ω₋ = ∏_β F_β^{l_β - 1} · Σ_{h ∈ G} h` of the Borel part `u_q(b₋)`.
The orders `l` are an argument here, linked to nothing; in the source `l_β` is the order of
`q_β²`, at least `2` (p. 4). The exponent `l β - 1` is truncated subtraction: at `l β = 0` it is
`0`, the exponent at `l β = 1`; neither value occurs in the source.
See more: lyubashenko-invariants-mcg, p. 32, prose (proof of Proposition 4.5.2) (p. 32).
Catalogue: qt-con-two-sided-integral-of-u-q-g-via-the-drinfeld-double. -/
def borelRightIntegral (K : G →* Hˣ) (l : Fin N → ℕ) (f : Fin N → H) : H :=
  (List.ofFn fun β => f β ^ (l β - 1)).prod * ∑ h, (K h : H)

/-- The two-sided integral `δ = j(δ₊ ω₋) = |G| Σ_{h ∈ G} h · ∏_α E_α^{l_α - 1} · ∏_β F_β^{l_β - 1}`
of `u_q(g)`: the image of the two-sided integral `δ₊ ω₋` of the unimodular double `D(u_q(b₊))`
under the epimorphism `j : D(u_q(b₊)) → u_q(g)`, written out in `u_q(g)`.
The orders `l` are an argument here, linked to nothing; in the source `l_β` is the order of
`q_β²`, at least `2` (p. 4), and `l β - 1` is truncated subtraction (at `l β = 0` it is `0`, as
at `l β = 1`). The source continues the argument over `ℂ`; here `k` is any field, and the term
is `0` when the characteristic of `k` divides `|G|`, a case the source does not consider.
See more: lyubashenko-invariants-mcg, p. 32, prose (proof of Proposition 4.5.2) (p. 32).
Catalogue: qt-con-two-sided-integral-of-u-q-g-via-the-drinfeld-double. -/
def twoSidedIntegral (K : G →* Hˣ) (l : Fin N → ℕ) (e f : Fin N → H) : H :=
  (Fintype.card G : k) • ((∑ h, (K h : H)) * (List.ofFn fun β => e β ^ (l β - 1)).prod *
    (List.ofFn fun β => f β ^ (l β - 1)).prod)

/-- The square `|2G| q^{-(2ρ|2ρ)} = |2G| q^{-4(ρ|ρ)}` of the renormalising prefactor
`√|2G| q^{-2(ρ|ρ)}` of `∫'`, where `2G = {g² : g ∈ G}` and `(2ρ|2ρ) = B twoRho twoRho`. The source
writes this prefactor (p. 33) with the radical standing over `|2G|` alone.
Differences from the page: the page prints the prefactor and not its square. The square is what
the normalisation `(∫' ⊗ ∫')(R¹²R²¹) = 1` of the proof fixes, whose last display is
`(∫ ⊗ ∫)(R¹²R²¹) = (∏_α (q_α - q_α⁻¹)^{l_α - 1} / (l_α - 1)_{q_α⁻²}!)² · (1/|2G|) · q^{(2ρ|2ρ)}`.
The page's values lie in `ℂ`. Here `k` is any field, `q` any unit of `k`, `B` any biadditive
integer form on an abelian group `Q`, `twoRho` any element of `Q` and `A` any finite commutative
group.
See more: lyubashenko-invariants-mcg, Proposition 4.6.2 (p. 33).
Catalogue: qt-con-renormalized-left-integral-on-u-q-g. -/
def renormalizationSquare (A : Type*) [CommGroup A] [Fintype A] [DecidableEq A] {Q : Type*}
    [AddCommGroup Q] (q : kˣ) (B : Q →+ Q →+ ℤ) (twoRho : Q) : k :=
  ((Finset.univ.image fun g : A => g ^ 2).card : k) * ((q ^ (-(B twoRho twoRho)) : kˣ) : k)

/-- The renormalized left integral
`∫' = √|2G| q^{-2(ρ|ρ)} · ∏_α (l_α - 1)_{q_α⁻²}! / (q_α - q_α⁻¹)^{l_α - 1} · ∫` of `u_q(g)`, where
`∫` is the left integral of Proposition 4.5.1: the coordinate functional, in the PBW basis `b`,
of the top monomial `b top = ∏_α E_α^{l_α - 1} · K_{-2ρ} · ∏_β F_β^{l_β - 1}`. The source defines
the renormalized left integral by this formula (p. 33), with the radical standing over `|2G|`
alone. The prefactor `√|2G| q^{-2(ρ|ρ)}` is the datum `s` with
`s² = renormalizationSquare = |2G| q^{-(2ρ|2ρ)}`, the square of the printed prefactor (the page
does not print the square).
Differences from the page: either root `s` is admitted, so `∫'` is fixed only up to the sign of
`s`, and no sign is chosen. The page's `∫'` has values in `ℂ`; here `k` is any field and the data
`q`, `B`, `twoRho`, `qα`, `l`, `b`, `top` are arbitrary. A further item of the page's statement is
not carried over.
See more: lyubashenko-invariants-mcg, Proposition 4.6.2 (p. 33).
Catalogue: qt-con-renormalized-left-integral-on-u-q-g. -/
def renormalizedIntegral (A : Type*) [CommGroup A] [Fintype A] [DecidableEq A] {Q : Type*}
    [AddCommGroup Q] (q : kˣ) (B : Q →+ Q →+ ℤ) (twoRho : Q) (s : k)
    (_hs : s ^ 2 = renormalizationSquare A q B twoRho) (qα : Fin N → kˣ) (l : Fin N → ℕ)
    {ι : Type*} (b : Module.Basis ι k H) (top : ι) : Module.Dual k H :=
  (s * ∏ α, qFactorial (qα α ^ (-2 : ℤ)) (l α - 1) /
    ((qα α : k) - ((qα α)⁻¹ : kˣ)) ^ (l α - 1)) • b.coord top

end QuantumGroup
