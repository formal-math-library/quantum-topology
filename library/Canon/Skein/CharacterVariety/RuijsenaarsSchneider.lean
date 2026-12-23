import Canon.AlgebraicTopology.FactorizationHomology.QuantumReduction
import Canon.AlgebraicTopology.FactorizationHomology.HarishChandra

noncomputable section

open MvPolynomial

namespace Matrix.GeneralLinearGroup

variable (N k : Type*) [Fintype N] [DecidableEq N] [Field k]

/-- Almost-commuting matrices: pairs `(A, B)` of invertible matrices whose commutator
`A B A⁻¹ B⁻¹` differs from the scalar matrix `t` by a matrix of rank exactly one.
See more: bzbj-quantum-character-varieties, §1.5, unnumbered, p. 9.
Catalogue: qt-def-almost-commuting-matrices. -/
def almostCommuting (t : kˣ) : Set (GL N k × GL N k) :=
  {AB | (((AB.1 * AB.2 * AB.1⁻¹ * AB.2⁻¹ : GL N k) : Matrix N N k) - (t : k) • 1).rank = 1}

/-- The set of orbits of almost-commuting pairs under simultaneous conjugation
`(A, B) ~ (g A g⁻¹, g B g⁻¹)`, `g ∈ GL_N(k)`: a bare quotient set of `k`-points, not the
mirabolic character variety of the torus (the GIT quotient, which differs from it when `t` is a
root of unity or `k` is not algebraically closed, and is not defined here).
See more: bzbj-quantum-character-varieties, §1.5, unnumbered, p. 9.
Catalogue: qt-def-almost-commuting-matrices. -/
def AlmostCommutingSpace (t : kˣ) : Type _ :=
  Quotient (Setoid.comap (Subtype.val : almostCommuting N k t → GL N k × GL N k)
    (MulAction.orbitRel (ConjAct (GL N k)) (GL N k × GL N k)))

/-- The orbit of an almost-commuting pair under simultaneous conjugation.
See more: bzbj-quantum-character-varieties, §1.5, unnumbered, p. 9.
Catalogue: qt-def-almost-commuting-matrices. -/
def AlmostCommutingSpace.mk (t : kˣ) (AB : almostCommuting N k t) : AlmostCommutingSpace N k t :=
  Quotient.mk _ AB

end Matrix.GeneralLinearGroup

namespace RuijsenaarsSchneider

variable (n : ℕ) (k : Type*) [Field k]

/-- The functions inverted on the regular phase space `T^*(kˣ)ⁿ_reg`: the positions `x_i`, the
momenta `p_i` and the differences `x_i - x_j`, `i ≠ j` (`Sum.inl i ↦ x_i`, `Sum.inr i ↦ p_i`).
See more: bzbj-quantum-character-varieties, §1.5, unnumbered, p. 9.
Catalogue: qt-def-trigonometric-ruijsenaars-schneider-system. -/
def denominators : Submonoid (MvPolynomial (Fin n ⊕ Fin n) k) :=
  Submonoid.closure (Set.range (fun i => X (Sum.inl i)) ∪ Set.range (fun i => X (Sum.inr i)) ∪
    {d | ∃ i j, i ≠ j ∧ d = X (Sum.inl i) - X (Sum.inl j)})

/-- The coordinate ring of the phase space `T^*(kˣ)ⁿ_reg` of the `n`-particle trigonometric
Ruijsenaars–Schneider system: `k[x^{±1}, p^{±1}, (x_i - x_j)⁻¹]`.
See more: bzbj-quantum-character-varieties, §1.5, unnumbered, p. 9.
Catalogue: qt-def-trigonometric-ruijsenaars-schneider-system. -/
abbrev CoordinateRing : Type _ := Localization (denominators n k)

variable {n k}

/-- The position `x_i` of the `i`-th particle, a coordinate function on the phase space.
See more: bzbj-quantum-character-varieties, §1.5, unnumbered, p. 9.
Catalogue: qt-def-trigonometric-ruijsenaars-schneider-system. -/
def position (i : Fin n) : CoordinateRing n k :=
  algebraMap (MvPolynomial (Fin n ⊕ Fin n) k) _ (X (Sum.inl i))

/-- The (multiplicative) momentum `p_i` of the `i`-th particle.
See more: bzbj-quantum-character-varieties, §1.5, unnumbered, p. 9.
Catalogue: qt-def-trigonometric-ruijsenaars-schneider-system. -/
def momentum (i : Fin n) : CoordinateRing n k :=
  algebraMap (MvPolynomial (Fin n ⊕ Fin n) k) _ (X (Sum.inr i))

/-- `(x_i - x_j)⁻¹` for `i ≠ j` (and `0` for `i = j`, never used).
See more: bzbj-quantum-character-varieties, §1.5, unnumbered, p. 9.
Catalogue: qt-def-trigonometric-ruijsenaars-schneider-system. -/
def positionDiffInv (i j : Fin n) : CoordinateRing n k :=
  if h : i = j then 0 else
    IsLocalization.mk' (CoordinateRing n k) (1 : MvPolynomial (Fin n ⊕ Fin n) k)
      (⟨X (Sum.inl i) - X (Sum.inl j), Submonoid.subset_closure (Or.inr ⟨i, j, h, rfl⟩)⟩ :
        denominators n k)

/-- The `r`-th trigonometric Ruijsenaars–Schneider Hamiltonian
`H_r = Σ_{|I| = r} Π_{i ∈ I, j ∉ I} (t x_i - x_j)/(x_i - x_j) · Π_{i ∈ I} p_i`.
See more: bzbj-quantum-character-varieties, §1.5, unnumbered, p. 9.
Catalogue: qt-def-trigonometric-ruijsenaars-schneider-system. -/
def hamiltonian (t : k) (r : ℕ) : CoordinateRing n k :=
  ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
    (∏ i ∈ I, ∏ j ∈ Iᶜ, (algebraMap k _ t * position i - position j) * positionDiffInv i j) *
      ∏ i ∈ I, momentum i

end RuijsenaarsSchneider

open RuijsenaarsSchneider in
/-- The trigonometric Ruijsenaars–Schneider system with `n` particles and coupling `t`: the phase
space `T^*(kˣ)ⁿ_reg` with the log-canonical Poisson bracket `{x_i, p_j} = δ_ij x_i p_j`,
`{x_i, x_j} = {p_i, p_j} = 0`, and the Hamiltonians `RuijsenaarsSchneider.hamiltonian t r`.
See more: bzbj-quantum-character-varieties, §1.5, unnumbered, p. 9.
Catalogue: qt-def-trigonometric-ruijsenaars-schneider-system. -/
structure TrigonometricRuijsenaarsSchneider (n : ℕ) (k : Type*) [Field k] (t : k) where
  /-- The Poisson bracket on the coordinate ring of the phase space. -/
  poisson : PoissonAlgebra k (CoordinateRing n k)
  bracket_position_momentum (i j : Fin n) : poisson.bracket (position i) (momentum j) =
    if i = j then position i * momentum j else 0
  bracket_position_position (i j : Fin n) : poisson.bracket (position i) (position j) = 0
  bracket_momentum_momentum (i j : Fin n) : poisson.bracket (momentum i) (momentum j) = 0

namespace TrigonometricRuijsenaarsSchneider

variable {n : ℕ} {k : Type*} [Field k] {t : k}

/-- The Hamiltonians `H_r` of the system, `r = 0, …, n` (`H_r = 0` for `r > n`).
See more: bzbj-quantum-character-varieties, §1.5, unnumbered, p. 9.
Catalogue: qt-def-trigonometric-ruijsenaars-schneider-system. -/
def hamiltonians (_S : TrigonometricRuijsenaarsSchneider n k t) (r : ℕ) :
    RuijsenaarsSchneider.CoordinateRing n k :=
  RuijsenaarsSchneider.hamiltonian t r

end TrigonometricRuijsenaarsSchneider
