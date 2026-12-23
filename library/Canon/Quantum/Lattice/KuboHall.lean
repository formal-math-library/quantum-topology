/-
The Hall conductance of a gapped ground state in infinite volume, by the Kubo formula.
-/
import Canon.Lemmas.FurtherTheory.StateInequalities
import Canon.Quantum.Lattice.QuasiLocal
import Canon.Quantum.Lattice.SpectralFlow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Asymptotics.Defs

/-!
# The Kubo formula in infinite volume

A lattice system with an on-site charge and a gapped ground state has a Hall conductance: the
currents through the boundaries of two half planes, averaged in time against a filter that inverts
the Liouvillian outside the gap, are commuted and evaluated in the state.

## Main definitions

* `Quantum.Lattice.regionCharge`: the charge of a finite set of sites.
* `Quantum.Lattice.IsChargeAction`: the action of `U(1)` by the charges of the sites.
* `Quantum.Lattice.IsDynamics`: the dynamics of an interaction on the quasi-local algebra.
* `Quantum.Lattice.IsGappedGroundState`: the unique ground state with a gap.
* `Quantum.Lattice.HasBulkGap`: a ground state with a bulk gap, possibly degenerate.
* `Quantum.Lattice.IsGapFilter`: the time filters at a gap.
* `Quantum.Lattice.filteredEvolution`: the average of the evolution against a filter.
* `Quantum.Lattice.boundaryCurrent`: the current of a term through the boundary of a region.
* `Quantum.Lattice.kuboSummand`: one summand of the double series of the Kubo formula.
* `Quantum.Lattice.hallConductance`: the sum of the double series at two half planes of `ℤ²`.
-/

open Filter Topology MeasureTheory Asymptotics ComplexOrder

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]

/-- The charge `Q_X` of a finite set `X` of sites in the quasi-local algebra `A`: the sum over the
sites `j` of `X` of the images of the on-site charges `Q j` under the embeddings of the one-site
algebras.

See more: standard notion (Bachmann–Bols–De Roeck–Fraas 2018, Quantization of conductance in gapped interacting systems)
Convention: the embeddings are those of a quasi-local algebra, compatible with `a ↦ a ⊗ 1`, so the sum is the image of the charge operator of the volume `X`. -/
noncomputable def regionCharge {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}
    (_hι : IsQuasiLocalAlgebra d ι) (Q : ∀ j : V, VolumeOp d {j}) (X : Finset V) : A :=
  ∑ j ∈ X, ι {j} (Q j)

/-- `ρ` is the action of `U(1)` on the quasi-local algebra by the on-site charges `Q j`, which are
self-adjoint with integer eigenvalues: a one-parameter group of automorphisms of period `2 π` that
on the elements of a finite volume `X` is the conjugation by `exp (i φ Q_X)`.

See more: standard notion (Bachmann–Bols–De Roeck–Fraas 2018, Quantization of conductance in gapped interacting systems, on-site U(1) symmetry)
See more: kapustin-fidkowski-local-commuting-projector p.3
Convention: the group `U(1)` is the real line modulo `2 π`, acting with `exp (i φ Q)` on the left; invariance of an interaction is no part of the action. -/
structure IsChargeAction {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra d ι) (Q : ∀ j : V, VolumeOp d {j})
    (ρ : ℝ → (A ≃⋆ₐ[ℂ] A)) : Prop where
  /-- The charges are self-adjoint. -/
  isSelfAdjoint : ∀ j, IsSelfAdjoint (Q j)
  /-- Their eigenvalues are integers. -/
  spectrum_int : ∀ j, ∀ z ∈ spectrum ℂ (Q j), ∃ n : ℤ, z = n
  /-- It is a group: `ρ (s + t) = ρ s ∘ ρ t`. -/
  apply_add : ∀ (s t : ℝ) (a : A), ρ (s + t) a = ρ s (ρ t a)
  /-- It has the period `2 π`. -/
  periodic : ∀ (φ : ℝ) (a : A), ρ (φ + 2 * Real.pi) a = ρ φ a
  /-- On the elements of a volume it is the conjugation by the exponential of its charge. -/
  apply_local : ∀ (φ : ℝ) (X : Finset V) (a : VolumeOp d X),
    ρ φ (ι X a) = NormedSpace.exp ((Complex.I * φ) • regionCharge hι Q X) * ι X a *
      NormedSpace.exp (-((Complex.I * φ) • regionCharge hι Q X))

/-- `τ` is the dynamics of the self-adjoint interaction `Φ` on the quasi-local algebra of `ι`: a
one-parameter group of its automorphisms, continuous on every element, which on a local element is
the norm limit along the finite volumes of `exp (i t H_Λ) a exp (-i t H_Λ)`.  For bounded
interactions of short range these are the groups with the generator `a ↦ i ∑ [Φ Y, a]` on local
elements: `ComparisonTheorems.BulkGap.isDynamics_iff_hasDerivAt`.

Original citation: Bratteli, Robinson, Operator Algebras and Quantum Statistical Mechanics 2.
See more: standard notion (Naaijkens, Quantum Spin Systems on Infinite Lattices, arXiv:1311.2717, Theorem
3.3.12)
Convention: the Heisenberg picture with `exp (i t H)` on the left; `atTop` orders the volumes by inclusion. -/
structure IsDynamics (ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A)
    (Φ : ∀ X : Finset V, VolumeOp d X) (τ : ℝ → (A ≃⋆ₐ[ℂ] A)) : Prop where
  /-- The embeddings make `A` the quasi-local algebra. -/
  isQuasiLocalAlgebra : IsQuasiLocalAlgebra d ι
  /-- The terms are self-adjoint, so the finite-volume evolutions are unitary. -/
  isSelfAdjoint : ∀ X, IsSelfAdjoint (Φ X)
  /-- It is a group: `τ (s + t) = τ s ∘ τ t`. -/
  apply_add : ∀ (s t : ℝ) (a : A), τ (s + t) a = τ s (τ t a)
  /-- It is continuous on every element. -/
  continuous : ∀ a : A, Continuous fun t => τ t a
  /-- On local elements it is the limit of the finite-volume evolutions. -/
  tendsto : ∀ (t : ℝ) (X : Finset V) (a : VolumeOp d X),
    Tendsto (fun Λ => NormedSpace.exp ((Complex.I * t) • ι Λ (volumeHamiltonian Φ Λ)) * ι X a *
      NormedSpace.exp (-((Complex.I * t) • ι Λ (volumeHamiltonian Φ Λ)))) atTop (𝓝 (τ t (ι X a)))

/-- The state `ω` is the unique gapped ground state of the interaction `Φ`, with gap `γ > 0`: it
is a ground state, there is no other one, and `ω (a* δ a) ≥ γ (ω (a* a) - |ω a|²)` for every local
`a`, where `δ a = [H, a]`.  In the representation of `ω` the inequality says that the generator of
the dynamics has the value `0` only on the multiples of the cyclic vector and nothing else below
`γ`: for bounded interactions of finite range a unique ground state is gapped exactly when the
spectrum of this operator lies in `{0} ∪ [γ, ∞)`, by
`Checks.Quantum.isGappedGroundState_iff_spectrum`.

See more: standard notion (Moon–Ogata 2020, Automorphic equivalence within gapped phases in the bulk)
Convention: the gap is the inequality on local elements, which follows from a spectral gap of the generator in the representation of the state and gives it back when these elements form a core. -/
structure IsGappedGroundState (ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A)
    (Φ : ∀ X : Finset V, VolumeOp d X) (ω : A →ₗ[ℂ] ℂ) (γ : ℝ) : Prop where
  /-- It is a ground state. -/
  isGroundState : IsGroundState ι Φ ω
  /-- The gap is positive. -/
  pos : 0 < γ
  /-- It is the only ground state. -/
  unique : ∀ φ : A →ₗ[ℂ] ℂ, IsGroundState ι Φ φ → φ = ω
  /-- The energy above the state is at least `γ` times the variance. -/
  le_apply : ∀ (X : Finset V) (a : VolumeOp d X) (b : A),
    Tendsto (fun Λ => ι Λ (volumeHamiltonian Φ Λ) * ι X a - ι X a * ι Λ (volumeHamiltonian Φ Λ))
      atTop (𝓝 b) →
    γ * ((ω (star (ι X a) * ι X a)).re - ‖ω (ι X a)‖ ^ 2) ≤ (ω (star (ι X a) * b)).re

/-- The ground state `ψ` of the interaction `Φ` has the bulk gap `γ > 0`: in its representation the
Hamiltonian `H` has no spectrum strictly between `0` and `γ`, written on local elements `a` as
`γ ψ (a* δ a) ≤ ψ ((δ a)* δ a)`, that is `γ H ≤ H²`, with `δ a = [H, a]`.  The eigenvalue `0` may be
degenerate.  For bounded interactions of finite range this is the gap in the spectrum of the bulk
Hamiltonian, by `ComparisonTheorems.BulkGap.hasSpectralGap_iff_hasBulkGap`.

See more: standard notion (Nachtergaele–Sims–Young 2022, Quasi-locality bounds for quantum lattice systems II, the bulk gap)
Convention: the gap is the inequality on local elements, which follows from spectrum in `{0} ∪ [γ, ∞)` and gives it back when these elements form a core; a number below a bulk gap is again one; neither uniqueness of `ψ` nor a simple eigenvalue `0` is asked. -/
structure HasBulkGap (ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A)
    (Φ : ∀ X : Finset V, VolumeOp d X) (ψ : A →ₗ[ℂ] ℂ) (γ : ℝ) : Prop where
  /-- It is a ground state. -/
  isGroundState : IsGroundState ι Φ ψ
  /-- The gap is positive. -/
  pos : 0 < γ
  /-- The generator has nothing between `0` and `γ`: its square is at least `γ` times itself. -/
  mul_re_le : ∀ (X : Finset V) (a : VolumeOp d X) (b : A),
    Tendsto (fun Λ => ι Λ (volumeHamiltonian Φ Λ) * ι X a - ι X a * ι Λ (volumeHamiltonian Φ Λ))
      atTop (𝓝 b) →
    γ * (ψ (star (ι X a) * b)).re ≤ (ψ (star b * b)).re

/-- A ground state above which the energy is at least `γ` times the variance has the bulk gap `γ`:
the expectation of `δ a` vanishes, so by Cauchy–Schwarz the square of the energy is at most the
variance times the square of the current. -/
theorem IsGroundState.hasBulkGap {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}
    {Φ : ∀ X : Finset V, VolumeOp d X} {ψ : A →ₗ[ℂ] ℂ} {γ : ℝ} (hg : IsGroundState ι Φ ψ)
    (h0 : 0 < γ) (h : ∀ (X : Finset V) (a : VolumeOp d X) (b : A),
      Tendsto (fun Λ => ι Λ (volumeHamiltonian Φ Λ) * ι X a - ι X a * ι Λ (volumeHamiltonian Φ Λ))
        atTop (𝓝 b) →
      γ * ((ψ (star (ι X a) * ι X a)).re - ‖ψ (ι X a)‖ ^ 2) ≤ (ψ (star (ι X a) * b)).re) :
    HasBulkGap ι Φ ψ γ := by
  refine ⟨hg, h0, fun X a b hb => ?_⟩
  have hs := hg.isState
  have hb0 : ψ b = 0 :=
    FurtherTheory.eq_zero_of_forall_nonneg (x := ψ (star (ι X a) * b)) fun c => by
      obtain ⟨b', hb', hp⟩ := hg.nonneg X (a + c • 1)
      rw [tendsto_nhds_unique hb' (hb.congr fun Λ => ?_), map_add (ι X), map_smul (ι X),
        map_one (ι X), star_add, star_smul, star_one, add_mul, smul_mul_assoc, one_mul, map_add,
        map_smul, smul_eq_mul] at hp
      · exact hp
      · simp only [map_add, map_smul, map_one, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
          mul_one, one_mul]
        abel
  obtain ⟨c, hc, hpos⟩ := hg.nonneg X a
  rw [tendsto_nhds_unique hc hb] at hpos
  have hv := h X a b hb
  have hcs := FurtherTheory.sq_re_apply_star_mul_le hs (ι X a - ψ (ι X a) • 1) b
  rw [FurtherTheory.apply_star_mul_self_sub hs, star_sub, star_smul, star_one, sub_mul,
    smul_mul_assoc, one_mul, map_sub, map_smul, hb0, smul_zero, sub_zero] at hcs
  have hw : 0 ≤ (ψ (star b * b)).re :=
    (Complex.nonneg_iff.1 (hs.apply_star_mul_self_nonneg b)).1
  rcases (Complex.nonneg_iff.1 hpos).1.eq_or_lt with he | hlt
  · rw [← he, mul_zero]; exact hw
  · refine le_of_mul_le_mul_left ?_ hlt
    nlinarith [mul_le_mul_of_nonneg_left hcs h0.le, mul_le_mul_of_nonneg_right hv hw]

/-- A unique gapped ground state has its gap as a bulk gap. -/
theorem IsGappedGroundState.hasBulkGap {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}
    {Φ : ∀ X : Finset V, VolumeOp d X} {ψ : A →ₗ[ℂ] ℂ} {γ : ℝ}
    (h : IsGappedGroundState ι Φ ψ γ) : HasBulkGap ι Φ ψ γ :=
  h.isGroundState.hasBulkGap h.pos h.le_apply

/-- The real function `W` is a filter at the gap `γ`, a weight of the Kubo formula in infinite
volume: it is integrable, decays at infinity faster than every inverse power, and its transform
`∫ W t exp (i ω t) dt` is `i / ω` for `γ ≤ |ω|`.
Then `F = i W` is a filter of exact quasi-adiabatic continuation: its transform is `-1 / ω` outside
the gap and smooth, and it may be taken odd. For `γ > 0` these are, up to null sets, the tail
integrals `W_γ` of the weights of the spectral flow that have all moments.

See more: standard notion (Bachmann–Bols–De Roeck–Fraas 2018, Quantization of conductance in gapped interacting systems)
See more: bmns-automorphic-equivalence-within p.8; bmns-automorphic-equivalence-within p.6
See more: bhm-topological-quantum-order p.24
Convention: sources differ, BBDF's class: no oddness (bhm's restriction for Hermiticity, given here by real `W`); properties, not bmns's formula: wider, but for `γ > 0` (meant) its all-moment `W_γ` a.e.; decay at large `|t|` only; transform `i/ω` for `γ ≤ |ω|` against `exp(iωt)` (`iW`: `-1/ω`). -/
structure IsGapFilter (γ : ℝ) (W : ℝ → ℝ) : Prop where
  /-- It is integrable. -/
  integrable : Integrable W
  /-- It decays faster than every inverse power. -/
  decay : ∀ n : ℕ, W =O[cocompact ℝ] fun t => (|t| ^ n)⁻¹
  /-- Outside the gap its transform is `i / ω`. -/
  transform : ∀ ω : ℝ, γ ≤ |ω| →
    ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * t) = Complex.I / ω

/-- The average `∫ W t • τ t a dt` of the evolution of `a` against the filter `W`.

See more: standard notion (Bachmann–Bols–De Roeck–Fraas 2018, Quantization of conductance in gapped interacting systems)
Convention: a Bochner integral, meant for integrable `W` and continuous isometric `τ`; otherwise it may be the default value `0`. -/
noncomputable def filteredEvolution (τ : ℝ → (A ≃⋆ₐ[ℂ] A)) (W : ℝ → ℝ) (a : A) : A :=
  ∫ t, (W t : ℂ) • τ t a

open scoped Classical in
/-- The current `i [Φ Z, Q_{Z ∩ S}]` of the term on `Z` through the boundary of the region `S`.
The currents of the terms of a finite volume add up to `i [H, Q_S]`, the rate of change of the
charge of `S`: `Quantum.Lattice.sum_boundaryCurrent`.

See more: standard notion (Bachmann–Bols–De Roeck–Fraas 2018, Quantization of conductance in gapped interacting systems)
Convention: the charge inside the commutator is that of the part of `Z` in `S`, on the right of the term. -/
noncomputable def boundaryCurrent {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra d ι) (Φ : ∀ X : Finset V, VolumeOp d X) (Q : ∀ j : V, VolumeOp d {j})
    (S : Set V) (Z : Finset V) : A :=
  Complex.I • (ι Z (Φ Z) * regionCharge hι Q (Z.filter fun x => x ∈ S) -
    regionCharge hι Q (Z.filter fun x => x ∈ S) * ι Z (Φ Z))

/-- The summand `i ψ ([J K₁, J K₂])` at a pair `(Z, Z')` of sets in the double series of the Kubo
formula, an auxiliary of it: `K₁` is the current of the term on `Z` through the boundary of `S₁`,
`K₂` that of `Z'` through the boundary of `S₂` and `J` the average of the dynamics against the
weight `W`.  The summand itself asks nothing of the functional `ψ` and of `W`; `hallConductance`,
the sum over all pairs, asks a ground state with a gap and a filter at it.

See more: standard notion (Bachmann–Bols–De Roeck–Fraas 2018, Quantization of conductance in gapped interacting systems, the summand of the Kubo formula)
Convention: the summand of one pair of terms in `σ = i ∑_{Z,Z'} ψ([J K_Z, J K_{Z'}])`, not the coefficient itself, which is `hallConductance`; the total current through a boundary is the sum of those of the terms; any functional and weight. -/
noncomputable def kuboSummand {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}
    {Φ : ∀ X : Finset V, VolumeOp d X} {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ)
    (ψ : A →ₗ[ℂ] ℂ) (W : ℝ → ℝ) (Q : ∀ j : V, VolumeOp d {j}) (S₁ S₂ : Set V)
    (p : Finset V × Finset V) : ℂ :=
  let K₁ := filteredEvolution τ W (boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q S₁ p.1)
  let K₂ := filteredEvolution τ W (boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q S₂ p.2)
  Complex.I * ψ (K₁ * K₂ - K₂ * K₁)

/-- The double series of `hallConductance`, over all pairs of terms: the sum of their summands at
the half planes `c 0 ≤ x 0` and `c 1 ≤ x 1` of `ℤ²`, for any weight `W` and any functional `ψ`.
Where it does not converge, it is `0`. -/
noncomputable def hallConductance.series {d : (Fin 2 → ℤ) → ℕ}
    {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X →⋆ₐ[ℂ] A}
    {Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X} {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ)
    (W : ℝ → ℝ) (Q : ∀ j : Fin 2 → ℤ, VolumeOp d {j}) (c : Fin 2 → ℤ) (ψ : A →ₗ[ℂ] ℂ) : ℂ :=
  ∑' p, kuboSummand hτ ψ W Q {x | c 0 ≤ x 0} {x | c 1 ≤ x 1} p

/-- The state `ψ` is the only ground state of `Φ` in its sector: no other one is a limit in norm of
what local operations make of `ψ`.  With a bulk gap this says that in the representation of `ψ` the
eigenvalue `0` of the Hamiltonian is simple, by `FurtherTheory.isOnlyInSector_iff_fixed`. -/
def IsOnlyInSector (ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A) (Φ : ∀ X : Finset V, VolumeOp d X)
    (ψ : A →ₗ[ℂ] ℂ) : Prop :=
  ∀ φ : A →ₗ[ℂ] ℂ, IsGroundState ι Φ φ →
    (∀ ε > 0, ∃ (X : Finset V) (c : VolumeOp d X), ∀ a,
      ‖φ a - ψ (star (ι X c) * a * ι X c)‖ ≤ ε * ‖a‖) → φ = ψ

/-- A ground state without any other is the only one in its sector. -/
instance {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}
    {ψ : A →ₗ[ℂ] ℂ} :
    Coe (∀ φ : A →ₗ[ℂ] ℂ, IsGroundState ι Φ φ → φ = ψ) (∀ φ : A →ₗ[ℂ] ℂ, IsGroundState ι Φ φ →
      (∀ ε > 0, ∃ (X : Finset V) (c : VolumeOp d X), ∀ a,
        ‖φ a - ψ (star (ι X c) * a * ι X c)‖ ≤ ε * ‖a‖) → φ = ψ) :=
  ⟨fun h φ hφ _ => h φ hφ⟩

/-- What `hallConductance` asks besides a dynamics and a bulk gap `γ`: `ψ` is the only ground state
of `Φ` in its sector, the terms are bounded and of finite range, and `W` is a function of tail
integrals of a weight at the gap `γ`, up to a null set, and decays faster than every inverse
power. -/
abbrev hallConductance.Regime {d : (Fin 2 → ℤ) → ℕ}
    (ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X →⋆ₐ[ℂ] A)
    (Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X) (ψ : A →ₗ[ℂ] ℂ) (γ : ℝ) (W : ℝ → ℝ) : Prop :=
  (∀ φ : A →ₗ[ℂ] ℂ, IsGroundState ι Φ φ →
      (∀ ε > 0, ∃ (X : Finset (Fin 2 → ℤ)) (c : VolumeOp d X), ∀ a,
        ‖φ a - ψ (star (ι X c) * a * ι X c)‖ ≤ ε * ‖a‖) → φ = ψ) ∧
    BddAbove (Set.range fun Z => ‖Φ Z‖) ∧
    BddAbove ((fun Z : Finset (Fin 2 → ℤ) => Metric.diam (Z : Set (Fin 2 → ℤ))) '' {Z | Φ Z ≠ 0}) ∧
    (∃ w, SpectralFlow.IsWeight γ w ∧ W =ᵐ[volume] SpectralFlow.filter w) ∧
    ∀ n : ℕ, W =O[cocompact ℝ] fun t => (|t| ^ n)⁻¹

/-- The Hall conductance of a gapped ground state `ψ`, with gap `γ`, of an interaction `Φ` of finite
range on `ℤ²` whose bounded terms conserve the on-site charges `Q`, by the Kubo formula in infinite
volume: the sum over all pairs of terms of their summands at the half planes `c 0 ≤ x 0` and
`c 1 ≤ x 1`, the time averages being taken with the dynamics of `Φ` against a function `W` of tail
integrals of a weight at the gap `γ` that decays faster than every inverse power.  For a unique
ground state these `W` are those of the Kubo formula, with the transform `i / ω` outside the gap,
and the value is its double series, by `Quantum.Lattice.hallConductance_eq_iff`.  Gapped means that
in the representation of `ψ` the Hamiltonian has the simple eigenvalue `0` and nothing else below
`γ`; `Φ` may have other ground states, as with topological order.  For bounded charges the series
converges absolutely, and its sum is the same at every corner `c`, which is `0` in the source, and
for every such `W`.

See more: standard notion (Bachmann–Bols–De Roeck–Fraas 2018, Quantization of conductance in gapped interacting systems)
Convention: `c 0 ≤ x 0` first, `c 1 ≤ x 1` second (swap or complement flips the sign); Kubo series, not flux derivatives on tori; `e = ħ = 1` (`2π e²/h` = 1); any charges, the source's are bounded, self-adjoint, integral; a sum that does not converge is `0`. -/
noncomputable def hallConductance {d : (Fin 2 → ℤ) → ℕ}
    {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X →⋆ₐ[ℂ] A}
    {Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X} {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} {ψ : A →ₗ[ℂ] ℂ} {γ : ℝ}
    {W : ℝ → ℝ} (hτ : IsDynamics ι Φ τ) (_hψ : HasBulkGap ι Φ ψ γ)
    (_h : hallConductance.Regime ι Φ ψ γ W) (Q : ∀ j : Fin 2 → ℤ, VolumeOp d {j})
    (_hQ : ∀ Z, Commute (regionCharge hτ.isQuasiLocalAlgebra Q Z) (ι Z (Φ Z)))
    (c : Fin 2 → ℤ) : ℂ :=
  hallConductance.series hτ W Q c ψ

end Quantum.Lattice
