import Mathlib.Data.Finsupp.Encodable
import Canon.RingTheory.HopfAlgebra.Quantized.Basic.Sanity

open TensorProduct CompletedTensorProduct PowerSeries
universe u v
noncomputable section

namespace QuantizedBasicSanity

variable {k : Type u} [Field k]

section SourceRegime

/-- A map into a countable type whose fibres are finite has a countable domain.

Catalogue: qt-def-quantized-formal-series-hopf-algebra. -/
theorem countable_of_finite_fibres {α β : Type*} [Countable β] (f : α → β)
    (h : ∀ b, (f ⁻¹' {b}).Finite) : Countable α := by
  have e : (Set.univ : Set α) = ⋃ b, f ⁻¹' {b} := by
    ext a
    simp
  exact Set.countable_univ_iff.mp (e ▸ Set.countable_iUnion fun b => (h b).countable)

/-- For a QFSH algebra `𝓑` over `k⟦h⟧` with countable formal basis `J`, every
classical limit `π : B → k[[u_σ]]` of the shape of `classicalLimit` (surjective, `k`-linear
through `constantCoeff`, each coefficient read off finitely many coordinates mod `h`) has
countably many variables. The variables `uᵢ` pulled back to `B` give vectors mod `h` on the
finite coordinate set that controls `uᵢ`; these are linearly independent, so each such set
controls finitely many `uᵢ`.

Catalogue: qt-def-quantized-formal-series-hopf-algebra. -/
theorem qfsh_countable_vars {B : Type*} [Ring B] [Algebra (PowerSeries k) B] {J : Type*}
    [Countable J] (𝓑 : QFSHAlgebra k B J) {σ : Type}
    (π : B →+* MvPowerSeries σ k) (hsurj : Function.Surjective π)
    (hsmul : ∀ (c : PowerSeries k) b, π (c • b) = MvPowerSeries.C (constantCoeff c) * π b)
    (hcont : ∀ d, ∃ s : Finset J, ∀ b, (∀ j ∈ s, X ∣ 𝓑.coord b j) →
      MvPowerSeries.coeff d (π b) = 0) : Countable σ := by
  classical
  choose S hS using hcont
  choose b hb using fun i : σ => hsurj (MvPowerSeries.X i)
  refine countable_of_finite_fibres (fun i : σ => S (Finsupp.single i 1)) fun s => ?_
  let v : (fun i : σ => S (Finsupp.single i 1)) ⁻¹' {s} → (s → k) :=
    fun i j => constantCoeff (𝓑.coord (b i) j)
  have hv : LinearIndependent k v := by
    refine linearIndependent_iff'.mpr fun t g hg i0 hi0 => ?_
    let y := ∑ i ∈ t, (PowerSeries.C (g i) : PowerSeries k) • b i
    have hy : ∀ j ∈ s, X ∣ 𝓑.coord y j := fun j hj => by
      rw [X_dvd_iff]
      have := congrFun hg ⟨j, hj⟩
      simpa [y, v, map_sum, Finset.sum_apply] using this
    have hs0 : S (Finsupp.single (i0 : σ) 1) = s := i0.2
    have h0 := hS (Finsupp.single (i0 : σ) 1) y (by rw [hs0]; exact hy)
    have hπ : π y = ∑ i ∈ t, MvPowerSeries.C (g i) * MvPowerSeries.X (i : σ) := by
      simp [y, map_sum, hsmul, hb]
    rw [hπ, map_sum] at h0
    rw [Finset.sum_eq_single i0] at h0
    · simpa [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X] using h0
    · intro i _ hne
      rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, if_neg, mul_zero]
      intro he
      exact hne (Subtype.ext (Finsupp.single_left_injective one_ne_zero he).symm)
    · intro h
      exact absurd hi0 h
  have := hv.finite
  exact Set.toFinite _

/-- For a QFSH algebra `𝓑` whose classical limit `π` has countably many variables, the
formal basis `J` is countable, when each coordinate mod `h` is read off finitely many
coefficients of `π` (the openness clause of `classicalLimit`). The basis vectors `eⱼ` give
vectors of coefficients on the finite set that controls `j`; these are linearly independent.

Catalogue: qt-def-quantized-formal-series-hopf-algebra. -/
theorem qfsh_countable_index {B : Type*} [Ring B] [Algebra (PowerSeries k) B] {J : Type*}
    (𝓑 : QFSHAlgebra k B J) {σ : Type} [Countable σ] (π : B →+* MvPowerSeries σ k)
    (hsmul : ∀ (c : PowerSeries k) b, π (c • b) = MvPowerSeries.C (constantCoeff c) * π b)
    (hopen : ∀ j, ∃ D : Finset (σ →₀ ℕ), ∀ b, (∀ d ∈ D, MvPowerSeries.coeff d (π b) = 0) →
      X ∣ 𝓑.coord b j) : Countable J := by
  classical
  choose D hD using hopen
  refine countable_of_finite_fibres D fun D0 => ?_
  let w : D ⁻¹' {D0} → (D0 → k) :=
    fun j d => MvPowerSeries.coeff (d : σ →₀ ℕ) (π (𝓑.coord.symm (Pi.single (j : J) 1)))
  have hw : LinearIndependent k w := by
    refine linearIndependent_iff'.mpr fun t g hg j0 hj0 => ?_
    let y := ∑ j ∈ t, (PowerSeries.C (g j) : PowerSeries k) • 𝓑.coord.symm (Pi.single (j : J) 1)
    have hy : ∀ d ∈ D0, MvPowerSeries.coeff d (π y) = 0 := fun d hd => by
      have := congrFun hg ⟨d, hd⟩
      simpa [y, w, map_sum, Finset.sum_apply, hsmul, MvPowerSeries.coeff_C_mul] using this
    have hs0 : D (j0 : J) = D0 := j0.2
    have h0 := hD (j0 : J) y (by rw [hs0]; exact hy)
    have hc : 𝓑.coord y (j0 : J) = PowerSeries.C (g j0) := by
      simp only [y, map_sum, map_smul, LinearEquiv.apply_symm_apply, Finset.sum_apply,
        Pi.smul_apply]
      rw [Finset.sum_eq_single j0]
      · simp
      · intro j _ hne
        rw [Pi.single_eq_of_ne, smul_zero]
        exact fun he => hne (Subtype.ext he.symm)
      · intro h
        exact absurd hj0 h
    rw [hc, X_dvd_iff, constantCoeff_C] at h0
    exact h0
  have := hw.finite
  exact Set.toFinite _

/-- Drinfeld's clause (2), `B/hB ≅ ℂ[[u₁, u₂, …]]` with a sequence of variables, comes back from
`QFSHAlgebra` exactly on countable formal bases: a QFSH algebra `𝓑` with `B ≅ k⟦h⟧^J` has `J`
countable if and only if its classical limit can be taken in countably many variables (the
clauses of the field `classicalLimit`, with `σ` countable). So the source's QFSH algebras are the
`QFSHAlgebra ℂ B J` with `J` countable; the field's arbitrary `σ` is a widening of the source.
See more: Drinfeld, Quantum groups (ICM 1986), §7, unnumbered.
Catalogue: qt-def-quantized-formal-series-hopf-algebra. -/
theorem qfsh_countable_index_iff {B : Type*} [Ring B] [Algebra (PowerSeries k) B] {J : Type*}
    (𝓑 : QFSHAlgebra k B J) : Countable J ↔ ∃ (σ : Type) (_ : Countable σ)
      (π : B →+* MvPowerSeries σ k), Function.Surjective π ∧
      (∀ b, π b = 0 ↔ ∃ b', b = (X : PowerSeries k) • b') ∧
      (∀ (c : PowerSeries k) b, π (c • b) = MvPowerSeries.C (constantCoeff c) * π b) ∧
      (∀ d, ∃ s : Finset J, ∀ b, (∀ j ∈ s, X ∣ 𝓑.coord b j) →
        MvPowerSeries.coeff d (π b) = 0) ∧
      ∀ j, ∃ D : Finset (σ →₀ ℕ), ∀ b, (∀ d ∈ D, MvPowerSeries.coeff d (π b) = 0) →
        X ∣ 𝓑.coord b j := by
  constructor
  · intro hJ
    obtain ⟨σ, π, h1, h2, h3, h4, h5⟩ := 𝓑.classicalLimit
    exact ⟨σ, qfsh_countable_vars 𝓑 π h1 h3 h4, π, h1, h2, h3, h4, h5⟩
  · rintro ⟨σ, hσ, π, -, -, h3, -, h5⟩
    exact qfsh_countable_index 𝓑 π h3 h5

/-- An h-formal group `G`, the spectrum of the QFSH algebra `G.Functions`, is one of the source's
(whose QFSH algebras have `B/hB ≅ ℂ[[u₁, u₂, …]]`, a sequence of variables) exactly when its
formal basis `G.Index` is countable: the classical limit of `G.qfsh` can then, and only then, be
taken in countably many variables.
See more: Drinfeld, Quantum groups (ICM 1986), §7, unnumbered.
Catalogue: qt-def-h-formal-group. -/
theorem hFormalGroup_countable_index_iff (G : HFormalGroup.{u, v} k) :
    Countable G.Index ↔ ∃ (σ : Type) (_ : Countable σ)
      (π : G.Functions →+* MvPowerSeries σ k), Function.Surjective π ∧
      (∀ b, π b = 0 ↔ ∃ b', b = (X : PowerSeries k) • b') ∧
      (∀ (c : PowerSeries k) b, π (c • b) = MvPowerSeries.C (constantCoeff c) * π b) ∧
      (∀ d, ∃ s : Finset G.Index, ∀ b, (∀ j ∈ s, X ∣ G.qfsh.coord b j) →
        MvPowerSeries.coeff d (π b) = 0) ∧
      ∀ j, ∃ D : Finset (σ →₀ ℕ), ∀ b, (∀ d ∈ D, MvPowerSeries.coeff d (π b) = 0) →
        X ∣ G.qfsh.coord b j :=
  qfsh_countable_index_iff G.qfsh

/-- In the source's regime, over `ℂ⟦h⟧`: the h-formal group `Ĝₐ` over `ℂ⟦h⟧` (functions
`ℂ⟦h⟧[[u]]`, formal basis `uⁿ`) meets Drinfeld's printed clause (2): its classical limit is
taken in countably many variables. It is exercised through `hFormalGroup_countable_index_iff`
at the countable basis `ℕ`.
See more: Drinfeld, Quantum groups (ICM 1986), §7, unnumbered.
Catalogue: qt-def-h-formal-group. -/
theorem formalAdditiveGroup_complex_printedClause :
    ∃ (σ : Type) (_ : Countable σ)
      (π : (GaDual.formalAdditiveGroup (k := ℂ)).Functions →+* MvPowerSeries σ ℂ),
      Function.Surjective π ∧
      (∀ b, π b = 0 ↔ ∃ b', b = (X : PowerSeries ℂ) • b') ∧
      (∀ (c : PowerSeries ℂ) b, π (c • b) = MvPowerSeries.C (constantCoeff c) * π b) ∧
      (∀ d, ∃ s : Finset (GaDual.formalAdditiveGroup (k := ℂ)).Index, ∀ b,
        (∀ j ∈ s, X ∣ (GaDual.formalAdditiveGroup (k := ℂ)).qfsh.coord b j) →
        MvPowerSeries.coeff d (π b) = 0) ∧
      ∀ j, ∃ D : Finset (σ →₀ ℕ), ∀ b, (∀ d ∈ D, MvPowerSeries.coeff d (π b) = 0) →
        X ∣ (GaDual.formalAdditiveGroup (k := ℂ)).qfsh.coord b j :=
  (hFormalGroup_countable_index_iff _).mp (inferInstanceAs (Countable (ULift.{0} ℕ)))

attribute [local instance] seriesAlgebra

end SourceRegime

end QuantizedBasicSanity

end
