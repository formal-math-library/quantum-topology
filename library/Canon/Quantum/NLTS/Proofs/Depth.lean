import Canon.Lemmas.Quantum.NLTS.Depth.FromFamily
import Canon.Lemmas.Quantum.NLTS.GoodCode
import Canon.Quantum.NLTS.Statements

/-!
# Proofs of the circuit lower bounds of the NLTS theorem

The clustered good family of codes gives, through the depth bound for low-energy states of its code
Hamiltonians, both forms of the theorem.
-/

namespace Quantum

/-- The good clustered codes form a clustered family. -/
theorem NLTS.exists_clusteredFamily :
    ∃ (w : ℕ) (c₁ c₂ : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ NLTS.ClusteredFamily w c₁ c₂ := by
  obtain ⟨w, c₁, c₂, -, h₁, h₂, h⟩ := NLTS.exists_clustered_css
  refine ⟨w, c₁, c₂, h₁, h₂, fun N ↦ ?_⟩
  obtain ⟨n, mX, mZ, HX, HZ, hn, hor, hr₁, hr₂, hc₁, hc₂, hrate, hX, hZ⟩ := h N
  refine ⟨n, hn, mX, mZ, ⟨HX, HZ, hor⟩, ⟨hr₁, hr₂, hc₁, hc₂⟩, hrate, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · exact hX x (by simpa using hx)
  · exact hZ x (by simpa using hx)

/-- Proof of `exists_stabilizer_hamiltonians_depth_log`.

Route: that of Anshu, Breuckmann and Nirkhe. The clustering of quantum Tanner codes, which they take
from Leverrier and Zémor, is `NLTS.exists_clustered_css`, by small-set expansion; there the
Ramanujan graphs are replaced by Cayley graphs of SL(3, p), whose mixing of small sets
(`NLTS.exists_smallSetMixing_pair`) stands for the spectral bound and the expander mixing lemma, and
the robust local codes by product-expanding ones (`NLTS.exists_productExpanding_codes`). Fact 3 and
the gentle measurement lemma in it are replaced by the bound `NLTS.outMass_add_le` for two
projections; the choice of a split into far clusters is `NLTS.cluster_dichotomy`, and that the
outcomes split so in one of the two bases is part of `NLTS.exists_width_bound`. Fact 4 is replaced
by the variance bound `NLTS.wellSpread_dist_le` for Lipschitz functions of the outcome, so no
polynomial of the parent Hamiltonian is needed. -/
theorem exists_stabilizer_hamiltonians_depth_log_proved :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
      ∃ (N : Set ℕ) (m : ℕ → ℕ)
        (H : ∀ n : ℕ, EuclideanSpace ℂ (Fin n → ZMod 2) →L[ℂ] EuclideanSpace ℂ (Fin n → ZMod 2)),
        N.Infinite ∧ (∀ n ∈ N, 0 < n) ∧
        (∀ n ∈ N, IsStabilizerHamiltonian k (m n) (H n)) ∧
        (∃ C : ℝ, ∀ n ∈ N, (m n : ℝ) ≤ C * n) ∧
        ∀ n ∈ N, 2 ≤ n → ∀ ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ,
          IsDensityMatrix ρ → energy (H n) ρ ≤ ε * n →
            ∀ d : ℕ, circuitDepth ρ ≤ d → c * Real.log n ≤ d := by
  obtain ⟨w, c₁, c₂, h₁, h₂, hfam⟩ := NLTS.exists_clusteredFamily
  obtain ⟨ε, c, hε, hc, N, m, H, hinf, hpos, hstab, hm, hdepth⟩ :=
    NLTS.depth_log_of_family h₁ h₂ hfam
  exact ⟨max w 1, le_max_right _ _, ε, c, hε, hc, N, m, H, hinf, hpos, hstab,
    ⟨1, fun n hn ↦ by rw [one_mul]; exact_mod_cast hm n hn⟩,
    fun n hn _ ρ _ hE d hd ↦ hdepth n hn ρ hE d hd⟩

/-- The lowest energy level of a self-adjoint operator is its least real eigenvalue. -/
theorem energyLevel_zero_eq_of_isLeast {ι : Type*} [Fintype ι] [Nonempty ι]
    {H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} (hH : IsSelfAdjoint H) {μ : ℝ}
    (hμ : IsLeast {ν : ℝ | Module.End.HasEigenvalue H.toLinearMap (ν : ℂ)} μ) :
    energyLevel H ⟨0, Fintype.card_pos⟩ = μ := by
  have hev : ∀ i, Module.End.HasEigenvalue H.toLinearMap
      (hH.isSymmetric.eigenvalues finrank_euclideanSpace i : ℂ) := fun i ↦
    hH.isSymmetric.hasEigenvalue_eigenvalues finrank_euclideanSpace i
  simp only [energyLevel, dif_pos hH]
  refine le_antisymm ?_ (hμ.2 (hev _))
  obtain ⟨i, hi⟩ := hH.isSymmetric.exists_eigenvalues_eq finrank_euclideanSpace hμ.1
  rw [← (Complex.ofReal_inj.mp hi)]
  exact hH.isSymmetric.eigenvalues_antitone _ (Fin.le_rev_iff.mpr (Nat.zero_le _))

/-- Proof of `nlts_conjecture`.

Route: that of Anshu, Breuckmann and Nirkhe, as for
`exists_stabilizer_hamiltonians_depth_log_proved`. The clustering of quantum Tanner codes, due to
Leverrier and Zémor, is `NLTS.exists_clustered_css`. In it Cayley graphs of SL(3, p) whose small
sets mix (`NLTS.exists_smallSetMixing_pair`) stand for the Ramanujan graphs with their spectral
bound and the expander mixing lemma, and product-expanding local codes
(`NLTS.exists_productExpanding_codes`) for the robust ones. The uncertainty of the two bases is
`NLTS.outMass_add_le`, without the gentle measurement lemma, and the split into far clusters
`NLTS.cluster_dichotomy`. The depth of a circuit with spread outcomes is bounded by their variance
(`NLTS.wellSpread_dist_le`, with the light cones of `NLTS.hasCone_circuit`), so neither the
Chebyshev polynomials nor a bound on the number of ancillas is needed. The Hamiltonians
(`NLTS.nlts_of_family`) have one zero term more, which makes the number of terms positive, and
their least eigenvalue `0` is the lowest energy level (`energyLevel_zero_eq_of_isLeast`). -/
theorem nlts_conjecture_proved :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ ε : ℝ, 0 < ε ∧
      ∃ (N : Set ℕ) (m : ℕ → ℕ)
        (H : ∀ n : ℕ, EuclideanSpace ℂ (Fin n → ZMod 2) →L[ℂ] EuclideanSpace ℂ (Fin n → ZMod 2)),
        N.Infinite ∧ (∀ n ∈ N, 0 < n) ∧
        (∀ n ∈ N, 1 ≤ m n ∧ IsQubitLocalHamiltonian k (m n) (H n)) ∧
        ∀ D : ℕ, 1 ≤ D → ∃ n₀ : ℕ, ∀ n ∈ N, n₀ ≤ n →
          ∀ ρ : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ, IsPreparableInDepth D ρ →
            energyLevel (H n) ⟨0, Fintype.card_pos⟩ + ε * m n < energy (H n) ρ := by
  obtain ⟨w, c₁, c₂, h₁, h₂, hfam⟩ := NLTS.exists_clusteredFamily
  obtain ⟨ε, hε, N, m, H, hinf, hpos, hloc, hD⟩ := NLTS.nlts_of_family h₁ h₂ hfam
  refine ⟨max w 1, le_max_right _ _, ε, hε, N, m, H, hinf, hpos, hloc, fun D _ ↦ ?_⟩
  obtain ⟨n₀, h₀⟩ := hD D
  refine ⟨n₀, fun n hn hn₀ ρ hρ ↦ ?_⟩
  obtain ⟨lam, hlam, hlt⟩ := h₀ n hn hn₀ ρ hρ
  obtain ⟨-, h, hh, hsum⟩ := hloc n hn
  have hsa : IsSelfAdjoint (H n) := hsum ▸ isSelfAdjoint_sum _ fun j _ ↦ (hh j).1.isSelfAdjoint
  rwa [energyLevel_zero_eq_of_isLeast hsa hlam]

end Quantum
