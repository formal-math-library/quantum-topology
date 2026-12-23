import Canon.Skein.Cluster.FockGoncharov.Mutation

namespace ClusterEnsemble.LatticeSeed.FloorOfTheExchangeEntry

variable {I : Type*} [Fintype I] {Λ : Type} [AddCommGroup Λ]

/-- Catalogue: qt-def-seed-mutation-2. -/
theorem floor_ε_cast_eq (s : LatticeSeed I Λ) (i k : I) (hk : k ∉ s.frozen) :
    ((⌊s.toSeed.ε i k⌋ : ℤ) : ℚ) = s.toSeed.ε i k := by
  obtain ⟨n, hn⟩ := s.integral i k fun h => hk h.2
  have e : s.toSeed.ε i k = n := hn
  rw [e, Int.floor_intCast]

end ClusterEnsemble.LatticeSeed.FloorOfTheExchangeEntry
