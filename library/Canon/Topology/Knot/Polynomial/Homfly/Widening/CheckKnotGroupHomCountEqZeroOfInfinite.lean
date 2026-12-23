import Canon.Topology.Knot.Polynomial.Homfly


local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

theorem knotGroupHomCount_eq_zero_of_infinite (G : Type*) [Group G] (f : Circle → 𝕊³)
    (x₀ : ↥(Set.range f)ᶜ) [Infinite (FundamentalGroup (↥(Set.range f)ᶜ) x₀ →* G)] :
    knotGroupHomCount G f x₀ = 0 :=
  Nat.card_eq_zero_of_infinite
