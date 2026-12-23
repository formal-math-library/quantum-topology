import Canon.Skein.Cluster.FockGoncharov.Mutation


namespace ClusterEnsemble.LatticeSeed

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]
  {K : Type*} [CommRing K]

theorem xMutation_mutate_basis_of_ε_eq_zero (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (h0 : ∀ j, s.toSeed.ε k j = 0) (x : Λ →+ Additive Kˣ)
    (hx : IsUnit (1 + ((x (s.basis k)).toMul : K))) (i : I) :
    (s.xMutation k hk x hx ((s.mutate k hk).basis i)).toMul =
      if i = k then (x (s.basis k)).toMul⁻¹ else (x (s.basis i)).toMul := by
  have hik : s.toSeed.ε i k = 0 := by
    have hd : (s.toSeed.d k : ℚ) ≠ 0 := by exact_mod_cast (s.toSeed.d_pos k).ne'
    have h := s.toSeed.skew i k
    rw [h0 i, zero_div, neg_zero, div_eq_zero_iff] at h
    exact h.resolve_right hd
  simp only [xMutation, LinearMap.toAddMonoidHom_coe, Module.Basis.constr_basis, toMul_ofMul,
    hik, Int.floor_zero, lt_irrefl, if_false, neg_zero, zpow_zero, mul_one]

theorem xMutation_of_ε_eq_zero (s : LatticeSeed I Λ) (k : I) (hk : k ∉ s.frozen)
    (h0 : ∀ j, s.toSeed.ε k j = 0) (x : Λ →+ Additive Kˣ)
    (hx : IsUnit (1 + ((x (s.basis k)).toMul : K))) (i : I) :
    (s.xMutation k hk x hx ((s.mutate k hk).basis i)).toMul =
      if i = k then (x (s.basis k)).toMul⁻¹ else (x (s.basis i)).toMul :=
  s.xMutation_mutate_basis_of_ε_eq_zero k hk h0 x hx i

end ClusterEnsemble.LatticeSeed
