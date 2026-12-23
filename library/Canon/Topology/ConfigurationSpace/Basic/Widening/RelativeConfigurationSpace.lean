import Canon.Topology.ConfigurationSpace.Basic

namespace RelativeConfigurationSpaceWidening

open scoped Manifold

/-- The configuration `(a, b)` of two points of `ℝ`, `a ≠ b`.
See more: Ayala–Francis, Factorization homology of topological manifolds, §5.2, unnumbered
(introduced before Proposition 5.5), pdf p. 31.
Catalogue: qt-def-configuration-space-relative-to-the-boundary. -/
def realPair (a b : ℝ) (h : a ≠ b) : TopCat.configurationSpace (Fin 2) ℝ :=
  ⟨![a, b], fun x y hxy ↦ by
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]⟩

/-- The open interval `(0, 1) ⊆ ℝ` is not closed.
See more: Ayala–Francis, Factorization homology of topological manifolds, §5.2, unnumbered
(introduced before Proposition 5.5), pdf p. 31.
Catalogue: qt-def-configuration-space-relative-to-the-boundary. -/
theorem not_isClosed_Ioo_zero_one : ¬ IsClosed (Set.Ioo (0 : ℝ) 1) := fun h ↦ by
  have h0 : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]; exact Set.left_mem_Icc.2 zero_le_one
  rw [h.closure_eq] at h0
  exact lt_irrefl _ h0.1

/-- The print's assumption `A = ∂M` fails at `M = ℝ`, `A = (0, 1)`: for every model with corners
`I` and every `C^n` (`n ≠ 0`) manifold structure on `ℝ` modelled on it, `I.boundary ℝ` is closed,
so it is not `(0, 1)`. The `C⁰` case (`n = 0`) is not covered.
See more: Ayala–Francis, Factorization homology of topological manifolds, §5.2, unnumbered
(introduced before Proposition 5.5), pdf p. 31.
Catalogue: qt-def-configuration-space-relative-to-the-boundary. -/
theorem boundary_ne_Ioo {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) [ChartedSpace H ℝ] {n : WithTop ℕ∞} [IsManifold I n ℝ]
    (hn : n ≠ 0) : I.boundary ℝ ≠ Set.Ioo 0 1 := fun h ↦
  not_isClosed_Ioo_zero_one (h ▸ ModelWithCorners.isClosed_boundary (I := I) (M := ℝ) hn)

/-- In `Conf_2(ℝ, (0, 1))` the configuration `(1/2, 2)`, which meets `(0, 1)`, is the base point.
See more: Ayala–Francis, Factorization homology of topological manifolds, §5.2, unnumbered
(introduced before Proposition 5.5), pdf p. 31.
Catalogue: qt-def-configuration-space-relative-to-the-boundary. -/
theorem mk_half_two_eq_base :
    (RelativeConfigurationSpace.mk (realPair (1 / 2) 2 (by norm_num)) :
      RelativeConfigurationSpace 2 ℝ (Set.Ioo 0 1)) = RelativeConfigurationSpace.base :=
  Quot.sound ⟨_, rfl, rfl, 0, by norm_num [realPair]⟩

/-- In `Conf_2(ℝ, (0, 1))` the configuration `(2, 3)`, which misses `(0, 1)`, is not the base
point: the collapse is of the configurations meeting `A`, not of all of them.
See more: Ayala–Francis, Factorization homology of topological manifolds, §5.2, unnumbered
(introduced before Proposition 5.5), pdf p. 31.
Catalogue: qt-def-configuration-space-relative-to-the-boundary. -/
theorem mk_two_three_ne_base :
    (RelativeConfigurationSpace.mk (realPair 2 3 (by norm_num)) :
      RelativeConfigurationSpace 2 ℝ (Set.Ioo 0 1)) ≠ RelativeConfigurationSpace.base := by
  intro h
  have := congrArg (Quot.lift (fun x : TopCat.configurationSpace (Fin 2) ℝ ⊕ Unit ↦
      Sum.elim (fun c ↦ ∃ k, c.1 k ∈ Set.Ioo (0 : ℝ) 1) (fun _ ↦ True) x)
    (by rintro x y ⟨c, hx, hy, hk⟩; subst hx hy; exact eq_true hk)) h
  simp only [RelativeConfigurationSpace.mk, Sum.elim_inl, RelativeConfigurationSpace.base,
    Sum.elim_inr, eq_iff_iff, iff_true] at this
  obtain ⟨k, hk⟩ := this
  fin_cases k <;> norm_num [realPair] at hk

/-- The instance at `M = ℝ`, `A = (0, 1)`: the two configurations above, with the failure of
`A = ∂M` for
the standard manifold structure of `ℝ` over `𝓘(ℝ, ℝ)`, and the continuity of
`Conf_2(ℝ) → Conf_2(ℝ, (0, 1))` for the quotient topology.
See more: Ayala–Francis, Factorization homology of topological manifolds, §5.2, unnumbered
(introduced before Proposition 5.5), pdf p. 31.
Catalogue: qt-def-configuration-space-relative-to-the-boundary. -/
theorem relative_Ioo_summary :
    (RelativeConfigurationSpace.mk (realPair (1 / 2) 2 (by norm_num)) :
      RelativeConfigurationSpace 2 ℝ (Set.Ioo 0 1)) = RelativeConfigurationSpace.base ∧
    (RelativeConfigurationSpace.mk (realPair 2 3 (by norm_num)) :
      RelativeConfigurationSpace 2 ℝ (Set.Ioo 0 1)) ≠ RelativeConfigurationSpace.base ∧
    (𝓘(ℝ, ℝ)).boundary ℝ ≠ Set.Ioo 0 1 ∧
    Continuous (RelativeConfigurationSpace.mk :
      TopCat.configurationSpace (Fin 2) ℝ → RelativeConfigurationSpace 2 ℝ (Set.Ioo 0 1)) :=
  ⟨mk_half_two_eq_base, mk_two_three_ne_base,
    boundary_ne_Ioo (n := 1) 𝓘(ℝ, ℝ) one_ne_zero, continuous_quot_mk.comp continuous_inl⟩

end RelativeConfigurationSpaceWidening
