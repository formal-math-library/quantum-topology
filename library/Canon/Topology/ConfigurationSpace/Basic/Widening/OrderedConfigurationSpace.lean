import Canon.Topology.ConfigurationSpace.Basic

namespace OrderedConfigurationSpaceWidening

/-- The configuration `ℕ → ℝ`, `n ↦ n + t`, of countably many distinct points of `ℝ`.
See more: Ayala–Francis, Factorization homology of topological manifolds, §2.2, unnumbered, pdf p. 9.
Catalogue: qt-def-ordered-configuration-space. -/
noncomputable def natShift (t : ℝ) : TopCat.configurationSpace ℕ ℝ :=
  ⟨fun n ↦ (n : ℝ) + t, fun _ _ h ↦ Nat.cast_injective (add_right_cancel h)⟩

/-- The index type `ℕ` is in bijection with no `Fin i`: the print's assumption that the labels
form a finite cardinality `{1, …, i}` fails for it.
See more: Ayala–Francis, Factorization homology of topological manifolds, §2.2, unnumbered, pdf p. 9.
Catalogue: qt-def-ordered-configuration-space. -/
theorem isEmpty_equiv_fin_nat (i : ℕ) : IsEmpty (ℕ ≃ Fin i) :=
  ⟨fun e ↦ haveI : Finite ℕ := Finite.of_equiv (Fin i) e.symm; not_finite ℕ⟩

/-- `TopCat.configurationSpace ℕ ℝ` is inhabited and not a point: `natShift 0 ≠ natShift 1`,
while the index type `ℕ` is no `Fin i`.
See more: Ayala–Francis, Factorization homology of topological manifolds, §2.2, unnumbered, pdf p. 9.
Catalogue: qt-def-ordered-configuration-space. -/
theorem natShift_ne_and_not_fin :
    natShift 0 ≠ natShift 1 ∧ ∀ i : ℕ, IsEmpty (ℕ ≃ Fin i) := by
  refine ⟨fun h ↦ ?_, isEmpty_equiv_fin_nat⟩
  have h0 := congrArg (fun c : TopCat.configurationSpace ℕ ℝ ↦ c.1 0) h
  simp only [natShift, Nat.cast_zero, add_zero, zero_add] at h0
  exact zero_ne_one h0

/-- The topology of `TopCat.configurationSpace ℕ ℝ` at work: `t ↦ natShift t` is continuous into the
subspace of `ℝ^ℕ` (product topology) of the injective maps.
See more: Ayala–Francis, Factorization homology of topological manifolds, §2.2, unnumbered, pdf p. 9.
Catalogue: qt-def-ordered-configuration-space. -/
theorem continuous_natShift : Continuous natShift :=
  (continuous_pi fun _ ↦ continuous_const.add continuous_id).subtype_mk _

/-- The printed case back: at `I = Fin 2` a point of `Conf_2(ℝ)` is a pair of distinct points.
See more: Ayala–Francis, Factorization homology of topological manifolds, §2.2, unnumbered, pdf p. 9.
Catalogue: qt-def-ordered-configuration-space. -/
theorem configurationSpace_fin_two_ne (c : TopCat.configurationSpace (Fin 2) ℝ) : c.1 0 ≠ c.1 1 :=
  fun h ↦ absurd (c.2 h) (by decide)

end OrderedConfigurationSpaceWidening
