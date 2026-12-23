import Canon.Lemmas.CubicCode.LatticeExcitation
import Canon.Quantum.CubicCode.Statements

/-!
# Haah's cubic code has no strings: proofs
-/

namespace Quantum

namespace CubicCode

/-- The generators on `ℤ³` commute, every excitation set is finite, and for `α = 3`, `c = 0` the
excitations in either of two boxes of width `w` farther apart than `3 w` are created by an
operator supported in that box.

Route: a departure from the published argument, which erases layers until the segment is a union of
flat ones along the axes, turns these by the threefold symmetry and excludes long ones by confusing
constraints; none of these steps is used. The syndromes that can be created form the ideal of `1 + x
+ y + z` and `1 + xy + yz + zx`, so their restriction to one of the two lines of the zero set of
this ideal vanishes (`CubicCode.charge_eq_zero_of_mem`). The restrictions of the parts in two
distant boxes cannot cancel, by comparing multiplicities of zeros with degrees
(`CubicCode.charge_eq_zero_of_far`), so both vanish, and a syndrome of restriction zero in a box is
created inside the box by a dimension count (`CubicCode.exists_mem_cube_of_charge_eq_zero`), which
takes the place of the erasing technique.
The phase flips are the bit flips after inversion of the lattice
(`Quantum.CubicCode.pauliForm_generator_inl`, `Quantum.CubicCode.exists_creator`). -/
theorem noStringsRule_proved :
    (∀ s t, pauliForm (generator s) (generator t) = 0) ∧
    (∀ P, (excitation P).Finite) ∧
    ∃ α c : ℝ, 1 ≤ α ∧ 0 ≤ c ∧
      ∀ (w : ℕ) (v₁ v₂ : Fin 3 → ℤ) (P : Qubit ℤ →₀ ZMod 2 × ZMod 2), 1 ≤ w →
        (∀ t ∈ excitation P, Sum.elim id id t ∈ box v₁ w ∪ box v₂ w) →
        (∀ x ∈ box v₁ w, ∀ y ∈ box v₂ w, α * w < dist x y) →
        ∀ v ∈ ({v₁, v₂} : Set (Fin 3 → ℤ)), ∃ Q : Qubit ℤ →₀ ZMod 2 × ZMod 2,
          (∀ q ∈ Q.support, ∃ u ∈ box v w, dist q.1 u ≤ c * w) ∧
          excitation Q = {t ∈ excitation P | Sum.elim id id t ∈ box v w} := by
  refine ⟨pauliForm_generator_generator, finite_excitation, 3, 0, by norm_num, le_rfl,
    fun w v₁ v₂ P hw hP hd v hv => ?_⟩
  obtain ⟨i, h₁₂, h₂₁⟩ := exists_far_coordinate hw hd
  rcases hv with rfl | rfl
  · obtain ⟨Q, h, hQ⟩ := exists_creator w hw v v₂ h₁₂ P hP
    exact ⟨Q, fun q hq => ⟨q.1, hQ q hq, by simp⟩, h⟩
  · obtain ⟨Q, h, hQ⟩ := exists_creator w hw v v₁ h₂₁ P fun t ht => (hP t ht).symm
    exact ⟨Q, fun q hq => ⟨q.1, hQ q hq, by simp⟩, h⟩

/-- The generators on `ℤ³` commute, and for `α = 3`, `c = 0` the excitations in either of two
boxes of width `w` farther apart than `3 w` are created by an operator supported in that box.

Route: as for `Quantum.CubicCode.noStringsRule_proved`: a departure from the published deformation
argument, through the vanishing of the restriction of creatable syndromes to a line of their
zero set (`CubicCode.charge_eq_zero_of_mem`), the comparison of multiplicities
(`CubicCode.charge_eq_zero_of_far`) and the local creation in a cube
(`CubicCode.exists_mem_cube_of_charge_eq_zero`), combined in `Quantum.CubicCode.exists_creator`. -/
theorem noStringsRule_absolute_proved :
    (∀ s t, pauliForm (generator s) (generator t) = 0) ∧
    ∃ α c : ℝ, 1 ≤ α ∧ 0 ≤ c ∧
      ∀ (w : ℕ) (v₁ v₂ : Fin 3 → ℤ), 1 ≤ w →
        (∀ x ∈ box v₁ w, ∀ y ∈ box v₂ w, α * w < dist x y) →
        ∀ P : Qubit ℤ →₀ ZMod 2 × ZMod 2,
          (∀ t ∈ excitation P, Sum.elim id id t ∈ box v₁ w ∪ box v₂ w) →
          ∀ v ∈ ({v₁, v₂} : Set (Fin 3 → ℤ)), ∃ Q : Qubit ℤ →₀ ZMod 2 × ZMod 2,
            (∀ q ∈ Q.support, ∃ u ∈ box v w, dist q.1 u ≤ c) ∧
            excitation Q = {t ∈ excitation P | Sum.elim id id t ∈ box v w} := by
  refine ⟨pauliForm_generator_generator, 3, 0, by norm_num, le_rfl,
    fun w v₁ v₂ hw hd P hP v hv => ?_⟩
  obtain ⟨i, h₁₂, h₂₁⟩ := exists_far_coordinate hw hd
  rcases hv with rfl | rfl
  · obtain ⟨Q, h, hQ⟩ := exists_creator w hw v v₂ h₁₂ P hP
    exact ⟨Q, fun q hq => ⟨q.1, hQ q hq, (dist_self _).le⟩, h⟩
  · obtain ⟨Q, h, hQ⟩ := exists_creator w hw v v₁ h₂₁ P fun t ht => (hP t ht).symm
    exact ⟨Q, fun q hq => ⟨q.1, hQ q hq, (dist_self _).le⟩, h⟩

end CubicCode

end Quantum
