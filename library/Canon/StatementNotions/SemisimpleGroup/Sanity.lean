import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearConnected
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearKilling
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Group.Reductive
import Canon.Lemmas.Hamiltonian.PlaneGroup
import Canon.Lemmas.Hamiltonian.Point
import Canon.Lemmas.StatementNotions.SemisimpleGroup
import Canon.StatementNotions.SemisimpleGroup

/-!
# Tests for connected semisimple groups

* A connected group is semisimple exactly when its Lie algebra is, and it is then reductive.
* The groups `SL_n` and the trivial group are connected and semisimple.
* The torus is connected and reductive but not semisimple.
* Finite groups with more than one element have a trivial radical but are not connected.
-/

noncomputable section

open HopfAlgebra ComplexAlgebraicGroup HamiltonianWitness

namespace StatementNotions.SemisimpleGroupSanity

/-- A connected group is semisimple exactly when its Lie algebra is. -/
theorem isConnectedSemisimple_iff_lieAlg {G : ComplexAlgebraicGroup} :
    IsConnectedSemisimple G ↔ ConnectedSpace (PrimeSpectrum G.functions) ∧
      LieAlgebra.IsSemisimple ℂ G.LieAlg :=
  isConnectedSemisimple_iff

/-- A connected semisimple group is reductive. -/
theorem isReductive {G : ComplexAlgebraicGroup} (h : IsConnectedSemisimple G) :
    HopfAlgebra.IsReductive ℂ G.functions := by
  obtain ⟨_, _⟩ := isConnectedSemisimple_iff.1 h
  exact isReductive_of_isSemisimple

/-- The groups `SL_n` are connected and semisimple. -/
theorem isConnectedSemisimple_specialLinear (n : ℕ) :
    IsConnectedSemisimple (specialLinear (n + 1)) :=
  isConnectedSemisimple_iff.2 ⟨connectedSpace_specialLinear n, SpecialLinearLie.isSemisimple _⟩

/-- The trivial group is connected and semisimple. -/
theorem isConnectedSemisimple_trivialGroup : IsConnectedSemisimple trivialGroup := by
  have : Subsingleton trivialGroup.LieAlg :=
    ⟨fun ξ η ↦ (eq_zero_of_trivialGroup ξ).trans (eq_zero_of_trivialGroup η).symm⟩
  exact isConnectedSemisimple_iff.2 ⟨inferInstanceAs (ConnectedSpace (PrimeSpectrum ℂ)),
    inferInstance⟩

/-- The torus is not semisimple: it is its own radical. -/
theorem not_isConnectedSemisimple_multiplicativeGroup :
    ¬ IsConnectedSemisimple multiplicativeGroup := fun h ↦ by
  obtain ⟨-, _⟩ := isConnectedSemisimple_iff.1 h
  have : IsLieAbelian multiplicativeGroup.LieAlg := ⟨fun ξ η ↦ tangent_ext (by
    rw [map_zero, LinearMap.zero_apply, PointDerivation.toForm_lie, LinearMap.convMul_apply,
      LinearMap.convMul_apply, comul_character]
    simp [mul_comm])⟩
  have := LieAlgebra.subsingleton_of_hasTrivialRadical_lie_abelian
    (R := ℂ) (L := multiplicativeGroup.LieAlg)
  have h1 := toForm_tangent 1
  rw [Subsingleton.elim (tangent 1) 0] at h1
  simp at h1

/-- A finite group with more than one element is not connected. -/
theorem not_isConnectedSemisimple_constantGroup {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    [Nontrivial Γ] : ¬ IsConnectedSemisimple (constantGroup Γ) := fun h ↦ by
  have : ConnectedSpace (PrimeSpectrum (Γ → ℂ)) := h.1
  have he : IsIdempotentElem (Pi.single 1 1 : Γ → ℂ) := by
    simp [IsIdempotentElem, ← Pi.single_mul]
  obtain ⟨x, hx⟩ := exists_ne (1 : Γ)
  rcases isClopen_iff.1 (PrimeSpectrum.isClopen_iff.2 ⟨_, he, rfl⟩) with h0 | h1
  · have := PrimeSpectrum.basicOpen_injOn_isIdempotentElem he (IsIdempotentElem.zero)
      (TopologicalSpace.Opens.ext (by simpa using h0))
    simpa using congrFun this 1
  · have := PrimeSpectrum.basicOpen_injOn_isIdempotentElem he (IsIdempotentElem.one)
      (TopologicalSpace.Opens.ext (by simpa using h1))
    simpa [hx] using congrFun this x

end StatementNotions.SemisimpleGroupSanity

end
