import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.Unknot.Matching
import Canon.Lemmas.SymplecticKhovanov.Potential.FlatMatching
import Canon.Lemmas.SymplecticKhovanov.Potential.MatchingExists
import Canon.Lemmas.SymplecticKhovanov.Potential.Nested
import Canon.Lemmas.SymplecticKhovanov.Potential.SkewSphere
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.Matching

/-!
# Tests of the Lagrangians of matchings for a potential

For the flat potential they are those of the flat Kähler form.  For every potential on the slices
exactly the crossingless matchings have one; it is a product of two-spheres, compact, exact and
Lagrangian for the form of the potential in the fibre over the endpoints, and unique up to
Hamiltonian isotopy.  It depends on the potential.
-/

namespace KahlerPotential.MatchingSanity

open EmbeddedKahler Set SymplecticKhovanov KhovanovStudies.SymplecticKhovanov

variable {n : ℕ} {α : ℝ} {φ : ℕ → ℂ → ℝ} {δ : Fin n → ℝ → ℂ} {μ : Fin (2 * n) → ℝ}
  {L L' : Set (Slice n)}

section Flat

/-- For the flat potential the Lagrangians of a matching are those of the flat Kähler form. -/
theorem isMatchingLagrangian_flat_iff :
    KahlerPotential.IsMatchingLagrangian (fun _ z => ‖z‖ ^ 2 / 4) n δ L ↔
      SymplecticKhovanov.IsMatchingLagrangian n δ L :=
  KahlerPotential.isMatchingLagrangian_flat_iff

/-- The same for the nested matching. -/
theorem isNestedMatchingLagrangian_flat_iff :
    KahlerPotential.IsNestedMatchingLagrangian (fun _ z => ‖z‖ ^ 2 / 4) n μ L ↔
      SymplecticKhovanov.IsNestedMatchingLagrangian n μ L :=
  and_congr_right fun _ => isMatchingLagrangian_flat_iff

end Flat

section Matchings

/-- For every potential the matchings that have a Lagrangian are those by disjoint embedded arcs,
straight near their midpoints. -/
theorem exists_isMatchingLagrangian_iff (hφ : IsSlicePotential n α φ) :
    (∃ L, KahlerPotential.IsMatchingLagrangian φ n δ L) ↔ IsCrossinglessMatching δ := by
  refine ⟨fun ⟨L, hL⟩ => ?_, fun hδ => (hφ.exists_isMatchingLagrangian hδ).imp fun _ => And.left⟩
  cases n with
  | zero => exact ⟨fun k => k.elim0, fun k => k.elim0⟩
  | succ n => exact hL.1

/-- For every function the Lagrangian lies in the fibre over the endpoints. -/
theorem subset_fibre (h : KahlerPotential.IsMatchingLagrangian φ n δ L) :
    L ⊆ fibre n (endpoints δ) := by
  cases n with
  | zero => exact fun y _ => by simp [fibre]
  | succ n =>
  obtain ⟨-, L', c, σ, U, s₀, V, c', σ', U', -, -, -, -, hV, hU', hc', rfl⟩ := h
  rintro _ ⟨y, hy, rfl⟩
  have h0 : y ∈ fibre (n + 1) (collision δ s₀) := by
    obtain ⟨u, rfl, hu, -⟩ := hV.eq_vanishingSet ▸ hy
    exact (hu s₀ ⟨le_rfl, hV.lt_one⟩).1
  have h1 := (hU'.isLiouvilleLine y (by simpa using h0) (hc' y hy) (1 + σ')
    ⟨by linarith [hU'.rescaling_pos], le_rfl⟩).1
  simpa [FurtherTheory.SymplecticKhovanov.collision_zero] using h1

/-- It is diffeomorphic to a product of `n` two-spheres. -/
theorem isSpherePower (hφ : IsSlicePotential n α φ)
    (hL : KahlerPotential.IsMatchingLagrangian φ n δ L) : IsSpherePower n L :=
  isSpherePower_of_isMatching hφ hL

/-- **It is a Lagrangian for the potential**, compact and exact, in the fibre over the endpoints. -/
theorem isCompactExactLagrangian (hφ : IsSlicePotential n α φ) (hn : 1 ≤ n)
    (hL : KahlerPotential.IsMatchingLagrangian φ n δ L) :
    KahlerPotential.IsCompactExactLagrangian (slicePotential n φ) (fibre n (endpoints δ)) L :=
  isCompactExactLagrangian_of_isMatching hn hφ hL

/-- It is unique up to Hamiltonian isotopy for the potential. -/
theorem areHamiltonianIsotopic (hφ : IsSlicePotential n α φ) (hn : 1 ≤ n)
    (hL : KahlerPotential.IsMatchingLagrangian φ n δ L)
    (hL' : KahlerPotential.IsMatchingLagrangian φ n δ L') :
    KahlerPotential.AreHamiltonianIsotopic (slicePotential n φ) (fibre n (endpoints δ)) L L' :=
  areHamiltonianIsotopic_of_isMatching hn hφ hL hL'

end Matchings

section Nested

/-- Exactly the increasing points have a nested matching with a Lagrangian. -/
theorem exists_isNestedMatchingLagrangian_iff (hφ : IsSlicePotential n α φ) :
    (∃ L, KahlerPotential.IsNestedMatchingLagrangian φ n μ L) ↔ StrictMono μ :=
  ⟨fun ⟨_, h⟩ => h.1, fun hμ => (hφ.exists_isNestedMatchingLagrangian hμ).imp fun _ => And.left⟩

/-- It is a Lagrangian for the potential, compact and exact, in the fibre over the points. -/
theorem isCompactExactLagrangian_nested (hφ : IsSlicePotential n α φ) (hn : 1 ≤ n)
    (hL : KahlerPotential.IsNestedMatchingLagrangian φ n μ L) :
    KahlerPotential.IsCompactExactLagrangian (slicePotential n φ) (fibre n fun k => (μ k : ℂ)) L :=
  isCompactExactLagrangian_of_isNested hn hφ hL

/-- **The Lagrangian depends on the potential**: for some potential the sphere of the Hermitian
matrices in the fibre, the flat Lagrangian of two points, is not one. -/
theorem exists_not_isNestedMatchingLagrangian_hermitian :
    ∃ φ, IsSlicePotential 1 2 φ ∧
      ¬ KahlerPotential.IsNestedMatchingLagrangian φ 1 ![0, 1]
        {y | y ∈ fibre 1 ![0, 1] ∧ (sliceMatrix y).IsHermitian} := by
  obtain ⟨φ, hφ, y, hy, v, hv, w, hw, h⟩ := exists_kahlerForm_realSphere_ne_zero
  refine ⟨φ, hφ, fun hL => h ?_⟩
  have h1 : {y | y ∈ fibre 1 ![0, 1] ∧ (sliceMatrix y).IsHermitian} =
      realSphere adjointMap (1 / 2) := by
    ext y
    have h1 : adjointMap y = y ↔ (sliceMatrix y).IsHermitian := by
      rw [Matrix.IsHermitian.ext_iff, Subtype.ext_iff, PiLp.ext_iff]
      simp [Prod.forall, Fin.forall_fin_two, adjointMap, sliceMatrix]
    rw [Set.mem_ofPred_eq, ← h1, fibre_one]
    simp [realSphere, quadric, and_comm]
  exact (isCompactExactLagrangian_of_isNested le_rfl hφ (h1 ▸ hL)).kahlerForm_eq_zero y hy v hv w hw

end Nested

end KahlerPotential.MatchingSanity
