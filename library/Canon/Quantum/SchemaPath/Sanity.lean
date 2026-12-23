import Canon.Quantum.SchemaPath
import Canon.Quantum.EnergyGap.Sanity
import Canon.Quantum.ToricCodeSchema.Sanity
import Canon.Quantum.TopologicalOrder.Sanity
import Canon.Lemmas.ComplementaryLemmas.Quantum.GappedPath
import Canon.Lemmas.ComplementaryLemmas.Quantum.NeighbourGap
import Canon.Lemmas.ComplementaryLemmas.Quantum.TorusGroundSpace
import Canon.Quantum.HamiltonianSchema
import Canon.Triangulation.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Canon.Lemmas.Quantum.ZeroSchema
import Canon.Lemmas.Quantum.SchemaScaling
import Canon.Lemmas.Quantum.ToricCodeGap
import Canon.Lemmas.Quantum.TopologicalOrder
import Mathlib.Tactic

/-!
# Tests for paths of Hamiltonian schemas

Paths: the family that rescales a schema from `1` down to `b` is a path from the schema to
its rescaling; a family that jumps from one schema to another one after `t = 0` is not a path.

The half of the product-state schema is another schema.
-/

namespace Quantum

namespace HamiltonianSchema.StablyConnected.Test

open HamiltonianSchema.Test

variable {d : ℕ} {c : Set ℕ}

/-! ### Paths -/

/-- The family that rescales the schema `S` from `1` down to `b`: at `t` in `[0, 1]` it is the
schema `S` with its terms multiplied by `1 - t (1 - b)`. -/
noncomputable def scaleFamily (S : HamiltonianSchema d c) (b : ℝ) :
    unitInterval → HamiltonianSchema d c :=
  fun t => S.scale (1 - t * (1 - b))

open Classical in
/-- The family that is the schema `S` at `t = 0` and the schema `S'` at every `t > 0`. -/
noncomputable def jumpFamily (S S' : HamiltonianSchema d c) :
    unitInterval → HamiltonianSchema d c :=
  fun t => if t = 0 then S else S'

/-- A constant family is a path. -/
theorem isPath_const (S : HamiltonianSchema d c) : IsPath fun _ : unitInterval => S :=
  fun _ _ _ => continuous_const

/-- The family that rescales a schema is a path. -/
theorem isPath_scaleFamily (S : HamiltonianSchema d c) (b : ℝ) : IsPath (scaleFamily S b) := by
  intro n K s
  show Continuous fun t : unitInterval =>
    (((1 - (t : ℝ) * (1 - b) : ℝ)) : ℂ) • S.localTerm K s
  exact (Complex.continuous_ofReal.comp (by fun_prop)).smul continuous_const

/-- The family that rescales a schema starts at the schema. -/
theorem scaleFamily_zero (S : HamiltonianSchema d c) (b : ℝ) : scaleFamily S b 0 = S := by
  show S.scale (1 - ((0 : unitInterval) : ℝ) * (1 - b)) = S
  rw [Set.Icc.coe_zero, zero_mul, sub_zero, HamiltonianSchema.scale_one]

/-- The family that rescales a schema ends at the schema rescaled by `b`. -/
theorem scaleFamily_one (S : HamiltonianSchema d c) (b : ℝ) :
    scaleFamily S b 1 = S.scale b := by
  show S.scale (1 - ((1 : unitInterval) : ℝ) * (1 - b)) = S.scale b
  rw [Set.Icc.coe_one, one_mul, sub_sub_cancel]

/-- A family that jumps from a schema to another one after `t = 0` is not a path: some term
of the two schemas differs, and it does not depend continuously on `t`. -/
theorem not_isPath_jumpFamily {S S' : HamiltonianSchema d c} (h : S ≠ S') :
    ¬ IsPath (jumpFamily S S') := by
  intro hp
  obtain ⟨n, K, s, hne⟩ : ∃ (n : ℕ) (K : AbstractSimplicialComplex (Fin n))
      (s : Finset (Fin n)), S.localTerm K s ≠ S'.localTerm K s := by
    by_contra hcon
    push Not at hcon
    exact h (HamiltonianSchema.ext_localTerm hcon)
  have hset : {t : unitInterval | (jumpFamily S S' t).localTerm K s = S'.localTerm K s} =
      {0}ᶜ := by
    ext t
    by_cases ht : t = 0
    · simp [jumpFamily, ht, hne]
    · simp [jumpFamily, ht]
  have hclosed : IsClosed ({0}ᶜ : Set unitInterval) :=
    hset ▸ isClosed_eq (hp n K s) continuous_const
  have hclopen : IsClopen ({0} : Set unitInterval) :=
    ⟨isClosed_singleton, isClosed_compl_iff.1 hclosed⟩
  rcases isClopen_iff.1 hclopen with h0 | h1
  · exact Set.singleton_ne_empty _ h0
  · have h2 : (1 : unitInterval) ∈ ({0} : Set unitInterval) := h1 ▸ Set.mem_univ _
    exact one_ne_zero (Set.mem_singleton_iff.1 h2)

/-- The family that is the schema without terms at `t = 0` and the schema with weights read off
the closed stars afterwards is not a path. -/
theorem not_isPath_jumpFamily_zeroSchema :
    ¬ IsPath (jumpFamily (zeroSchema 2 {1}) (starWeightedSchema {1})) :=
  not_isPath_jumpFamily fun h =>
    IsStable.Test.not_isStable_zeroSchema (h ▸ Quantum.isStable_starWeightedSchema {1})

/-! ### Paths on which the energy gap stays open -/

section Gap

variable {size : ∀ n : ℕ, AbstractSimplicialComplex (Fin n) → ℝ}

/-- The sphere has triangulations with arbitrarily many vertices. -/
theorem exists_le_numVertices_sphere (r : ℝ) :
    ∃ T : TriangulationB (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), r ≤ T.numVertices := by
  obtain ⟨n, hn⟩ := exists_nat_ge r
  obtain ⟨T, hT, -⟩ := exists_triangulation_sphere_fan (max n 4) (le_max_right _ _)
  exact ⟨T, hn.trans (by rw [hT]; exact_mod_cast le_max_left n 4)⟩

/-- Scaled by zero, a schema has no terms. -/
theorem scale_zero (S : HamiltonianSchema d c) : S.scale 0 = zeroSchema d c :=
  HamiltonianSchema.ext_localTerm fun n K s => by
    simp [HamiltonianSchema.scale_localTerm, zeroSchema]

end Gap

/-! ### The relation -/

/-- The product-state schema with qubits on the edges and the schema with half its terms are
two schemas: on the boundary of the tetrahedron their Hamiltonians multiply the configuration
with all qubits in the state `1` by an energy that is not `0` and by half of it. -/
theorem productSchema_ne_scale : productSchema {2} ≠ (productSchema {2}).scale (1 / 2) := by
  intro h
  let K := AbstractSimplicialComplex.simplexBoundaryB 2
  have h1 := congrArg (fun S : HamiltonianSchema 2 {2} =>
    S.hamiltonian K (EuclideanSpace.single (fun _ => 1) 1)) h
  simp only [HamiltonianSchema.scale_hamiltonian, smul_apply] at h1
  rw [show (productSchema {2}).hamiltonian K = sumLocalTerms 2 {2} K (productTerm {2} K) from
    HamiltonianSchema.ofRule_hamiltonian isSurfaceComplex_simplexBoundary,
    sumLocalTerms_productTerm_single] at h1
  have h2 := congrArg (fun φ : EuclideanSpace ℂ (sites {2} K → Fin 2) =>
    φ.ofLp fun _ => 1) h1
  have he : ({0, 1} : Finset (Fin 4)) ∈ sites {2} K :=
    mem_sites.2 ⟨AbstractSimplicialComplex.mem_faces_simplexBoundary.2
      ⟨Finset.insert_nonempty _ _, by decide⟩, by decide⟩
  have hne : productEnergy {2} K (fun _ => 1) ≠ 0 := fun h0 =>
    (show (1 : Fin 2) ≠ 0 by decide)
      (congrFun ((productEnergy_eq_zero_iff {2} K _).mp h0) ⟨_, he⟩)
  simp at h2
  have h3 : (productEnergy {2} K (fun _ => 1) : ℂ) = 0 := by linear_combination 2 * h2
  exact hne (by exact_mod_cast h3)

/-- The Hamiltonian of the toric code has no energy between its ground energy and this plus
`2 · min Je Jm`. -/
theorem groundEnergy_toricCode_add_le {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) {Je Jm μ : ℝ}
    (hJe : 0 < Je) (hJm : 0 < Jm)
    (hμ : Module.End.HasEigenvalue (toricCode.hamiltonian K Je Jm).toLinearMap (μ : ℂ))
    (hne : μ ≠ groundEnergy (toricCode.hamiltonian K Je Jm)) :
    groundEnergy (toricCode.hamiltonian K Je Jm) + 2 * min Je Jm ≤ μ := by
  obtain ⟨E₀, hE₀, h⟩ := toricCode.hamiltonian_levels K hJe hJm
  have hg : groundEnergy (toricCode.hamiltonian K Je Jm) = E₀ := by
    refine groundEnergy_eq_of_isLeast _ _ ⟨hE₀, fun ν hν => ?_⟩
    by_cases hν' : ν = E₀
    · exact hν'.ge
    · linarith [h ν hν hν', lt_min hJe hJm]
  rw [hg] at hne ⊢
  exact h μ hμ hne

/-- On a triangulated closed surface the product-state schema has one ground state, and its other
energies lie above the ground energy by at least `1`. -/
theorem groundSpace_productSchema (c : Set ℕ) {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    (hK : IsSurfaceComplex K) :
    Module.finrank ℂ (groundSpace ((productSchema c).hamiltonian K)) = 1 ∧
      ∀ μ : ℝ, Module.End.HasEigenvalue ((productSchema c).hamiltonian K).toLinearMap (μ : ℂ) →
        μ ≠ groundEnergy ((productSchema c).hamiltonian K) →
          groundEnergy ((productSchema c).hamiltonian K) + 1 ≤ μ := by
  classical
  rw [productSchema_hamiltonian c hK]
  obtain ⟨h1, h2⟩ := ComplementaryLemmas.groundSpace_diagonalHamiltonian
    ((productEnergy_eq_zero_iff c K 0).2 rfl) zero_le_one fun x hx => by
      rw [productEnergy] at hx ⊢
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast hx)
  refine ⟨h1.trans ?_, h2⟩
  simp only [productEnergy_eq_zero_iff]
  rw [Finset.filter_eq' Finset.univ, if_pos (Finset.mem_univ _), Finset.card_singleton]

end HamiltonianSchema.StablyConnected.Test

end Quantum
