/-
Tests of the partition function as a tempered distribution.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Basic
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.Damping
import Canon.QuantumTeichmuller.KnotTriangulations
import Canon.QuantumTeichmuller.PartitionFunction.Sanity
import Canon.StatementNotions.AdmissibleTriangulation.Sanity
import Canon.StatementNotions.PartitionDistribution

/-!
# Tests of partition functions as tempered distributions

The distribution is unique and has the values of the library's partition function, it is the
integral where that converges absolutely, for closed triangulations it is the partition value, for a
single tetrahedron the weight, with two sides glued a multiple of the delta distribution, and there
is none when the delta factors are dependent.
-/

noncomputable section

open Filter MeasureTheory QuantumTeichmuller QuantumTeichmuller.OrderedTriangulation
open scoped SchwartzMap Topology

namespace StatementNotions

variable {X : OrderedTriangulation} {b : ℂ} {α : X.Shape} {Q : ℝ}
  {Z W : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ}

/-- The distribution has the values of the library's partition function. -/
theorem IsPartitionDistribution.partitionFunction_eq (h : IsPartitionDistribution b α Z)
    (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) : α.partitionFunction b φ = Z φ :=
  (h.2 φ).limUnder_eq

/-- A shaped triangulation has at most one partition function. -/
theorem IsPartitionDistribution.unique (hZ : IsPartitionDistribution b α Z)
    (hW : IsPartitionDistribution b α W) : Z = W :=
  ContinuousLinearMap.ext fun φ => tendsto_nhds_unique (hZ.2 φ) (hW.2 φ)

/-- Where the integral converges absolutely, it is the partition function. -/
theorem isPartitionDistribution_of_isConvergent (hα : α.IsAbsolutelyConvergent b) :
    IsPartitionDistribution b α Z ↔ ∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ),
      Z φ = ∫ x, α.integrand b x * φ (X.boundaryValues x) ∂X.constraintMeasure := by
  refine ⟨fun h φ => (h.partitionFunction_eq φ).symm.trans
    (α.partitionFunction_eq_integral (hα.2.1 φ)), fun h => ⟨hα.1, fun φ => ?_⟩⟩
  rw [h φ]
  exact tendsto_integral_gaussianDamping (hα.2.1 φ)

/-- At the parameters of the Teichmüller TQFT the damped integrals converge absolutely. -/
theorem integrable_damped (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hX : Function.Surjective X.faceForms) (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x => α.integrand b x * φ (X.boundaryValues x) * gaussianDamping ε x)
      X.constraintMeasure := by
  obtain ⟨ν, hν, hmap⟩ := exists_map_subtype_eq_constraintMeasure hX
  obtain ⟨M, hM⟩ := α.exists_norm_integrand_le hQ hb
  have hc : Continuous fun x => α.integrand b x * φ (X.boundaryValues x) *
      (gaussianDamping ε x : ℂ) :=
    ((α.continuous_integrand hQ hb).mul (φ.continuous.comp continuous_boundaryValues)).mul
      (Complex.continuous_ofReal.comp (continuous_gaussianDamping ε))
  rw [← hmap, integrable_map_measure hc.aestronglyMeasurable measurable_subtype_coe.aemeasurable]
  refine AndersenKashaev.integrable_of_norm_le_exp ν (hc.comp continuous_subtype_val)
    (K := M * SchwartzMap.seminorm ℂ 0 0 φ * Real.exp (1 / (4 * ε))) one_pos fun x => ?_
  have hn : ‖(x : X.Face → ℝ)‖ ^ 2 ≤ ∑ f, (x : X.Face → ℝ) f ^ 2 := by
    rcases isEmpty_or_nonempty X.Face with h | h
    · simp [Subsingleton.elim (x : X.Face → ℝ) 0]
    · obtain ⟨f, hf⟩ := Finite.exists_max fun f => ‖(x : X.Face → ℝ) f‖
      have : ‖(x : X.Face → ℝ)‖ ≤ ‖(x : X.Face → ℝ) f‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hf
      calc ‖(x : X.Face → ℝ)‖ ^ 2 ≤ ‖(x : X.Face → ℝ) f‖ ^ 2 := by gcongr
        _ = (x : X.Face → ℝ) f ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
        _ ≤ _ := Finset.single_le_sum (f := fun f => (x : X.Face → ℝ) f ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ f)
  have hg : ‖((gaussianDamping ε (x : X.Face → ℝ) : ℝ) : ℂ)‖ ≤
      Real.exp (1 / (4 * ε)) * Real.exp (-1 * ‖x‖) := by
    rw [Complex.norm_real, gaussianDamping, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : 0 ≤ ε * (‖x‖ - 1 / (2 * ε)) ^ 2 := by positivity
    have h2 : ε * (‖x‖ - 1 / (2 * ε)) ^ 2 = ε * ‖x‖ ^ 2 - ‖x‖ + 1 / (4 * ε) := by
      field_simp
      ring
    have h3 : ε * ‖x‖ ^ 2 ≤ ε * ∑ f, (x : X.Face → ℝ) f ^ 2 := by
      gcongr
      exact hn
    linarith
  rw [Function.comp_apply, norm_mul, norm_mul, mul_assoc (M * _)]
  exact mul_le_mul (mul_le_mul (hM _) (SchwartzMap.norm_le_seminorm ℂ φ _) (norm_nonneg _)
    ((norm_nonneg _).trans (hM x))) hg (norm_nonneg _)
      (mul_nonneg ((norm_nonneg _).trans (hM x)) (apply_nonneg _ _))

/-- For a closed triangulation the distribution is the number that the library calls its partition
value, times the value of the test function at the only point. -/
theorem IsPartitionDistribution.hasPartitionValue (h : IsPartitionDistribution b α Z)
    (hX : X.IsClosed) (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) {φ : 𝓢(X.BoundaryFace → ℝ, ℂ)}
    (hφ : φ 0 = 1) : α.HasPartitionValue b (Z φ) := by
  have : IsEmpty X.BoundaryFace := ⟨fun s => hX _ s.2⟩
  have hφ' : ∀ x, φ (X.boundaryValues x) = 1 := fun x => by
    rw [Subsingleton.elim (X.boundaryValues x) 0, hφ]
  refine ⟨hX, h.1, eventually_nhdsWithin_of_forall fun ε hε => ?_, ?_,
    (AndersenKashaev.parameter_cases hQ hb).1, by simp [hb]⟩
  · simpa only [hφ', mul_one] using integrable_damped hQ hb h.1 φ hε
  · simpa only [hφ', mul_one] using h.2 φ

/-- The partition function of a single tetrahedron is its weight. -/
theorem isPartitionDistribution_tetrahedron (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (ε : ℤˣ)
    (α : (tetrahedron ε).Shape) : ∀ Z, IsPartitionDistribution b α Z ↔ ∀ φ, Z φ =
      tetrahedralWeight b ε (α.angle 0 0 / Real.pi) (α.angle 0 2 / Real.pi)
        fun x => φ fun s => x s.1.2 := by
  intro Z
  let _ : Fintype (tetrahedron ε).BoundaryFace := instFintypeBoundaryFace _
  have hα := α.isAbsolutelyConvergent_of_forall_boundary (fun _ => rfl) hQ hb
  refine (isPartitionDistribution_of_isConvergent hα).trans (forall_congr' fun φ => ?_)
  rw [← α.partitionFunction_eq_integral (hα.2.1 φ),
    partitionFunction_tetrahedron_weight ε α b φ ?_ (hα.2.1 φ)]
  exact ((α.continuous_integrand hQ hb).mul
    (φ.continuous.comp continuous_boundaryValues)).measurable

/-- The partition function of a tetrahedron with two sides glued, whose integral does not converge
absolutely (`oneGluing_not_isConvergent`), is a multiple of the delta distribution. -/
theorem exists_isPartitionDistribution_oneGluing (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (α : oneGluing.Shape) : ∃ Z, IsPartitionDistribution b α Z ∧ ∀ φ, Z φ =
      tetrahedralFactor b 1 (α.angle 0 0 / Real.pi) (α.angle 0 2 / Real.pi) 0 * φ 0 := by
  obtain ⟨Z, hZ⟩ := exists_isPartitionDistribution hQ hb
    (fun w hw => isAdmissibleTriangulation_oneGluing.eq_zero hw) α
  have key : ∀ (h : Fintype oneGluing.BoundaryFace) (φ : 𝓢(oneGluing.BoundaryFace → ℝ, ℂ)),
      α.partitionFunction b φ =
        tetrahedralFactor b 1 (α.angle 0 0 / Real.pi) (α.angle 0 2 / Real.pi) 0 * φ 0 := by
    intro h
    obtain rfl : h = Subtype.fintype _ := Subsingleton.elim _ _
    exact oneGluing_partitionFunction hQ hb α
  exact ⟨Z, hZ, fun φ => (hZ.partitionFunction_eq φ).symm.trans (key _ φ)⟩

/-- The double of a tetrahedron has no partition function: its delta factors are dependent. -/
theorem not_exists_isPartitionDistribution_doubled (α : doubled.Shape) :
    ¬ ∃ Z, IsPartitionDistribution b α Z :=
  fun ⟨_, h⟩ => doubled_dependent.1 h.1

end StatementNotions

end
