/-
Integrals against the Liouville measure as limits of averages near the relation of a surface group.
-/
import Canon.Lemmas.WittenVolume.SU2Mass
import Canon.Lemmas.WittenVolume.SliceOrbitLimit

/-!
# Integrals against the Liouville measure as weighted averages

The averages of a continuous invariant function of `2 g` elements of `SU(2)`, weighted by a
central approximate unit at their product of commutators, tend to a multiple of its integral over
the representation space.  The laws converge near every irreducible orbit, and their masses tend
to the mass of the limit, so nothing escapes to the reducible orbits.

## Main statements

* `ConjectureProofs.SymplecticVolume.tendsto_integral_of_tendsto_mass`: convergence from local
  limits and masses.
* `ConjectureProofs.SymplecticVolume.tendsto_integral_orbitLaw`: the limit of the averages.
* `ConjectureProofs.SymplecticVolume.integrable_liouvilleMeasure`: continuous functions are
  integrable.
-/

open Matrix MeasureTheory Filter Topology WittenVolume SymplecticVolume SU2Rep
open scoped ENNReal ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace ConjectureProofs.SymplecticVolume

section Portmanteau

variable {Q : Type*} [MetricSpace Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]

/-- A finite measure carried by an open set on which it is the local limit of finite measures,
their masses tending to its mass, is their limit on all continuous functions. -/
theorem tendsto_integral_of_tendsto_mass {α : Type*} {l : Filter α} {ν : α → Measure Q}
    [∀ i, IsFiniteMeasure (ν i)] {m : Measure Q} [IsFiniteMeasure m] {R : Set Q} (hR : IsOpen R)
    (hmR : m Rᶜ = 0) (hloc : IsLocalLimit l ν m R)
    (hmass : Tendsto (fun i => (ν i).real Set.univ) l (𝓝 (m.real Set.univ))) (F : C(Q, ℝ)) :
    Tendsto (fun i => ∫ q, F q ∂ν i) l (𝓝 (∫ q, F q ∂m)) := by
  obtain ⟨w, hw0, hw1, hws, hwm, hwR⟩ := exists_cutoff hR
  have hint : ∀ (μ : Measure Q) [IsFiniteMeasure μ] (f : C(Q, ℝ)), Integrable f μ :=
    fun μ _ f => f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have key : ∀ f : C(Q, ℝ), (∀ q, 0 ≤ f q) → ∀ ε > 0,
      ∀ᶠ i in l, ∫ q, f q ∂m - ε ≤ ∫ q, f q ∂ν i := by
    intro f hf ε hε
    have h1 : Tendsto (fun n => ∫ q, (w n * f) q ∂m) atTop (𝓝 (∫ q, f q ∂m)) := by
      refine tendsto_integral_of_dominated_convergence (fun q => f q)
        (fun n => (w n * f).continuous.aestronglyMeasurable) (hint m f)
        (fun n => .of_forall fun q => ?_) ?_
      · rw [ContinuousMap.mul_apply, norm_mul, Real.norm_of_nonneg (hw0 n q),
          Real.norm_of_nonneg (hf q)]
        exact mul_le_of_le_one_left (hf q) (hw1 n q)
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hmR] with q hq
        obtain ⟨n, hn⟩ := hwR q (not_not.1 hq)
        refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun k hk => ?_⟩)
        have : w k q = 1 := hwm hk hn
        simp [this]
    obtain ⟨n, hn⟩ := (h1.eventually (eventually_gt_nhds (by linarith :
      ∫ q, f q ∂m - ε / 2 < ∫ q, f q ∂m))).exists
    have h2 := (hloc (w n * f) ((tsupport_mul_subset_left (f := ⇑(w n)) (g := ⇑f)).trans
      (hws n))).2
    filter_upwards [h2.eventually (eventually_gt_nhds (by linarith :
      ∫ q, (w n * f) q ∂m - ε / 2 < ∫ q, (w n * f) q ∂m))] with i hi
    have hle : ∫ q, (w n * f) q ∂ν i ≤ ∫ q, f q ∂ν i := integral_mono (hint _ _) (hint _ _)
      fun q => mul_le_of_le_one_left (hf q) (hw1 n q)
    linarith
  obtain ⟨C, hC⟩ : ∃ C, ∀ q, ‖F q‖ ≤ C := ⟨‖F‖, F.norm_coe_le_norm⟩
  have e1 : ∀ (μ : Measure Q) [IsFiniteMeasure μ],
      ∫ q, (F + ContinuousMap.const Q C) q ∂μ = ∫ q, F q ∂μ + μ.real Set.univ * C :=
    fun μ _ => by
      simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
      rw [integral_add (hint μ F) (integrable_const C), integral_const, smul_eq_mul]
  have e2 : ∀ (μ : Measure Q) [IsFiniteMeasure μ],
      ∫ q, (ContinuousMap.const Q C - F) q ∂μ = μ.real Set.univ * C - ∫ q, F q ∂μ :=
    fun μ _ => by
      simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply]
      rw [integral_sub (integrable_const C) (hint μ F), integral_const, smul_eq_mul]
  have hm : Tendsto (fun i => (ν i).real Set.univ * C) l (𝓝 (m.real Set.univ * C)) :=
    hmass.mul_const C
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [key (F + ContinuousMap.const Q C) (fun q => by
      simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
      have := hC q
      rw [Real.norm_eq_abs, abs_le] at this
      linarith) (ε / 4) (by linarith),
    key (ContinuousMap.const Q C - F) (fun q => by
      simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply]
      have := hC q
      rw [Real.norm_eq_abs, abs_le] at this
      linarith) (ε / 4) (by linarith),
    (Metric.tendsto_nhds.1 hm) (ε / 4) (by linarith)] with i h1 h2 h3
  rw [e1 m, e1 (ν i)] at h1
  rw [e2 m, e2 (ν i)] at h2
  rw [Real.dist_eq, abs_lt] at h3 ⊢
  constructor <;> linarith

end Portmanteau

attribute [local instance] isTopologicalGroup_su2 compactSpace_su2 secondCountableTopology_su2
attribute [local instance] homTopology

variable {Γ : Type*} [Group Γ] {g : ℕ} {a b : Fin g → Γ}
  [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)]

/-- The factor between the averages and the integrals against the Liouville measure. -/
def volumeFactor (g : ℕ) : ℝ := (2 * Real.pi ^ 2) ^ (g - 1) / 2

/-- The factor is positive. -/
theorem volumeFactor_pos (g : ℕ) : 0 < volumeFactor g := by
  rw [volumeFactor]
  positivity

/-- **The averages of a continuous class function near the relation** tend to the multiple of its
integral against the Liouville measure. -/
theorem tendsto_integral_orbitLaw [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] (μ : Measure (specialUnitaryGroup (Fin 2) ℂ))
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (hab : IsStandardGenerators a b) (hg : 2 ≤ g)
    {χ : ℕ → specialUnitaryGroup (Fin 2) ℂ → ℝ} (hχ : IsApproxUnit atTop μ χ)
    (hcen : ∀ n k z, χ n (k * z * k⁻¹) = χ n z)
    (F : C(ConjOrbits (Fin g × Fin 2) (specialUnitaryGroup (Fin 2) ℂ), ℝ)) :
    Tendsto (fun n => ∫ x, χ n (relator x g) * F (conjOrbit x)
        ∂Measure.pi fun _ : Fin g × Fin 2 => μ) atTop
      (𝓝 (volumeFactor g * ∫ q, F (toOrbit a b q) ∂liouvilleMeasure g Γ)) := by
  have : μ.IsMulRightInvariant := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μ
  let _ : MeasurableSpace (ConjOrbits (Fin g × Fin 2) (specialUnitaryGroup (Fin 2) ℂ)) := borel _
  have : BorelSpace (ConjOrbits (Fin g × Fin 2) (specialUnitaryGroup (Fin 2) ℂ)) := ⟨rfl⟩
  have := secondCountableTopology_conjOrbits (G := specialUnitaryGroup (Fin 2) ℂ) (Fin g × Fin 2)
  let _ := TopologicalSpace.metrizableSpaceMetric
    (ConjOrbits (Fin g × Fin 2) (specialUnitaryGroup (Fin 2) ℂ))
  have : FiniteDimensional ℝ (Matrix (Fin 2) (Fin 2) ℂ) := Module.Finite.trans ℂ _
  have : Finite (Subgroup.center (specialUnitaryGroup (Fin 2) ℂ)) := Nat.finite_of_card_ne_zero (by
    rw [natCard_center_su2]; norm_num)
  have hι : Continuous (Submonoid.subtype (specialUnitaryGroup (Fin 2) ℂ)) := continuous_subtype_val
  have hinj : Function.Injective (Submonoid.subtype (specialUnitaryGroup (Fin 2) ℂ)) :=
      Subtype.val_injective
  obtain ⟨ec, hec⟩ := exists_expCoord_su2
  obtain ⟨U₀, hU₀, hU₀0, himg, hU₀i, c, hc0, hc, hμU⟩ :=
    exists_coordChart μ su2Basis hι hinj mem_su2_iff_mem_lieAlgebra hec
  have hcval := coordChartConst_su2 μ hec hU₀ hU₀0 hU₀i hc hμU
  set K := volumeFactor g with hKdef
  have hK0 : 0 < K := volumeFactor_pos g
  set P : ℝ := (4 * Real.pi ^ 2) ^ (3 * g - 3) with hP
  have hP0 : 0 < P := by positivity
  have hcK : c.toReal ^ (2 * g) /
      ((Nat.card (Subgroup.center (specialUnitaryGroup (Fin 2) ℂ)) : ℝ) * c.toReal ^ 2) * P =
        K := by
    rw [natCard_center_su2, hP, hKdef, volumeFactor]
    have hcv : c.toReal = 1 / (4 * √2 * Real.pi ^ 2) := by
      rw [hcval, ENNReal.toReal_ofReal (by positivity)]
    obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    rw [hcv, show 2 * (k + 1) = 2 * k + 2 by ring, show 3 * (k + 1) - 3 = 3 * k by omega,
      Nat.add_sub_cancel, pow_add, pow_mul, pow_mul]
    have h2 : (1 / (4 * √2 * Real.pi ^ 2)) ^ 2 = 1 / (32 * Real.pi ^ 4) := by
      rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    rw [h2]
    have h3 : (1 / (32 * Real.pi ^ 4)) * (4 * Real.pi ^ 2) ^ 3 = 2 * Real.pi ^ 2 := by
      field_simp
      ring
    rw [← h3, mul_pow]
    push_cast
    field_simp
    rw [← mul_pow]
    congr 1
    field_simp
  set M : Measure (ConjOrbits (Fin g × Fin 2) (specialUnitaryGroup (Fin 2) ℂ)) :=
    ENNReal.ofReal K • (liouvilleMeasure g Γ).map (toOrbit a b) with hMdef
  have he := hab.isClosedEmbedding_toOrbit.measurableEmbedding
  have hsum : Summable fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
    (summable_nat_add_iff 1 (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹)).2
      (Real.summable_nat_pow_inv.2 one_lt_two)
  have := fun n => isFiniteMeasure_orbitLaw (g := g) μ (hχ.continuous n)
  -- the mass of the limit
  set T : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ (2 * g) with hT
  have hT0 : 0 ≤ T := tsum_nonneg fun n => by positivity
  have hMuniv : M Set.univ = ENNReal.ofReal T := by
    rw [hMdef, Measure.smul_apply, smul_eq_mul, he.map_apply, Set.preimage_univ,
      hab.liouvilleMeasure_univ hg, ← ENNReal.ofReal_mul hK0.le]
    congr 1
    rw [hKdef, volumeFactor]
    field_simp
    exact hT.symm
  have : IsFiniteMeasure M := ⟨by rw [hMuniv]; exact ENNReal.ofReal_lt_top⟩
  -- where it lives
  set R : Set (ConjOrbits (Fin g × Fin 2) (specialUnitaryGroup (Fin 2) ℂ)) :=
    conjOrbit '' {x | ∃ p q, x p * x q ≠ x q * x p} with hRdef
  have hRopen : IsOpen R := by
    refine isOpenMap_conjOrbit _ ?_
    simp only [Set.ofPred_exists]
    exact isOpen_iUnion fun p => isOpen_iUnion fun q =>
      isOpen_ne_fun (by fun_prop) (by fun_prop)
  have hM1 : M (conjOrbit '' {x | relator x g = 1})ᶜ = 0 := by
    rw [hMdef, Measure.smul_apply, smul_eq_mul, he.map_apply, ← hab.range_toOrbit,
      Set.preimage_compl, Set.preimage_range, Set.compl_univ, measure_empty, mul_zero]
  have hMR : M Rᶜ = 0 := by
    rw [hMdef, Measure.smul_apply, smul_eq_mul, he.map_apply]
    refine mul_eq_zero_of_right _ (measure_mono_null ?_
      (liouvilleMeasure_compl_irreducibleLocus g Γ))
    intro c hc hirr
    induction c using Quotient.inductionOn with | _ ρ => ?_
    exact hc ⟨_, (hab.mk_mem_irreducibleLocus_iff_generatorTuple ρ).1 hirr, rfl⟩
  -- the local limit at an orbit
  have hlocal : ∀ q ∈ R, ∃ O, IsOpen O ∧ q ∈ O ∧
      IsLocalLimit atTop (fun n => orbitLaw μ (χ n)) M O := by
    rintro _ ⟨x₀, ⟨p₀, q₀, hpq⟩, rfl⟩
    by_cases hrel : relator x₀ g = 1
    swap
    · obtain ⟨U, hU, hUc, hUs⟩ := exists_mem_nhds_isClosed_subset
        (isOpen_compl_singleton.mem_nhds
          (Ne.symm hrel : (1 : specialUnitaryGroup (Fin 2) ℂ) ≠ relator x₀ g))
      have hO : IsOpen (conjOrbit '' {y : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ |
          relator y g ∉ U}) :=
        isOpenMap_conjOrbit _ (hUc.isOpen_compl.preimage (continuous_relator g))
      refine ⟨_, hO, ⟨x₀, fun h => hUs h rfl, rfl⟩,
        isLocalLimit_of_eventually_zero ?_ (measure_mono_null ?_ hM1)⟩
      · filter_upwards [hχ.eventually_eq_zero U hU] with n hn
        rw [orbitLaw, Measure.map_apply continuous_conjOrbit.measurable hO.measurableSet,
          withDensity_apply _ (hO.preimage continuous_conjOrbit).measurableSet]
        refine setLIntegral_eq_zero (hO.preimage continuous_conjOrbit).measurableSet ?_
        rintro y ⟨w, hw, hwy⟩
        obtain ⟨k, rfl⟩ := Quotient.exact hwy
        simp only [relator_conj, hcen, hn _ hw, ENNReal.ofReal_zero, Pi.zero_apply]
      · rintro _ ⟨y, hy, rfl⟩ ⟨w, hw, hwy⟩
        obtain ⟨k, rfl⟩ := Quotient.exact hwy
        refine hy ?_
        rw [relator_conj, hw, mul_one, mul_inv_cancel]
        exact mem_of_mem_nhds hU
    have hcent : ∀ k, (∀ i, k * x₀ i = x₀ i * k) → k ∈ Subgroup.center
        (specialUnitaryGroup (Fin 2) ℂ) := by
      intro k hk
      let σ : FreeGroup (Fin g × Fin 2) →* (specialUnitaryGroup (Fin 2) ℂ) := FreeGroup.lift x₀
      refine mem_center_su2_iff.2 (eq_one_or_eq_neg_one_of_commute (ρ := σ)
        ((forall_invariant_iff_exists_not_commute σ).2 ⟨FreeGroup.of p₀, FreeGroup.of q₀,
          by simpa [σ] using hpq⟩) fun γ => ?_)
      induction γ using FreeGroup.induction_on with
      | C1 => simp
      | of i => simpa [σ] using hk i
      | inv_of i h => exact map_inv σ _ ▸ (Commute.inv_right (h : Commute k (σ _))).eq
      | mul u v hu hv => exact map_mul σ u v ▸ (Commute.mul_right (hu : Commute k _) hv).eq
    let e : (Fin 3 ⊕ Fin (6 * g - 6)) ⊕ Fin 3 ≃ (Fin g × Fin 2) × Fin 3 :=
      Fintype.equivOfCardEq (by simp; omega)
    obtain ⟨S, hS⟩ := exists_slice hι hinj mem_su2_iff_mem_lieAlgebra su2Basis hec
      adMatrix_mul_transpose e x₀ hrel hcent hU₀ hU₀0 hU₀i
    refine ⟨conjOrbit '' S.orbitSet, isOpenMap_conjOrbit _ S.isOpen_orbitSet,
      ⟨x₀, S.mem_orbitSet, rfl⟩,
      S.isLocalLimit_orbitLaw μ hι hinj mem_su2_iff_mem_lieAlgebra su2Basis hec e hU₀ hU₀i himg
        hc0 hc hμU hM1 ?_ hχ hcen⟩
    intro W hW hWm
    rw [hMdef, Measure.smul_apply, smul_eq_mul,
      hab.map_toOrbit_liouvilleMeasure_image S.isOpen_Bu
        (y := fun u => S.τ u 0) (D := fun u => S.jac su2Basis e (0, u, 0)) ?_ ?_ ?_ ?_ ?_ hW hWm]
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun u => ?_
      rw [← ENNReal.ofReal_mul hK0.le, ← ENNReal.ofReal_mul (by positivity), ← hP]
      congr 1
      rw [← hcK]
      field_simp
    · exact fun i u hu => ((S.contDiffAt_τ u hu 0 S.zero_mem_Bw i).comp u
        (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
    · intro u hu
      rw [S.relator_τ u hu 0 S.zero_mem_Bw]
      exact hinj (by rw [hec, map_zero, NormedSpace.exp_zero, map_one])
    · intro u hu
      by_contra! hcom
      have hcen' : ∀ i, S.τ u 0 i ∈ Subgroup.center (specialUnitaryGroup (Fin 2) ℂ) := fun i =>
        (S.conj_τ _ (u, 0) ⟨hu, S.zero_mem_Bw⟩ (u, 0) ⟨hu, S.zero_mem_Bw⟩
          fun j => mul_inv_eq_of_eq_mul (hcom i j)).1
      have hall : ∀ k : (specialUnitaryGroup (Fin 2) ℂ), k ∈ Subgroup.center
          (specialUnitaryGroup (Fin 2) ℂ) := fun k =>
        (S.conj_τ _ (u, 0) ⟨hu, S.zero_mem_Bw⟩ (u, 0) ⟨hu, S.zero_mem_Bw⟩
          fun j => mul_inv_eq_of_eq_mul (Subgroup.mem_center_iff.1 (hcen' j) k)).1
      exact hpq (Subgroup.mem_center_iff.1 (hall (x₀ q₀)) (x₀ p₀))
    · exact S.injOn_conjOrbit_τ
    · intro u hu
      obtain ⟨H, -, hH, hHD⟩ := hS u hu
      exact ⟨H, hH, hHD⟩
  -- all continuous functions
  have hall : IsLocalLimit atTop (fun n => orbitLaw μ (χ n)) M R := by
    choose O hOo hqO hOl using hlocal
    intro f hf
    refine isLocalLimit_iUnion (fun q : R => O q q.2) (fun q => hOo _ _)
      (fun q => hOl _ _) f fun q hq => ?_
    exact Set.mem_iUnion.2 ⟨⟨q, hf hq⟩, hqO q (hf hq)⟩
  have hmass : Tendsto (fun n => (orbitLaw (g := g) μ (χ n)).real Set.univ) atTop
      (𝓝 (M.real Set.univ)) := by
    rw [measureReal_def, hMuniv, ENNReal.toReal_ofReal hT0]
    refine (tendsto_integral_approxUnit_commutatorMap μ (specialUnitaryGroup (Fin 2) ℂ).subtype
      continuous_subtype_val Subtype.val_injective (isIrrepSystem_binaryForms μ) hsum hg hχ).congr
      fun n => ?_
    have h := integral_orbitLaw μ (hχ.continuous n) (hχ.nonneg n)
      (ContinuousMap.const (ConjOrbits (Fin g × Fin 2) (specialUnitaryGroup (Fin 2) ℂ)) (1 : ℝ))
    simp only [ContinuousMap.const_apply, mul_one, integral_const, smul_eq_mul] at h
    rw [h, ← (measurePreserving_uncurryPairs μ).map_eq, integral_map
      (f := fun x => χ n (relator x g))
      (measurePreserving_uncurryPairs μ).measurable.aemeasurable
      ((hχ.continuous n).comp (continuous_relator g)).aestronglyMeasurable]
    simp only [relator_uncurryPairs]
  have h := tendsto_integral_of_tendsto_mass hRopen hMR hall hmass F
  simp only [integral_orbitLaw μ (hχ.continuous _) (hχ.nonneg _)] at h
  rwa [hMdef, integral_smul_measure, ENNReal.toReal_ofReal hK0.le, he.integral_map,
    smul_eq_mul] at h

omit [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)] in
/-- The representation space is compact. -/
theorem compactSpace_repSpace (Γ : Type*) [Group Γ] : CompactSpace (RepSpace Γ) :=
  compactSpace_quotient isInducing_homTopology (conjSetoid Γ)

/-- **Continuous functions are integrable** against the Liouville measure of a surface group of
genus at least two. -/
theorem integrable_liouvilleMeasure (hab : IsStandardGenerators a b) (hg : 2 ≤ g)
    {E : Type*} [NormedAddCommGroup E] {f : RepSpace Γ → E}
    (hf : Continuous f) : Integrable f (liouvilleMeasure g Γ) := by
  have := compactSpace_repSpace Γ
  have : IsFiniteMeasure (liouvilleMeasure g Γ) := ⟨by
    rw [hab.liouvilleMeasure_univ hg]; exact ENNReal.ofReal_lt_top⟩
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end ConjectureProofs.SymplecticVolume
