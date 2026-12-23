import Canon.RepresentationTheory.Smooth.Measure
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Real

open MeasureTheory Measure
open scoped ENNReal NNReal

/-- For scalar and value ring `ℂ`, `C_c^∞(X; ℂ)` is the space `C_c^∞(X)` of `smoothCompactSupport`.
Catalogue: nt-def-vector-valued-locally-constant-compactly-supported-functions. -/
theorem smoothCompactSupportVec_complex (X : Type*) [TopologicalSpace X] :
    smoothCompactSupportVec ℂ X ℂ = smoothCompactSupport X :=
  rfl

/-- Degenerate case: on a compact space `X` the support condition is vacuous, and `C_c^∞(X; V)` is
the set of locally constant functions `X → V`.
Catalogue: nt-def-vector-valued-locally-constant-compactly-supported-functions. -/
theorem mem_smoothCompactSupportVec_iff_of_compactSpace (R X V : Type*) [Semiring R]
    [TopologicalSpace X] [CompactSpace X] [AddCommMonoid V] [Module R V] (f : X → V) :
    f ∈ smoothCompactSupportVec R X V ↔ IsLocallyConstant f :=
  ⟨And.left, fun hf => ⟨hf, HasCompactSupport.of_compactSpace f⟩⟩

/-- On an infinite discrete space a nonzero constant function is locally constant but not in
`C_c^∞(X; V)`: compact support is required.
Catalogue: nt-def-vector-valued-locally-constant-compactly-supported-functions. -/
theorem const_not_mem_smoothCompactSupportVec (X V : Type*) [TopologicalSpace X]
    [DiscreteTopology X] [Infinite X] [AddCommGroup V] [Module ℂ V] (v : V) (hv : v ≠ 0) :
    (fun _ : X => v) ∉ smoothCompactSupportVec ℂ X V := by
  rintro ⟨-, h⟩
  have hs : tsupport (fun _ : X => v) = Set.univ := by
    simp [tsupport, Function.support_const hv]
  rw [HasCompactSupport, hs] at h
  exact Set.infinite_univ h.finite_of_discrete

/-- The indicator `v · 1_{[0,1]}` on `ℝ` is compactly supported but not locally constant, hence not
in `C_c^∞(ℝ; V)`: local constancy is required.
Catalogue: nt-def-vector-valued-locally-constant-compactly-supported-functions. -/
theorem indicator_Icc_not_mem_smoothCompactSupportVec (V : Type*) [AddCommGroup V] [Module ℂ V]
    (v : V) (hv : v ≠ 0) :
    HasCompactSupport ((Set.Icc (0 : ℝ) 1).indicator fun _ => v) ∧
      (Set.Icc (0 : ℝ) 1).indicator (fun _ => v) ∉ smoothCompactSupportVec ℂ ℝ V := by
  refine ⟨HasCompactSupport.intro' isCompact_Icc isClosed_Icc
    fun _ hx => Set.indicator_of_notMem hx _, ?_⟩
  rintro ⟨h, -⟩
  have h02 := h.apply_eq_of_preconnectedSpace 0 2
  simp only [Set.indicator_apply, Set.mem_Icc] at h02
  norm_num at h02
  exact hv h02

/-- Every abelian locally compact group is unimodular.
Catalogue: nt-def-unimodular-group. -/
theorem isUnimodular_of_commGroup (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] : IsUnimodular G := by
  unfold IsUnimodular
  refine MonoidHom.ext fun g => ?_
  borelize G
  rw [MonoidHom.one_apply]
  change modularCharacterFun g = 1
  rw [modularCharacterFun_eq_haarScalarFactor haar g]
  have h : (fun x : G => x * g) = (fun x => g * x) := funext fun x => mul_comm x g
  convert haarScalarFactor_self (haar : Measure G) using 2
  rw [h, map_mul_left_eq_self]

/-- Every compact group is unimodular.
Catalogue: nt-def-unimodular-group. -/
theorem isUnimodular_of_compactSpace (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [CompactSpace G] : IsUnimodular G := by
  unfold IsUnimodular
  refine MonoidHom.ext fun g => ?_
  borelize G
  rw [MonoidHom.one_apply]
  change modularCharacterFun g = 1
  have h := congrArg (fun ν : Measure G => ν Set.univ)
    (map_right_mul_eq_modularCharacterFun_smul (haar : Measure G) g)
  simp only [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, Set.preimage_univ,
    Measure.coe_nnreal_smul_apply] at h
  have h0 : (haar : Measure G) Set.univ ≠ 0 := isOpen_univ.measure_ne_zero _ Set.univ_nonempty
  have htop : (haar : Measure G) Set.univ ≠ ⊤ := measure_ne_top _ _
  exact ENNReal.coe_eq_one.mp ((ENNReal.mul_eq_right h0 htop).mp h.symm)

section Quotient

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G]

/-- Every measure on the trivial subgroup is right invariant. -/
instance isMulRightInvariant_bot (ν : Measure (⊥ : Subgroup G)) : ν.IsMulRightInvariant :=
  ⟨fun k => by rw [Subsingleton.elim k 1]; simp [Measure.map_id']⟩

/-- Counting measure on `⊤ ≤ G`, for `G` countable with measurable points, is right
invariant. -/
instance isMulRightInvariant_count_top [Countable G] [MeasurableSingletonClass G] :
    (Measure.count : Measure (⊤ : Subgroup G)).IsMulRightInvariant :=
  ⟨fun k => by
    have : MeasurableMul (⊤ : Subgroup G) :=
      ⟨fun c => (measurable_subtype_coe.const_mul (c : G)).subtype_mk,
        fun c => (measurable_subtype_coe.mul_const (c : G)).subtype_mk⟩
    refine Measure.ext_iff_singleton.mpr fun x => ?_
    rw [Measure.map_apply (measurable_mul_const k) (measurableSet_singleton x),
      Set.preimage_mul_right_singleton, count_singleton, count_singleton]⟩

/-- For the trivial subgroup with the unit Dirac mass, `f^♮(Hg) = f(g)`.
Catalogue: nt-con-pushforward-map-cc-g-cc-h-g. -/
theorem rightCosetIntegral_bot_dirac (f : G → ℂ) (g : G) :
    (⊥ : Subgroup G).rightCosetIntegral (Measure.dirac 1) f (Quotient.mk _ g) = f g := by
  have h1 : ((default : (⊥ : Subgroup G)) : G) = 1 :=
    Subgroup.mem_bot.mp (default : (⊥ : Subgroup G)).2
  simp [Subgroup.rightCosetIntegral, integral_unique, h1]

/-- `f^♮` is homogeneous in the measure: `(c · dh)`-averaging is `c` times `dh`-averaging (no
normalisation by the total mass of `dh`).
Catalogue: nt-con-pushforward-map-cc-g-cc-h-g. -/
theorem rightCosetIntegral_smul_measure (H : Subgroup G) (ν : Measure H) [ν.IsMulRightInvariant]
    (c : ℝ≥0) (f : G → ℂ) :
    H.rightCosetIntegral (c • ν) f = c • H.rightCosetIntegral ν f := by
  funext x
  induction x using Quotient.ind
  simp [Subgroup.rightCosetIntegral]

/-- For the trivial subgroup with the unit Dirac mass, the pushforward of `dg` along `G → H\G`
is a quotient measure.
Catalogue: nt-def-quotient-invariant-measure-integration-in-stages. -/
theorem isQuotientMeasure_bot (μ : Measure G) :
    (⊥ : Subgroup G).IsQuotientMeasure μ (Measure.dirac 1) (μ.map (Quotient.mk _)) := by
  intro f hf
  have hm : Measurable ((⊥ : Subgroup G).rightCosetIntegral (Measure.dirac 1) f ∘
      Quotient.mk _) := by
    have hsharp : (⊥ : Subgroup G).rightCosetIntegral (Measure.dirac 1) f ∘ Quotient.mk _ = f :=
      funext (rightCosetIntegral_bot_dirac f)
    rw [hsharp]
    exact hf.1.continuous.measurable
  have hmk : Measurable (Quotient.mk (QuotientGroup.rightRel (⊥ : Subgroup G))) :=
    measurable_quotient_mk''
  rw [integral_map_of_stronglyMeasurable hmk (measurable_from_quotient.mpr hm).stronglyMeasurable]
  simp only [rightCosetIntegral_bot_dirac]

/-- On a finite discrete group, with counting measures on `G` and on `H = G`, the quotient
measure on the point `G\G` is the unit Dirac mass (not the pushforward `|G| · δ`).
Catalogue: nt-def-quotient-invariant-measure-integration-in-stages. -/
theorem isQuotientMeasure_top_count [Finite G] [DiscreteTopology G] :
    (⊤ : Subgroup G).IsQuotientMeasure Measure.count Measure.count
      (Measure.dirac (Quotient.mk _ 1)) := by
  classical
  have := Fintype.ofFinite G
  intro f _
  rw [integral_dirac' _ _
    (measurable_from_quotient.mpr (measurable_of_finite _)).stronglyMeasurable]
  simp only [Subgroup.rightCosetIntegral, Quotient.lift_mk, mul_one, integral_count]
  exact (Fintype.sum_equiv (Subgroup.topEquiv (G := G)).toEquiv _ _ fun _ => rfl).symm

/-- On a compact group, twice the Dirac mass at the base point of `H\G = G` is not a quotient
measure of the unit Dirac masses (integration in stages fails on `f = 1`).
Catalogue: nt-def-quotient-invariant-measure-integration-in-stages. -/
theorem not_isQuotientMeasure_two_smul_dirac [CompactSpace G] :
    ¬ (⊥ : Subgroup G).IsQuotientMeasure (Measure.dirac 1) (Measure.dirac 1)
      ((2 : ℝ≥0∞) • Measure.dirac (Quotient.mk _ (1 : G))) := by
  intro h
  have hc : (⊥ : Subgroup G).rightCosetIntegral (Measure.dirac 1) (fun _ : G => (1 : ℂ)) =
      fun _ => 1 := by
    funext x
    induction x using Quotient.ind
    exact rightCosetIntegral_bot_dirac _ _
  have h1 := h (fun _ => 1) ⟨IsLocallyConstant.const 1, HasCompactSupport.of_compactSpace _⟩
  rw [hc, integral_smul_measure] at h1
  norm_num at h1

end Quotient
