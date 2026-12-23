import Canon.Lemmas.Links3.WittenVolume.IrreducibleCharacter
import Canon.Published3.CompactGroup.BinaryForms.Sanity
import Canon.Published3.CompactGroup.CommutatorDensity

/-!
# Tests for the law of a product of random commutators

The irreducible characters are orthonormal, and those of `SU(2)` are the traces on binary forms. For
a compact group with a faithful representation and convergent series `∑ d⁻²`, in particular for a
finite group, the averages over products of commutators are the integrals against the density.
-/

namespace Published3.CommutatorDensitySanity

open IrreducibleCharacter MeasureTheory WittenVolume
open scoped commutatorElement ComplexConjugate

section Characters

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The constant function `1` is an irreducible character. -/
theorem one_mem_irreducibleCharacters : (1 : C(G, ℂ)) ∈ irreducibleCharacters G := by
  have : IsSimpleModule ℂ (Fin 1 → ℂ) := isSimpleModule_iff_finrank_eq_one.2 (by simp)
  have h : MatrixIrrep (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) :=
    ⟨one_pos, continuous_const, fun W _ => eq_bot_or_eq_top W⟩
  obtain ⟨σ, hσ⟩ := exists_character_eq_trace h
  exact ⟨σ, fun x => by simp [hσ]⟩

/-- The irreducible characters of a compact group are orthonormal. -/
theorem integral_conj_mul_irreducibleCharacters [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {χ ψ : C(G, ℂ)} (hχ : χ ∈ irreducibleCharacters G) (hψ : ψ ∈ irreducibleCharacters G)
    [Decidable (χ = ψ)] : ∫ x, conj (χ x) * ψ x ∂μ = if χ = ψ then 1 else 0 := by
  classical
  have : μ.IsMulRightInvariant := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μ
  obtain ⟨J, d, π, hπ⟩ := exists_irrepSystem G
  have hr : irreducibleCharacters G = _ := (range_charMap hπ).symm
  rw [hr] at hχ hψ
  obtain ⟨i, rfl⟩ := hχ
  obtain ⟨j, rfl⟩ := hψ
  refine (inner_charLp μ hπ i _).symm.trans
    ((orthonormal_iff_ite.1 (orthonormal_charLp μ hπ) i j).trans ?_)
  simp only [(injective_charMap hπ).eq_iff]

end Characters

/-- The irreducible characters of `SU(2)` are the traces on the binary forms of each degree. -/
theorem mem_irreducibleCharacters_specialUnitaryGroup
    {χ : C(Matrix.specialUnitaryGroup (Fin 2) ℂ, ℂ)} :
    χ ∈ irreducibleCharacters (Matrix.specialUnitaryGroup (Fin 2) ℂ) ↔
      ∃ n, ∀ x, χ x = (binaryFormRep n x).trace := by
  have := SU2Rep.compactSpace_su2
  have : IsTopologicalGroup (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
    { continuous_inv := SU2Rep.continuous_inv_su2 }
  let _ : MeasurableSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ) := borel _
  have : BorelSpace (Matrix.specialUnitaryGroup (Fin 2) ℂ) := ⟨rfl⟩
  let μ := Measure.haarMeasure (G := Matrix.specialUnitaryGroup (Fin 2) ℂ) ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  have hr := range_charMap (isIrrepSystem_binaryForms μ)
  refine (Set.ext_iff.1 hr χ).symm.trans (exists_congr fun n => ?_)
  exact ⟨fun h x => h ▸ ((BinaryFormsSanity.areEquivalent_binaryFormRep n).trace_eq x).symm,
    fun h => ContinuousMap.ext fun x =>
      ((BinaryFormsSanity.areEquivalent_binaryFormRep n).trace_eq x).symm.trans (h x).symm⟩

section Law

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

/-- The density is the series over any complete system of irreducible representations. -/
theorem commutatorDensity_eq_lawLp {J : Type*} {d : J → ℕ}
    {π : ∀ j, G →* Matrix (Fin (d j)) (Fin (d j)) ℂ} (hπ : IsIrrepSystem π) (g : ℕ) :
    commutatorDensity μ g = lawLp μ hπ g := by
  refine (tsum_characters hπ fun χ => (χ 1) ^ (1 - 2 * g : ℤ) •
    ContinuousMap.toLp (E := ℂ) 2 μ ℂ χ).trans (tsum_congr fun j => ?_)
  have hd : (d j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hπ.irrep j).pos.ne'
  rw [charLp]
  congr 1
  simp [charMap, lawCoeff, zpow_sub₀ hd]
  norm_cast

variable [μ.IsHaarMeasure] [T2Space G] [SecondCountableTopology G]

variable {m : Type*} [Fintype m] [DecidableEq m] (ι : G →* Matrix m m ℂ) (hι : Continuous ι)
  (hinj : Function.Injective ι)

include hι hinj in
/-- The density is that of the law of a product of `g` commutators of independent random elements,
if `G` has a faithful representation and the series `∑ d⁻²` converges. -/
theorem integral_prod_commutator (hG : Representation.wittenZeta G 2 < ⊤) {g : ℕ} (hg : 1 ≤ g)
    (t : C(G, ℂ)) :
    ∫ x : Fin g → G × G, t (List.ofFn fun i => ⁅(x i).1, (x i).2⁆).prod
      ∂(Measure.pi fun _ => μ.prod μ) = ∫ z, commutatorDensity μ g z * t z ∂μ := by
  have : μ.IsMulRightInvariant := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μ
  obtain ⟨J, d, π, hπ⟩ := exists_irrepSystem G
  have hsum : Summable fun j => ((d j : ℝ) ^ 2)⁻¹ := by
    rw [hπ.wittenZeta_eq_tsum] at hG
    refine (ENNReal.summable_toReal hG.ne).congr fun j => ?_
    simp
  have h := integral_commutatorMap_eq_inner μ ι hι hinj hπ hsum hg (star t)
  have h' := congrArg conj h
  rw [← integral_conj, L2.inner_def, ← integral_conj] at h'
  rw [commutatorDensity_eq_lawLp μ hπ]
  refine (integral_congr_ae (.of_forall fun x => (star_star _).symm)).trans (h'.trans
    (integral_congr_ae ?_))
  filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) μ (star t)] with z hz
  rw [hz, RCLike.inner_apply, map_mul, RCLike.conj_conj, mul_comm]
  exact congrArg _ (star_star (t z))

include hι hinj in
/-- The case of a single commutator. -/
theorem integral_commutator (hG : Representation.wittenZeta G 2 < ⊤) (t : C(G, ℂ)) :
    ∫ x, t ⁅x.1, x.2⁆ ∂μ.prod μ = ∫ z, commutatorDensity μ 1 z * t z ∂μ := by
  rw [← integral_prod_commutator μ ι hι hinj hG le_rfl t,
    ← (measurePreserving_funUnique (μ.prod μ) (Fin 1)).integral_comp']
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_singleton]
  congr!

end Law

/-- For a finite group the averages over products of `g` commutators of independent random elements
are the integrals against the density. -/
theorem integral_prod_commutator_of_finite {G : Type*} [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsHaarMeasure] {g : ℕ} (hg : 1 ≤ g) (t : C(G, ℂ)) :
    ∫ x : Fin g → G × G, t (List.ofFn fun i => ⁅(x i).1, (x i).2⁆).prod
      ∂(Measure.pi fun _ => μ.prod μ) = ∫ z, commutatorDensity μ g z * t z ∂μ := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨J, d, π, hπ⟩ := exists_irrepSystem G
  have := finite_irrepSystem hπ
  have := Fintype.ofFinite J
  refine integral_prod_commutator μ
    ((Matrix.permMatrixHom (n := G) (R := ℂ)).comp (MulAction.toPermHom G G))
    continuous_of_discreteTopology ?_ ?_ hg t
  · intro x y hxy
    have h := congrFun (congrArg (Matrix.mulVec · (Pi.single 1 1)) hxy) x
    simpa [Matrix.permMatrix_mulVec, Pi.single_apply, eq_comm, inv_mul_eq_one] using h
  · rw [hπ.wittenZeta_eq_tsum, tsum_fintype]
    exact ENNReal.sum_lt_top.2 fun j _ => ENNReal.pow_lt_top
      (ENNReal.inv_lt_top.2 (Nat.cast_pos.2 (hπ.irrep j).pos))

end Published3.CommutatorDensitySanity
