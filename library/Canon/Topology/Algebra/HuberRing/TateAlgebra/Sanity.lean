import Canon.Topology.Algebra.HuberRing.TateAlgebra
import Canon.Topology.Algebra.HuberRing.Sanity
import Canon.Lemmas.Padic.SquareTopology
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Topology.Algebra.OpenSubgroup

open Filter Topology Pointwise

universe u v

namespace TateAlgebraSanity

section General

variable {k : Type u} [Field k]
variable {R : Type v} [CommRing R] [TopologicalSpace R] [Algebra k R]

/-- In a topological ring, a set `a • R₀` that is a neighbourhood of `0` is open: it is the
carrier of an additive subgroup. -/
theorem isOpen_smul_of_mem_nhds [IsTopologicalRing R] (R₀ : Subring R) (a : k)
    (h : a • (R₀ : Set R) ∈ 𝓝 (0 : R)) : IsOpen (a • (R₀ : Set R)) := by
  let H : AddSubgroup R := R₀.toAddSubgroup.map (DistribSMul.toAddMonoidHom R a)
  have hH : (H : Set R) = a • (R₀ : Set R) := by
    rw [AddSubgroup.coe_map]
    exact Set.image_smul
  rw [← hH] at h ⊢
  exact H.isOpen_of_mem_nhds h

/-- A nonarchimedean field holds an element `ϖ ≠ 0` with `v ϖ < 1`, for its absolute value. -/
theorem exists_lt_one [TopologicalSpace k] (v : AbsoluteValue k ℝ)
    (hv : v.DefinesNonarchimedeanField) :
    ∃ ϖ : k, ϖ ≠ 0 ∧ v ϖ < 1 := by
  obtain ⟨x, hx0, hx1⟩ := hv.isNontrivial
  rcases lt_or_gt_of_ne hx1 with h | h
  · exact ⟨x, hx0, h⟩
  · exact ⟨x⁻¹, inv_ne_zero hx0, by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h⟩

/-- If `v ϖ < 1`, then `d * ϖ ^ n` tends to `0` in `k`. -/
theorem tendsto_mul_pow [TopologicalSpace k] (v : AbsoluteValue k ℝ)
    (hv : v.DefinesNonarchimedeanField) (d ϖ : k)
    (hϖ : v ϖ < 1) : Tendsto (fun n : ℕ => d * ϖ ^ n) atTop (𝓝 0) := by
  rw [(hv.hasBasis_nhds 0).tendsto_right_iff]
  intro ε hε
  have h : Tendsto (fun n : ℕ => v d * v ϖ ^ n) atTop (𝓝 (v d * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg ϖ) hϖ).const_mul (v d)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn
  rw [sub_zero, map_mul, map_pow]
  exact hn

/-- A Tate `k`-algebra is a Tate ring. -/
theorem isTateRing [TopologicalSpace k] [IsNonarchimedeanField k] (h : IsTateAlgebra k R) :
    IsTateRing R := by
  have := h.isTopologicalRing
  have := h.continuousSMul
  obtain ⟨v, hv⟩ := IsNonarchimedeanField.exists_definesNonarchimedeanField (K := k)
  obtain ⟨R₀, hB, hO⟩ := h.exists_subring
  have hc : Tendsto (algebraMap k R) (𝓝 0) (𝓝 0) := by
    have := (continuous_algebraMap k R).tendsto 0
    rwa [map_zero] at this
  have hR₀ : (R₀ : Set R) ∈ 𝓝 (0 : R) := by
    have := hB.mem_of_mem (i := 1) one_ne_zero
    rwa [one_smul] at this
  have hev : ∀ (d ϖ : k), v ϖ < 1 → ∀ᶠ n : ℕ in atTop, algebraMap k R (d * ϖ ^ n) ∈ R₀ :=
    fun d ϖ hϖ => (hc.comp (tendsto_mul_pow v hv d ϖ hϖ)).eventually hR₀
  obtain ⟨ϖ₁, hϖ₁0, hϖ₁1⟩ := exists_lt_one v hv
  obtain ⟨N, hN, hN1⟩ := ((hev 1 ϖ₁ hϖ₁1).and (eventually_ge_atTop 1)).exists
  set ϖ : k := ϖ₁ ^ N with hϖdef
  have hϖ0 : ϖ ≠ 0 := pow_ne_zero N hϖ₁0
  have hϖ1 : v ϖ < 1 := by
    rw [hϖdef, map_pow]
    exact pow_lt_one₀ (v.nonneg ϖ₁) hϖ₁1 (Nat.one_le_iff_ne_zero.1 hN1)
  have hπ : algebraMap k R ϖ ∈ R₀ := by
    rw [one_mul] at hN
    exact hN
  let π : R₀ := ⟨algebraMap k R ϖ, hπ⟩
  let I : Ideal R₀ := Ideal.span {π}
  have hpow : ∀ n : ℕ, ((π ^ n : R₀) : R) = algebraMap k R (ϖ ^ n) := by
    intro n
    rw [SubmonoidClass.coe_pow, map_pow]
  have hmemI : ∀ n : ℕ, ∀ x : R₀, x ∈ I ^ n → ∃ y : R₀, y * π ^ n = x := by
    intro n x hx
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hx
    exact hx
  have hadic : IsAdic I := by
    rw [isAdic_iff]
    refine ⟨fun n => ?_, fun s hs => ?_⟩
    · have hsub : Subtype.val ⁻¹' ((ϖ ^ n) • (R₀ : Set R)) ⊆ ((I ^ n : Ideal R₀) : Set R₀) := by
        rintro x ⟨y, hy, hxy⟩
        have hx : x = ⟨y, hy⟩ * π ^ n := by
          apply Subtype.ext
          rw [Subring.coe_mul, hpow, ← hxy]
          change ϖ ^ n • y = y * algebraMap k R (ϖ ^ n)
          rw [Algebra.smul_def, mul_comm]
        rw [hx]
        exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self π) n)
      have hn : ((I ^ n : Ideal R₀) : Set R₀) ∈ 𝓝 (0 : R₀) :=
        Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
          (hB.mem_of_mem (pow_ne_zero n hϖ0))) hsub
      exact (I ^ n).toAddSubgroup.isOpen_of_mem_nhds hn
    · obtain ⟨t, ht, hts⟩ := (mem_nhds_subtype _ _ _).1 hs
      obtain ⟨b, hb0, hbt⟩ := hB.mem_iff.1 ht
      obtain ⟨n, hn⟩ := (hev b⁻¹ ϖ hϖ1).exists
      refine ⟨n, fun x hx => hts (hbt ?_)⟩
      obtain ⟨y, rfl⟩ := hmemI n x hx
      have he : ((y * π ^ n : R₀) : R) = b • ((y : R) * algebraMap k R (b⁻¹ * ϖ ^ n)) := by
        rw [Subring.coe_mul, hpow, Algebra.smul_def, mul_left_comm, ← map_mul,
          mul_inv_cancel_left₀ hb0]
      rw [he]
      exact Set.smul_mem_smul_set (R₀.mul_mem y.2 hn)
  have hopen : IsOpen (R₀ : Set R) := by
    have := hO 1 one_ne_zero
    rwa [one_smul] at this
  have hunit : IsUnit (algebraMap k R ϖ) := (isUnit_iff_ne_zero.2 hϖ0).map (algebraMap k R)
  have hnil : IsTopologicallyNilpotent (algebraMap k R ϖ) := by
    have h1 : Tendsto (fun n : ℕ => algebraMap k R (1 * ϖ ^ n)) atTop (𝓝 0) :=
      hc.comp (tendsto_mul_pow v hv 1 ϖ hϖ1)
    refine h1.congr fun n => ?_
    rw [one_mul, map_pow]
  exact { exists_isRingOfDefinition := ⟨R₀, hopen, I, ⟨{π}, by rw [Finset.coe_singleton]⟩, hadic⟩
          exists_isPseudoUniformizer := ⟨algebraMap k R ϖ, hunit, hnil⟩ }

/-- Openness is redundant: the basis clause alone, with the topological ring and the
continuous scalar multiplication, gives a Tate `k`-algebra. -/
theorem isTateAlgebra_iff [TopologicalSpace k] [IsNonarchimedeanField k] :
    IsTateAlgebra k R ↔ IsTopologicalRing R ∧ ContinuousSMul k R ∧ ∃ R₀ : Subring R,
      (𝓝 (0 : R)).HasBasis (fun a : k => a ≠ 0) (fun a : k => a • (R₀ : Set R)) := by
  constructor
  · intro h
    obtain ⟨R₀, hB, -⟩ := h.exists_subring
    exact ⟨h.isTopologicalRing, h.continuousSMul, R₀, hB⟩
  · rintro ⟨h1, h2, R₀, hB⟩
    exact ⟨h1, h2, R₀, hB, fun a ha => isOpen_smul_of_mem_nhds R₀ a (hB.mem_of_mem ha)⟩

/-- The structure map of a Tate `k`-algebra is continuous. -/
theorem continuous_algebraMap_of_isTateAlgebra [TopologicalSpace k] [IsNonarchimedeanField k]
    (h : IsTateAlgebra k R) : Continuous (algebraMap k R) := by
  have := h.continuousSMul
  exact continuous_algebraMap k R

/-- In a Tate `k`-algebra, for every witness `R₀`, a subset lies in some `a • R₀` exactly
when it is bounded in the sense of the Huber module. -/
theorem exists_smul_iff_isBounded [TopologicalSpace k] [IsNonarchimedeanField k] :
    IsTateAlgebra k R → ∀ R₀ : Subring R,
      (𝓝 (0 : R)).HasBasis (fun a : k => a ≠ 0) (fun a : k => a • (R₀ : Set R)) →
      ∀ M : Set R, (∃ a : k, a ≠ 0 ∧ M ⊆ a • (R₀ : Set R)) ↔ TopologicalRing.IsBounded M := by
  intro _ R₀ hB M
  constructor
  · rintro ⟨a, ha, hM⟩ U hU
    obtain ⟨b, hb, hbU⟩ := hB.mem_iff.1 hU
    refine ⟨(b / a) • (R₀ : Set R), hB.mem_of_mem (div_ne_zero hb ha), ?_⟩
    rintro _ ⟨r, hr, rfl⟩ s hs
    obtain ⟨r', hr', rfl⟩ := hM hs
    apply hbU
    rw [smul_mul_smul_comm, div_mul_cancel₀ b ha]
    exact Set.smul_mem_smul_set (R₀.mul_mem hr hr')
  · intro hM
    have hR₀ : (R₀ : Set R) ∈ 𝓝 (0 : R) := by
      have := hB.mem_of_mem (i := 1) one_ne_zero
      rwa [one_smul] at this
    obtain ⟨V, hV, hVM⟩ := hM _ hR₀
    obtain ⟨c, hc, hcV⟩ := hB.mem_iff.1 hV
    refine ⟨c⁻¹, inv_ne_zero hc, fun s hs => ?_⟩
    have h1 : (c • (1 : R)) * s ∈ R₀ := hVM _ (hcV (Set.smul_mem_smul_set R₀.one_mem)) s hs
    rw [smul_one_mul] at h1
    rw [← inv_smul_smul₀ hc s]
    exact Set.smul_mem_smul_set h1

/-- In a Tate `k`-algebra, for every witness `R₀`, an element is power-bounded exactly when
all its powers lie in one multiple `a • R₀`, `a ≠ 0`. -/
theorem isPowerBounded_iff [TopologicalSpace k] [IsNonarchimedeanField k] :
    IsTateAlgebra k R → ∀ R₀ : Subring R,
      (𝓝 (0 : R)).HasBasis (fun a : k => a ≠ 0) (fun a : k => a • (R₀ : Set R)) →
      ∀ x : R, IsPowerBounded x ↔ ∃ a : k, a ≠ 0 ∧ ∀ n : ℕ, x ^ n ∈ a • (R₀ : Set R) := by
  intro h R₀ hB x
  rw [IsPowerBounded, ← exists_smul_iff_isBounded h R₀ hB]
  exact exists_congr fun a => and_congr_right fun _ => Set.range_subset_iff

/-- The product `ℕ → k` is no Tate `k`-algebra: a neighbourhood of `0` holds every
function vanishing below some `N`, and scaling shows `Pi.single N 1` in every `a • R₀`. -/
theorem not_isTateAlgebra_pi [TopologicalSpace k] [IsNonarchimedeanField k] :
    ¬ IsTateAlgebra k (ℕ → k) := by
  rintro ⟨-, -, R₀, hB, -⟩
  obtain ⟨v, hv⟩ := IsNonarchimedeanField.exists_definesNonarchimedeanField (K := k)
  have hR₀ : (R₀ : Set (ℕ → k)) ∈ 𝓝 (0 : ℕ → k) := by
    have := hB.mem_of_mem (i := 1) one_ne_zero
    rwa [one_smul] at this
  rw [nhds_pi, Filter.mem_pi] at hR₀
  obtain ⟨I, hI, t, ht, hIt⟩ := hR₀
  obtain ⟨M, hM⟩ := hI.bddAbove
  have hU : {f : ℕ → k | v (f (M + 1)) < 1} ∈ 𝓝 (0 : ℕ → k) := by
    have h1 : {y : k | v (y - 0) < 1} ∈ 𝓝 (0 : k) := (hv.hasBasis_nhds 0).mem_of_mem one_pos
    have h2 := (continuous_apply (M + 1)).continuousAt.preimage_mem_nhds
      (x := (0 : ℕ → k)) h1
    refine Filter.mem_of_superset h2 fun f (hf : v (f (M + 1) - 0) < 1) => ?_
    rw [sub_zero] at hf
    exact hf
  obtain ⟨a, ha, haU⟩ := hB.mem_iff.1 hU
  have hg : Pi.single (M + 1) (1 : k) ∈ a • (R₀ : Set (ℕ → k)) := by
    refine ⟨a⁻¹ • Pi.single (M + 1) (1 : k), hIt fun i hi => ?_, smul_inv_smul₀ ha _⟩
    have hne : i ≠ M + 1 := by
      have := hM hi
      omega
    rw [Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero]
    exact mem_of_mem_nhds (ht i)
  have hlt : v ((Pi.single (M + 1) (1 : k) : ℕ → k) (M + 1)) < 1 := haU hg
  rw [Pi.single_eq_same, map_one] at hlt
  exact lt_irrefl _ hlt

end General

section Padic

/-- `ℚ_p` is a Tate `ℚ_p`-algebra. The statement names no subring; the proof's witness is
`R₀ = ℤ_p`: `a • ℤ_p` is the closed ball of radius `‖a‖`, and the balls of radius `‖p‖ ^ n`
form a basis at `0`. -/
theorem isTateAlgebra_padic (p : ℕ) [Fact p.Prime] : IsTateAlgebra ℚ_[p] ℚ_[p] := by
  refine isTateAlgebra_iff.2 ⟨inferInstance, inferInstance, PadicInt.subring p, ?_⟩
  refine (Metric.nhds_basis_closedBall (x := (0 : ℚ_[p]))).to_hasBasis (fun ε hε => ?_)
    (fun a ha => ⟨‖a‖, norm_pos_iff.2 ha, (Padic.smul_subring_eq_closedBall p ha).ge⟩)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p := p))
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨(p : ℚ_[p]) ^ n, pow_ne_zero n hp, ?_⟩
  rw [Padic.smul_subring_eq_closedBall p (pow_ne_zero n hp)]
  exact Metric.closedBall_subset_closedBall (by rw [norm_pow]; exact hn.le)

/-- `ℚ₂` is a Tate `ℚ₂`-algebra. A definition whose basis is indexed by all
`a`, zero included, fails here: `{0} = 0 • R₀` is no neighbourhood of `0` in `ℚ₂`. -/
theorem isTateAlgebra_padic_two : IsTateAlgebra ℚ_[2] ℚ_[2] := isTateAlgebra_padic 2

/-- At `k = ℚ₂`: the product `ℕ → ℚ₂`, a topological `ℚ₂`-algebra with continuous scalar
multiplication, is no Tate `ℚ₂`-algebra: it has no ring of definition. -/
theorem not_isTateAlgebra_pi_padic_two : ¬ IsTateAlgebra ℚ_[2] (ℕ → ℚ_[2]) :=
  not_isTateAlgebra_pi

/-- `ℚ₂` with the topology induced by `x ↦ x²` has continuous scalar multiplication, and
its sets `a • ℤ₂`, `a ≠ 0`, are open and form a basis of neighbourhoods of `0`. -/
theorem squareTopPadic_two_clauses : ContinuousSMul ℚ_[2] (SquareTopPadic 2) ∧
    ∃ R₀ : Subring (SquareTopPadic 2),
      (𝓝 (0 : SquareTopPadic 2)).HasBasis (fun a : ℚ_[2] => a ≠ 0)
        (fun a => a • (R₀ : Set (SquareTopPadic 2))) ∧
      ∀ a : ℚ_[2], a ≠ 0 → IsOpen (a • (R₀ : Set (SquareTopPadic 2))) :=
  ⟨inferInstance, SquareTopPadic.integers 2, SquareTopPadic.hasBasis_nhds_zero 2,
    fun _ ha => SquareTopPadic.isOpen_smul_integers 2 ha⟩

/-- All the same `ℚ₂` with the topology induced by `x ↦ x²` is no Tate `ℚ₂`-algebra: a
Tate algebra is a topological ring, and here the addition is not continuous. -/
theorem not_isTateAlgebra_squareTopPadic_two : ¬ IsTateAlgebra ℚ_[2] (SquareTopPadic 2) :=
  fun h => SquareTopPadic.not_isTopologicalRing 2 h.isTopologicalRing

end Padic

section RestrictedSeries

open AlgebraHuberRingPrintModels MvPowerSeries

attribute [local instance] gaussTateTop

/-- The scalars of `ℚ₂⟨T⟩`: a `2`-adic number is sent to the constant series. -/
noncomputable local instance ratTateAlgebra : Algebra ℚ_[2] (ratTate 2 (Fin 1)) :=
  ((C : ℚ_[2] →+* MvPowerSeries (Fin 1) ℚ_[2]).codRestrict (ratTate 2 (Fin 1))
    fun c => MvPowerSeries.isRestricted_C _ c).toAlgebra

theorem coe_algebraMap_ratTate (c : ℚ_[2]) :
    ((algebraMap ℚ_[2] (ratTate 2 (Fin 1)) c : ratTate 2 (Fin 1)) :
      MvPowerSeries (Fin 1) ℚ_[2]) = C c :=
  rfl

/-- The ring `ℚ₂⟨T⟩` of restricted power series, the series `Σ aₙ Tⁿ` over `ℚ₂` with
`aₙ → 0`, with the topology of the Gauss norm `sup ‖aₙ‖`, is a Tate `ℚ₂`-algebra. -/
theorem isTateAlgebra_ratTate : IsTateAlgebra ℚ_[2] (ratTate 2 (Fin 1)) := by
  have hring : IsTopologicalRing (ratTate 2 (Fin 1)) :=
    tBasis.nonarchimedean.toIsTopologicalRing
  have hcont : Continuous (algebraMap ℚ_[2] (ratTate 2 (Fin 1))) := by
    refine continuous_of_continuousAt_zero (algebraMap ℚ_[2] (ratTate 2 (Fin 1))) ?_
    rw [ContinuousAt, map_zero, tBasis.hasBasis_nhds_zero.tendsto_right_iff]
    intro i _
    have h2 : (0 : ℝ) < ‖(2 : ℚ_[2])‖ ^ i := pow_pos (norm_pos_iff.2 two_ne_zero) i
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℚ_[2]) h2] with c hc m
    rw [coe_algebraMap_ratTate, coeff_C]
    split_ifs
    · simpa using hc
    · rw [norm_zero]
      exact h2.le
  have hsmul : ContinuousSMul ℚ_[2] (ratTate 2 (Fin 1)) := continuousSMul_of_algebraMap _ _ hcont
  obtain ⟨R₀, hR₀⟩ := isTateRing_ratTateT.exists_isRingOfDefinition
  obtain ⟨hB, hO⟩ := HuberRingSanity.hasBasis_smul_of_isRingOfDefinition (k := ℚ_[2]) hR₀
  exact ⟨hring, hsmul, R₀, hB, hO⟩

/-- The variable `T` of `ℚ₂⟨T⟩`. -/
noncomputable def ratTateT : ratTate 2 (Fin 1) :=
  ⟨X 0, MvPowerSeries.isRestricted_monomial _ _ _⟩

/-- In the Tate `ℚ₂`-algebra `ℚ₂⟨T⟩` the variable `T` is power-bounded, and the scalar `1 / 2`
is not: its powers leave every multiple of the unit ball. -/
theorem isTateAlgebra_ratTate_and_isPowerBounded :
    IsTateAlgebra ℚ_[2] (ratTate 2 (Fin 1)) ∧ IsPowerBounded ratTateT ∧
      ¬ IsPowerBounded (algebraMap ℚ_[2] (ratTate 2 (Fin 1)) 2⁻¹) := by
  refine ⟨isTateAlgebra_ratTate, fun U hU => ?_, fun hb => ?_⟩
  · obtain ⟨i, -, hi⟩ := tBasis.hasBasis_nhds_zero.mem_iff.mp hU
    refine ⟨tBall i, tBasis.hasBasis_nhds_zero.mem_of_mem trivial, ?_⟩
    rintro v hv _ ⟨n, rfl⟩
    have hT : ratTateT ∈ tA0 := fun m => by
      show ‖coeff m (X 0 : MvPowerSeries (Fin 1) ℚ_[2])‖ ≤ ‖(2 : ℚ_[2])‖ ^ 0
      rw [coeff_X, pow_zero]
      split_ifs
      · rw [norm_one]
      · rw [norm_zero]
        exact zero_le_one
    have hTn : ratTateT ^ n ∈ tBall 0 := tA0.pow_mem hT n
    exact hi (tBall_mul hv hTn)
  · have h2 : ‖(2 : ℚ_[2])‖ < 1 := by
      have h := Padic.norm_p_lt_one (p := 2)
      exact_mod_cast h
    have h0 : 0 < ‖(2 : ℚ_[2])‖ := norm_pos_iff.2 two_ne_zero
    obtain ⟨V, hV, hVb⟩ := hb (tBall 0) (tBasis.hasBasis_nhds_zero.mem_of_mem trivial)
    obtain ⟨j, -, hj⟩ := tBasis.hasBasis_nhds_zero.mem_iff.mp hV
    have hmem : algebraMap ℚ_[2] (ratTate 2 (Fin 1)) (2 ^ j) ∈ tBall j := fun m => by
      rw [coe_algebraMap_ratTate, coeff_C]
      split_ifs
      · rw [norm_pow]
      · rw [norm_zero]
        exact pow_nonneg h0.le j
    have h1 : ‖coeff 0 (((algebraMap ℚ_[2] (ratTate 2 (Fin 1)) (2 ^ j) *
        algebraMap ℚ_[2] (ratTate 2 (Fin 1)) 2⁻¹ ^ (j + 1) : ratTate 2 (Fin 1))) :
          MvPowerSeries (Fin 1) ℚ_[2])‖ ≤ ‖(2 : ℚ_[2])‖ ^ 0 :=
      hVb _ (hj hmem) _ ⟨j + 1, rfl⟩ 0
    rw [← map_pow, ← map_mul, coe_algebraMap_ratTate, coeff_C, if_pos rfl, pow_zero, norm_mul,
      norm_pow, norm_pow, norm_inv, pow_succ, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ h0.ne', one_pow, one_mul] at h1
    exact absurd h1 (not_le.2 ((one_lt_inv₀ h0).2 h2))

end RestrictedSeries

end TateAlgebraSanity
