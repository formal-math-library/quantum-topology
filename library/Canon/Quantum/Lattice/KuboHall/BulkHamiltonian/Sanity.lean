/-
Tests for the bulk Hamiltonian and the gap of a ground state.
-/
import Canon.Lemmas.BulkGap.CommutatorSeries
import Canon.Lemmas.BulkGap.Core
import Canon.Lemmas.BulkGap.CountingField
import Canon.Lemmas.BulkGap.GroundGroup
import Canon.Lemmas.BulkGap.NonlocalElement
import Canon.Lemmas.BulkGap.Spectrum
import Canon.Lemmas.Quantum.Lattice.TracialState
import Canon.Published.QuantumLattice.AdmissibleFamily.Sanity
import Canon.Published3.Analysis.CompactResolvent.Sanity
import Canon.Quantum.Lattice.KuboHall.BulkHamiltonian
import Canon.Quantum.Lattice.KuboHall.Sanity

/-!
# Tests for the bulk Hamiltonian and the gap of a ground state

* Spectra: Mathlib's spectrum for bounded operators; eigenvalues; closed, and real for self-adjoint
  operators; the closure of the eigenvalues when these have a basis of eigenvectors.
* Interactions: the source's condition on the square lattice; the Ising chain, and fields; terms
  that are unbounded, of infinite range or not self-adjoint; without a bound on the balls there need
  not be a dynamics.
* Local elements: dense, everything in a finite system, not everything in an infinite one.
* The derivation `[H, ·]` and the generator: derivations, with the involution; the commutator with
  the Hamiltonian of a finite system; for bounded interactions of finite range `[H, ·]` is defined
  on all local elements, and there the generator is `i [H, ·]`; it is densely defined, closed and
  unbounded.
* Ground states: without interaction every state; they are invariant; for bounded interactions of
  finite range they are the ground states of the interaction; a configuration of two qubits with a
  diagonal energy is one exactly when its energy is least.
* The bulk Hamiltonian: it exists in every GNS triple and is unique; it takes `π a Ω` to
  `-i π (δ a) Ω`; for two qubits it is the energy above the least one.
* Gaps: no choice of the GNS triple enters; for two qubits the number of excited sites has the gap
  one and no larger one; the spectrum of a degenerate ground state can have a gap, but it is not the
  only ground state.
* Fields on the square lattice: the vacuum is a ground state when no weight is negative, the tracial
  state is none when one is positive; with positive weights the vacuum is the only ground state, and
  it has the gap `γ` when every weight is at least `γ`; when all weights are `1` the spectrum of the
  bulk Hamiltonian is the set of the natural numbers.
* Unique gapped ground states: on the square lattice they are the gapped ground states of the
  library; the cluster interaction has one, a field with positive weights exactly when these have a
  positive lower bound, and without interaction there is none.
-/

namespace ComparisonTheorems.BulkGap.Sanity

open Filter Topology Quantum.Lattice
open scoped ComplexOrder InnerProductSpace LinearPMap

/-! ### Spectra -/

section Spectrum

open Published3

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {T : E →ₗ.[𝕜] E} {c : 𝕜}

/-- For a bounded operator defined everywhere this is Mathlib's spectrum. -/
theorem operatorSpectrum_toPMap_top (A : E →L[𝕜] E) :
    operatorSpectrum (A.toLinearMap.toPMap ⊤) = spectrum 𝕜 A := by
  ext c
  change (¬ ∃ R, IsResolvent _ c R) ↔ ¬ c ∈ resolventSet 𝕜 A
  simp only [CompactResolventSanity.isResolvent_toPMap_top_iff, exists_and_left, exists_eq,
    and_true]

/-- Eigenvalues are in the spectrum. -/
theorem mem_operatorSpectrum_of_eigenvector {x : T.domain} (hx : x ≠ 0) (h : T x = c • (x : E)) :
    c ∈ operatorSpectrum T := fun ⟨R, hR⟩ => hx <| Subtype.ext <| by
  have h1 := hR.2 x
  rw [h, sub_self, map_zero] at h1
  exact h1.symm

/-- The spectrum of an operator that is not closed is everything. -/
theorem operatorSpectrum_of_not_isClosed (hT : ¬ T.IsClosed) : operatorSpectrum T = Set.univ := by
  refine Set.eq_univ_of_forall fun c ⟨R, h⟩ => hT ?_
  have h1 : (T.graph : Set (E × E)) = {p | R (p.2 - c • p.1) = p.1} := by
    ext ⟨x, y⟩
    constructor
    · intro hxy
      obtain ⟨u, rfl, rfl⟩ := (LinearPMap.mem_graph_iff T).1 hxy
      exact h.2 u
    · intro hxy
      obtain ⟨hy, e⟩ := h.exists_apply_eq (y - c • x)
      refine (LinearPMap.mem_graph_iff T).2 ⟨⟨_, hy⟩, hxy, e.trans ?_⟩
      rw [show R (y - c • x) = x from hxy, sub_add_cancel]
  rw [LinearPMap.IsClosed, h1]
  exact isClosed_eq (by fun_prop) continuous_fst

/-- A bound from below and a dense range keep a scalar out of the spectrum of a closed operator. -/
theorem notMem_operatorSpectrum [CompleteSpace E] (hT : T.IsClosed) {δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ x : T.domain, δ * ‖(x : E)‖ ≤ ‖T x - c • (x : E)‖)
    (hd : DenseRange fun x : T.domain => T x - c • (x : E)) : c ∉ operatorSpectrum T := by
  set S : T.domain →ₗ[𝕜] E := T.toFun - c • T.domain.subtype with hS
  have hSx : ∀ x, S x = T x - c • (x : E) := fun x => rfl
  have hinj : Function.Injective S := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h := hb x
    rw [← hSx, hx, norm_zero] at h
    exact Subtype.ext (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h hδ))
  have hclosed : IsClosed (Set.range S) := by
    refine IsSeqClosed.isClosed fun w y hw hlim => ?_
    choose x hx using hw
    have hc : CauchySeq fun n => (x n : E) := by
      refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq (δ * ε) (mul_pos hδ hε)
      refine ⟨N, fun n hn => ?_⟩
      have h1 := hb (x n - x N)
      rw [← hSx, map_sub, hx, hx] at h1
      have h2 := hN n hn
      rw [dist_eq_norm] at h2 ⊢
      exact lt_of_mul_lt_mul_left (h1.trans_lt h2) hδ.le
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
    have hmem : (v, y + c • v) ∈ T.graph := by
      refine (LinearPMap.IsClosed.eq_1 T ▸ hT).mem_of_tendsto (b := atTop)
        (f := fun n => ((x n : E), T (x n))) (hv.prodMk_nhds ?_) (.of_forall fun n => T.mem_graph _)
      refine (hlim.add (hv.const_smul c)).congr fun n => ?_
      rw [← hx, hSx, sub_add_cancel]
    obtain ⟨u, hu1, hu2⟩ := (LinearPMap.mem_graph_iff T).1 hmem
    simp only at hu1 hu2
    exact ⟨u, by rw [hSx, hu2, hu1, add_sub_cancel_right]⟩
  let e := LinearEquiv.ofBijective S
    ⟨hinj, Set.range_eq_univ.1 (hclosed.closure_eq ▸ hd.closure_range)⟩
  refine not_not.2 ⟨(T.domain.subtype ∘ₗ e.symm.toLinearMap).mkContinuous δ⁻¹ fun w => ?_,
    fun w => ?_, fun x => ?_⟩
  · rw [← div_eq_inv_mul, le_div_iff₀' hδ]
    refine (hb (e.symm w)).trans (le_of_eq ?_)
    exact congrArg norm (e.apply_symm_apply w)
  · exact ⟨(e.symm w).2, e.apply_symm_apply w⟩
  · exact congrArg Subtype.val (e.symm_apply_apply x)

/-- The spectrum is closed. -/
theorem isClosed_operatorSpectrum [CompleteSpace E] : IsClosed (operatorSpectrum T) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro c hc
  obtain ⟨R, hR⟩ := not_not.1 hc
  refine ⟨(‖R‖ + 1)⁻¹, by positivity, fun d hd => not_not.2 ?_⟩
  have hlt : ‖(d - c) • R‖ < 1 := by
    rw [Metric.mem_ball, dist_eq_norm, ← one_div, lt_div_iff₀ (by positivity)] at hd
    rw [norm_smul]
    nlinarith [norm_nonneg (d - c)]
  let u := Units.oneSub ((d - c) • R) hlt
  have hu : ∀ z, (u : E →L[𝕜] E) z = z - (d - c) • R z := fun z => rfl
  have h1 : ∀ z, (u : E →L[𝕜] E) ((↑u⁻¹ : E →L[𝕜] E) z) = z :=
    fun z => DFunLike.congr_fun u.mul_inv z
  have h2 : ∀ z, (↑u⁻¹ : E →L[𝕜] E) ((u : E →L[𝕜] E) z) = z :=
    fun z => DFunLike.congr_fun u.inv_mul z
  refine ⟨R ∘L (↑u⁻¹ : E →L[𝕜] E), fun y => ?_, fun x => ?_⟩
  · obtain ⟨hy, e⟩ := hR.exists_apply_eq ((↑u⁻¹ : E →L[𝕜] E) y)
    refine ⟨hy, ?_⟩
    have h3 := h1 y
    rw [hu] at h3
    show T ⟨R ((↑u⁻¹ : E →L[𝕜] E) y), hy⟩ - d • R ((↑u⁻¹ : E →L[𝕜] E) y) = y
    rw [e]
    linear_combination (norm := module) h3
  · have h3 := hR.2 x
    have h4 : T x - d • (x : E) = (u : E →L[𝕜] E) (T x - c • (x : E)) := by
      rw [hu, h3]
      module
    rw [h4]
    show R ((↑u⁻¹ : E →L[𝕜] E) _) = _
    rw [h2, h3]

end Spectrum

section Hilbert

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  {T : 𝓗 →ₗ.[ℂ] 𝓗}

/-- A self-adjoint operator is symmetric. -/
theorem inner_apply_comm (hT : IsSelfAdjoint T) (x y : T.domain) :
    ⟪T x, (y : 𝓗)⟫_ℂ = ⟪(x : 𝓗), T y⟫_ℂ := by
  have h := LinearPMap.adjoint_isFormalAdjoint hT.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.1 hT] at h
  exact h x y

/-- The spectrum of a self-adjoint operator is real. -/
theorem operatorSpectrum_subset_real (hT : IsSelfAdjoint T) :
    operatorSpectrum T ⊆ Set.range ((↑) : ℝ → ℂ) := by
  intro z hz
  by_contra hre
  have him : 0 < |z.im| := abs_pos.2 fun h => hre ⟨z.re, Complex.ext rfl h.symm⟩
  have hb : ∀ (w : ℂ) (x : T.domain), |w.im| * ‖(x : 𝓗)‖ ≤ ‖T x - w • (x : 𝓗)‖ := fun w x => by
    have hreal : (⟪(x : 𝓗), T x⟫_ℂ).im = 0 := by
      have h := congrArg Complex.im (inner_conj_symm (T x) (x : 𝓗))
      rw [inner_apply_comm hT, Complex.conj_im] at h
      linarith
    rcases eq_or_ne (x : 𝓗) 0 with h0 | h0
    · rw [h0, norm_zero, mul_zero]; exact norm_nonneg _
    refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 h0)
    refine le_trans (le_of_eq ?_) ((Complex.abs_im_le_norm _).trans
      (norm_inner_le_norm (𝕜 := ℂ) (x : 𝓗) (T x - w • (x : 𝓗))))
    rw [inner_sub_right, inner_smul_right, Complex.sub_im, hreal, zero_sub, abs_neg,
      inner_self_eq_norm_sq_to_K, Complex.mul_im]
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_im, mul_zero,
      Complex.ofReal_re, zero_add, abs_mul, abs_of_nonneg (sq_nonneg ‖(x : 𝓗)‖)]
    ring
  refine notMem_operatorSpectrum hT.isClosed him (hb z) ?_ hz
  have hdense : (LinearMap.range (T.toFun - z • T.domain.subtype)).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro y hy
    have h1 : ∀ x : T.domain, ⟪(starRingEnd ℂ) z • y, (x : 𝓗)⟫_ℂ = ⟪y, T x⟫_ℂ := fun x => by
      have h := Submodule.inner_left_of_mem_orthogonal
        (LinearMap.mem_range_self (T.toFun - z • T.domain.subtype) x) hy
      change ⟪y, T x - z • (x : 𝓗)⟫_ℂ = 0 at h
      rw [inner_sub_right, inner_smul_right, sub_eq_zero] at h
      rw [inner_smul_left, Complex.conj_conj, h]
    have h2 : y ∈ T†.domain := LinearPMap.mem_adjoint_domain_of_exists y ⟨_, h1⟩
    have h3 : (y, (starRingEnd ℂ) z • y) ∈ T†.graph :=
      (LinearPMap.mem_graph_iff _).2
        ⟨⟨y, h2⟩, rfl, LinearPMap.adjoint_apply_eq hT.dense_domain ⟨y, h2⟩ h1⟩
    rw [LinearPMap.isSelfAdjoint_def.1 hT] at h3
    obtain ⟨u, hu1, hu2⟩ := (LinearPMap.mem_graph_iff T).1 h3
    simp only at hu1 hu2
    have h4 := hb ((starRingEnd ℂ) z) u
    rw [hu2, hu1, sub_self, norm_zero, Complex.conj_im, abs_neg] at h4
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h4 him)
  exact Submodule.dense_iff_topologicalClosure_eq_top.2 hdense

/-- A self-adjoint operator with a basis of eigenvectors has the closure of the eigenvalues as
spectrum. -/
theorem operatorSpectrum_of_hilbertBasis (hT : IsSelfAdjoint T) {κ : Type*} (b : HilbertBasis κ ℂ 𝓗)
    {μ : κ → ℝ} (hμ : ∀ i, ∃ h : b i ∈ T.domain, T ⟨b i, h⟩ = (μ i : ℂ) • b i) :
    operatorSpectrum T = closure (Set.range fun i => (μ i : ℂ)) := by
  refine Set.Subset.antisymm (fun c hc => ?_) (closure_minimal ?_ isClosed_operatorSpectrum)
  · by_contra hne
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl c hne
    have hdist : ∀ i, δ ≤ ‖(μ i : ℂ) - c‖ := fun i => by
      by_contra! h
      exact hball (by rwa [Metric.mem_ball, dist_eq_norm]) (subset_closure ⟨i, rfl⟩)
    have hsum : ∀ y : 𝓗, HasSum (fun i => ‖⟪b i, y⟫_ℂ‖ ^ 2) (‖y‖ ^ 2) := fun y => by
      have h := Complex.hasSum_re (b.hasSum_inner_mul_inner y y)
      rw [← RCLike.re_to_complex, inner_self_eq_norm_sq] at h
      refine h.congr_fun fun i => ?_
      rw [← inner_conj_symm y (b i), ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    refine notMem_operatorSpectrum hT.isClosed hδ (fun x => ?_) ?_ hc
    · have hcoef : ∀ i, ⟪b i, T x - c • (x : 𝓗)⟫_ℂ = ((μ i : ℂ) - c) * ⟪b i, (x : 𝓗)⟫_ℂ := by
        intro i
        obtain ⟨h, e⟩ := hμ i
        rw [inner_sub_right, inner_smul_right, ← inner_apply_comm hT ⟨b i, h⟩ x, e, inner_smul_left,
          Complex.conj_ofReal, sub_mul]
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      rw [mul_pow]
      refine hasSum_le (fun i => ?_) ((hsum x).mul_left (δ ^ 2)) (hsum _)
      rw [hcoef, norm_mul, mul_pow]
      gcongr
      exact hdist i
    · have h1 : (LinearMap.range (T.toFun - c • T.domain.subtype)).topologicalClosure = ⊤ := by
        refine top_le_iff.1 (b.dense_span.ge.trans (Submodule.topologicalClosure_mono ?_))
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        obtain ⟨h, e⟩ := hμ i
        have hne' : (μ i : ℂ) - c ≠ 0 := norm_pos_iff.1 (hδ.trans_le (hdist i))
        refine LinearMap.mem_range.2 ⟨((μ i : ℂ) - c)⁻¹ • ⟨b i, h⟩, ?_⟩
        rw [map_smul]
        show ((μ i : ℂ) - c)⁻¹ • (T ⟨b i, h⟩ - c • b i) = b i
        rw [e, ← sub_smul, inv_smul_smul₀ hne']
      exact Submodule.dense_iff_topologicalClosure_eq_top.2 h1
  · rintro _ ⟨i, rfl⟩
    obtain ⟨h, e⟩ := hμ i
    exact mem_operatorSpectrum_of_eigenvector (x := ⟨b i, h⟩)
      (fun h0 => b.orthonormal.ne_zero i (congrArg Subtype.val h0)) e

end Hilbert

/-! ### Interactions -/

section Interaction

open Published.QuantumLattice

/-- The link with admissible families: an interaction is uniformly bounded and of finite range when
the constant family is admissible. -/
theorem isBoundedFiniteRange_iff_isAdmissibleFamily {V : Type*} [DecidableEq V]
    [PseudoMetricSpace V] {d : V → ℕ} {Φ : ∀ X : Finset V, VolumeOp d X} :
    IsBoundedFiniteRange Φ ↔ ∃ R C, IsAdmissibleFamily R C fun _ => Φ := by
  constructor
  · rintro ⟨h1, ⟨C, hC⟩, R, hR⟩
    refine ⟨R, max C 0, fun _ _ => h1, fun _ _ => hR, fun _ => contDiffOn_const,
      fun _ _ X => (hC ⟨X, rfl⟩).trans (le_max_left _ _), fun s _ X => ?_⟩
    simp
  · rintro ⟨R, C, h⟩
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    exact ⟨h.isSelfAdjoint 0 h0, ⟨C, Set.forall_mem_range.2 (h.norm_le 0 h0)⟩, R, h.eq_zero 0 h0⟩

/-- The source's notion: on the square lattice the distance may be the Euclidean one and the range a
natural number. -/
theorem isBoundedFiniteRange_iff_euclidean {d : (Fin 2 → ℤ) → ℕ}
    {Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X} :
    IsBoundedFiniteRange Φ ↔ (∀ X, IsSelfAdjoint (Φ X)) ∧ (∃ C : ℝ, ∀ X, ‖Φ X‖ ≤ C) ∧
      ∃ R : ℕ, ∀ X : Finset (Fin 2 → ℤ), (∃ x ∈ X, ∃ y ∈ X,
        R < √(((x 0 - y 0 : ℤ) : ℝ) ^ 2 + ((x 1 - y 1 : ℤ) : ℝ) ^ 2)) → Φ X = 0 := by
  constructor
  · rintro ⟨h1, ⟨C, hC⟩, R, hR⟩
    refine ⟨h1, ⟨C, fun X => hC ⟨X, rfl⟩⟩, ⌈2 * R⌉₊, fun X ⟨x, hx, y, hy, h⟩ => hR X ?_⟩
    have h2 := Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hx hy
    have h3 : ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ Metric.diam (X : Set (Fin 2 → ℤ)) := fun i => by
      refine le_trans (le_of_eq ?_) ((dist_le_pi_dist x y i).trans h2)
      rw [Int.dist_eq, Int.cast_sub]
    have h4 := (Nat.le_ceil (2 * R)).trans_lt (h.trans_le (Real.sqrt_le_sqrt
      (add_le_add (sq_le_sq' (neg_le_of_abs_le (h3 0)) (le_of_abs_le (h3 0)))
        (sq_le_sq' (neg_le_of_abs_le (h3 1)) (le_of_abs_le (h3 1))))))
    have h5 : √(Metric.diam (X : Set (Fin 2 → ℤ)) ^ 2 + Metric.diam (X : Set (Fin 2 → ℤ)) ^ 2) ≤
        2 * Metric.diam (X : Set (Fin 2 → ℤ)) := Real.sqrt_le_iff.2
      ⟨by positivity, by nlinarith [sq_nonneg (Metric.diam (X : Set (Fin 2 → ℤ)))]⟩
    linarith
  · rintro ⟨h1, ⟨C, hC⟩, R, hR⟩
    refine ⟨h1, ⟨C, Set.forall_mem_range.2 hC⟩, R, fun X hX => hR X ?_⟩
    by_contra! h
    refine hX.not_ge (Metric.diam_le_of_forall_dist_le (Nat.cast_nonneg R) fun x hx y hy =>
      (dist_pi_le_iff (Nat.cast_nonneg R)).2 fun i => ?_)
    refine le_trans ?_ (h x hx y hy)
    rw [Int.dist_eq, ← Int.cast_sub, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    fin_cases i <;> simp [sq_nonneg]

/-- Example. The Ising chain in a transverse field. -/
theorem isBoundedFiniteRange_ising (s : ℝ) : IsBoundedFiniteRange fun X =>
    AdmissibleFamilySanity.coupling X + s • AdmissibleFamilySanity.transverse X := by
  refine ⟨fun X => IsSelfAdjoint.add (R := VolumeOp (fun _ => 2) X)
    (AdmissibleFamilySanity.coupling_spec X).1
    (AdmissibleFamilySanity.isSelfAdjoint_smul (AdmissibleFamilySanity.transverse_spec X).1 s),
    ⟨1 + |s|, Set.forall_mem_range.2 fun X => (norm_add_le _ _).trans (add_le_add
      (AdmissibleFamilySanity.coupling_spec X).2 ?_)⟩, 1, fun X hX => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg s) (AdmissibleFamilySanity.transverse_spec X).2
  · obtain ⟨h1, h2⟩ := AdmissibleFamilySanity.eq_zero_of_lt_diam hX
    rw [h1, h2, zero_add]
    exact smul_zero (A := VolumeOp (fun _ => 2) X) s

/-- A field is a bounded interaction of finite range exactly when its weights are bounded. -/
theorem isBoundedFiniteRange_siteTerm_iff {c : Finset (Fin 2 → ℤ) → ℝ} :
    IsBoundedFiniteRange (PlanarModel.siteTerm c) ↔ ∃ M, ∀ p, |c {p}| ≤ M := by
  constructor
  · rintro ⟨-, ⟨M, hM⟩, -⟩
    refine ⟨M, fun p => (le_of_eq ?_).trans (hM ⟨{p}, rfl⟩)⟩
    simp only
    rw [PlanarModel.siteTerm_eq_smul, norm_smul, (PlanarModel.norm_field {p}).2 (by simp), mul_one,
      Real.norm_eq_abs]
  · rintro ⟨M, hM⟩
    refine ⟨fun Z => isSelfAdjoint_diagonalOp Z _, ⟨M, ?_⟩, 0, fun X hX => ?_⟩
    · rintro _ ⟨X, rfl⟩
      simp only
      by_cases hX : PlanarModel.siteTerm c X = 0
      · rw [hX, norm_zero]
        exact (abs_nonneg _).trans (hM 0)
      · obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 (card_eq_one_of_siteTerm_ne_zero hX)
        rw [PlanarModel.siteTerm_eq_smul, norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) (PlanarModel.norm_field _).1).trans (hM q)
    · by_contra h
      obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 (card_eq_one_of_siteTerm_ne_zero h)
      simp at hX

/-- Non-example. With a term on every pair of sites the range is infinite. -/
theorem not_isBoundedFiniteRange_pair : ¬ IsBoundedFiniteRange fun X : Finset (Fin 2 → ℤ) =>
    if X.card = 2 then (1 : VolumeOp (fun _ => 2) X) else 0 := by
  rintro ⟨-, -, R, hR⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max R 0)
  have hne : (0 : Fin 2 → ℤ) ≠ ![(n : ℤ), 0] := fun h => by
    have h0 := congrFun h 0
    simp only [Pi.zero_apply, Matrix.cons_val_zero] at h0
    rw [← Int.cast_natCast (R := ℝ), ← h0, Int.cast_zero] at hn
    exact absurd hn (not_lt.2 (le_max_right R 0))
  have h := hR {0, ![(n : ℤ), 0]} ((le_max_left R 0).trans_lt (hn.trans_le ?_))
  · rw [if_pos (Finset.card_pair hne)] at h
    exact one_ne_zero h
  · refine le_trans ?_ (Metric.dist_le_diam_of_mem (Set.Finite.isBounded (Finset.finite_toSet _))
      (x := 0) (y := ![(n : ℤ), 0]) (by simp) (by simp))
    refine le_trans ?_ (dist_le_pi_dist _ _ 0)
    simp [Int.dist_eq]

/-- Non-example. The terms of an interaction are self-adjoint. -/
theorem not_isBoundedFiniteRange_I : ¬ IsBoundedFiniteRange fun X : Finset (Fin 2 → ℤ) =>
    if X = {0} then (Complex.I • 1 : VolumeOp (fun _ => 2) X) else 0 := by
  intro h
  have h1 := (h.isSelfAdjoint {0}).star_eq
  simp only [if_true, star_smul, star_one] at h1
  have h2 := smul_left_injective ℂ (one_ne_zero (α := VolumeOp (fun _ => 2) {(0 : Fin 2 → ℤ)})) h1
  have h3 := congrArg Complex.im h2
  simp at h3
  norm_num at h3

end Interaction

section Pairs

variable {V : Type*} [DecidableEq V]

/-- The energy `diag (0, 1)` of the site `x`, once for every pair of sites that contains `x`. -/
noncomputable def pairCount (x : V) (X : Finset V) : VolumeOp (fun _ => 2) X :=
  if h : x ∈ X ∧ X.card = 2 then includeOp (Finset.singleton_subset_iff.2 h.1)
    (diagonalOp {x} fun u => (u ⟨x, Finset.mem_singleton_self x⟩ : ℝ)) else 0

/-- It is uniformly bounded, and of finite range when all distances are bounded. -/
theorem isBoundedFiniteRange_pairCount [PseudoMetricSpace V] {R : ℝ} (hR : ∀ x y : V, dist x y ≤ R)
    (x : V) : IsBoundedFiniteRange (pairCount x) := by
  set K : VolumeOp (fun _ => 2) {x} :=
    diagonalOp {x} fun u => (u ⟨x, Finset.mem_singleton_self x⟩ : ℝ) with hK
  refine ⟨fun X => ?_, ⟨‖K‖, Set.forall_mem_range.2 fun X => ?_⟩, max R 0, fun X hX => ?_⟩
  · rw [pairCount]
    split_ifs with h
    · rw [← includeHom_apply]
      exact (isSelfAdjoint_diagonalOp _ _).map (includeHom _)
    · exact IsSelfAdjoint.zero (VolumeOp (fun _ => 2) X)
  · rw [pairCount]
    split_ifs with h
    · rw [← includeHom_apply]
      exact NonUnitalStarAlgHom.norm_apply_le (includeHom _) K
    · simp
  · exact absurd (Metric.diam_le_of_forall_dist_le (le_max_right R 0) fun y _ z _ =>
      (hR y z).trans (le_max_left R 0)) hX.not_ge

/-- The energy of a volume around `x` is that of the site `x`, once for every other site. -/
theorem apply_volumeHamiltonian_pairCount {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset V, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    {x : V} {Λ : Finset V} (hx : x ∈ Λ) : ι Λ (volumeHamiltonian (pairCount x) Λ) =
      ((Λ.erase x).card : ℂ) •
        ι {x} (diagonalOp {x} fun u => (u ⟨x, Finset.mem_singleton_self x⟩ : ℝ)) := by
  rw [hι.apply_volumeHamiltonian]
  have hinj : Set.InjOn (fun y => ({x, y} : Finset V)) (Λ.erase x : Set V) := fun y hy z hz h => by
    have h1 : y ∈ ({x, z} : Finset V) := by
      rw [← show ({x, y} : Finset V) = {x, z} from h]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    exact (Finset.mem_insert.1 h1).elim (fun h2 => absurd h2 (Finset.ne_of_mem_erase hy))
      Finset.mem_singleton.1
  rw [← Finset.sum_subset (s₁ := (Λ.erase x).image fun y => {x, y}), Finset.sum_image hinj]
  · rw [Finset.sum_congr rfl fun y hy => ?_, Finset.sum_const, Nat.cast_smul_eq_nsmul]
    have h : x ∈ ({x, y} : Finset V) ∧ ({x, y} : Finset V).card = 2 :=
      ⟨Finset.mem_insert_self _ _, Finset.card_pair (Finset.ne_of_mem_erase hy).symm⟩
    rw [pairCount, dif_pos h, hι.apply_includeOp]
  · refine Finset.image_subset_iff.2 fun y hy => Finset.mem_powerset.2 ?_
    exact Finset.insert_subset hx (Finset.singleton_subset_iff.2 (Finset.mem_of_mem_erase hy))
  · intro X hX hX'
    rw [pairCount, dif_neg, map_zero]
    rintro ⟨h1, h2⟩
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 ((Finset.card_erase_of_mem h1).trans (by rw [h2]))
    have hy' : y ∈ X.erase x := hy ▸ Finset.mem_singleton_self y
    refine hX' (Finset.mem_image.2 ⟨y, Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hy',
      Finset.mem_powerset.1 hX (Finset.mem_of_mem_erase hy')⟩, ?_⟩)
    rw [← hy, Finset.insert_erase h1]

/-- Without a bound on the balls an interaction that is uniformly bounded and of finite range need
not have a dynamics. -/
theorem not_isDynamics_pairCount [Infinite V] (x : V) {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset V, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A} (τ : ℝ → (A ≃⋆ₐ[ℂ] A)) :
    ¬ IsDynamics ι (pairCount x) τ := fun hτ => by
  have hι := hτ.isQuasiLocalAlgebra
  set k := ι {x} (diagonalOp {x} fun u => (u ⟨x, Finset.mem_singleton_self x⟩ : ℝ)) with hk
  set a : VolumeOp (fun _ => 2) {x} := matrixUnit {x} (fun _ => 1) fun _ => 0 with ha
  have hB : k * ι {x} a - ι {x} a * k = ι {x} a := by
    rw [hk, ← map_mul, ← map_mul, ← map_sub, ha, commutator_diagonalOp]
    simp
  have hB0 : 0 < ‖ι {x} a‖ := norm_pos_iff.2 fun h => by
    have h1 := hι.injective {x} (h.trans (map_zero _).symm)
    have h2 := congrArg (fun T => opMatrix T (fun _ => 1) fun _ => 0) h1
    simp only [ha, opMatrix_matrixUnit, Matrix.single_apply_same] at h2
    simp [opMatrix] at h2
  have hf : ∀ Λ : Finset V, x ∈ Λ →
      LatticeDynamics.heisenberg (ι Λ (volumeHamiltonian (pairCount x) Λ)) Real.pi (ι {x} a) =
        (-1 : ℂ) ^ (Λ.erase x).card • ι {x} a := fun Λ hx => by
    set N := (Λ.erase x).card
    have hpow : ∀ n, (commutatorMap (ι Λ (volumeHamiltonian (pairCount x) Λ)) ^ n) (ι {x} a) =
        (N : ℂ) ^ n • ι {x} a := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, commutatorMap_apply,
          apply_volumeHamiltonian_pairCount hι hx, smul_mul_assoc, mul_smul_comm, ← smul_sub, hB,
          smul_smul, pow_succ]
    refine (hasSum_heisenberg _ _ _).unique ?_
    have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ)
      (Complex.I * (Real.pi : ℂ) * N)).smul_const (ι {x} a)
    rw [← Complex.exp_eq_exp_ℂ, mul_comm Complex.I, mul_comm _ (N : ℂ), Complex.exp_nat_mul,
      Complex.exp_pi_mul_I] at h1
    refine h1.congr_fun fun n => ?_
    rw [hpow, smul_smul]
    congr 1
    simp only [smul_eq_mul]
    ring
  obtain ⟨Λ₀, hΛ₀⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.1 (hτ.tendsto Real.pi {x} a)) (‖ι {x} a‖) hB0)
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (insert x Λ₀)
  have h1 := hΛ₀ (insert x Λ₀) (Finset.subset_insert _ _)
  have h2 := hΛ₀ (insert z (insert x Λ₀))
    ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
  have hx : x ∈ insert x Λ₀ := Finset.mem_insert_self _ _
  have hzx : z ≠ x := fun h => hz (h ▸ hx)
  have h3 := dist_triangle_right _ _ (τ Real.pi (ι {x} a)) |>.trans_lt (add_lt_add h1 h2)
  rw [← LatticeDynamics.heisenberg, ← LatticeDynamics.heisenberg, hf _ hx,
    hf _ (Finset.mem_insert_of_mem hx), Finset.erase_insert_of_ne hzx, Finset.card_insert_of_notMem
      (fun h => hz (Finset.mem_of_mem_erase h)), dist_eq_norm, ← sub_smul, pow_succ, norm_smul,
    show ((-1 : ℂ) ^ ((insert x Λ₀).erase x).card - (-1) ^ ((insert x Λ₀).erase x).card * -1) =
      2 * (-1) ^ ((insert x Λ₀).erase x).card by ring, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, mul_one] at h3
  norm_num at h3
  linarith

end Pairs

/-! ### Local elements -/

section Local

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)

/-- The local elements are dense. -/
theorem topologicalClosure_localAlgebra : (localAlgebra hι).topologicalClosure = ⊤ :=
  SetLike.coe_injective hι.dense.closure_eq

/-- The link with the algebras of regions: that of all sites is the closure. -/
theorem regionAlgebra_univ :
    hι.regionAlgebra Set.univ = (localAlgebra hι).topologicalClosure := by
  refine le_antisymm (topologicalClosure_localAlgebra hι ▸ le_top)
    (StarSubalgebra.topologicalClosure_mono ?_)
  intro a ha
  obtain ⟨X, b, rfl⟩ := Set.mem_iUnion.1 ha
  exact StarAlgebra.subset_adjoin ℂ _
    (Set.mem_iUnion₂.2 ⟨X, Set.subset_univ _, Set.mem_range_self b⟩)

/-- In a finite system everything is local. -/
theorem localAlgebra_of_finite [Finite V] : localAlgebra hι = ⊤ := by
  cases nonempty_fintype V
  refine SetLike.coe_injective ?_
  have h1 : ((localAlgebra hι : StarSubalgebra ℂ A) : Set A) =
      LinearMap.range (ι Finset.univ : VolumeOp d Finset.univ →ₗ[ℂ] A) := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun X => ?_) fun a ha => Set.mem_iUnion.2 ⟨_, ha⟩
    rintro _ ⟨b, rfl⟩
    exact ⟨includeOp (Finset.subset_univ X) b, hι.apply_includeOp _ b⟩
  have h2 := (Submodule.closed_of_finiteDimensional
    (LinearMap.range (ι Finset.univ : VolumeOp d Finset.univ →ₗ[ℂ] A))).closure_eq
  rw [← h1] at h2
  rw [← h2]
  exact hι.dense.closure_eq

/-- On infinitely many sites of at least two levels some elements are not local. -/
theorem localAlgebra_ne_top [Infinite V] [Countable V] (hd : ∀ x, 2 ≤ d x) :
    localAlgebra hι ≠ ⊤ := by
  intro h
  obtain ⟨a, ha⟩ := exists_notMem_range hd hι
  obtain ⟨X, b, hb⟩ := Set.mem_iUnion.1 (show a ∈ localAlgebra hι from h ▸ StarSubalgebra.mem_top)
  exact ha X b hb

/-! ### The derivation and the generator -/

variable {Φ : ∀ X : Finset V, VolumeOp d X}

/-- The graph of the derivation: `b` is the limit of the commutators, which is unique. -/
theorem mem_graph_interactionDerivation {a b : A} :
    (a, b) ∈ (interactionDerivation hι Φ).graph ↔ a ∈ localAlgebra hι ∧ Tendsto (fun Λ =>
      ι Λ (volumeHamiltonian Φ Λ) * a - a * ι Λ (volumeHamiltonian Φ Λ)) atTop (𝓝 b) := by
  constructor
  · intro h
    obtain ⟨u, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 h
    exact ⟨u.2.1, tendsto_nhds_limUnder u.2.2⟩
  · exact fun ⟨h1, h2⟩ => (LinearPMap.mem_graph_iff _).2 ⟨⟨a, h1, b, h2⟩, rfl, h2.limUnder_eq⟩

/-- It is a derivation. -/
theorem interactionDerivation_mul {a a' b b' : A}
    (ha : (a, a') ∈ (interactionDerivation hι Φ).graph)
    (hb : (b, b') ∈ (interactionDerivation hι Φ).graph) :
    (a * b, a' * b + a * b') ∈ (interactionDerivation hι Φ).graph := by
  rw [mem_graph_interactionDerivation] at ha hb ⊢
  exact ⟨mul_mem ha.1 hb.1, ((ha.2.mul_const b).add (hb.2.const_mul a)).congr fun Λ => by
    noncomm_ring⟩

/-- With self-adjoint terms it takes adjoints to adjoints with a sign. -/
theorem interactionDerivation_star (hΦ : ∀ X, IsSelfAdjoint (Φ X)) {a b : A}
    (h : (a, b) ∈ (interactionDerivation hι Φ).graph) :
    (star a, -star b) ∈ (interactionDerivation hι Φ).graph := by
  rw [mem_graph_interactionDerivation] at h ⊢
  refine ⟨star_mem h.1, h.2.star.neg.congr fun Λ => ?_⟩
  have hH : IsSelfAdjoint (ι Λ (volumeHamiltonian Φ Λ)) := by
    rw [hι.apply_volumeHamiltonian]
    exact Finset.sum_induction _ IsSelfAdjoint (fun _ _ => IsSelfAdjoint.add) (IsSelfAdjoint.zero A)
      fun X _ => (hΦ X).map (ι X)
  rw [star_sub, star_mul, star_mul, hH.star_eq, neg_sub]

/-- In a finite system it is the commutator with the Hamiltonian. -/
theorem interactionDerivation_of_finite [Fintype V] (a : A) :
    (a, ι Finset.univ (volumeHamiltonian Φ Finset.univ) * a -
      a * ι Finset.univ (volumeHamiltonian Φ Finset.univ)) ∈
        (interactionDerivation hι Φ).graph := by
  refine (mem_graph_interactionDerivation hι).2
    ⟨localAlgebra_of_finite hι ▸ StarSubalgebra.mem_top, ?_⟩
  rw [OrderTop.atTop_eq]
  exact tendsto_pure_nhds _ _

variable {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ)

/-- The graph of the generator: `b` is the derivative of the orbit of `a` at the time `0`. -/
theorem mem_graph_dynamicsGenerator {a b : A} :
    (a, b) ∈ (dynamicsGenerator hτ).graph ↔ HasDerivAt (fun t => τ t a) b 0 := by
  constructor
  · intro h
    obtain ⟨u, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 h
    exact u.2.hasDerivAt
  · exact fun h => (LinearPMap.mem_graph_iff _).2 ⟨⟨a, h.differentiableAt⟩, rfl, h.deriv⟩

/-- The orbit of an element of the domain satisfies the equation of motion at all times. -/
theorem hasDerivAt_orbit {a b : A} (h : (a, b) ∈ (dynamicsGenerator hτ).graph) (t : ℝ) :
    HasDerivAt (fun s => τ s a) (τ t b) t := by
  rw [mem_graph_dynamicsGenerator] at h
  have h1 : HasDerivAt (fun s => τ (s - t) a) b t :=
    HasDerivAt.comp_sub_const (f := fun s => τ s a) t t (by rwa [sub_self])
  let L : A →L[ℝ] A := ⟨((τ t : A →⋆ₐ[ℂ] A) : A →ₗ[ℂ] A).restrictScalars ℝ,
    (StarAlgEquiv.isometry (τ t)).continuous⟩
  refine (L.hasFDerivAt.comp_hasDerivAt t h1).congr_of_eventuallyEq (.of_forall fun s => ?_)
  show τ s a = τ t (τ (s - t) a)
  rw [← hτ.apply_add, add_sub_cancel]

/-- It is a derivation. -/
theorem dynamicsGenerator_mul {a a' b b' : A} (ha : (a, a') ∈ (dynamicsGenerator hτ).graph)
    (hb : (b, b') ∈ (dynamicsGenerator hτ).graph) :
    (a * b, a' * b + a * b') ∈ (dynamicsGenerator hτ).graph := by
  rw [mem_graph_dynamicsGenerator] at ha hb ⊢
  simp only [map_mul]
  have h := ha.mul hb
  rwa [KuboHallSanity.IsDynamics.apply_time_zero hτ,
    KuboHallSanity.IsDynamics.apply_time_zero hτ] at h

/-- It respects the involution. -/
theorem dynamicsGenerator_star {a b : A} (h : (a, b) ∈ (dynamicsGenerator hτ).graph) :
    (star a, star b) ∈ (dynamicsGenerator hτ).graph := by
  rw [mem_graph_dynamicsGenerator] at h ⊢
  simp only [map_star]
  exact h.star

/-- It is densely defined. -/
theorem dense_domain_dynamicsGenerator : Dense ((dynamicsGenerator hτ).domain : Set A) :=
  dense_differentiableAt hτ.apply_add hτ.continuous

/-- It is closed. -/
theorem isClosed_dynamicsGenerator : (dynamicsGenerator hτ).IsClosed := by
  refine IsSeqClosed.isClosed fun x p hx hp => ?_
  have h1 := (Prod.tendsto_iff _ _).1 hp
  have hu : TendstoUniformly (fun n s => τ s (x n).2) (fun s => τ s p.2) atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.1 h1.2 ε hε] with n hn s
    rwa [(StarAlgEquiv.isometry (τ s)).dist_eq, dist_comm]
  have h2 := hasDerivAt_of_tendstoUniformly hu (.of_forall fun n s => hasDerivAt_orbit hτ (hx n) s)
    (fun s => ((StarAlgEquiv.isometry (τ s)).continuous.tendsto _).comp h1.1) 0
  rw [KuboHallSanity.IsDynamics.apply_time_zero hτ] at h2
  exact (mem_graph_dynamicsGenerator hτ).2 h2

end Local

section FiniteRange

variable {V : Type*} [PseudoMetricSpace V] [DecidableEq V]
  (hV : ∀ r : ℝ, ∃ N : ℕ, ∀ x : V, (Metric.closedBall x r).encard ≤ N) {d : V → ℕ}
  {Φ : ∀ X : Finset V, VolumeOp d X} (hΦ : IsBoundedFiniteRange Φ)

include hV hΦ

/-- On sites whose balls have a bounded number of points few terms of an interaction of finite range
meet a site. -/
theorem exists_isShortRange_of_finiteRange : ∃ N, IsShortRange Φ N := by
  obtain ⟨R, hR⟩ := hΦ.exists_range
  exact exists_isShortRange (fun r => (hV r).imp fun N hN x S hS => by
      have h := (Set.encard_le_encard fun y hy => by
        rw [Metric.mem_closedBall, dist_comm]; exact hS y hy).trans (hN x)
      rwa [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at h)
    ⟨R, fun X ⟨x, hx, y, hy, h⟩ =>
      hR X (h.trans_le (Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hx hy))⟩

variable {A : Type*} [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- There the derivation of the interaction is defined on all local elements. -/
theorem coe_domain_interactionDerivation (hι : IsQuasiLocalAlgebra d ι) :
    ((interactionDerivation hι Φ).domain : Set A) = localAlgebra hι := by
  obtain ⟨N, hN⟩ := exists_isShortRange_of_finiteRange hV hΦ
  refine Set.Subset.antisymm (fun a ha => ha.1) fun a ha => ?_
  obtain ⟨X, x, rfl⟩ := Set.mem_iUnion.1 ha
  obtain ⟨-, b, -, hb⟩ := exists_commutator_eq hι hN (Quantum.Lattice.apply_mem_localRange X x)
  exact ⟨ha, b, tendsto_const_nhds.congr' (hb.mono fun Λ hΛ => hΛ.symm)⟩

/-- There the generator of the dynamics takes a local element `a` to `i [H, a]`. -/
theorem I_smul_mem_graph_dynamicsGenerator {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ) {a b : A}
    (h : (a, b) ∈ (interactionDerivation hτ.isQuasiLocalAlgebra Φ).graph) :
    (a, Complex.I • b) ∈ (dynamicsGenerator hτ).graph := by
  obtain ⟨M, hM⟩ := hΦ.bddAbove_norm
  obtain ⟨N, hN⟩ := exists_isShortRange_of_finiteRange hV hΦ
  obtain ⟨h1, h2⟩ := (mem_graph_interactionDerivation _).1 h
  obtain ⟨X, x, rfl⟩ := Set.mem_iUnion.1 h1
  exact (mem_graph_dynamicsGenerator hτ).2
    (analyticOnNhd_dynamics hτ hN (Set.forall_mem_range.1 hM) h2).2

end FiniteRange

section General

open Quantum.Lattice.KuboHallSanity

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}
  {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} {hτ : IsDynamics ι Φ τ} {φ : A →ₗ[ℂ] ℂ}

/-! ### Ground states of a dynamics -/

/-- The condition on a ground state by derivatives. -/
theorem isGroundStateOf_iff_hasDerivAt :
    IsGroundStateOf hτ φ ↔ CStarAlgebra.IsState φ ∧
      ∀ a b : A, HasDerivAt (fun t => τ t a) b 0 → 0 ≤ -Complex.I * φ (star a * b) := by
  refine ⟨fun h => ⟨h.isState, fun a b hab => ?_⟩, fun h => ⟨h.1, fun a => h.2 a _ a.2.hasDerivAt⟩⟩
  have h0 := h.nonneg ⟨a, hab.differentiableAt⟩
  rwa [show dynamicsGenerator hτ ⟨a, hab.differentiableAt⟩ = b from hab.deriv] at h0

/-- Without interaction every state is a ground state, and only states are. -/
theorem isGroundStateOf_zero_iff (hτ : IsDynamics ι 0 τ) (φ : A →ₗ[ℂ] ℂ) :
    IsGroundStateOf hτ φ ↔ CStarAlgebra.IsState φ := by
  refine isGroundStateOf_iff_hasDerivAt.trans (and_iff_left fun a b h => ?_)
  simp only [IsDynamics.unique hτ (isDynamics_zero hτ.isQuasiLocalAlgebra)] at h
  rw [h.unique (hasDerivAt_const 0 a), mul_zero, map_zero, mul_zero]

/-- A ground state is invariant under the dynamics. -/
theorem apply_dynamics (h : IsGroundStateOf hτ φ) (t : ℝ) (a : A) : φ (τ t a) = φ a :=
  apply_eq_of_ground hτ.apply_add hτ.continuous h.isState
    (isGroundStateOf_iff_hasDerivAt.1 h).2 t a

/-- The link with the ground states of an interaction. On sites whose balls have a bounded number of
points, the ground states of the dynamics of a bounded interaction of finite range are the states
with `φ (a* [H, a]) ≥ 0` for every local `a`. -/
theorem isGroundStateOf_iff_isGroundState {V : Type*} [PseudoMetricSpace V] [DecidableEq V]
    (hV : ∀ r : ℝ, ∃ N : ℕ, ∀ x : V, (Metric.closedBall x r).encard ≤ N)
    {d : V → ℕ} {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}
    (hΦ : IsBoundedFiniteRange Φ) {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ) :
    IsGroundStateOf hτ φ ↔ IsGroundState ι Φ φ := by
  obtain ⟨M, hM⟩ := hΦ.bddAbove_norm
  replace hM := Set.forall_mem_range.1 hM
  obtain ⟨N, hN⟩ := exists_isShortRange_of_finiteRange hV hΦ
  rw [isGroundStateOf_iff_hasDerivAt]
  constructor
  · refine fun h => ⟨hτ.isQuasiLocalAlgebra, h.1, hτ.isSelfAdjoint, fun X a => ?_⟩
    obtain ⟨-, c, hc⟩ := (coe_domain_interactionDerivation hV hΦ hτ.isQuasiLocalAlgebra).ge
      (Set.mem_iUnion.2 ⟨X, a, rfl⟩)
    have h0 := h.2 _ _ (analyticOnNhd_dynamics hτ hN hM hc).2
    rw [mul_smul_comm, map_smul, smul_eq_mul, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg,
      one_mul] at h0
    exact ⟨c, hc, h0⟩
  · refine fun h => ⟨h.isState, fun a b hab => ?_⟩
    let f : A →L[ℂ] ℂ := φ.mkContinuous 1 fun a => (one_mul ‖a‖).symm ▸ h.isState.norm_apply_le a
    have hb : Complex.I • -Complex.I • b = b := by
      rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    rw [← hb] at hab ⊢
    rw [mul_smul_comm, map_smul, smul_eq_mul, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg,
      one_mul]
    refine closure_minimal (t := {p : A × A | 0 ≤ f (star p.1 * p.2)}) ?_
      (isClosed_le continuous_const (f.continuous.comp (by fun_prop)))
      (mem_closure_localGraph hτ hN hM hab)
    rintro _ ⟨X, x, c, hc, rfl⟩
    obtain ⟨c', hc', h0⟩ := h.nonneg X x
    rwa [tendsto_nhds_unique hc' hc] at h0

/-! ### The bulk Hamiltonian -/

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  {π : A →⋆ₐ[ℂ] (𝓗 →L[ℂ] 𝓗)} {Ω : 𝓗} {hφ : IsGroundStateOf hτ φ} {hπ : π.IsGNSTriple φ Ω}
  {H H' : 𝓗 →ₗ.[ℂ] 𝓗}

/-- A ground state has a bulk Hamiltonian in every GNS triple, and only one. -/
theorem existsUnique_isBulkHamiltonian (hφ : IsGroundStateOf hτ φ) (hπ : π.IsGNSTriple φ Ω) :
    ∃! H, IsBulkHamiltonian hφ hπ H := by
  obtain ⟨H, ⟨h1, h2, h3⟩, hu⟩ := existsUnique_generator hτ.apply_add hτ.continuous hφ.isState
    (isGroundStateOf_iff_hasDerivAt.1 hφ).2 hπ
  exact ⟨H, ⟨h1, h2, h3⟩, fun H' h => hu H' ⟨h.isSelfAdjoint, h.nonneg, h.exists_unitaryGroup⟩⟩

/-- The value on the vectors of elements in the domain of the generator: `H (π a Ω) = -i π (δ a) Ω`.
-/
theorem mem_graph_bulkHamiltonian (h : IsBulkHamiltonian hφ hπ H)
    (a : (dynamicsGenerator hτ).domain) :
    (π a Ω, π (-Complex.I • dynamicsGenerator hτ a) Ω) ∈ H.graph := by
  obtain ⟨U, hU, rfl, hcov⟩ := h.exists_unitaryGroup
  refine (UnitaryGroup.mem_graph_generator _ _).2 ?_
  refine (hasDerivAt_unitaryGroup hcov a.2.hasDerivAt).congr_deriv ?_
  rw [map_smul, smul_apply, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  rfl

/-- The ground state has the energy zero. -/
theorem bulkHamiltonian_vacuum (h : IsBulkHamiltonian hφ hπ H) : (Ω, 0) ∈ H.graph := by
  obtain ⟨U, hU, rfl, hcov⟩ := h.exists_unitaryGroup
  refine (UnitaryGroup.mem_graph_generator _ _).2 ?_
  have h1 : ∀ t, U t Ω = Ω := fun t => by simpa using hcov t 1
  simpa only [h1, smul_zero] using hasDerivAt_const (0 : ℝ) Ω

/-- The energy of an excitation `π a Ω` is `-i φ (a* δ a)`. -/
theorem inner_bulkHamiltonian (h : IsBulkHamiltonian hφ hπ H) (a : (dynamicsGenerator hτ).domain) :
    ∃ ha : π a Ω ∈ H.domain, inner ℂ (π a Ω) (H ⟨π a Ω, ha⟩) =
      -Complex.I * φ (star (a : A) * dynamicsGenerator hτ a) := by
  obtain ⟨x, h1, h2⟩ := (LinearPMap.mem_graph_iff H).1 (mem_graph_bulkHamiltonian h a)
  simp only at h1 h2
  refine ⟨h1 ▸ x.2, ?_⟩
  rw [show (⟨π a Ω, h1 ▸ x.2⟩ : H.domain) = x from Subtype.ext h1.symm, h2, hπ.inner_apply_apply,
    mul_smul_comm, map_smul, smul_eq_mul]

omit [CompleteSpace 𝓗] in
/-- A resolvent in terms of the graph. -/
theorem isResolvent_iff_graph {T : 𝓗 →ₗ.[ℂ] 𝓗} {c : ℂ} {R : 𝓗 →L[ℂ] 𝓗} :
    Published3.IsResolvent T c R ↔ (∀ y, (R y, y + c • R y) ∈ T.graph) ∧
      ∀ x z, (x, z) ∈ T.graph → R (z - c • x) = x := by
  refine and_congr (forall_congr' fun y => ?_)
    ⟨fun h x z hxz => ?_, fun h x => h _ _ (T.mem_graph x)⟩
  · refine ⟨fun ⟨hy, e⟩ => (LinearPMap.mem_graph_iff T).2 ⟨_, rfl, eq_add_of_sub_eq e⟩, fun h => ?_⟩
    obtain ⟨x, h1, h2⟩ := (LinearPMap.mem_graph_iff T).1 h
    simp only at h1 h2
    refine ⟨h1 ▸ x.2, ?_⟩
    rw [show (⟨R y, h1 ▸ x.2⟩ : T.domain) = x from Subtype.ext h1.symm, h2, add_sub_cancel_right]
  · obtain ⟨x, rfl, rfl⟩ := (LinearPMap.mem_graph_iff T).1 hxz
    exact h x

/-- The spectrum does not depend on the GNS triple. -/
theorem operatorSpectrum_eq {𝓗' : Type*} [NormedAddCommGroup 𝓗'] [InnerProductSpace ℂ 𝓗']
    [CompleteSpace 𝓗'] {π' : A →⋆ₐ[ℂ] (𝓗' →L[ℂ] 𝓗')} {Ω' : 𝓗'} {hπ' : π'.IsGNSTriple φ Ω'}
    {H' : 𝓗' →ₗ.[ℂ] 𝓗'} (h : IsBulkHamiltonian hφ hπ H) (h' : IsBulkHamiltonian hφ hπ' H') :
    operatorSpectrum H = operatorSpectrum H' := by
  obtain ⟨U, hU, rfl, hcov⟩ := h.exists_unitaryGroup
  obtain ⟨U', hU', rfl, hcov'⟩ := h'.exists_unitaryGroup
  obtain ⟨e, heΩ, he⟩ := hπ.exists_unitary hπ'
  have hUe : ∀ t x, e (U t x) = U' t (e x) := fun t => congrFun <|
    hπ.denseRange.equalizer (e.continuous.comp (U t).continuous)
      ((U' t).continuous.comp e.continuous) (funext fun a => by
        show e (U t (π a Ω)) = U' t (e (π a Ω))
        rw [hcov, he, he, heΩ, hcov'])
  have hg : ∀ x y, (x, y) ∈ (UnitaryGroup.generator U).graph ↔
      (e x, e y) ∈ (UnitaryGroup.generator U').graph := fun x y => by
    simp only [UnitaryGroup.mem_graph_generator, ← hUe, ← map_smul]
    let E : 𝓗 →L[ℝ] 𝓗' := (e : 𝓗 →L[ℂ] 𝓗').restrictScalars ℝ
    let E' : 𝓗' →L[ℝ] 𝓗 := (e.symm : 𝓗' →L[ℂ] 𝓗).restrictScalars ℝ
    refine ⟨fun h => E.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h, fun h => ?_⟩
    have h1 := E'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
    simpa [E', Function.comp_def] using h1
  refine Set.ext fun c => not_congr ⟨fun ⟨R, hR⟩ => ?_, fun ⟨R, hR⟩ => ?_⟩
  · rw [isResolvent_iff_graph] at hR
    refine ⟨(e : 𝓗 →L[ℂ] 𝓗') ∘L R ∘L (e.symm : 𝓗' →L[ℂ] 𝓗),
      isResolvent_iff_graph.2 ⟨fun y => ?_, fun x z hxz => ?_⟩⟩
    · obtain ⟨y, rfl⟩ := e.surjective y
      simpa using (hg _ _).1 (hR.1 y)
    · obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨z, rfl⟩ := e.surjective z
      show e (R (e.symm (e z - c • e x))) = e x
      rw [← map_smul, ← map_sub, e.symm_apply_apply, hR.2 x z ((hg x z).2 hxz)]
  · rw [isResolvent_iff_graph] at hR
    refine ⟨(e.symm : 𝓗' →L[ℂ] 𝓗) ∘L R ∘L (e : 𝓗 →L[ℂ] 𝓗'),
      isResolvent_iff_graph.2 ⟨fun y => (hg _ _).2 ?_, fun x z hxz => ?_⟩⟩
    · simpa using hR.1 (e y)
    · simpa using congrArg e.symm (hR.2 _ _ ((hg x z).1 hxz))

/-- The energy of the ground state is in the spectrum. -/
theorem zero_mem_operatorSpectrum (h : IsBulkHamiltonian hφ hπ H) : 0 ∈ operatorSpectrum H := by
  rintro ⟨R, hR⟩
  have h1 := (isResolvent_iff_graph.1 hR).2 _ _ (bulkHamiltonian_vacuum h)
  have h2 := hπ.inner_apply 1
  rw [zero_smul, sub_zero, map_zero] at h1
  rw [map_one, one_apply_eq_self, hφ.isState.apply_one, ← h1, inner_zero_left] at h2
  exact zero_ne_one h2

/-- The second condition says that every point of the spectrum is `0` or at least `γ`. -/
theorem hasSpectralGap_iff (h : IsBulkHamiltonian hφ hπ H) (γ : ℝ) :
    HasSpectralGap h γ ↔ (∀ ψ, IsGroundStateOf hτ ψ → ψ = φ) ∧
      0 < γ ∧ ∀ z ∈ operatorSpectrum H, z = 0 ∨ (γ : ℂ) ≤ z := by
  refine and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun hs z hz => or_iff_not_imp_left.2 fun h0 => ?_, fun hs z hz => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := hs ⟨hz, h0⟩
    exact Complex.real_le_real.2 hr
  · have h1 := (hs z hz.1).resolve_left hz.2
    obtain ⟨r, hr⟩ := operatorSpectrum_subset_real h.isSelfAdjoint hz.1
    exact ⟨r, Complex.real_le_real.1 (hr ▸ h1), hr⟩

/-- A smaller positive number is again a gap. -/
theorem hasSpectralGap_mono {h : IsBulkHamiltonian hφ hπ H} {γ γ' : ℝ} (hγ : HasSpectralGap h γ)
    (h0 : 0 < γ') (hle : γ' ≤ γ) : HasSpectralGap h γ' :=
  ⟨hγ.1, h0, hγ.2.2.trans (Set.image_mono (Set.Ici_subset_Ici.2 hle))⟩

/-- Nor does the gap depend on the GNS triple. -/
theorem hasSpectralGap_congr {𝓗' : Type*} [NormedAddCommGroup 𝓗'] [InnerProductSpace ℂ 𝓗']
    [CompleteSpace 𝓗'] {π' : A →⋆ₐ[ℂ] (𝓗' →L[ℂ] 𝓗')} {Ω' : 𝓗'} {hπ' : π'.IsGNSTriple φ Ω'}
    {H' : 𝓗' →ₗ.[ℂ] 𝓗'} (h : IsBulkHamiltonian hφ hπ H) (h' : IsBulkHamiltonian hφ hπ' H')
    (γ : ℝ) : HasSpectralGap h γ ↔ HasSpectralGap h' γ := by
  rw [HasSpectralGap, HasSpectralGap, operatorSpectrum_eq h h']

end General

/-! ### Two qubits -/

section Qubits

open Quantum.Lattice.QuasiLocalSanity Quantum.Lattice.KuboHallSanity

/-- The generator of the dynamics of a diagonal energy `E` is `a ↦ i [E, a]`. -/
theorem hasDerivAt_phaseEvolution (E : Conf → ℝ) (a : Pair) :
    HasDerivAt (fun t => phaseEvolution E t a)
      (Complex.I • (diag (fun u => (E u : ℂ)) * a - a * diag fun u => (E u : ℂ))) 0 := by
  let L : (Conf → Conf → ℂ) →ₗ[ℂ] Pair :=
    (Matrix.toEuclideanCLM (n := Conf) (𝕜 := ℂ)).toAlgEquiv.toLinearMap ∘ₗ
      (Matrix.ofLinearEquiv ℂ).toLinearMap
  have hL : ∀ f u v, coef (L f) u v = f u v := fun f u v => coef_toEuclideanCLM _ u v
  have hf : HasDerivAt
      (fun t : ℝ => fun u v => Complex.exp (Complex.I * t * (E u - E v)) * coef a u v)
      (fun u v => Complex.I * (E u - E v) * coef a u v) 0 :=
    hasDerivAt_pi.2 fun u => hasDerivAt_pi.2 fun v => by
      have h1 : HasDerivAt (fun t : ℝ => Complex.I * t * (E u - E v))
          (Complex.I * (E u - E v)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).mul_const
          ((E u : ℂ) - E v)
      simpa using h1.cexp.mul_const (coef a u v)
  have h := ((LinearMap.toContinuousLinearMap L).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hf
  refine (h.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_
  · refine coef_ext fun u v => ?_
    rw [coef_phaseEvolution]
    exact (hL (fun u v => Complex.exp (Complex.I * t * (E u - E v)) * coef a u v) u v).symm
  · refine coef_ext fun u v => (hL _ u v).trans ?_
    rw [coef_smul, coef_sub, coef_diag_mul, coef_mul_diag]
    ring

/-- Examples and non-examples. A configuration of two qubits with a diagonal energy is a ground
state of the dynamics exactly when its energy is least. -/
theorem isGroundStateOf_entry_iff (E : Conf → ℝ) (u : Conf) :
    IsGroundStateOf (isDynamics_phaseEvolution E) (entry u) ↔ ∀ x, E u ≤ E x := by
  have hsum : ∀ a : Pair, -Complex.I * entry u (star a *
      Complex.I • (diag (fun x => (E x : ℂ)) * a - a * diag fun x => (E x : ℂ))) =
      ∑ x, star (coef a x u) * coef a x u * (E x - E u) := fun a => by
    rw [mul_smul_comm, map_smul, smul_eq_mul, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg,
      one_mul, entry_commutator_diag]
    rfl
  rw [isGroundStateOf_iff_hasDerivAt]
  constructor
  · rintro ⟨-, h⟩ x
    have h1 := h _ _ (hasDerivAt_phaseEvolution E (matrixUnit x u))
    rw [hsum, Finset.sum_eq_single x (fun y _ hy => by
      rw [coef_matrixUnit, if_neg fun e => hy e.1.symm, mul_zero, zero_mul]) (by simp),
      coef_matrixUnit, if_pos ⟨rfl, rfl⟩, star_one, one_mul, one_mul, ← Complex.ofReal_sub,
      Complex.zero_le_real] at h1
    exact sub_nonneg.1 h1
  · refine fun h => ⟨isState_entry u, fun a b hab => ?_⟩
    rw [hab.unique (hasDerivAt_phaseEvolution E a), hsum]
    refine Finset.sum_nonneg fun x _ => mul_nonneg (star_mul_self_nonneg _) ?_
    rw [← Complex.ofReal_sub, Complex.zero_le_real]
    exact sub_nonneg.2 (h x)

/-- The GNS triple of a configuration: the operators on the space of two qubits. -/
theorem isGNSTriple_entry (u : Conf) :
    (StarAlgHom.id ℂ Pair).IsGNSTriple (entry u) (EuclideanSpace.single u 1) := by
  refine ⟨fun b => ?_, Function.Surjective.denseRange fun v =>
    ⟨(innerSL ℂ (EuclideanSpace.single u (1 : ℂ))).smulRight v, ?_⟩⟩
  · obtain ⟨M, rfl⟩ := (Matrix.toEuclideanCLM (n := Conf) (𝕜 := ℂ)).surjective b
    show inner ℂ _ (Matrix.toEuclideanCLM (𝕜 := ℂ) M _) =
      coef (Matrix.toEuclideanCLM (𝕜 := ℂ) M) u u
    rw [EuclideanSpace.inner_single_left, map_one, one_mul, coef_toEuclideanCLM,
      Matrix.ofLp_toEuclideanCLM]
    show M.mulVec (Pi.single u 1) u = M u u
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  · show inner ℂ (EuclideanSpace.single u (1 : ℂ)) (EuclideanSpace.single u 1) • v = v
    rw [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply, if_pos rfl,
      one_smul]

/-- Value. The bulk Hamiltonian of a configuration of least energy is the energy above it. -/
theorem isBulkHamiltonian_entry (E : Conf → ℝ) {u : Conf} (hu : ∀ x, E u ≤ E x) :
    IsBulkHamiltonian ((isGroundStateOf_entry_iff E u).2 hu) (isGNSTriple_entry u)
      ((diag fun x => ((E x - E u : ℝ) : ℂ)).toLinearMap.toPMap ⊤) := by
  obtain ⟨H, hH, -⟩ := existsUnique_isBulkHamiltonian ((isGroundStateOf_entry_iff E u).2 hu)
    (isGNSTriple_entry u)
  set Ω : EuclideanSpace ℂ Conf := EuclideanSpace.single u 1
  set D : Pair := diag fun x => (E x : ℂ)
  have hΩ : D Ω = (E u : ℂ) • Ω := by
    ext x
    rw [diag_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    split_ifs with h
    · rw [h]
    · rw [mul_zero, mul_zero]
  have hD : ∀ v, diag (fun x => ((E x - E u : ℝ) : ℂ)) v = D v - (E u : ℂ) • v := fun v => by
    ext x
    rw [PiLp.sub_apply, PiLp.smul_apply, diag_apply, diag_apply, smul_eq_mul, Complex.ofReal_sub,
      sub_mul]
  have hv : ∀ v, (v, diag (fun x => ((E x - E u : ℝ) : ℂ)) v) ∈ H.graph := fun v => by
    set a : Pair := (innerSL ℂ Ω).smulRight v
    have ha : a Ω = v := by
      show inner ℂ Ω Ω • v = v
      rw [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply, if_pos rfl,
        one_smul]
    have h1 := hasDerivAt_phaseEvolution E a
    have h2 := mem_graph_bulkHamiltonian hH ⟨a, h1.differentiableAt⟩
    rw [show dynamicsGenerator (isDynamics_phaseEvolution E) ⟨a, h1.differentiableAt⟩ = _ from
      h1.deriv, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h2
    have h3 : (D * a - a * D) Ω = D v - (E u : ℂ) • v := by
      rw [sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hΩ, map_smul, ha]
    have h4 : (a Ω, (D * a - a * D) Ω) ∈ H.graph := h2
    rwa [ha, h3, ← hD] at h4
  have htop : H.domain = ⊤ := eq_top_iff.2 fun v _ => by
    obtain ⟨x, hx, -⟩ := (LinearPMap.mem_graph_iff H).1 (hv v)
    exact (show (x : EuclideanSpace ℂ Conf) = v from hx) ▸ x.2
  convert hH
  refine LinearPMap.ext htop.symm fun v h h' => ?_
  obtain ⟨x, hx, hx'⟩ := (LinearPMap.mem_graph_iff H).1 (hv v)
  rw [show (⟨v, h'⟩ : H.domain) = x from Subtype.ext hx.symm, hx']
  rfl

/-- Value. Its spectrum consists of the differences of energies. -/
theorem operatorSpectrum_entry (E : Conf → ℝ) (u : Conf) :
    operatorSpectrum ((diag fun x => ((E x - E u : ℝ) : ℂ)).toLinearMap.toPMap ⊤) =
      Set.range fun x => ((E x - E u : ℝ) : ℂ) := by
  rw [operatorSpectrum_toPMap_top, diag, AlgEquiv.spectrum_eq, spectrum_diagonal]

/-- A configuration of two qubits with a strictly least energy is the only ground state. -/
theorem eq_entry_of_isGroundStateOf {E : Conf → ℝ} {u : Conf} (hu : ∀ x, x ≠ u → E u < E x)
    {φ : Pair →ₗ[ℂ] ℂ} (hφ : IsGroundStateOf (isDynamics_phaseEvolution E) φ) : φ = entry u := by
  have hE := isDynamics_phaseEvolution E
  refine eq_entry_of_isGroundState hu ⟨hE.isQuasiLocalAlgebra, hφ.isState, hE.isSelfAdjoint,
    fun X a => ⟨_, tendsto_apply_univ _, ?_⟩⟩
  have h := (isGroundStateOf_iff_hasDerivAt.1 hφ).2 _ _
    (hasDerivAt_phaseEvolution E (intoAll (d := Two) X a))
  rw [mul_smul_comm, map_smul, smul_eq_mul, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg,
    one_mul] at h
  rwa [volumeHamiltonian_term, intoAll_univ]

/-- Examples and non-examples. A configuration of two qubits with a diagonal energy is a unique
gapped ground state with the gap `γ` exactly when all others have at least the energy `γ` more. -/
theorem hasSpectralGap_entry_iff (E : Conf → ℝ) {u : Conf} (hu : ∀ x, E u ≤ E x) (γ : ℝ) :
    HasSpectralGap (isBulkHamiltonian_entry E hu) γ ↔ 0 < γ ∧ ∀ x, x ≠ u → E u + γ ≤ E x := by
  rw [HasSpectralGap, operatorSpectrum_entry]
  constructor
  · rintro ⟨h1, hγ, h2⟩
    refine ⟨hγ, fun x hx => ?_⟩
    have hne : E x ≠ E u := fun h => by
      have h3 := DFunLike.congr_fun (h1 _ ((isGroundStateOf_entry_iff E x).2 fun y => h ▸ hu y))
        (matrixUnit u u)
      rw [show entry x (matrixUnit u u) = coef (matrixUnit u u) x x from rfl,
        show entry u (matrixUnit u u) = coef (matrixUnit u u) u u from rfl, coef_matrixUnit,
        coef_matrixUnit, if_neg fun h => hx h.1.symm, if_pos ⟨rfl, rfl⟩] at h3
      exact zero_ne_one h3
    obtain ⟨r, hr, hr'⟩ := h2 ⟨⟨x, rfl⟩, by simpa [sub_eq_zero] using hne⟩
    linarith [(Set.mem_Ici.1 hr).trans_eq (Complex.ofReal_injective hr')]
  · rintro ⟨hγ, h⟩
    refine ⟨fun ψ hψ => eq_entry_of_isGroundStateOf (fun x hx => by linarith [h x hx]) hψ, hγ, ?_⟩
    rintro _ ⟨⟨x, rfl⟩, hx⟩
    exact ⟨_, le_sub_iff_add_le'.2 (h x fun e => hx (by simp [e])), rfl⟩

/-- The configuration `00` has the least number of excited sites, none. -/
theorem count_least (x : Conf) : count (conf 0 0) ≤ count x := by
  rw [show count (conf 0 0) = 0 by simp [count, conf], count]
  positivity

/-- Value. The number of excited sites of two qubits has the gap one in the configuration `00`, and
no larger one. -/
theorem hasSpectralGap_count_iff (γ : ℝ) :
    HasSpectralGap (isBulkHamiltonian_entry count count_least) γ ↔ 0 < γ ∧ γ ≤ 1 := by
  refine (hasSpectralGap_entry_iff count count_least γ).trans (and_congr_right fun _ => ?_)
  rw [show count (conf 0 0) = 0 by simp [count, conf]]
  refine ⟨fun h => ?_, fun h x hx => ?_⟩
  · simpa [count, conf] using h (conf 1 0) fun h => by
      simpa [conf] using congrFun h ⟨false, Finset.mem_univ _⟩
  · have h0 : 1 ≤ (x ⟨false, Finset.mem_univ _⟩ : ℕ) + x ⟨true, Finset.mem_univ _⟩ := by
      by_contra h0
      obtain ⟨h1, h2⟩ := Nat.add_eq_zero_iff.1 (Nat.lt_one_iff.1 (not_le.1 h0))
      refine hx (funext fun i => Fin.ext ?_)
      rcases i with ⟨_ | _, -⟩
      · simpa [conf] using h1
      · simpa [conf] using h2
    rw [count, zero_add]
    exact h.trans (by exact_mod_cast h0)

/-- The excitation of the first site with the energy two, the second one being free. -/
noncomputable def firstSite (x : Conf) : ℝ := 2 * (x ⟨false, Finset.mem_univ _⟩ : ℕ)

/-- Its least value. -/
theorem firstSite_least (x : Conf) : firstSite (conf 0 0) ≤ firstSite x := by
  simp [firstSite, conf]

/-- Non-example, degenerate. Apart from `0` its spectrum lies in `[2, ∞)`, but `00` is no unique
gapped ground state: the configuration `01` is a ground state too. -/
theorem not_hasSpectralGap_firstSite :
    operatorSpectrum ((diag fun x => ((firstSite x - firstSite (conf 0 0) : ℝ) :
      ℂ)).toLinearMap.toPMap ⊤) \ {0} ⊆ (fun r : ℝ => (r : ℂ)) '' Set.Ici 2 ∧
    ∀ γ, ¬ HasSpectralGap (isBulkHamiltonian_entry firstSite firstSite_least) γ := by
  refine ⟨?_, fun γ h => ?_⟩
  · rw [operatorSpectrum_entry]
    rintro _ ⟨⟨x, rfl⟩, hx⟩
    refine ⟨_, ?_, rfl⟩
    rcases Nat.eq_zero_or_pos (x ⟨false, Finset.mem_univ _⟩ : ℕ) with h0 | h0
    · exact absurd (by simpa [firstSite, conf] using h0) hx
    · have : (1 : ℝ) ≤ (x ⟨false, Finset.mem_univ _⟩ : ℕ) := by exact_mod_cast h0
      simpa [firstSite, conf] using this
  · obtain ⟨hγ, h1⟩ := (hasSpectralGap_entry_iff firstSite firstSite_least γ).1 h
    have h2 := h1 (conf 0 1) fun h => by
      simpa [conf] using congrFun h ⟨true, Finset.mem_univ _⟩
    simp [firstSite, conf] at h2
    linarith

end Qubits

/-! ### Fields on the square lattice -/

section Fields

open LatticeDynamics
open Quantum.Lattice.KuboHallSanity (fadingWeight)

/-- On the square lattice the balls of each radius have a bounded number of points. -/
theorem exists_encard_closedBall_le (r : ℝ) :
    ∃ N : ℕ, ∀ x : Fin 2 → ℤ, (Metric.closedBall x r).encard ≤ N := by
  have h := (isCompact_closedBall (0 : Fin 2 → ℤ) r).finite_of_discrete
  refine ⟨h.toFinset.card, fun x => ?_⟩
  rw [← h.encard_eq_coe_toFinset_card, ← (sub_left_injective (b := x)).encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨y, hy, rfl⟩
  simpa [dist_eq_norm] using hy

/-- The generator of a unitary group of period `2 π` has its spectrum in the integers. -/
theorem operatorSpectrum_subset_of_periodic {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] {U : ℝ → 𝓗 →L[ℂ] 𝓗} (hU : UnitaryGroup U)
    (h : U (2 * Real.pi) = 1) :
    operatorSpectrum (UnitaryGroup.generator U) ⊆ Set.range fun n : ℤ => (n : ℂ) := by
  intro z hz
  by_contra hn
  exact hz (exists_isResolvent_of_periodic hU h fun n hn' => hn ⟨n, hn'.symm⟩)

variable {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}
  {c : Finset (Fin 2 → ℤ) → ℝ} {M : ℝ} {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} {ω : A →ₗ[ℂ] ℂ}

/-- Value. The operator that moves the site `p` from its lower to its upper level raises the energy
of a field by the weight of `p`. -/
theorem interactionDerivation_matrixUnit (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    (p : Fin 2 → ℤ) : (ι {p} (matrixUnit {p} (fun _ => 1) fun _ => 0),
      (c {p} : ℂ) • ι {p} (matrixUnit {p} (fun _ => 1) fun _ => 0)) ∈
      (interactionDerivation hι (PlanarModel.siteTerm c)).graph := by
  have h := hasCommutator_siteTerm hι c {p} (matrixUnit {p} (fun _ => 1) fun _ => 0)
  rw [commutator_diagonalOp, fieldEnergy_zero, sub_zero, fieldEnergy_one, Finset.sum_singleton,
    map_smul] at h
  exact (LinearPMap.mem_graph_iff _).2
    ⟨⟨_, Set.mem_iUnion.2 ⟨{p}, _, rfl⟩, _, h⟩, rfl, h.limUnder_eq⟩

/-- The vacuum is a ground state of a bounded field exactly when no site has a negative weight: with
one such site, flipping it would lower the energy. -/
theorem isGroundStateOf_vacuum_iff (hM : ∀ Z, |c Z| ≤ M)
    (hτ : IsDynamics ι (PlanarModel.siteTerm c) τ) (hω : IsVacuum ι ω) :
    IsGroundStateOf hτ ω ↔ ∀ p, 0 ≤ c {p} := by
  refine ⟨fun h p => ?_, fun hc =>
    ⟨hω.isState, fun a => nonneg_of_hasDerivAt hM hc hτ hω a.2.hasDerivAt⟩⟩
  have hd := hasDerivAt_dynamics_matrixUnit hM hτ {p} (fun _ => 1) fun _ => 0
  have h1 : 0 ≤ -Complex.I * ω (star (ι {p} _) * deriv (fun t => τ t (ι {p} _)) 0) :=
    h.nonneg ⟨_, hd.differentiableAt⟩
  rw [hd.deriv, fieldEnergy_zero, sub_zero, fieldEnergy_one, Finset.sum_singleton, mul_smul_comm,
    mul_smul_comm, map_smul, map_smul, apply_star_matrixUnit_mul hω, smul_eq_mul, smul_eq_mul,
    mul_one, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at h1
  exact_mod_cast h1

/-- Non-example. The tracial state is no ground state of a field with a positive weight: moving the
site to its lower level lowers the energy. -/
theorem not_isGroundStateOf_of_tracial (hM : ∀ Z, |c Z| ≤ M)
    (hτ : IsDynamics ι (PlanarModel.siteTerm c) τ) {p : Fin 2 → ℤ} (hp : 0 < c {p})
    {φ : A →ₗ[ℂ] ℂ} (hφ : ∀ a b, φ (a * b) = φ (b * a)) : ¬ IsGroundStateOf hτ φ := by
  intro h
  have hd := hasDerivAt_dynamics_matrixUnit hM hτ {p} (fun _ => 0) fun _ => 1
  have h1 : 0 ≤ -Complex.I * φ (star (ι {p} _) * deriv (fun t => τ t (ι {p} _)) 0) :=
    h.nonneg ⟨_, hd.differentiableAt⟩
  have h2 : φ (star (ι {p} (matrixUnit {p} (fun _ => 0) fun _ => 1)) *
      ι {p} (matrixUnit {p} (fun _ => 0) fun _ => 1)) = ((1 / 2 : ℝ) : ℂ) := by
    rw [← map_star, ← map_mul, star_matrixUnit, matrixUnit_mul, if_pos rfl,
      IsQuasiLocalAlgebra.tracial_apply_local h.isState hφ, opMatrix_matrixUnit]
    exact (congrArg (· / _) (Matrix.trace_single_eq_same _ (1 : ℂ))).trans (by simp)
  rw [hd.deriv, fieldEnergy_zero, zero_sub, fieldEnergy_one, Finset.sum_singleton,
    mul_smul_comm, mul_smul_comm, map_smul, map_smul, h2, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    neg_mul, Complex.I_mul_I, neg_neg, one_mul] at h1
  have h3 : 0 ≤ -c {p} * (1 / 2) := by exact_mod_cast h1
  linarith

/-- In a bounded field with positive weights the vacuum is the only ground state. -/
theorem eq_vacuum_of_isGroundStateOf (hM : ∀ Z, |c Z| ≤ M) (hc : ∀ p, 0 < c {p})
    (hτ : IsDynamics ι (PlanarModel.siteTerm c) τ) (hω : IsVacuum ι ω) {φ : A →ₗ[ℂ] ℂ}
    (hφ : IsGroundStateOf hτ φ) : φ = ω :=
  hω.eq_of_isGroundState_onSite hτ.isQuasiLocalAlgebra hc <|
    (isGroundStateOf_iff_isGroundState exists_encard_closedBall_le
      (isBoundedFiniteRange_siteTerm_iff.2 ⟨M, fun p => hM {p}⟩) hτ).1 hφ

/-- A site of weight `0` can be moved to its upper level without energy, which gives a second ground
state. -/
theorem exists_isGroundStateOf_ne (hM : ∀ Z, |c Z| ≤ M)
    (hτ : IsDynamics ι (PlanarModel.siteTerm c) τ) (hω : IsVacuum ι ω) (hg : IsGroundStateOf hτ ω)
    {p : Fin 2 → ℤ} (hp : c {p} = 0) : ∃ φ, IsGroundStateOf hτ φ ∧ φ ≠ ω := by
  set e := ι {p} (matrixUnit {p} (fun _ => 1) fun _ => 0) with he
  have hd : HasDerivAt (fun t => τ t e) 0 0 := by
    simpa [fieldEnergy_zero, fieldEnergy_one, hp] using
      hasDerivAt_dynamics_matrixUnit hM hτ {p} (fun _ => 1) fun _ => 0
  have he1 : ω (star e * e) = 1 := apply_star_matrixUnit_mul hω {p} fun _ => 1
  refine ⟨ω ∘ₗ LinearMap.mulLeft ℂ (star e) ∘ₗ LinearMap.mulRight ℂ e,
    isGroundStateOf_iff_hasDerivAt.2 ⟨⟨fun a => ?_, ?_⟩, fun a b hab => ?_⟩, fun h => ?_⟩
  · simpa [mul_assoc] using hω.isState.apply_star_mul_self_nonneg (a * e)
  · simpa using he1
  · have h1 : HasDerivAt (fun t => τ t (a * e)) (b * e) 0 := by
      simpa only [map_mul, dynamics_zero hτ, mul_zero, add_zero] using hab.fun_mul hd
    simpa [mul_assoc] using (isGroundStateOf_iff_hasDerivAt.1 hg).2 _ _ h1
  · have h1 := LinearMap.congr_fun h (ι {p} (matrixUnit {p} (fun _ => 0) fun _ => 0))
    have h2 : ι {p} (matrixUnit {p} (fun _ => 0) fun _ => 0) * e = 0 := by
      rw [he, ← map_mul, matrixUnit_mul, if_neg fun h => zero_ne_one (congrFun h ⟨p, by simp⟩),
        map_zero]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulRight_apply, h2, map_zero,
      map_zero, hω.apply_local, opMatrix_matrixUnit, Matrix.single_apply_same] at h1
    exact zero_ne_one h1

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  {π : A →⋆ₐ[ℂ] (𝓗 →L[ℂ] 𝓗)} {Ω : 𝓗}

/-- A ground state of a bounded field has a bulk Hamiltonian. -/
theorem exists_isBulkHamiltonian_vacuum (hM : ∀ Z, |c Z| ≤ M)
    {hτ : IsDynamics ι (PlanarModel.siteTerm c) τ} (hω : IsVacuum ι ω) (hg : IsGroundStateOf hτ ω)
    (hπ : π.IsGNSTriple ω Ω) : ∃ H, IsBulkHamiltonian hg hπ H := by
  obtain ⟨H, ⟨hH, U, hU, rfl, hcov⟩, -⟩ := Checks.Quantum.existsUnique_bulkHamiltonian
    dist_le_of_siteTerm_ne_zero 0 (norm_siteTerm_le hM) hτ
    (isGroundState_siteTerm hτ.isQuasiLocalAlgebra hω ((isGroundStateOf_vacuum_iff hM hτ hω).1 hg))
    hπ
  exact ⟨_, hU.isSelfAdjoint_generator', hH, U, hU, rfl, hcov⟩

/-- Apart from `0` the spectrum of the bulk Hamiltonian of the vacuum lies in `[γ, ∞)` exactly when
every weight is `0` or at least `γ`. -/
theorem operatorSpectrum_vacuum_subset_iff (hM : ∀ Z, |c Z| ≤ M)
    {hτ : IsDynamics ι (PlanarModel.siteTerm c) τ} (hω : IsVacuum ι ω) {hg : IsGroundStateOf hτ ω}
    {hπ : π.IsGNSTriple ω Ω} {H : 𝓗 →ₗ.[ℂ] 𝓗} (hH : IsBulkHamiltonian hg hπ H) {γ : ℝ}
    (hγ : 0 < γ) : operatorSpectrum H \ {0} ⊆ (fun r : ℝ => (r : ℂ)) '' Set.Ici γ ↔
      ∀ p, c {p} = 0 ∨ γ ≤ c {p} := by
  obtain ⟨U, hU, rfl, hcov⟩ := hH.exists_unitaryGroup
  refine Iff.trans ⟨fun h z h0 hz => ?_, fun h z hz => ?_⟩
    (forall_exists_isResolvent_siteTerm_iff hM ((isGroundStateOf_vacuum_iff hM hτ hω).1 hg) hω hτ hπ
      hU hcov hγ)
  · by_contra hcon
    obtain ⟨r, hr, hrz⟩ := h ⟨hcon, h0⟩
    exact hz r hr hrz.symm
  · by_contra hcon
    exact hz.1 (h z hz.2 fun r hr hzr => hcon ⟨r, hr, hzr.symm⟩)

/-- Examples of the source's kind, and non-examples. The vacuum of a bounded field is a unique
gapped ground state with the gap `γ` exactly when every weight is at least `γ`. -/
theorem hasSpectralGap_vacuum_iff (hM : ∀ Z, |c Z| ≤ M)
    {hτ : IsDynamics ι (PlanarModel.siteTerm c) τ} (hω : IsVacuum ι ω) {hg : IsGroundStateOf hτ ω}
    {hπ : π.IsGNSTriple ω Ω} {H : 𝓗 →ₗ.[ℂ] 𝓗} (hH : IsBulkHamiltonian hg hπ H) (γ : ℝ) :
    HasSpectralGap hH γ ↔ 0 < γ ∧ ∀ p, γ ≤ c {p} := by
  constructor
  · rintro ⟨h1, hγ, h2⟩
    refine ⟨hγ, fun p => ((operatorSpectrum_vacuum_subset_iff hM hω hH hγ).1 h2 p).resolve_left
      fun hp => ?_⟩
    obtain ⟨φ, hφ, hne⟩ := exists_isGroundStateOf_ne hM hτ hω hg hp
    exact hne (h1 φ hφ)
  · exact fun ⟨hγ, h⟩ =>
      ⟨fun φ => eq_vacuum_of_isGroundStateOf hM (fun p => hγ.trans_le (h p)) hτ hω, hγ,
        (operatorSpectrum_vacuum_subset_iff hM hω hH hγ).2 fun p => .inr (h p)⟩

/-- Example of the source's kind. On the square lattice of qubits the field that counts the sites in
the upper level has the state without such sites as a ground state, and the spectrum of its bulk
Hamiltonian is the set of the natural numbers: each excitation has the energy one. -/
theorem exists_operatorSpectrum_eq_natCast (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ (τ : ℝ → (A ≃⋆ₐ[ℂ] A)) (hτ : IsDynamics ι PlanarModel.field τ) (ω : A →ₗ[ℂ] ℂ)
      (hω : IsGroundStateOf hτ ω), IsVacuum ι ω ∧
      ∀ (𝓗 : Type*) [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
        (π : A →⋆ₐ[ℂ] (𝓗 →L[ℂ] 𝓗)) (Ω : 𝓗) (hπ : π.IsGNSTriple ω Ω),
        ∃ (H : 𝓗 →ₗ.[ℂ] 𝓗) (hH : IsBulkHamiltonian hω hπ H),
          operatorSpectrum H = Set.range (fun n : ℕ => (n : ℂ)) ∧ HasSpectralGap hH 1 := by
  have h1 : ∀ Z : Finset (Fin 2 → ℤ), |(1 : ℝ)| ≤ 1 := by simp
  obtain ⟨τ, hτ⟩ := exists_isDynamics_siteTerm hι h1
  obtain ⟨ω, hω⟩ := exists_isVacuum hι
  refine ⟨τ, hτ, ω, (isGroundStateOf_vacuum_iff h1 hτ hω).2 fun _ => zero_le_one, hω,
    fun 𝓗 _ _ _ π Ω hπ => ?_⟩
  obtain ⟨H, hH⟩ := exists_isBulkHamiltonian_vacuum h1 hω
    ((isGroundStateOf_vacuum_iff h1 hτ hω).2 fun _ => zero_le_one) hπ
  refine ⟨H, hH, Set.ext fun z => ?_, (hasSpectralGap_vacuum_iff h1 hω hH 1).2
    ⟨one_pos, fun _ => le_rfl⟩⟩
  obtain ⟨U, hU, rfl, hcov⟩ := hH.exists_unitaryGroup
  have h := exists_isResolvent_field_iff hω hτ hπ hU hcov z
  refine (not_congr h).trans ?_
  push Not
  exact exists_congr fun n => eq_comm

/-- Non-example. Fields whose positive weights tend to zero have only one ground state, but it has
no gap. -/
theorem exists_not_hasSpectralGap (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ (τ : ℝ → (A ≃⋆ₐ[ℂ] A)) (hτ : IsDynamics ι (PlanarModel.siteTerm fadingWeight) τ)
      (ω : A →ₗ[ℂ] ℂ) (hω : IsGroundStateOf hτ ω), (∀ φ, IsGroundStateOf hτ φ → φ = ω) ∧
      ∀ (𝓗 : Type*) [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
        (π : A →⋆ₐ[ℂ] (𝓗 →L[ℂ] 𝓗)) (Ω : 𝓗) (hπ : π.IsGNSTriple ω Ω) (H : 𝓗 →ₗ.[ℂ] 𝓗)
        (hH : IsBulkHamiltonian hω hπ H) (γ : ℝ), ¬ HasSpectralGap hH γ := by
  have hs : ∀ Z : Finset (Fin 2 → ℤ), (0 : ℝ) ≤ ((∑ x ∈ Z, (|x 0| + |x 1|) : ℤ) : ℝ) := fun Z =>
    by exact_mod_cast Finset.sum_nonneg fun x _ => by positivity
  have h0 : ∀ Z, 0 < fadingWeight Z := fun Z => by
    have := hs Z
    rw [fadingWeight]
    positivity
  have h1 : ∀ Z, |fadingWeight Z| ≤ 1 := fun Z => by
    rw [abs_of_pos (h0 Z), fadingWeight]
    exact inv_le_one_of_one_le₀ (by linarith [hs Z])
  obtain ⟨τ, hτ⟩ := exists_isDynamics_siteTerm hι h1
  obtain ⟨ω, hω⟩ := exists_isVacuum hι
  refine ⟨τ, hτ, ω, (isGroundStateOf_vacuum_iff h1 hτ hω).2 fun p => (h0 {p}).le,
    fun φ => eq_vacuum_of_isGroundStateOf h1 (fun p => h0 {p}) hτ hω,
    fun 𝓗 _ _ _ π Ω hπ H hH γ h => ?_⟩
  obtain ⟨hγ, h⟩ := (hasSpectralGap_vacuum_iff h1 hω hH γ).1 h
  obtain ⟨n, hn⟩ := exists_nat_gt γ⁻¹
  refine absurd (h ![(n : ℤ), 0]) (not_le.2 ?_)
  have hn0 : (0 : ℝ) < n := (inv_pos.2 hγ).trans hn
  simp only [fadingWeight, Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
    abs_zero, add_zero, Nat.abs_cast, Int.cast_natCast]
  rw [inv_lt_comm₀ (by linarith) hγ]
  linarith

/-- The generator is unbounded. When all weights are `1` it multiplies an element that excites `n`
sites by `i n`, so it is not defined everywhere. -/
theorem domain_dynamicsGenerator_ne_top (hτ : IsDynamics ι PlanarModel.field τ) :
    (dynamicsGenerator hτ).domain ≠ ⊤ := fun h => by
  let f : A →ₗ[ℂ] A := (dynamicsGenerator hτ).toFun ∘ₗ (LinearEquiv.ofTop _ h).symm.toLinearMap
  have hf : ∀ a b, HasDerivAt (fun t => τ t a) b 0 → f a = b := fun a b hab => hab.deriv
  have hgraph : (f.graph : Set (A × A)) = (dynamicsGenerator hτ).graph := by
    ext ⟨a, b⟩
    refine ⟨fun hb => ?_, fun hb => (hf a b ((mem_graph_dynamicsGenerator hτ).1 hb)).symm⟩
    exact (show b = f a from hb) ▸ (dynamicsGenerator hτ).mem_graph ⟨a, h ▸ Submodule.mem_top⟩
  let F : A →L[ℂ] A := ⟨f, f.continuous_of_isClosed_graph (hgraph ▸ isClosed_dynamicsGenerator hτ)⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ‖F‖
  obtain ⟨X, hX⟩ := Infinite.exists_subset_card_eq (Fin 2 → ℤ) n
  set a := ι X (matrixUnit X (fun _ => 1) fun _ => 0) with ha
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 fun h0 => by
    have h1 := hτ.isQuasiLocalAlgebra.injective X (h0.trans (map_zero _).symm)
    have h2 := congrArg (fun T => opMatrix T (fun _ => 1) fun _ => 0) h1
    simp only [opMatrix_matrixUnit, Matrix.single_apply_same] at h2
    simp [opMatrix] at h2
  have h1 := F.le_opNorm a
  rw [show F a = Complex.I • ((n : ℝ) : ℂ) • a from hf _ _ ?_, norm_smul, norm_smul, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_natCast] at h1
  · exact hn.not_ge (le_of_mul_le_mul_right h1 ha0)
  · have h2 := hasDerivAt_dynamics_matrixUnit (c := fun _ => 1) (M := 1) (by simp) hτ X (fun _ => 1)
      fun _ => 0
    rwa [fieldEnergy_zero, fieldEnergy_one, Finset.sum_const, hX, sub_zero, nsmul_one] at h2

end Fields

/-! ### Unique gapped ground states -/

section Unique

universe u

variable {A : Type u} [CStarAlgebra A] {d : (Fin 2 → ℤ) → ℕ}
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X →⋆ₐ[ℂ] A}
  {Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X} {τ : ℝ → (A ≃⋆ₐ[ℂ] A)}

/-- The link with the library. For a bounded interaction of finite range on the square lattice the
unique gapped ground states with the gap `γ` are the library's gapped ground states. -/
theorem isGappedGroundState_iff_hasSpectralGap (hΦ : IsBoundedFiniteRange Φ)
    {hτ : IsDynamics ι Φ τ} {φ : A →ₗ[ℂ] ℂ} {hφ : IsGroundStateOf hτ φ} {𝓗 : Type*}
    [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
    {π : A →⋆ₐ[ℂ] (𝓗 →L[ℂ] 𝓗)} {Ω : 𝓗} {hπ : π.IsGNSTriple φ Ω} {H : 𝓗 →ₗ.[ℂ] 𝓗}
    (hH : IsBulkHamiltonian hφ hπ H) (γ : ℝ) :
    IsGappedGroundState ι Φ φ γ ↔ HasSpectralGap hH γ := by
  obtain ⟨M, hM⟩ := hΦ.bddAbove_norm
  obtain ⟨D, hD⟩ := hΦ.exists_range
  obtain ⟨R, hR⟩ := Quantum.Lattice.KuboHallSanity.exists_natAbs_sub_le (Φ := Φ) ⟨D, by
    rintro _ ⟨Z, hZ, rfl⟩
    by_contra! h
    exact hZ (hD Z h)⟩
  obtain ⟨U, hU, rfl, hcov⟩ := hH.exists_unitaryGroup
  have hg : ∀ ψ, IsGroundStateOf hτ ψ ↔ IsGroundState ι Φ ψ := fun ψ =>
    isGroundStateOf_iff_isGroundState exists_encard_closedBall_le hΦ hτ
  refine (Checks.Quantum.isGappedGroundState_iff_spectrum
    (fun X hX x hx y hy => FurtherTheory.supGeometry_dist_le (hR X hX x hx y hy)) 0
    (Set.forall_mem_range.1 hM) hτ ((hg φ).1 hφ) hπ hU hcov).trans ?_
  simp only [HasSpectralGap, hg, ← exists_isResolvent_iff_bijective hU]
  refine and_congr_right fun _ => and_congr_right fun hγ => ⟨fun h z hz => ?_, fun h z h0 hz => ?_⟩
  · by_contra hcon
    exact hz.1 (h z hz.2 fun r hr hzr => hcon ⟨r, hr, hzr.symm⟩)
  · by_contra hcon
    obtain ⟨r, hr, hrz⟩ := h ⟨hcon, h0⟩
    exact hz r hr hrz.symm

/-- A state has a GNS triple. -/
theorem exists_isGNSTriple {φ : A →ₗ[ℂ] ℂ} (hφ : CStarAlgebra.IsState φ) :
    ∃ (𝓗 : Type u) (_ : NormedAddCommGroup 𝓗) (_ : InnerProductSpace ℂ 𝓗) (_ : CompleteSpace 𝓗)
      (π : A →⋆ₐ[ℂ] (𝓗 →L[ℂ] 𝓗)) (Ω : 𝓗), π.IsGNSTriple φ Ω :=
  let ⟨_, _, _, _, π, Ω, _, h⟩ := hφ.exists_gns
  StarAlgHom.exists_isGNSTriple_of_vector π Ω φ fun a => (h a).symm

/-- A bounded interaction of finite range on the square lattice has a unique gapped ground state
exactly when some state is a gapped ground state of it. -/
theorem hasUniqueGappedGroundState_iff (hΦ : IsBoundedFiniteRange Φ) (hτ : IsDynamics ι Φ τ) :
    HasUniqueGappedGroundState hτ ↔ ∃ φ γ, IsGappedGroundState ι Φ φ γ := by
  constructor
  · rintro ⟨φ, hφ, γ, hγ⟩
    obtain ⟨𝓗, _, _, _, π, Ω, hπ⟩ := exists_isGNSTriple hφ.isState
    obtain ⟨H, hH, -⟩ := existsUnique_isBulkHamiltonian hφ hπ
    exact ⟨φ, γ, (isGappedGroundState_iff_hasSpectralGap hΦ hH γ).2 (hγ 𝓗 π Ω hπ H hH)⟩
  · exact fun ⟨φ, γ, h⟩ => ⟨φ, (isGroundStateOf_iff_isGroundState exists_encard_closedBall_le hΦ
      hτ).2 h.isGroundState, γ, fun 𝓗 _ _ _ π Ω hπ H hH =>
        (isGappedGroundState_iff_hasSpectralGap hΦ hH γ).1 h⟩

/-- Non-example. Without interaction every state is a ground state, so none is the only one. -/
theorem not_hasSpectralGap_zero
    {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A} {hτ : IsDynamics ι 0 τ}
    {φ : A →ₗ[ℂ] ℂ} {hφ : IsGroundStateOf hτ φ} {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] {π : A →⋆ₐ[ℂ] (𝓗 →L[ℂ] 𝓗)} {Ω : 𝓗}
    {hπ : π.IsGNSTriple φ Ω} {H : 𝓗 →ₗ.[ℂ] 𝓗} (hH : IsBulkHamiltonian hφ hπ H) (γ : ℝ) :
    ¬ HasSpectralGap hH γ := fun h => by
  obtain ⟨ω, ψ, hne, hv, -, hψ⟩ := PlanarModel.ising_two_groundStates hτ.isQuasiLocalAlgebra
  exact hne ((h.1 ω ((isGroundStateOf_zero_iff hτ ω).2 hv.isState)).trans
    (h.1 ψ ((isGroundStateOf_zero_iff hτ ψ).2 hψ.isState)).symm)

/-- Examples and non-examples. A bounded field with positive weights has a unique ground state. This
has a gap exactly when the weights have a positive lower bound. -/
theorem hasUniqueGappedGroundState_siteTerm_iff
    {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A} {c : Finset (Fin 2 → ℤ) → ℝ}
    {M : ℝ} (hM : ∀ Z, |c Z| ≤ M) (hc : ∀ p, 0 < c {p})
    (hτ : IsDynamics ι (PlanarModel.siteTerm c) τ) :
    HasUniqueGappedGroundState hτ ↔ ∃ γ > 0, ∀ p, γ ≤ c {p} := by
  obtain ⟨ω, hω⟩ := exists_isVacuum hτ.isQuasiLocalAlgebra
  constructor
  · rintro ⟨φ, hφ, γ, h⟩
    obtain rfl := eq_vacuum_of_isGroundStateOf hM hc hτ hω hφ
    obtain ⟨𝓗, _, _, _, π, Ω, hπ⟩ := exists_isGNSTriple hω.isState
    obtain ⟨H, hH, -⟩ := existsUnique_isBulkHamiltonian hφ hπ
    exact ⟨γ, (hasSpectralGap_vacuum_iff hM hω hH γ).1 (h 𝓗 π Ω hπ H hH)⟩
  · exact fun ⟨γ, h⟩ => ⟨ω, (isGroundStateOf_vacuum_iff hM hτ hω).2 fun p => (hc p).le, γ,
      fun 𝓗 _ _ _ π Ω hπ H hH => (hasSpectralGap_vacuum_iff hM hω hH γ).2 h⟩

/-- Non-example. Without interaction there is none. -/
theorem not_hasUniqueGappedGroundState_zero
    {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A} (hτ : IsDynamics ι 0 τ) :
    ¬ HasUniqueGappedGroundState hτ := fun ⟨φ, hφ, γ, h⟩ => by
  obtain ⟨𝓗, _, _, _, π, Ω, hπ⟩ := exists_isGNSTriple hφ.isState
  obtain ⟨H, hH, -⟩ := existsUnique_isBulkHamiltonian hφ hπ
  exact not_hasSpectralGap_zero hH γ (h 𝓗 π Ω hπ H hH)

/-- Example of the source's kind: interacting sites.  On the square lattice the cluster interaction,
commuting terms on five sites each, has a unique gapped ground state. -/
theorem exists_hasUniqueGappedGroundState_cluster
    {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ (τ : ℝ → (A ≃⋆ₐ[ℂ] A))
      (hτ : IsDynamics ι (stabilizerInteraction (clusterWord squareNeighbours)) τ),
      HasUniqueGappedGroundState hτ := by
  set N : (Fin 2 → ℤ) → Finset (Fin 2 → ℤ) := squareNeighbours
  obtain ⟨φ, hφ, -⟩ := exists_isGappedGroundState_square hι
  have hsa := hφ.isGroundState.isSelfAdjoint
  have hinj : Function.Injective fun x => (clusterWord N x).support := fun x y h => by
    simp only [support_clusterWord, Finset.ext_iff, Finset.mem_insert, N, mem_squareNeighbours,
      funext_iff, Fin.forall_fin_two] at h
    have ha := (h ![x 0 + 1, x 1]).1 (by simp)
    have hb := (h ![x 0 - 1, x 1]).1 (by simp)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha hb
    ext k
    fin_cases k <;> simp <;> omega
  have hnorm : ∀ X, ‖stabilizerInteraction (clusterWord N) X‖ ≤ 1 := fun X => by
    by_cases h : ∃ x, (clusterWord N x).support = X
    · obtain ⟨x, rfl⟩ := h
      have : Nontrivial A := ⟨1, 0, fun h => one_ne_zero (α := ℂ) <| by
        rw [← hφ.isGroundState.isState.apply_one, h, map_zero]⟩
      have h1 : ‖pauliWord ι (clusterWord N x)‖ = 1 := CStarRing.norm_of_mem_unitary
        (Unitary.mem_iff.2 ⟨hι.star_pauliWord_mul_self _, hι.pauliWord_mul_star_self _⟩)
      have h2 := norm_sub_le 1 (pauliWord ι (clusterWord N x))
      rw [h1, CStarRing.norm_one] at h2
      rw [← hι.norm_apply, apply_stabilizerInteraction hinj, norm_smul]
      norm_num
      linarith
    · rw [stabilizerInteraction_eq_zero fun i hi => h ⟨i, hi⟩, norm_zero]
      exact zero_le_one
  have hrange : ∀ X, stabilizerInteraction (clusterWord N) X ≠ 0 →
      ∀ x ∈ X, ∀ y ∈ X, ∀ i, (x i - y i).natAbs ≤ 2 := fun X hX => by
    obtain ⟨z, rfl⟩ : ∃ x, (clusterWord N x).support = X := by
      by_contra! h
      exact hX (stabilizerInteraction_eq_zero h)
    intro x hx y hy i
    simp only [support_clusterWord, Finset.mem_insert, N, mem_squareNeighbours, funext_iff,
      Fin.forall_fin_two] at hx hy
    fin_cases i <;> simp <;> omega
  obtain ⟨τ, hτ⟩ := Quantum.Lattice.KuboHallSanity.exists_isDynamics_plane hι hsa hrange hnorm
  refine ⟨τ, hτ, (hasUniqueGappedGroundState_iff ⟨hsa, ⟨1, Set.forall_mem_range.2 hnorm⟩, 2,
    fun X hX => ?_⟩ hτ).2 ⟨φ, 1, hφ⟩⟩
  by_contra h
  refine hX.not_ge (Metric.diam_le_of_forall_dist_le zero_le_two fun x hx y hy =>
    (dist_pi_le_iff zero_le_two).2 fun i => ?_)
  rw [Int.dist_eq', Int.abs_eq_natAbs]
  exact_mod_cast hrange X h x hx y hy i

end Unique

end ComparisonTheorems.BulkGap.Sanity
