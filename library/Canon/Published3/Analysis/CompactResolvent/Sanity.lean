/-
Tests for operators with compact resolvent.
-/
import Canon.Published3.Analysis.CompactResolvent
import Canon.Analysis.SpectralFlow
import Canon.Lemmas.Links3.Analysis.CompactResolvent
import Canon.Lemmas.SpectralFlow.SelfAdjoint
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries

/-!
# Tests for `Published3.IsResolvent` and `Published3.HasCompactResolvent`

* `isResolvent_toPMap_top_iff`: for a bounded operator this is Mathlib's resolvent, with the sign of
  `(T - c)⁻¹`.
* `isResolvent_unique`, `sub_eq_smul_comp`: uniqueness and the resolvent identity.
* `hasCompactResolvent_iff`: the source's condition on all scalars outside the spectrum.
* `not_exists_isResolvent_iff`, `finiteDimensional_eigenspace`: the spectrum consists of eigenvalues
  of finite multiplicity.
* `isSelfAdjoint_and_hasCompactResolvent_iff`: operators given on a domain of their own, with a
  compact inclusion in the Hilbert space.
* Examples: the operator `-d²/dx²` on a circle, the operators of a space of finite dimension.
* Non-examples: a bounded operator of a space of infinite dimension, the operator with domain `0`.
-/

namespace Published3.CompactResolventSanity

open Filter Topology

section Normed

variable {𝕜 H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  {T : H →ₗ.[𝕜] H} {c d : 𝕜} {R S : H →L[𝕜] H}

/-- For a bounded operator defined everywhere the resolvent is Mathlib's, up to the sign: Mathlib
inverts `c - A`. -/
theorem isResolvent_toPMap_top_iff {A : H →L[𝕜] H} :
    IsResolvent (A.toLinearMap.toPMap ⊤) c R ↔ c ∈ resolventSet 𝕜 A ∧ R = -resolvent A c := by
  have h1 : IsResolvent (A.toLinearMap.toPMap ⊤) c R ↔
      (algebraMap 𝕜 _ c - A) * -R = 1 ∧ -R * (algebraMap 𝕜 _ c - A) = 1 := by
    simp only [IsResolvent, ContinuousLinearMap.ext_iff]
    refine and_congr (forall_congr' fun y => ?_) ?_
    · refine ⟨fun ⟨_, e⟩ => ?_, fun e => ⟨trivial, ?_⟩⟩
      · refine Eq.trans ?_ e
        change c • -R y - A (-R y) = A (R y) - c • R y
        rw [map_neg]
        module
      · refine Eq.trans ?_ e
        change A (R y) - c • R y = c • -R y - A (-R y)
        rw [map_neg]
        module
    · refine ⟨fun h x => ?_, fun h x => ?_⟩
      · refine Eq.trans ?_ (h ⟨x, trivial⟩)
        change -R (c • x - A x) = R (A x - c • x)
        rw [← map_neg, neg_sub]
      · refine Eq.trans ?_ (h x)
        change R (A x - c • (x : H)) = -R (c • (x : H) - A x)
        rw [← map_neg, neg_sub]
  rw [h1, spectrum.mem_resolventSet_iff]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨⟨⟨_, _, h, h'⟩, rfl⟩, ?_⟩
    exact neg_eq_iff_eq_neg.1 (Ring.inverse_unit (⟨_, _, h, h'⟩ : (H →L[𝕜] H)ˣ)).symm
  · rintro ⟨h, rfl⟩
    rw [neg_neg]
    exact ⟨Ring.mul_inverse_cancel _ h, Ring.inverse_mul_cancel _ h⟩

/-- The resolvent at a scalar is unique. -/
theorem isResolvent_unique (h : IsResolvent T c R) (h' : IsResolvent T c S) : R = S :=
  h.unique h'

/-- The resolvent identity `(T - c)⁻¹ - (T - d)⁻¹ = (c - d) (T - c)⁻¹ (T - d)⁻¹`. -/
theorem sub_eq_smul_comp (h : IsResolvent T c R) (h' : IsResolvent T d S) :
    R - S = (c - d) • R ∘L S :=
  h.sub_eq h'

/-- The source asks that the resolvents at all scalars outside the spectrum are compact; one is
enough. -/
theorem hasCompactResolvent_iff :
    HasCompactResolvent T ↔
      (∃ c R, IsResolvent T c R) ∧ ∀ c R, IsResolvent T c R → IsCompactOperator R :=
  ⟨fun ⟨c, R, h, hR⟩ => ⟨⟨c, R, h⟩, fun _ _ h' => h.isCompactOperator hR h'⟩,
    fun ⟨⟨c, R, h⟩, h'⟩ => ⟨c, R, h, h' c R h⟩⟩

/-- The spectrum of an operator with compact resolvent consists of eigenvalues. -/
theorem not_exists_isResolvent_iff [CompleteSpace H] (h : HasCompactResolvent T) :
    (¬ ∃ S, IsResolvent T d S) ↔ ∃ x : T.domain, x ≠ 0 ∧ T x = d • (x : H) := by
  refine ⟨(h.exists_isResolvent_or d).resolve_left, fun ⟨x, hx, e⟩ ⟨S, hS⟩ => hx ?_⟩
  have h1 := hS.2 x
  rw [e, sub_self, map_zero] at h1
  exact Subtype.ext h1.symm

/-- The operator with domain `0` has no resolvent. -/
theorem not_hasCompactResolvent_bot [Nontrivial H] : ¬ HasCompactResolvent (⊥ : H →ₗ.[𝕜] H) := by
  rintro ⟨c, R, h, -⟩
  obtain ⟨y, hy⟩ := exists_ne (0 : H)
  obtain ⟨h1, e⟩ := h.exists_apply_eq y
  have h2 : R y = 0 := (Submodule.mem_bot 𝕜).1 h1
  rw [show (⟨R y, h1⟩ : (⊥ : H →ₗ.[𝕜] H).domain) = 0 from Subtype.ext h2, LinearPMap.map_zero, h2,
    smul_zero, add_zero] at e
  exact hy e.symm

end Normed

section Hilbert

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {T : H →ₗ.[𝕜] H}

/-- The eigenvalues of an operator with compact resolvent have finite multiplicity. -/
theorem finiteDimensional_eigenspace (h : HasCompactResolvent T) (μ : ℝ) :
    FiniteDimensional 𝕜 (SpectralFlow.eigenspace T μ) :=
  h.finiteDimensional fun _ hx => SpectralFlow.mem_eigenspace_iff_ofReal.1 hx

/-- A bounded operator defined everywhere has compact resolvent only on a space of finite
dimension. -/
theorem hasCompactResolvent_toPMap_top_iff [CompleteSpace H] {A : H →L[𝕜] H} :
    HasCompactResolvent (A.toLinearMap.toPMap ⊤) ↔ FiniteDimensional 𝕜 H := by
  constructor
  · rintro ⟨c, R, h, hR⟩
    refine FiniteDimensional.of_isCompactOperator_id ?_
    convert! hR.clm_comp (A - c • 1) using 1
    ext y
    exact (h.1 y).choose_spec.symm
  · intro
    have := FiniteDimensional.proper_rclike 𝕜 H
    have h1 : ((‖A‖ * ‖(1 : H →L[𝕜] H)‖ + 1 : ℝ) : 𝕜) ∈ resolventSet 𝕜 A := by
      refine spectrum.mem_resolventSet_of_norm_lt_mul ?_
      rw [RCLike.norm_ofReal]
      exact (lt_add_one _).trans_le (le_abs_self _)
    exact ⟨_, _, isResolvent_toPMap_top_iff.2 ⟨h1, rfl⟩,
      isCompactOperator_of_locallyCompactSpace_dom _⟩

/-- Let the domain of an operator `T` be a Banach space `W` of its own, with a compact inclusion `j`
in the Hilbert space `H`, and let `S` be `T` as a map on `W`. Then `T` is self-adjoint with compact
resolvent exactly when `S` is symmetric and `S - c` maps `W` bijectively to `H` for some real
number `c`. -/
theorem isSelfAdjoint_and_hasCompactResolvent_iff [CompleteSpace H] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W] {j S : W →L[𝕜] H}
    (hj : Function.Injective j) (hj' : IsCompactOperator j) (hd : T.domain = j.range)
    (hT : ∀ w (hw : j w ∈ T.domain), T ⟨j w, hw⟩ = S w) :
    IsSelfAdjoint T ∧ HasCompactResolvent T ↔
      (∀ v w, inner 𝕜 (S v) (j w) = inner 𝕜 (j v) (S w)) ∧
        ∃ c : ℝ, Function.Bijective (S - (c : 𝕜) • j) :=
  Published3.isSelfAdjoint_and_hasCompactResolvent_iff hj hj' hd hT

end Hilbert

open Real in
/-- The operator `-d²/dx²` on a circle of length `l` is self-adjoint with compact resolvent: its
eigenfunctions are the trigonometric monomials. -/
theorem exists_laplacian_circle {l : ℝ} [Fact (0 < l)] :
    ∃ T : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := l)) →ₗ.[ℂ]
        MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := l)),
      IsSelfAdjoint T ∧ HasCompactResolvent T ∧ ∀ n : ℤ, ∃ μ : ℂ,
        (∀ x : ℝ, -iteratedDeriv 2 (fun y : ℝ => fourier n (y : AddCircle l)) x =
          μ * fourier n (x : AddCircle l)) ∧
        ∃ h : fourierLp 2 n ∈ T.domain, T ⟨fourierLp 2 n, h⟩ = μ • fourierLp 2 n := by
  have hl : 0 < l := Fact.out
  have hs : Summable fun n : ℤ => |(2 * π * n / l) ^ 2 - (-1)|⁻¹ := by
    refine ((Real.summable_one_div_int_pow.2 one_lt_two).mul_left
      ((l / (2 * π)) ^ 2)).of_norm_bounded_eventually ?_
    filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with n hn
    have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
    have h1 : 0 < (2 * π * n / l) ^ 2 := by positivity
    have h2 : (l / (2 * π)) ^ 2 * (1 / (n : ℝ) ^ 2) = ((2 * π * n / l) ^ 2)⁻¹ := by
      field_simp
    rw [norm_inv, norm_abs_eq_norm, norm_eq_abs, abs_of_pos (by linarith), h2]
    exact inv_anti₀ h1 (by linarith)
  obtain ⟨T, h1, h2, h3⟩ := exists_diagonal (fourierBasis (T := l)) (μ := fun n : ℤ =>
    (2 * π * n / l) ^ 2) (c := -1) (fun n => (neg_one_lt_zero.trans_le (sq_nonneg _)).ne') hs
  refine ⟨T, h1, h2, fun n => ⟨((2 * π * n / l) ^ 2 : ℝ), fun x => ?_, ?_⟩⟩
  · have h4 : deriv (fun y : ℝ => fourier n (y : AddCircle l)) = fun y : ℝ =>
        2 * π * Complex.I * n / l * fourier n (y : AddCircle l) :=
      funext fun y => (hasDerivAt_fourier l n y).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, h4,
      ((hasDerivAt_fourier l n x).const_mul _).deriv]
    push_cast
    linear_combination (2 * π * n / l : ℂ) ^ 2 * fourier n (x : AddCircle l) * -Complex.I_sq
  · simpa using h3 n

end Published3.CompactResolventSanity
