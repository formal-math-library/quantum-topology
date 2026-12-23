import Canon.Skein.Cluster.QuantumEnsemble.Intertwiner

noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace FourierTransform

namespace ClusterAlgebra.IntertwinerSanity

open Feed

section Helpers

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- `compMeasurableEquiv e` acts by `f ↦ f ∘ e`. -/
theorem coeFn_compMeasurableEquiv (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) (f : Lp ℂ 2 ν) :
    (Lp.compMeasurableEquiv e he f : α → ℂ) =ᵐ[μ] f ∘ e :=
  Lp.coeFn_compMeasurePreserving f he

variable [TopologicalSpace α] [OpensMeasurableSpace α]

/-- `circleMul h` acts by `f ↦ h f`. -/
theorem coeFn_circleMul (h : C(α, Circle)) (f : Lp ℂ 2 μ) :
    (Lp.circleMul h f : α → ℂ) =ᵐ[μ] fun x => (h x : ℂ) * f x := by
  have hL : MemLp (fun x => (h x : ℂ)) ⊤ μ :=
    memLp_top_of_bound (continuous_subtype_val.comp h.continuous).aestronglyMeasurable 1
      (.of_forall fun x => (Circle.norm_coe (h x)).le)
  change ((ContinuousLinearMap.mul ℂ ℂ).holderL μ ⊤ 2 2 (hL.toLp _) f : α → ℂ) =ᵐ[μ] _
  filter_upwards [ContinuousLinearMap.coeFn_holder (r := 2) (ContinuousLinearMap.mul ℂ ℂ)
    (hL.toLp _) f, hL.coeFn_toLp] with x h1 h2
  simp only [ContinuousLinearMap.holderL_apply_apply, h1, h2, ContinuousLinearMap.mul_apply']

/-- Multiplication operators compose by multiplying the symbols. -/
theorem circleMul_mul (m₁ m₂ : C(α, Circle)) (f : Lp ℂ 2 μ) :
    Lp.circleMul (m₁ * m₂) f = Lp.circleMul m₁ (Lp.circleMul m₂ f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_circleMul (m₁ * m₂) f, coeFn_circleMul m₁ (Lp.circleMul m₂ f),
    coeFn_circleMul m₂ f] with x h1 h2 h3
  rw [h1, h2, h3, ContinuousMap.mul_apply, Circle.coe_mul, mul_assoc]

/-- A constant symbol `c` multiplies by `c`. -/
theorem circleMul_const (c : Circle) (f : Lp ℂ 2 μ) :
    Lp.circleMul (ContinuousMap.const α c) f = (c : ℂ) • f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_circleMul (ContinuousMap.const α c) f, Lp.coeFn_smul (c : ℂ) f]
    with x h1 h2
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, ContinuousMap.const_apply]

variable {I : Type} [Fintype I]

/-- Fourier multipliers compose by multiplying the symbols. -/
theorem fourierMultiplier_mul (m₁ m₂ : C(EuclideanSpace ℝ I, Circle)) (f : logFeedL2 I) :
    logFeedFourierMultiplier (m₁ * m₂) f =
      logFeedFourierMultiplier m₁ (logFeedFourierMultiplier m₂ f) := by
  simp only [logFeedFourierMultiplier, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply, circleMul_mul]

/-- The Fourier multiplier of a constant symbol `c` is multiplication by `c`. -/
theorem fourierMultiplier_const (c : Circle) (f : logFeedL2 I) :
    logFeedFourierMultiplier (ContinuousMap.const _ c) f = (c : ℂ) • f := by
  simp only [logFeedFourierMultiplier, LinearIsometryEquiv.trans_apply, circleMul_const,
    map_smul, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply]

section Translate

open FourierTransform SchwartzMap
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Fourier multiplier with symbol `ξ ↦ 𝐞(-⟪v, ξ⟫)` is translation by `v`:
`m · 𝓕 F = 𝓕 (F(· - v))` on `L²(E)` (Schwartz functions are dense). -/
theorem fourier_translate (v : E) (m : C(E, Circle)) (hm : ∀ ξ, m ξ = 𝐞 (-⟪v, ξ⟫))
    (F : Lp ℂ 2 (volume : Measure E)) :
    Lp.circleMul m (Lp.fourierTransformₗᵢ E ℂ F) = Lp.fourierTransformₗᵢ E ℂ
      (Lp.compMeasurePreserving (fun x => x - v) (measurePreserving_sub_right volume v) F) := by
  have hd := SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (μ := volume)
    (p := 2) ENNReal.ofNat_ne_top
  have hT := (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _
    (measurePreserving_sub_right volume v)).continuous
  refine hd.induction_on F (isClosed_eq (by fun_prop) ((LinearIsometryEquiv.continuous _).comp hT))
    fun f => ?_
  change Lp.circleMul m (𝓕 (f.toLp 2 volume)) = 𝓕 (Lp.compMeasurePreserving (fun x => x - v)
    (measurePreserving_sub_right volume v) (f.toLp 2 volume))
  have htr : Lp.compMeasurePreserving (fun x => x - v) (measurePreserving_sub_right volume v)
      (f.toLp 2 volume) = (compSubConstCLM ℂ v f).toLp 2 := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving (f.toLp 2 volume)
        (measurePreserving_sub_right volume v),
      ((measurePreserving_sub_right volume v).quasiMeasurePreserving.ae_eq_comp
        (f.coeFn_toLp 2 volume)), (compSubConstCLM ℂ v f).coeFn_toLp 2 volume] with x h1 h2 h3
    rw [h1, h2, h3, compSubConstCLM_apply, Function.comp_apply]
  rw [htr, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  refine Lp.ext ?_
  filter_upwards [coeFn_circleMul m ((𝓕 f).toLp 2 volume), (𝓕 f).coeFn_toLp 2 volume,
    (𝓕 (compSubConstCLM ℂ v f)).coeFn_toLp 2 volume] with ξ h1 h2 h3
  rw [h1, h2, h3, fourier_coe, fourier_coe, hm]
  have := congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 volume (innerₗ E)
    (f : E → ℂ) (-v)) ξ
  simp only [Function.comp_def, ← sub_eq_add_neg] at this
  change _ = 𝓕 (fun x => f (x - v)) ξ
  rw [show 𝓕 (fun x => f (x - v)) ξ = _ from this, Circle.smul_def, smul_eq_mul]
  simp only [map_neg, LinearMap.neg_apply, innerₗ_apply_apply, mul_eq_mul_left_iff,
    Circle.coe_ne_zero, or_false]
  rfl

end Translate

end Helpers

/-- The feed of type `A₂`: `ε = ((0, 1), (-1, 0))`, `d = (1, 1)`. -/
def a2 : Feed (Fin 2) where
  ε := !![0, 1; -1, 0]
  d := fun _ => 1
  d_pos _ := one_pos
  skew a b := by fin_cases a <;> fin_cases b <;> simp

/-- The feed with one vertex: `ε = 0`, `d = 1`. -/
def pt : Feed Unit where
  ε := 0
  d := fun _ => 1
  d_pos _ := one_pos
  skew _ _ := by simp

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- Test (FG p. 33): `Φ(x̂_k)` is unitary for a unitary-valued `Φ` (functional calculus of the
self-adjoint `x̂_k`); likewise for `x̃_k` (any `w`).
Catalogue: qt-def-quantum-intertwiner-for-a-cluster-mutation. -/
theorem dilogOperator_mem_unitary (i : Feed I) (ħ : ℝ) (Φ : ℝ → C(ℝ, Circle)) (k : I)
    (w : I → ℤ) : (i.dilogOperator ħ Φ k w : logFeedL2 I →L[ℂ] logFeedL2 I) ∈
      unitary (logFeedL2 I →L[ℂ] logFeedL2 I) :=
  (Unitary.linearIsometryEquiv.symm (i.dilogOperator ħ Φ k w)).2

omit [DecidableEq I] in
/-- The functional calculus is multiplicative: `(ΦΨ)(x̂) = Φ(x̂) Ψ(x̂)`.
Catalogue: qt-def-quantum-intertwiner-for-a-cluster-mutation. -/
theorem dilogOperator_mul (i : Feed I) (ħ : ℝ) (Φ Ψ : ℝ → C(ℝ, Circle)) (k : I) (w : I → ℤ)
    (f : logFeedL2 I) :
    i.dilogOperator ħ (Φ * Ψ) k w f = i.dilogOperator ħ Φ k w (i.dilogOperator ħ Ψ k w f) := by
  simp only [dilogOperator, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
    Pi.mul_apply, ContinuousMap.mul_comp, fourierMultiplier_mul]

/-- At a vertex `k` with `ε_k· = 0` (so `x̂_k = x̃_k`), `K♯ = 1` for every `Φ`: `K_{i',i} = K'`.
Catalogue: qt-def-quantum-intertwiner-for-a-cluster-mutation. -/
theorem mutationIntertwiner_eq_prime_of_isolated (i : Feed I) (ħ : ℝ) (Φ : ℝ → C(ℝ, Circle))
    (k : I) (h : ∀ j, i.ε k j = 0) :
    i.mutationIntertwiner ħ Φ k = i.mutationIntertwinerPrime ħ k := by
  have hw : (fun j => max (-i.ε k j) 0) = fun j => max (i.ε k j) 0 := funext fun j => by simp [h j]
  rw [mutationIntertwiner, hw, LinearIsometryEquiv.symm_trans_self, LinearIsometryEquiv.trans_refl]

/-- The quadratic form `q_i(a) = Σ_{p,j} d_p |ε_pj| a_p a_j` of the Gaussian of `K'`. -/
def gaugeForm (i : Feed I) (a : I → ℝ) : ℝ :=
  ∑ p, ∑ j, (i.d p : ℝ) * |(i.ε p j : ℝ)| * a p * a j

/-- Shifting `a_k` by `r` changes `q_i` by `2r Σ_j d_k |ε_kj| a_j` (`ε_kk = 0`). -/
theorem gaugeForm_add_single (i : Feed I) (k : I) (r : ℝ) (a : I → ℝ) :
    gaugeForm i (a + Pi.single k r) =
      gaugeForm i a + 2 * r * ∑ j, (i.d k : ℝ) * |(i.ε k j : ℝ)| * a j := by
  have hε : i.ε k k = 0 := by nlinarith [i.skew k k, i.d_pos k]
  have hsym : ∀ p, (i.d p : ℝ) * |(i.ε p k : ℝ)| = i.d k * |(i.ε k p : ℝ)| := fun p => by
    have h := congrArg (fun x : ℤ => |(x : ℝ)|) (i.skew p k)
    simp only [Int.cast_mul, Int.cast_neg, abs_mul, abs_neg] at h
    rw [abs_of_pos (by exact_mod_cast i.d_pos p : (0 : ℝ) < i.d p),
      abs_of_pos (by exact_mod_cast i.d_pos k : (0 : ℝ) < i.d k)] at h
    linarith
  set c : I → I → ℝ := fun p j => (i.d p : ℝ) * |(i.ε p j : ℝ)|
  have e : ∀ p j, c p j * (a + Pi.single k r : I → ℝ) p * (a + Pi.single k r : I → ℝ) j =
      c p j * a p * a j + (Pi.single k r : I → ℝ) p * (c p j * a j) +
        (Pi.single k r : I → ℝ) j * (c p j * a p) +
        (Pi.single k r : I → ℝ) p * ((Pi.single k r : I → ℝ) j * c p j) := fun p j => by
    simp only [Pi.add_apply]; ring
  have t2 : ∑ p, ∑ j, (Pi.single k r : I → ℝ) p * (c p j * a j) = r * ∑ j, c k j * a j := by
    simp only [← Finset.mul_sum]
    simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have t3 : ∑ p, ∑ j, (Pi.single k r : I → ℝ) j * (c p j * a p) = r * ∑ j, c k j * a j := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      c, hsym]
  have t4 : ∑ p, ∑ j, (Pi.single k r : I → ℝ) p * ((Pi.single k r : I → ℝ) j * c p j) = 0 := by
    simp only [← Finset.mul_sum]
    simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      c, hε, Int.cast_zero, abs_zero, mul_zero]
  change ∑ p, ∑ j, c p j * (a + Pi.single k r : I → ℝ) p * (a + Pi.single k r : I → ℝ) j =
    ∑ p, ∑ j, c p j * a p * a j + 2 * r * ∑ j, c k j * a j
  simp only [e, Finset.sum_add_distrib, t2, t3, t4]
  ring

/-- `µ'_{log,k}` turns a shift of `a_k` by `r` into a shift by `-r`. -/
theorem logMutatePrime_add_single (i : Feed I) (k : I) (r : ℝ) (a : I → ℝ) :
    i.logMutatePrime k (a + Pi.single k r) = i.logMutatePrime k a - Pi.single k r := by
  have hε : i.ε k k = 0 := by nlinarith [i.skew k k, i.d_pos k]
  have hα : ∀ x : ℝ, i.alphaMinus k (Function.update a k x) = i.alphaMinus k a :=
    fun x => Finset.sum_congr rfl fun j _ => by
      by_cases hj : j = k
      · simp only [hj, hε, neg_zero, max_self, Int.cast_zero, Function.update_self, zero_mul]
      · simp only [ne_eq, hj, not_false_eq_true, Function.update_of_ne]
  have hu : a + Pi.single k r = Function.update a k (a k + r) := by
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  funext j
  change Function.update (a + Pi.single k r) k
    (i.alphaMinus k (a + Pi.single k r) - (a + Pi.single k r : I → ℝ) k) j =
      Function.update a k (i.alphaMinus k a - a k) j - (Pi.single k r : I → ℝ) j
  rw [hu, hα]
  by_cases hj : j = k
  · subst hj; simp only [Function.update_self, Pi.single_eq_same]; ring
  · simp [hj]

/-- `µ'_{log,k}` is quasi-measure-preserving (it is a linear involution). -/
theorem logMutatePrime_quasiMeasurePreserving (i : Feed I) (k : I) :
    Measure.QuasiMeasurePreserving (i.logMutatePrime k) volume volume := by
  have hε : i.ε k k = 0 := by nlinarith [i.skew k k, i.d_pos k]
  have hinv : (i.logMutatePrime k) ∘ₗ (i.logMutatePrime k) = LinearMap.id := by
    refine LinearMap.ext fun a => ?_
    have h := logMutatePrime_add_single i k (i.alphaMinus k a - 2 * a k) a
    have hu : a + Pi.single k (i.alphaMinus k a - 2 * a k) = i.logMutatePrime k a := by
      funext j
      by_cases hj : j = k
      · subst hj
        change _ = Function.update a j (i.alphaMinus j a - a j) j
        simp only [Pi.add_apply, Pi.single_eq_same, Function.update_self]; ring
      · change _ = Function.update a k (i.alphaMinus k a - a k) j
        simp [hj]
    rw [hu] at h
    rw [LinearMap.comp_apply, h, LinearMap.id_apply]
    funext j
    by_cases hj : j = k
    · subst hj
      change Function.update a j (i.alphaMinus j a - a j) j - _ = _
      simp only [Function.update_self, Pi.single_eq_same]; ring
    · change Function.update a k (i.alphaMinus k a - a k) j - _ = _
      simp [hj]
  have hdet : LinearMap.det (i.logMutatePrime k) ≠ 0 := by
    intro h
    have := congrArg LinearMap.det hinv
    rw [LinearMap.det_comp, h, mul_zero, LinearMap.det_id] at this
    exact zero_ne_one this
  exact Measure.LinearMap.quasiMeasurePreserving volume _ hdet

/-- `K'` acts by `f ↦ exp(i Q / 2πħ) · f ∘ µ'_{log,k}`, `Q = (q_{i'} ∘ µ'_{log,k} - q_i) / 4`. -/
theorem coeFn_mutationIntertwinerPrime (i : Feed I) (ħ : ℝ) (k : I) {g : logFeedL2 I}
    {φ : (I → ℝ) → ℂ} (hg : (g : (I → ℝ) → ℂ) =ᵐ[volume] φ) :
    (i.mutationIntertwinerPrime ħ k g : (I → ℝ) → ℂ) =ᵐ[volume] fun a =>
      (Circle.exp ((gaugeForm (i.mutate k) (i.logMutatePrime k a) - gaugeForm i a) / 4 /
        (2 * Real.pi * ħ)) : ℂ) * φ (i.logMutatePrime k a) := by
  have h1 := (logMutatePrime_quasiMeasurePreserving i k).ae_eq_comp hg
  change (Lp.circleMul _ (Lp.compMeasurableEquiv _ _ g) : (I → ℝ) → ℂ) =ᵐ[volume] _
  refine (coeFn_circleMul _ _).trans ?_
  filter_upwards [coeFn_compMeasurableEquiv _ _ g, h1] with a e1 e2
  rw [e1]
  exact congrArg _ e2

/-- For `A₂` and `k = 2` (index `1`): `A'_2 = A_1 / A_2`, so
`K' f (a₁, a₂) = exp(i (a₁²/2 - a₁a₂) / 2πħ) f (a₁, a₁ - a₂)` (`Q = a₁²/2 - a₁a₂`).
Catalogue: qt-def-quantum-intertwiner-for-a-cluster-mutation. -/
theorem mutationIntertwinerPrime_a2 (ħ : ℝ) (f : logFeedL2 (Fin 2)) :
    (a2.mutationIntertwinerPrime ħ 1 f : (Fin 2 → ℝ) → ℂ) =ᵐ[volume] fun a =>
      (Circle.exp ((a 0 ^ 2 / 2 - a 0 * a 1) / (2 * Real.pi * ħ)) : ℂ) * f ![a 0, a 0 - a 1] := by
  refine (coeFn_mutationIntertwinerPrime a2 ħ 1 (.refl _ _)).trans (.of_forall fun a => ?_)
  dsimp only
  have hmu : a2.logMutatePrime 1 a = ![a 0, a 0 - a 1] := by
    funext j
    change Function.update a 1 (a2.alphaMinus 1 a - a 1) j = _
    fin_cases j <;> simp [alphaMinus, a2, Fin.sum_univ_two]
  rw [hmu]
  congr 4
  simp [gaugeForm, a2, Feed.mutate, Fin.sum_univ_two]
  ring

/-- The character `x ↦ e^{isx}` of `ℝ`. -/
def expChar (s : ℝ) : C(ℝ, Circle) := ⟨fun x => Circle.exp (s * x), by fun_prop⟩

/-- Test (FG p. 33, `x̂_k = 2πiħ_k∂_k - α`): for `Φ ħ' = e^{is·}`, `Φ(x̂_k) = e^{is x̂_k}` acts by
`f ↦ e^{-isα(a)} f(a - 2πħ_k s e_k)`, `α = Σ_j w_j a_j`, `w_k = 0` (`w = [ε_k·]₊`: `α = α+_k`).
Catalogue: qt-def-quantum-intertwiner-for-a-cluster-mutation.
Catalogue: qt-con-intertwiner-ki-i-for-the-quantum-double. -/
theorem dilogOperator_expChar (i : Feed I) (ħ : ℝ) (hħ : ħ ≠ 0) (s : ℝ) (k : I) (w : I → ℤ)
    (hw : w k = 0) (f : logFeedL2 I) :
    (i.dilogOperator ħ (fun _ => expChar s) k w f : (I → ℝ) → ℂ) =ᵐ[volume] fun a =>
      (Circle.exp (-(s * ∑ j, (w j : ℝ) * a j)) : ℂ) *
        f (a - Pi.single k (2 * Real.pi * (ħ / i.d k) * s)) := by
  set r := 2 * Real.pi * (ħ / i.d k) * s
  set v : EuclideanSpace ℝ I := EuclideanSpace.single k r
  set u : I → ℝ := Pi.single k r
  have hmp := PiLp.volume_preserving_toLp I
  have hu := measurePreserving_sub_right (volume : Measure (I → ℝ)) u
  have hv := measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ I)) v
  set g : C(I → ℝ, Circle) := Circle.exp.comp
    ⟨fun a => -(a k * ∑ j, (w j : ℝ) * a j) / (2 * Real.pi * (ħ / i.d k)), by fun_prop⟩
  set m : C(EuclideanSpace ℝ I, Circle) := (expChar s).comp
    ⟨fun ξ => -4 * Real.pi ^ 2 * (ħ / i.d k) * WithLp.ofLp ξ k, by fun_prop⟩
  have hm : ∀ ξ, m ξ = 𝐞 (-⟪v, ξ⟫) := fun ξ => by
    apply Subtype.ext
    simp only [m, v, expChar, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Circle.coe_exp,
      Real.fourierChar_apply, EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial]
    congr 3
    ring
  set e := MeasurableEquiv.toLp 2 (I → ℝ)
  have hD : i.dilogOperator ħ (fun _ => expChar s) k w f = Lp.circleMul g
      (Lp.compMeasurableEquiv e hmp (Lp.compMeasurePreserving (· - v) hv
        ((Lp.compMeasurableEquiv e hmp).symm (Lp.circleMul g⁻¹ f)))) := by
    change Lp.circleMul g (Lp.compMeasurableEquiv e hmp
      ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ I) ℂ).symm (Lp.circleMul m
        (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ I) ℂ ((Lp.compMeasurableEquiv e hmp).symm
          ((Lp.circleMul g).symm f)))))) = _
    rw [fourier_translate v m hm, LinearIsometryEquiv.symm_apply_apply]
    rfl
  rw [hD]
  set W := Lp.circleMul g⁻¹ f
  set Z := (Lp.compMeasurableEquiv e hmp).symm W
  set Y := Lp.compMeasurePreserving (· - v) hv Z
  set X := Lp.compMeasurableEquiv e hmp Y
  have h1 := coeFn_circleMul g X
  have h2 : (X : (I → ℝ) → ℂ) =ᵐ[volume] Y ∘ e := Lp.coeFn_compMeasurePreserving Y hmp
  have h3 : (Y : _ → ℂ) ∘ e =ᵐ[volume] Z ∘ (· - v) ∘ e :=
    hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving Z hv)
  have h4 : (Z : _ → ℂ) ∘ (· - v) ∘ e =ᵐ[volume] W ∘ e.symm ∘ (· - v) ∘ e :=
    (hv.comp hmp).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving W hmp.symm)
  have hue : e.symm ∘ (· - v) ∘ e = (· - u) := funext fun a => by
    simp only [Function.comp_apply, MeasurableEquiv.toLp_apply, MeasurableEquiv.toLp_symm_apply,
      WithLp.ofLp_sub, PiLp.ofLp_single, e, v, u]
  rw [hue] at h4
  have h5 : (W : _ → ℂ) ∘ (· - u) =ᵐ[volume] (fun a => ((g⁻¹ a : Circle) : ℂ) * f a) ∘ (· - u) :=
    hu.quasiMeasurePreserving.ae_eq_comp (coeFn_circleMul g⁻¹ f)
  filter_upwards [h1, h2, h3, h4, h5] with a e1 e2 e3 e4 e5
  rw [e1, e2, e3, e4, e5]
  simp only [Function.comp_apply, ContinuousMap.inv_apply, ← mul_assoc, ← Circle.coe_mul]
  congr 2
  have hS : ∑ j, (w j : ℝ) * (a - u) j = ∑ j, (w j : ℝ) * a j :=
    Finset.sum_congr rfl fun j _ => by
      by_cases hj : j = k
      · subst hj; simp only [hw, Int.cast_zero, zero_mul]
      · simp only [u, Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero]
  have hk : (a - u) k = a k - r := by simp only [u, Pi.sub_apply, Pi.single_eq_same]
  have hħk : ħ / i.d k ≠ 0 := div_ne_zero hħ (by exact_mod_cast (i.d_pos k).ne')
  simp only [g, ContinuousMap.comp_apply, ContinuousMap.coe_mk, ← Circle.exp_neg,
    ← Circle.exp_add, hS, hk]
  congr 1
  have hd : (i.d k : ℝ) ≠ 0 := by exact_mod_cast (i.d_pos k).ne'
  simp only [r]
  field_simp
  ring

/-- Index-dependent `Φ ħ' = e^{is(ħ')·}`: `Φ(x̂_k)` evaluates the family at `ħ_k = ħ/d_k`, acting by
`f ↦ e^{-is(ħ_k)α(a)} f(a - 2πħ_k s(ħ_k) e_k)` (`Φ~_k = Φ^{ħ_k}`, FG §5.1).
Catalogue: qt-def-quantum-intertwiner-for-a-cluster-mutation.
Catalogue: qt-con-intertwiner-ki-i-for-the-quantum-double. -/
theorem dilogOperator_expChar_index (i : Feed I) (ħ : ℝ) (hħ : ħ ≠ 0) (s : ℝ → ℝ) (k : I)
    (w : I → ℤ) (hw : w k = 0) (f : logFeedL2 I) :
    (i.dilogOperator ħ (fun ħ' => expChar (s ħ')) k w f : (I → ℝ) → ℂ) =ᵐ[volume] fun a =>
      (Circle.exp (-(s (ħ / i.d k) * ∑ j, (w j : ℝ) * a j)) : ℂ) *
        f (a - Pi.single k (2 * Real.pi * (ħ / i.d k) * s (ħ / i.d k))) :=
  dilogOperator_expChar i ħ hħ (s (ħ / i.d k)) k w hw f

/-- `Φ(x̂_k) = e^{is x̂_k}` on an a.e. representative `φ`: `f ↦ e^{-isα(a)} φ(a - 2πħ_k s e_k)`. -/
theorem dilogOperator_expChar_of_ae (i : Feed I) (ħ : ℝ) (hħ : ħ ≠ 0) (s : ℝ) (k : I)
    (w : I → ℤ) (hw : w k = 0) {g : logFeedL2 I} {φ : (I → ℝ) → ℂ}
    (hg : (g : (I → ℝ) → ℂ) =ᵐ[volume] φ) :
    (i.dilogOperator ħ (fun _ => expChar s) k w g : (I → ℝ) → ℂ) =ᵐ[volume] fun a =>
      (Circle.exp (-(s * ∑ j, (w j : ℝ) * a j)) : ℂ) *
        φ (a - Pi.single k (2 * Real.pi * (ħ / i.d k) * s)) := by
  have h := (measurePreserving_sub_right (volume : Measure (I → ℝ))
    (Pi.single k (2 * Real.pi * (ħ / i.d k) * s))).quasiMeasurePreserving.ae_eq_comp hg
  filter_upwards [dilogOperator_expChar i ħ hħ s k w hw g, h] with a e1 e2
  rw [e1]
  exact congrArg _ e2

/-- Characterisation of `K'` (FG Theorem 5.6, with `µ'_k` of FG (42), `mutateXPrime`:
`X'_k ↦ X_k⁻¹`) in Weyl form: `K' e^{is x̂'_k} = e^{-is x̂_k} K'`, i.e. `K' x̂'_k K'⁻¹ = -x̂_k`,
where `x̂'_k` is the generator of `i' = µ_k(i)`. The bare pullback `f ↦ f ∘ µ'_{log,k}` fails it: it
gives `e^{-is(α+_k + α-_k)} e^{-is x̂_k} K'`.
Catalogue: qt-def-quantum-intertwiner-for-a-cluster-mutation.
Catalogue: qt-con-intertwiner-ki-i-for-the-quantum-double. -/
theorem mutationIntertwinerPrime_weyl (i : Feed I) (ħ : ℝ) (hħ : ħ ≠ 0) (s : ℝ) (k : I)
    (f : logFeedL2 I) :
    i.mutationIntertwinerPrime ħ k ((i.mutate k).dilogOperator ħ (fun _ => expChar s) k
        (fun j => max ((i.mutate k).ε k j) 0) f) =
      i.dilogOperator ħ (fun _ => expChar (-s)) k (fun j => max (i.ε k j) 0)
        (i.mutationIntertwinerPrime ħ k f) := by
  have hε : i.ε k k = 0 := by nlinarith [i.skew k k, i.d_pos k]
  have hε' : ∀ j, (i.mutate k).ε k j = -i.ε k j := fun j => by simp [Feed.mutate]
  have hw' : (fun j => max ((i.mutate k).ε k j) 0) k = 0 := by simp [hε', hε]
  have hw : (fun j => max (i.ε k j) 0) k = 0 := by simp [hε]
  have hd : (i.d k : ℝ) ≠ 0 := by exact_mod_cast (i.d_pos k).ne'
  refine Lp.ext ?_
  filter_upwards [coeFn_mutationIntertwinerPrime i ħ k
      (dilogOperator_expChar (i.mutate k) ħ hħ s k
        (fun j => max ((i.mutate k).ε k j) 0) hw' f),
    dilogOperator_expChar_of_ae i ħ hħ (-s) k (fun j => max (i.ε k j) 0) hw
      (coeFn_mutationIntertwinerPrime i ħ k (.refl _ (f : (I → ℝ) → ℂ)))] with a e1 e2
  rw [e1, e2]
  set S := ∑ j, (i.d k : ℝ) * |(i.ε k j : ℝ)| * a j
  set r := 2 * Real.pi * (ħ / i.d k) * s
  have hr : 2 * Real.pi * (ħ / (i.mutate k).d k) * s = r := rfl
  have ht : a - Pi.single k (2 * Real.pi * (ħ / i.d k) * -s) = a + Pi.single k r := by
    rw [sub_eq_add_neg, ← Pi.single_neg, show -(2 * Real.pi * (ħ / i.d k) * -s) = r by ring]
  have hS' : ∑ j, ((i.mutate k).d k : ℝ) * |((i.mutate k).ε k j : ℝ)| *
      i.logMutatePrime k a j = S := Finset.sum_congr rfl fun j _ => by
    by_cases hj : j = k
    · subst hj; simp [hε', hε]
    · change _ * Function.update a k _ j = _
      simp [hj, Feed.mutate]
  have hA : gaugeForm (i.mutate k) (i.logMutatePrime k a - Pi.single k r) =
      gaugeForm (i.mutate k) (i.logMutatePrime k a) - 2 * r * S := by
    rw [sub_eq_add_neg, ← Pi.single_neg, gaugeForm_add_single, hS']; ring
  have hS : ∑ j, (((max ((i.mutate k).ε k j) 0 : ℤ)) : ℝ) * i.logMutatePrime k a j =
      i.alphaMinus k a := Finset.sum_congr rfl fun j _ => by
    by_cases hj : j = k
    · subst hj; simp [hε', hε]
    · change _ * Function.update a k _ j = _
      simp [hε', hj]
  have hP : ∑ j, (((max (i.ε k j) 0 : ℤ)) : ℝ) * a j = i.alphaPlus k a := rfl
  have hSα : S = i.d k * (i.alphaPlus k a + i.alphaMinus k a) := by
    simp only [S, Feed.alphaPlus, Feed.alphaMinus, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Int.cast_max, Int.cast_max, Int.cast_neg, Int.cast_zero,
      ← max_zero_add_max_neg_zero_eq_abs_self]
    ring
  rw [hr, ht, logMutatePrime_add_single, hA, gaugeForm_add_single, hS, hP]
  simp only [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
  congr 3
  rw [hSα, show ∑ j, (i.d k : ℝ) * |(i.ε k j : ℝ)| * a j =
    i.d k * (i.alphaPlus k a + i.alphaMinus k a) from hSα]
  simp only [r]
  field_simp
  ring

/-- The `xMutationIntertwiner` form: `K_{i'→i} e^{is x̂'_k} = e^{-is x̂_k} K_{i'→i}`
(`K_{i'→i} x̂'_k K_{i'→i}⁻¹ = -x̂_k`, the `k`-component of `mutateXPrime`; `Φ(x̂_k)` commutes with
`e^{is x̂_k}`). Fails for the bare pullback.
Catalogue: qt-con-elementary-intertwiner-ki-i-for-a-feed-mutation-x-variety-ca. -/
theorem xMutationIntertwiner_weyl (i : Feed I) (ħ : ℝ) (hħ : ħ ≠ 0) (Φ : ℝ → C(ℝ, Circle))
    (s : ℝ) (k : I) (f : logFeedL2 I) :
    i.xMutationIntertwiner ħ Φ k ((i.mutate k).dilogOperator ħ (fun _ => expChar s) k
        (fun j => max ((i.mutate k).ε k j) 0) f) =
      i.dilogOperator ħ (fun _ => expChar (-s)) k (fun j => max (i.ε k j) 0)
        (i.xMutationIntertwiner ħ Φ k f) := by
  simp only [xMutationIntertwiner, LinearIsometryEquiv.trans_apply]
  rw [mutationIntertwinerPrime_weyl i ħ hħ s k f, ← dilogOperator_mul, ← dilogOperator_mul,
    mul_comm Φ]

/-- A `p ≠ k` component on `A₂` (`k = 1`, `p = 0`, `[ε_pk]₊ = 1`):
`K' x̂'_p K'⁻¹ = x̂_p + [ε_pk]₊ x̂_k` (`mutateXPrime`: `X'_p ↦ X_p X_k^{[ε_pk]₊}`) in Weyl form,
`K' e^{is x̂'_0} = e^{iπħs²} e^{is x̂_0} e^{is x̂_1} K'`, where
`e^{is(x̂_0 + x̂_1)} = e^{iπħs²} e^{is x̂_0} e^{is x̂_1}` as `[x̂_0, x̂_1] = 2πiħ`.
Fails for the bare pullback, which leaves a residual phase `e^{isa_1}`.
Catalogue: qt-def-quantum-intertwiner-for-a-cluster-mutation.
Catalogue: qt-con-elementary-intertwiner-ki-i-for-a-feed-mutation-x-variety-ca. -/
theorem mutationIntertwinerPrime_weyl_a2 (ħ : ℝ) (hħ : ħ ≠ 0) (s : ℝ) (f : logFeedL2 (Fin 2)) :
    a2.mutationIntertwinerPrime ħ 1 ((a2.mutate 1).dilogOperator ħ (fun _ => expChar s) 0
        (fun j => max ((a2.mutate 1).ε 0 j) 0) f) =
      (Circle.exp (Real.pi * ħ * s ^ 2) : ℂ) • a2.dilogOperator ħ (fun _ => expChar s) 0
        (fun j => max (a2.ε 0 j) 0) (a2.dilogOperator ħ (fun _ => expChar s) 1
          (fun j => max (a2.ε 1 j) 0) (a2.mutationIntertwinerPrime ħ 1 f)) := by
  have hw' : (fun j => max ((a2.mutate 1).ε 0 j) 0) 0 = 0 := by simp [a2, Feed.mutate]
  have hw0 : (fun j => max (a2.ε 0 j) 0) 0 = 0 := by simp [a2]
  have hw1 : (fun j => max (a2.ε 1 j) 0) 1 = 0 := by simp [a2]
  refine Lp.ext ?_
  filter_upwards [coeFn_mutationIntertwinerPrime a2 ħ 1
      (dilogOperator_expChar (a2.mutate 1) ħ hħ s 0
        (fun j => max ((a2.mutate 1).ε 0 j) 0) hw' f),
    Lp.coeFn_smul (Circle.exp (Real.pi * ħ * s ^ 2) : ℂ) (a2.dilogOperator ħ
      (fun _ => expChar s) 0 (fun j => max (a2.ε 0 j) 0) (a2.dilogOperator ħ (fun _ => expChar s)
        1 (fun j => max (a2.ε 1 j) 0) (a2.mutationIntertwinerPrime ħ 1 f))),
    dilogOperator_expChar_of_ae a2 ħ hħ s 0 (fun j => max (a2.ε 0 j) 0) hw0
      (dilogOperator_expChar_of_ae a2 ħ hħ s 1 (fun j => max (a2.ε 1 j) 0) hw1
        (coeFn_mutationIntertwinerPrime a2 ħ 1 (.refl _ (f : (Fin 2 → ℝ) → ℂ))))] with a e1 e2 e3
  rw [e1, e2, Pi.smul_apply, e3, smul_eq_mul]
  have hmu : ∀ b : Fin 2 → ℝ, a2.logMutatePrime 1 b = ![b 0, b 0 - b 1] := fun b => by
    funext j
    change Function.update b 1 (a2.alphaMinus 1 b - b 1) j = _
    fin_cases j <;> simp [alphaMinus, a2, Fin.sum_univ_two]
  simp only [hmu, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
  congr 1
  · congr 2
    simp [gaugeForm, a2, Feed.mutate, Fin.sum_univ_two, Pi.single_apply]
    field_simp
    ring
  · congr 1
    funext j
    fin_cases j <;> simp [a2, Feed.mutate]

/-- For a constant `Φ ≡ c`, `Φ(x̂_k) = c`, so `K_{i'→i} = c K'`.
Catalogue: qt-con-elementary-intertwiner-ki-i-for-a-feed-mutation-x-variety-ca. -/
theorem xMutationIntertwiner_const (i : Feed I) (ħ : ℝ) (c : Circle) (k : I) (f : logFeedL2 I) :
    i.xMutationIntertwiner ħ (fun _ => ContinuousMap.const ℝ c) k f =
      (c : ℂ) • i.mutationIntertwinerPrime ħ k f := by
  simp only [xMutationIntertwiner, dilogOperator, LinearIsometryEquiv.trans_apply,
    ContinuousMap.const_comp, fourierMultiplier_const, map_smul,
    LinearIsometryEquiv.apply_symm_apply]

/-- One vertex, `Φ ≡ c`: `K_{i'→i} f (a) = c f(-a)` (`A'_k = A_k⁻¹`).
Catalogue: qt-con-elementary-intertwiner-ki-i-for-a-feed-mutation-x-variety-ca. -/
theorem xMutationIntertwiner_pt (ħ : ℝ) (c : Circle) (f : logFeedL2 Unit) :
    (pt.xMutationIntertwiner ħ (fun _ => ContinuousMap.const ℝ c) () f : (Unit → ℝ) → ℂ)
      =ᵐ[volume] fun a => (c : ℂ) * f (fun _ => -a ()) := by
  have h2 : (pt.mutationIntertwinerPrime ħ () f : (Unit → ℝ) → ℂ) =ᵐ[volume]
      fun a => f (fun _ => -a ()) := by
    refine (coeFn_mutationIntertwinerPrime pt ħ () (.refl _ _)).trans (.of_forall fun a => ?_)
    have hmu : pt.logMutatePrime () a = fun _ => -a () := by
      funext j
      change Function.update a () (pt.alphaMinus () a - a ()) j = _
      cases j
      simp [alphaMinus, pt]
    dsimp only
    rw [hmu]
    simp [gaugeForm, pt, Feed.mutate]
  rw [xMutationIntertwiner_const]
  filter_upwards [Lp.coeFn_smul (c : ℂ) (pt.mutationIntertwinerPrime ħ () f), h2] with a h1 h3
  rw [h1, Pi.smul_apply, h3, smul_eq_mul]

/-- Non-constant `Φ ħ' = e^{is·}`: `K_{i'→i} f (a) = e^{-isα+_k(a)} (K' f)(a - 2πħ_k s e_k)` a.e.
Catalogue: qt-con-elementary-intertwiner-ki-i-for-a-feed-mutation-x-variety-ca. -/
theorem xMutationIntertwiner_expChar (i : Feed I) (ħ : ℝ) (hħ : ħ ≠ 0) (s : ℝ) (k : I)
    (f : logFeedL2 I) :
    (i.xMutationIntertwiner ħ (fun _ => expChar s) k f : (I → ℝ) → ℂ) =ᵐ[volume] fun a =>
      (Circle.exp (-(s * i.alphaPlus k a)) : ℂ) *
        (i.mutationIntertwinerPrime ħ k f : (I → ℝ) → ℂ)
          (a - Pi.single k (2 * Real.pi * (ħ / i.d k) * s)) := by
  have hε : i.ε k k = 0 := by nlinarith [i.skew k k, i.d_pos k]
  have hw : (fun j => max (i.ε k j) 0) k = 0 := by simp only [hε, max_self]
  have h := dilogOperator_expChar i ħ hħ s k (fun j => max (i.ε k j) 0) hw
    (i.mutationIntertwinerPrime ħ k f)
  have hx : i.xMutationIntertwiner ħ (fun _ => expChar s) k f = i.dilogOperator ħ
      (fun _ => expChar s) k (fun j => max (i.ε k j) 0) (i.mutationIntertwinerPrime ħ k f) := rfl
  rw [hx]
  filter_upwards [h] with a ha
  rw [ha, alphaPlus]

/-- Index-dependent `Φ ħ' = e^{is(ħ')·}`: `K_{i'→i} f (a) = e^{-is(ħ_k)α+_k(a)} (K' f)(a - 2πħ_k
s(ħ_k) e_k)` a.e., `ħ_k = ħ/d_k`.
Catalogue: qt-con-elementary-intertwiner-ki-i-for-a-feed-mutation-x-variety-ca. -/
theorem xMutationIntertwiner_expChar_index (i : Feed I) (ħ : ℝ) (hħ : ħ ≠ 0) (s : ℝ → ℝ) (k : I)
    (f : logFeedL2 I) :
    (i.xMutationIntertwiner ħ (fun ħ' => expChar (s ħ')) k f : (I → ℝ) → ℂ) =ᵐ[volume] fun a =>
      (Circle.exp (-(s (ħ / i.d k) * i.alphaPlus k a)) : ℂ) *
        (i.mutationIntertwinerPrime ħ k f : (I → ℝ) → ℂ)
          (a - Pi.single k (2 * Real.pi * (ħ / i.d k) * s (ħ / i.d k))) :=
  xMutationIntertwiner_expChar i ħ hħ (s (ħ / i.d k)) k f

/-- FG's `Φ^ħ(z) = S_{πħ}(-iz)⁻¹` for `ħ > 0` (the change of variable from Kashaev's `S_γ`).
Catalogue: qt-def-quantum-intertwiner-for-a-cluster-mutation. -/
theorem fockGoncharovDilog_apply (ħ : ℝ) (hħ : 0 < ħ) (z : ℝ) :
    (Complex.fockGoncharovDilog ħ z : ℂ) =
      (Complex.faddeevDilog (Real.pi * ħ) (-Complex.I * z))⁻¹ := by
  rw [Complex.fockGoncharovDilog, dif_pos hħ]
  rfl

open Filter Topology Complex in
/-- Asymptotics of FG's quantum dilogarithm: `Φ^ħ(z) → 1` as `z → -∞` (`ħ > 0`).
Catalogue: qt-def-quantum-intertwiner-for-a-cluster-mutation. -/
theorem fockGoncharovDilog_tendsto_atBot (ħ : ℝ) (hħ : 0 < ħ) :
    Tendsto (fun z : ℝ => (Complex.fockGoncharovDilog ħ z : ℂ)) atBot (𝓝 1) := by
  set γ : ℝ := Real.pi * ħ
  have hγ : 0 < γ := mul_pos Real.pi_pos hħ
  set c : ℝ := min 1 (Real.pi / γ) / 2
  have hc : 0 < c := by positivity
  have hc1 : c ≤ 1 / 2 := by simp only [c]; linarith [min_le_left 1 (Real.pi / γ)]
  have hc2 : γ * c ≤ Real.pi / 2 := by
    have : γ * (Real.pi / γ) = Real.pi := mul_div_cancel₀ _ hγ.ne'
    simp only [c]; nlinarith [min_le_right 1 (Real.pi / γ)]
  obtain ⟨K, hK, hb⟩ := faddeevDilog_integrand_bound hγ hc hc1 hc2
  set F : ℝ → ℂ := fun z => ∫ t : ℝ, exp ((-I * z) * (t + c * I)) /
    ((t + c * I) * sinh (Real.pi * (t + c * I)) * sinh (γ * (t + c * I)))
  have hF : Tendsto F atBot (𝓝 0) := by
    refine squeeze_zero_norm (a := fun z => Real.exp (z * c) * (K⁻¹ * Real.pi)) (fun z => ?_) ?_
    · calc ‖F z‖ ≤ ∫ t : ℝ, Real.exp (z * c) * (K⁻¹ * (1 + t ^ 2)⁻¹) :=
            norm_integral_le_of_norm_le ((integrable_inv_one_add_sq.const_mul _).const_mul _)
              (.of_forall fun t => (hb t).2 z)
        _ = Real.exp (z * c) * (K⁻¹ * Real.pi) := by
          rw [integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq]
    · simpa only [zero_mul, Function.comp_def, id] using
        (Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const hc)).mul_const (K⁻¹ * Real.pi)
  have hval : (fun z : ℝ => (Complex.fockGoncharovDilog ħ z : ℂ)) =
      fun z => (exp ((1 / 4) * F z))⁻¹ := funext fun z => by
    rw [Complex.fockGoncharovDilog, dif_pos hħ]
    rfl
  rw [hval]
  have h4 : Tendsto (fun z => (1 / 4 : ℂ) * F z) atBot (𝓝 0) := by
    simpa only [mul_zero] using hF.const_mul (1 / 4 : ℂ)
  have h := ((continuous_exp.tendsto 0).comp h4).inv₀ (exp_ne_zero 0)
  simpa only [Function.comp_def, exp_zero, inv_one] using h

/-- Degenerate case: for `ħ ≤ 0` (outside FG), `Φ^ħ` is the junk value `1`.
Catalogue: qt-def-quantum-intertwiner-for-a-cluster-mutation. -/
theorem fockGoncharovDilog_of_nonpos (ħ : ℝ) (hħ : ħ ≤ 0) : Complex.fockGoncharovDilog ħ = 1 := by
  rw [Complex.fockGoncharovDilog, dif_neg (not_lt.2 hħ)]

/-- The two-step relabelling `σ` then `τ`. -/
def relabelTwice (i : Feed I) (σ τ : Equiv.Perm I) :
    i.ClusterTransformation ((i.relabel σ).relabel τ) :=
  (Quiver.Path.nil.cons (ClusterStep.relabel i σ)).cons (ClusterStep.relabel (i.relabel σ) τ)

/-- The one-step relabelling `σ`. -/
def relabelOnce (i : Feed I) (σ : Equiv.Perm I) : i.ClusterTransformation (i.relabel σ) :=
  Quiver.Path.nil.cons (ClusterStep.relabel i σ)

/-- The relation `σ` then `τ` = `τσ` of `Ĝ` holds on the nose for `K^o`.
Catalogue: qt-con-quantum-intertwiner-for-a-cluster-transformation. -/
theorem intertwiner_relabel_relabel (ħ : ℝ) (Φ : ℝ → C(ℝ, Circle)) (i : Feed I)
    (σ τ : Equiv.Perm I) :
    (relabelTwice i σ τ).intertwiner ħ Φ = (relabelOnce i (τ * σ)).intertwiner ħ Φ := by
  ext f : 1
  simp only [relabelTwice, relabelOnce, ClusterTransformation.intertwiner, ClusterStep.intertwiner,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_refl, id_eq]
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f) =
    Lp.compMeasurePreserving _ _ f
  exact (Lp.compMeasurePreserving_comp_apply f _ _).symm

/-- At a vertex with `ε_k· = 0`, `µ_k(i) = i`, `µ'_{log,k}` is `a_k ↦ -a_k` and the Gaussian of
`K'` is `1`: `K' f (a) = f (a with a_k ↦ -a_k)`. -/
theorem coeFn_mutationIntertwinerPrime_of_isolated (i : Feed I) (ħ : ℝ) (k : I)
    (h : ∀ j, i.ε k j = 0) {g : logFeedL2 I} {φ : (I → ℝ) → ℂ}
    (hg : (g : (I → ℝ) → ℂ) =ᵐ[volume] φ) :
    (i.mutationIntertwinerPrime ħ k g : (I → ℝ) → ℂ) =ᵐ[volume]
      fun a => φ (Function.update a k (-a k)) := by
  have hc : ∀ p, i.ε p k = 0 := fun p => by
    have := i.skew p k
    rw [h p, zero_mul, neg_zero] at this
    exact (mul_eq_zero.1 this).resolve_right (i.d_pos p).ne'
  have hm : i.mutate k = i := by
    refine Feed.ext (Matrix.ext fun p j => ?_) rfl
    by_cases hp : p = k
    · subst hp; simp [Feed.mutate, h]
    · by_cases hj : j = k
      · subst hj; simp [Feed.mutate, hc]
      · simp [Feed.mutate, hp, hj, h, hc]
  have hq : ∀ (a : I → ℝ) (x : ℝ), gaugeForm i (Function.update a k x) = gaugeForm i a :=
    fun a x => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by
      by_cases hp : p = k
      · subst hp; simp [h]
      · by_cases hj : j = k
        · subst hj; simp [hc]
        · simp [hp, hj]
  have hmu : ∀ a, i.logMutatePrime k a = Function.update a k (-a k) := fun a => by
    change Function.update a k (i.alphaMinus k a - a k) = _
    simp [alphaMinus, h]
  refine (coeFn_mutationIntertwinerPrime i ħ k hg).trans (.of_forall fun a => ?_)
  dsimp only
  rw [hmu, hm, hq, sub_self, zero_div, zero_div, Circle.exp_zero, Circle.coe_one, one_mul]

/-- The relation `µ_k µ_k = id` of `Ĝ` holds on the nose for `K^o` at a vertex with `ε_k· = 0`.
Catalogue: qt-con-quantum-intertwiner-for-a-cluster-transformation. -/
theorem intertwiner_mutate_mutate_of_isolated (ħ : ℝ) (Φ : ℝ → C(ℝ, Circle)) (i : Feed I)
    (k : I) (h : ∀ j, i.ε k j = 0) :
    ClusterTransformation.intertwiner ħ Φ
      ((Quiver.Path.nil.cons (ClusterStep.mutate i k)).cons (ClusterStep.mutate (i.mutate k) k) :
        i.ClusterTransformation ((i.mutate k).mutate k)) = LinearIsometryEquiv.refl ℂ _ := by
  have h' : ∀ j, (i.mutate k).ε k j = 0 := fun j => by simp [Feed.mutate, h j]
  ext f : 1
  simp only [ClusterTransformation.intertwiner, ClusterStep.intertwiner,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_refl, id_eq,
    mutationIntertwiner_eq_prime_of_isolated _ _ _ _ h,
    mutationIntertwiner_eq_prime_of_isolated _ _ _ _ h']
  refine Lp.ext ?_
  filter_upwards [coeFn_mutationIntertwinerPrime_of_isolated _ ħ k h
    (coeFn_mutationIntertwinerPrime_of_isolated _ ħ k h' (.refl _ (f : (I → ℝ) → ℂ)))] with a e
  rw [e]
  simp

end ClusterAlgebra.IntertwinerSanity

namespace ClusterAlgebra.IntertwinerSanity

open Feed

/-- On the one-vertex feed `pt` (`A'_k = A_k⁻¹`, `K♯ = 1` as `ε = 0`), FG's `K_{i',i}` is
the reflection `f ↦ f(-a)` for every `ħ`; this rules out the identity (`refl`). The
dilogarithm cancels here, so the Faddeev factor itself is not pinned by this value.
Catalogue: qt-con-intertwiner-ki-i-for-the-quantum-double. -/
theorem faddeevMutationIntertwiner_pt (ħ : ℝ) (f : logFeedL2 Unit) :
    (pt.faddeevMutationIntertwiner ħ () f : (Unit → ℝ) → ℂ) =ᵐ[volume]
      fun a => f (fun _ => -a ()) := by
  have h0 : ∀ j, pt.ε () j = 0 := fun _ => rfl
  have hu : ∀ a : Unit → ℝ, Function.update a () (-a ()) = fun _ => -a () :=
    fun a => funext fun u => by cases u; simp
  rw [faddeevMutationIntertwiner, mutationIntertwiner_eq_prime_of_isolated pt ħ _ () h0]
  filter_upwards [coeFn_mutationIntertwinerPrime_of_isolated pt ħ () h0
    (.refl _ (f : (Unit → ℝ) → ℂ))] with a e
  rw [e, hu]

/-- Test (FG §1.3, (11)-(12)): on the one-vertex feed `pt` at `ħ = 1`, FG's X-intertwiner
satisfies `K e^{is x̂'} = e^{-is x̂} K`, where `e^{is x̂}` is translation by `-2πs` (no phase, as
`ε = 0`). The identity (`refl`) fallback would make translation by `2π s` equal translation by
`-2π s` on `L²(ℝ)`, which fails for `s ≠ 0`, so the fallback falsifies this statement.
Catalogue: qt-con-elementary-intertwiner-ki-i-for-a-feed-mutation-x-variety-ca. -/
theorem faddeevXMutationIntertwiner_pt_weyl (s : ℝ) (f : logFeedL2 Unit) :
    pt.faddeevXMutationIntertwiner 1 () ((pt.mutate ()).dilogOperator 1 (fun _ => expChar s) ()
        (fun j => max ((pt.mutate ()).ε () j) 0) f) =
      pt.dilogOperator 1 (fun _ => expChar (-s)) () (fun j => max (pt.ε () j) 0)
        (pt.faddeevXMutationIntertwiner 1 () f) :=
  xMutationIntertwiner_weyl pt 1 one_ne_zero Complex.fockGoncharovDilog s () f

/-- The one-step cluster transformation `µ : pt → µ(pt)` of the one-vertex feed. -/
def ptMutateOnce : pt.ClusterTransformation (pt.mutate ()) :=
  Quiver.Path.nil.cons (ClusterStep.mutate pt ())

/-- FG's `K^o_c` of the one-step transformation `c = µ` of `pt` is the reflection
`f ↦ f(-a)`; this rules out the identity (`refl`, the value on the empty path) fallback.
Catalogue: qt-con-quantum-intertwiner-for-a-cluster-transformation. -/
theorem faddeevIntertwiner_ptMutateOnce (ħ : ℝ) (f : logFeedL2 Unit) :
    (ClusterTransformation.faddeevIntertwiner ħ ptMutateOnce f : (Unit → ℝ) → ℂ) =ᵐ[volume]
      fun a => f (fun _ => -a ()) := by
  have h : ClusterTransformation.faddeevIntertwiner ħ ptMutateOnce f =
      pt.faddeevMutationIntertwiner ħ () f := by
    simp only [ClusterTransformation.faddeevIntertwiner, ptMutateOnce,
      ClusterTransformation.intertwiner, ClusterStep.intertwiner, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.coe_refl, id_eq, faddeevMutationIntertwiner]
  rw [h]
  exact faddeevMutationIntertwiner_pt ħ f

end ClusterAlgebra.IntertwinerSanity
