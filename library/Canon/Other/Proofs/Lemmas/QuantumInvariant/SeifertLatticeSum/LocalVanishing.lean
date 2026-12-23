import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertLatticeSum.BlockCharacter
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertLatticeSum.LocalSum
import Canon.Other.Proofs.Lemmas.RepresentationTheory.UnitaryGroup.Existence
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Group.Compact

/-!
# Negligibility of unrealisable local sums

When no unitary conjugates of the points `exp (2πi ξᵢ)` and `h` commutators multiply to one, the
local lattice sum decreases faster than every power of `r`: it is a combination of scaled values
of a kernel on the unitary groups of the blocks, averaged over products of conjugates and
commutators, and these products keep away from one.

## Main results

* `Canon.isBigO_localSum_of_not_realisable`
-/

noncomputable section

open Filter Asymptotics Matrix MeasureTheory
open scoped ContDiff Topology

namespace Canon

variable {n s h : ℕ} {b : Fin n → Fin n}

theorem word_ne_one_of_not_realisable {x : Fin s → Fin n → Circle}
    (hnot : ∀ (g : Fin s → unitaryGroup (Fin n) ℂ) (a c : Fin h → unitaryGroup (Fin n) ℂ),
      (List.ofFn fun i => g i * UnitaryGroup.torus (x i) * (g i)⁻¹).prod *
        (List.ofFn fun i => a i * c i * (a i)⁻¹ * (c i)⁻¹).prod ≠ 1)
    (σ : Fin s → Equiv.Perm (Fin n))
    (g : Fin s → ∀ j, unitaryGroup (Fin (blockSize b j)) ℂ)
    (a c : Fin h → ∀ j, unitaryGroup (Fin (blockSize b j)) ℂ) :
    (List.ofFn fun i => g i * (fun j => UnitaryGroup.torus ((x i ∘ σ i) ∘ blockEnum b j)) *
      (g i)⁻¹).prod * (List.ofFn fun i => a i * c i * (a i)⁻¹ * (c i)⁻¹).prod ≠ 1 := by
  intro he
  choose u hu using fun i => exists_conj_torus_comp_perm (x i) (σ i)
  refine hnot (fun i => blockEmbedding b (g i) * u i) (fun i => blockEmbedding b (a i))
    (fun i => blockEmbedding b (c i)) ?_
  have := congrArg (blockEmbedding b) he
  simp only [map_mul, map_list_prod, List.map_ofFn, map_one, Function.comp_def, map_inv] at this
  refine Eq.trans ?_ this
  congr 3
  funext i
  rw [show blockEmbedding b (fun j => UnitaryGroup.torus fun k => x i (σ i (blockEnum b j k))) =
    UnitaryGroup.torus (x i ∘ σ i) from blockEmbedding_torus b (x i ∘ σ i), hu i,
        _root_.mul_inv_rev]
  group

theorem continuous_ofFn_prod {M P : Type*} [Monoid M] [TopologicalSpace M] [ContinuousMul M]
    [TopologicalSpace P] {k : ℕ} {F : Fin k → P → M} (hF : ∀ i, Continuous (F i)) :
    Continuous fun p => (List.ofFn fun i => F i p).prod := by
  simp only [List.ofFn_eq_map]
  exact continuous_list_prod _ fun i _ => hF i

theorem contDiff_blockDifference (b : Fin n → Fin n) : ContDiff ℝ ∞ (blockDifference b) :=
  contDiff_prod fun p _ => Complex.ofRealCLM.contDiff.comp
    ((contDiff_apply ℝ ℝ p.1).sub (contDiff_apply ℝ ℝ p.2))

section BlockSum

variable {χ : ∀ j, (Fin (blockSize b j) → ℤ) → unitaryGroup (Fin (blockSize b j)) ℂ → ℂ}
  {F : (Fin n → ℝ) → ℂ} {y : Fin s → ∀ j, unitaryGroup (Fin (blockSize b j)) ℂ}

theorem continuous_blockDefect : Continuous (blockDefect b) :=
  continuous_finsetSum _ fun j _ => by
    have : Continuous fun g : ∀ j, unitaryGroup (Fin (blockSize b j)) ℂ =>
        (g j : Matrix (Fin (blockSize b j)) (Fin (blockSize b j)) ℂ).trace :=
      (continuous_subtype_val.comp (continuous_apply j)).matrix_trace
    exact (continuous_const.sub this).mul (continuous_const.sub this.star)

theorem continuous_conjWord {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Continuous fun q : (Fin s → G) × (Fin s → G) × (Fin h → G) × (Fin h → G) =>
      (List.ofFn fun i => q.2.1 i * q.1 i * (q.2.1 i)⁻¹).prod *
        (List.ofFn fun i => q.2.2.1 i * q.2.2.2 i * (q.2.2.1 i)⁻¹ * (q.2.2.2 i)⁻¹).prod :=
  (continuous_ofFn_prod fun i => by fun_prop).mul (continuous_ofFn_prod fun i => by fun_prop)

/-- Near points where no word is one the kernel at every word decreases faster than every power
of `r`, uniformly. -/
theorem exists_norm_kernel_le_near (hχ : ∀ j, UnitaryGroup.IsCharacterFamily (χ j))
    (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F)
    (hy : ∀ (g : Fin s → ∀ j, unitaryGroup (Fin (blockSize b j)) ℂ)
      (a c : Fin h → ∀ j, unitaryGroup (Fin (blockSize b j)) ℂ),
      (List.ofFn fun i => g i * y i * (g i)⁻¹).prod *
        (List.ofFn fun i => a i * c i * (a i)⁻¹ * (c i)⁻¹).prod ≠ 1) (K : ℕ) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 y, ∀ (r : ℕ), 0 < r →
      ∀ (g : Fin s → ∀ j, unitaryGroup (Fin (blockSize b j)) ℂ)
        (a c : Fin h → ∀ j, unitaryGroup (Fin (blockSize b j)) ℂ),
      ‖∑' l : Fin n → ℤ, F ((r : ℝ)⁻¹ • fun i => (l i : ℝ)) * blockCharacter b χ l
        ((List.ofFn fun i => g i * z i * (g i)⁻¹).prod *
          (List.ofFn fun i => a i * c i * (a i)⁻¹ * (c i)⁻¹).prod)‖ * (r : ℝ) ^ K ≤ C := by
  obtain ⟨C₀, D, hgrow⟩ := norm_blockCharacter_le b hχ
  obtain ⟨C₁, hkernel⟩ := exists_norm_pow_mul_kernel_le (χ := blockCharacter b χ)
    (h := blockDefect b) (P := blockPairs b) hF hFc hgrow
    (blockDefect_mul_blockCharacter b hχ) (Fintype.card (Fin n) + D + K)
  let W : (Fin s → ∀ j, unitaryGroup (Fin (blockSize b j)) ℂ) →
      (Fin s → ∀ j, unitaryGroup (Fin (blockSize b j)) ℂ) ×
        (Fin h → ∀ j, unitaryGroup (Fin (blockSize b j)) ℂ) ×
          (Fin h → ∀ j, unitaryGroup (Fin (blockSize b j)) ℂ) → ℝ :=
    fun z p => ‖blockDefect b ((List.ofFn fun i => p.1 i * z i * (p.1 i)⁻¹).prod *
      (List.ofFn fun i => p.2.1 i * p.2.2 i * (p.2.1 i)⁻¹ * (p.2.2 i)⁻¹).prod)‖
  have hW : Continuous (Function.uncurry W) :=
    (continuous_blockDefect.comp continuous_conjWord).norm
  obtain ⟨p₀, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (hW.comp (Continuous.prodMk_right y)).continuousOn
  have hε : 0 < W y p₀ := norm_pos_iff.2 fun h0 =>
    hy p₀.1 p₀.2.1 p₀.2.2 (eq_one_of_blockDefect_eq_zero b h0)
  have hnear : ∀ᶠ z in 𝓝 y, ∀ p ∈ Set.univ, W y p₀ / 2 < W z p := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun p _ => ?_
    exact continuousAt_const.eventually_lt hW.continuousAt
      ((half_lt_self hε).trans_le (hmin (Set.mem_univ p)))
  refine ⟨|C₁| / (W y p₀ / 2) ^ (Fintype.card (Fin n) + D + K),
    hnear.mono fun z hz r hr g a c => ?_⟩
  set m := Fintype.card (Fin n) + D + K
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  set v := (List.ofFn fun i => g i * z i * (g i)⁻¹).prod *
    (List.ofFn fun i => a i * c i * (a i)⁻¹ * (c i)⁻¹).prod
  have hw := hkernel r hr v
  rw [norm_mul, norm_pow] at hw
  have hpow : (W y p₀ / 2) ^ m ≤ ‖blockDefect b v‖ ^ m :=
    pow_le_pow_left₀ (half_pos hε).le (hz (g, a, c) (Set.mem_univ _)).le m
  have hexp : (r : ℝ) ^ (Fintype.card (Fin n) + D) * (r : ℝ) ^ K ≤ (r : ℝ) ^ (2 * m) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by exact_mod_cast hr) (by omega)
  set A := ‖∑' l : Fin n → ℤ, F ((r : ℝ)⁻¹ • fun i => (l i : ℝ)) * blockCharacter b χ l v‖
  have hA : 0 ≤ A := norm_nonneg _
  rw [le_div_iff₀ (pow_pos (half_pos hε) m)]
  refine le_of_mul_le_mul_right ?_ (pow_pos hr' (Fintype.card (Fin n) + D))
  calc A * (r : ℝ) ^ K * (W y p₀ / 2) ^ m * (r : ℝ) ^ (Fintype.card (Fin n) + D)
      = A * (W y p₀ / 2) ^ m * ((r : ℝ) ^ (Fintype.card (Fin n) + D) * (r : ℝ) ^ K) := by ring
    _ ≤ A * ‖blockDefect b v‖ ^ m * (r : ℝ) ^ (2 * m) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow hA) hexp (mul_nonneg (pow_nonneg hr'.le _)
        (pow_nonneg hr'.le _)) (mul_nonneg hA (pow_nonneg (norm_nonneg _) _))
    _ ≤ |C₁| * (r : ℝ) ^ (Fintype.card (Fin n) + D) := by
      rw [mul_comm A]
      exact hw.trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity))

/-- The kernel averaged over the products of conjugates of nearby points and commutators
decreases faster than every power of `r`, uniformly. -/
theorem exists_norm_blockSum_le (hχ : ∀ j, UnitaryGroup.IsCharacterFamily (χ j))
    (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F)
    (hy : ∀ (g : Fin s → ∀ j, unitaryGroup (Fin (blockSize b j)) ℂ)
      (a c : Fin h → ∀ j, unitaryGroup (Fin (blockSize b j)) ℂ),
      (List.ofFn fun i => g i * y i * (g i)⁻¹).prod *
        (List.ofFn fun i => a i * c i * (a i)⁻¹ * (c i)⁻¹).prod ≠ 1) (K : ℕ) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 y, ∀ r : ℕ, 0 < r →
      ‖∑' l : Fin n → ℤ, F ((r : ℝ)⁻¹ • fun i => (l i : ℝ)) *
        (∏ i, blockCharacter b χ l (z i)) / blockDimension b l ^ (s + 2 * h) *
          blockDimension b l‖ * (r : ℝ) ^ K ≤ C := by
  let : ∀ j, MeasurableSpace (unitaryGroup (Fin (blockSize b j)) ℂ) := fun j => borel _
  have : ∀ j, BorelSpace (unitaryGroup (Fin (blockSize b j)) ℂ) := fun j => ⟨rfl⟩
  let μ : ∀ j, Measure (unitaryGroup (Fin (blockSize b j)) ℂ) := fun j => Measure.haarMeasure ⊤
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j => ⟨by
    rw [← TopologicalSpace.PositiveCompacts.coe_top]
    exact Measure.haarMeasure_self⟩
  have havg : ∀ l, IsAveragingCharacter (Measure.pi μ) (blockCharacter b χ l)
      (blockDimension b l) :=
    fun l => IsAveragingCharacter.pi fun j => (hχ j).averaging (μ j) _
  obtain ⟨C, hC⟩ := exists_norm_kernel_le_near hχ hF hFc hy K
  refine ⟨C, hC.mono fun z hz r hr => ?_⟩
  set c : (Fin n → ℤ) → ℂ := fun l => F ((r : ℝ)⁻¹ • fun i => (l i : ℝ))
  have hfin : (Function.support c).Finite := finite_support_scaled hFc hr
  have hS : ∀ l ∉ hfin.toFinset, c l = 0 := fun l hl => by simpa using hl
  have hrK : (0 : ℝ) < (r : ℝ) ^ K := pow_pos (by exact_mod_cast hr) K
  rw [← le_div_iff₀ hrK, tsum_eq_sum (s := hfin.toFinset) fun l hl => by
    rw [show F ((r : ℝ)⁻¹ • fun i => (l i : ℝ)) = 0 from hS l hl, zero_mul, zero_div, zero_mul]]
  have hb := norm_sum_mul_prod_le (F := hfin.toFinset) (fun l _ => havg l)
    (C := C / (r : ℝ) ^ K) s h z c 1 fun g a a' => ?_
  · simpa only [(havg _).map_one] using hb
  rw [mul_one, le_div_iff₀ hrK]
  have := hz r hr g a a'
  rwa [tsum_eq_sum (s := hfin.toFinset) fun l hl => by
    rw [show F ((r : ℝ)⁻¹ • fun i => (l i : ℝ)) = 0 from hS l hl, zero_mul]] at this

end BlockSum

/-- The local sum of points without realisation decreases faster than every power of `r`. -/
theorem isBigO_localSum_of_not_realisable
    {f : (Fin n → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f) (hsupp : tsupport f ⊆ blockNeighbourhood b)
    (hcpt : HasCompactSupport f) {m : ℕ} (hm : 0 < m) (hms : m + 2 = s + 2 * h)
    (ξ δ : Fin s → Fin n → ℝ)
    (hnot : ∀ (g : Fin s → unitaryGroup (Fin n) ℂ) (a c : Fin h → unitaryGroup (Fin n) ℂ),
      (List.ofFn fun i => g i * UnitaryGroup.torus (expTorus (ξ i)) * (g i)⁻¹).prod *
        (List.ofFn fun i => a i * c i * (a i)⁻¹ * (c i)⁻¹).prod ≠ 1) (K : ℕ) :
    (fun r : ℕ => (r : ℂ) ^ K * localSum m f ξ δ r) =O[atTop] fun _ => (1 : ℝ) := by
  classical
  choose χ hχ using fun j : Fin n => UnitaryGroup.exists_isCharacterFamily (blockSize b j)
  obtain ⟨Cb, hCb, hdiff⟩ := blockDifference_eq_prod b
  set N := ((orderedPairs n).filter fun p => b p.1 = b p.2).card
  let F : (Fin n → ℝ) → ℂ := fun t => f t * sineFactor b t ^ m * blockDifference b t
  have hF : ContDiff ℝ ∞ F :=
    (contDiff_mul_sineFactor hf hsupp m).mul (contDiff_blockDifference b)
  have hFc : HasCompactSupport F := hcpt.mul_right.mul_right
  let x : ℕ → Fin s → Fin n → Circle := fun r i => expTorus (ξ i + (r : ℝ)⁻¹ • δ i)
  let pts : (Fin s → Equiv.Perm (Fin n)) → (Fin s → Fin n → Circle) →
      Fin s → ∀ j, unitaryGroup (Fin (blockSize b j)) ℂ :=
    fun σ y i j => UnitaryGroup.torus ((y i ∘ σ i) ∘ blockEnum b j)
  have hpts : ∀ σ, Continuous (pts σ) := fun σ => continuous_pi fun i => continuous_pi fun j =>
    UnitaryGroup.continuous_torus.comp (continuous_pi fun k =>
      show Continuous fun y : Fin s → Fin n → Circle => y i (σ i (blockEnum b j k)) from
        continuous_apply_apply i _)
  have hx : Tendsto x atTop (𝓝 fun i => expTorus (ξ i)) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    refine (Circle.exp.continuous.tendsto _).comp ?_
    simpa using ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const
      (δ i j)).const_add (ξ i j) |>.const_mul (2 * Real.pi)
  choose C hC using fun σ : Fin s → Equiv.Perm (Fin n) =>
    exists_norm_blockSum_le hχ hF hFc
      (y := pts σ fun i => expTorus (ξ i)) (h := h)
      (word_ne_one_of_not_realisable hnot σ) (N * m + N + K)
  have hev : ∀ᶠ r in atTop, ∀ σ, ∀ r' : ℕ, 0 < r' →
      ‖∑' l : Fin n → ℤ, F ((r' : ℝ)⁻¹ • fun i => (l i : ℝ)) *
        (∏ i, blockCharacter b χ l (pts σ (x r) i)) / blockDimension b l ^ (s + 2 * h) *
          blockDimension b l‖ * (r' : ℝ) ^ (N * m + N + K) ≤ C σ :=
    eventually_all.2 fun σ => ((hpts σ).tendsto _).comp hx (hC σ)
  let w : ℂ := (Finset.univ.filter fun π : Equiv.Perm (Fin n) => ∀ q, b (π q) = b q).card
  have hw : w ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨1, by simp⟩)
  let A : (Fin s → Fin n → Circle) → (Fin s → Equiv.Perm (Fin n)) → ℂ := fun y σ =>
    ∏ i, ((σ i).sign : ℂ) * ∏ j, alternant (staircaseWeight (blockSize b j))
      ((y i ∘ σ i) ∘ blockEnum b j)
  obtain ⟨MA, hMA⟩ : ∃ MA, ∀ y σ, ‖A y σ‖ ≤ MA := by
    have hA : ∀ σ, Continuous fun y => A y σ := fun σ => continuous_finsetProd _ fun i _ =>
      continuous_const.mul (continuous_finsetProd _ fun j _ => by
        simp only [alternant_eq_sum]
        refine continuous_finsetSum _ fun π _ => continuous_const.mul
          (continuous_finsetProd _ fun k _ => Continuous.zpow₀ ?_ _ fun _ =>
            Or.inl (Circle.coe_ne_zero _))
        exact continuous_subtype_val.comp (show Continuous fun y : Fin s → Fin n → Circle =>
          y i (σ i (blockEnum b j k)) from continuous_apply_apply i _))
    choose M hM using fun σ => isCompact_univ.exists_bound_of_continuousOn (hA σ).continuousOn
    exact ⟨∑ σ, |M σ|, fun y σ => ((hM σ y (Set.mem_univ y)).trans (le_abs_self _)).trans
      (Finset.single_le_sum (fun σ _ => abs_nonneg (M σ)) (Finset.mem_univ σ))⟩
  refine .of_bound (‖(w ^ s)⁻¹ * (Cb ^ m)⁻¹ * Cb⁻¹‖ * ∑ σ, MA * C σ) ?_
  filter_upwards [hev, eventually_gt_atTop 0] with r hr hr0
  have hmain : localSum m f ξ δ r = ((w ^ s)⁻¹ * (Cb ^ m)⁻¹ * Cb⁻¹) * ((r : ℂ) ^ (N * m + N) *
      ∑ σ, A (x r) σ * ∑' l : Fin n → ℤ, F ((r : ℝ)⁻¹ • fun i => (l i : ℝ)) *
        (∏ i, blockCharacter b χ l (pts σ (x r) i)) / blockDimension b l ^ (s + 2 * h) *
          blockDimension b l) := by
    have hfin : ∀ σ, Summable fun l : Fin n → ℤ => A (x r) σ * (F ((r : ℝ)⁻¹ • fun i => (l i : ℝ)) *
        (∏ i, blockCharacter b χ l (pts σ (x r) i)) / blockDimension b l ^ (s + 2 * h) *
          blockDimension b l) := fun σ =>
      summable_of_hasFiniteSupport ((finite_support_scaled hFc hr0).subset fun l hl => by
        simp only [Function.mem_support] at hl ⊢
        exact fun h0 => hl (by rw [h0]; ring))
    simp only [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun σ _ => hfin σ, ← tsum_mul_left, ← tsum_mul_left, localSum]
    refine tsum_congr fun l => ?_
    have halt : ∏ i, alternant l (x r i) = (w ^ s)⁻¹ * ∑ σ, A (x r) σ *
        ∏ i, blockCharacter b χ l (pts σ (x r) i) := by
      have e : ∀ i, alternant l (x r i) = w⁻¹ * ∑ π : Equiv.Perm (Fin n), (π.sign : ℂ) *
          blockAlternant b l (x r i ∘ π) := fun i => by
        rw [sum_sign_mul_blockAlternant, inv_mul_cancel_left₀ hw]
      simp only [e, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        inv_pow, Fintype.prod_sum, ← blockCharacter_torus b hχ]
      refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
      simp only [A, pts, Finset.prod_mul_distrib]
      ring
    rw [show (∏ i, alternant l (expTorus (ξ i + (r : ℝ)⁻¹ • δ i))) = _ from halt,
      inv_weylSine_pow b, blockDifference_smul, hdiff l, ← blockDimension]
    have hF' : F ((r : ℝ)⁻¹ • fun i => (l i : ℝ)) = f ((r : ℝ)⁻¹ • fun i => (l i : ℝ)) *
        sineFactor b ((r : ℝ)⁻¹ • fun i => (l i : ℝ)) ^ m *
          ((((r : ℝ)⁻¹ : ℝ) : ℂ) ^ N * (Cb * blockDimension b l)) := by
      simp only [F, blockDifference_smul, hdiff l]
      rfl
    simp only [hF']
    rcases eq_or_ne (blockDimension b l) 0 with hd | hd
    · simp [hd, hm.ne']
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [show s + 2 * h = m + 2 by omega]
    push_cast
    have hr1 : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    simp only [inv_pow, mul_pow, ← pow_mul, N]
    field_simp
    ring
  rw [hmain, norm_mul, norm_pow, Complex.norm_natCast, norm_mul (((w ^ s)⁻¹ * (Cb ^ m)⁻¹) * Cb⁻¹),
    norm_mul ((r : ℂ) ^ (N * m + N)), norm_pow, Complex.norm_natCast, norm_one, mul_one]
  calc (r : ℝ) ^ K * (‖(w ^ s)⁻¹ * (Cb ^ m)⁻¹ * Cb⁻¹‖ * ((r : ℝ) ^ (N * m + N) * _))
      ≤ (r : ℝ) ^ K * (‖(w ^ s)⁻¹ * (Cb ^ m)⁻¹ * Cb⁻¹‖ * ((r : ℝ) ^ (N * m + N) *
          ∑ σ, MA * ‖∑' l : Fin n → ℤ, F ((r : ℝ)⁻¹ • fun i => (l i : ℝ)) *
            (∏ i, blockCharacter b χ l (pts σ (x r) i)) / blockDimension b l ^ (s + 2 * h) *
              blockDimension b l‖)) := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hMA _ σ) (norm_nonneg _))
    _ ≤ _ := by
        rw [mul_left_comm, ← mul_assoc ((r : ℝ) ^ K), ← pow_add, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum]
        refine Finset.sum_le_sum fun σ _ => ?_
        have hMA0 : 0 ≤ MA := (norm_nonneg _).trans (hMA (x r) σ)
        rw [show K + (N * m + N) = N * m + N + K by ring]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [mul_comm ((r : ℝ) ^ (N * m + N + K)), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hr σ r hr0) hMA0

end Canon

end
