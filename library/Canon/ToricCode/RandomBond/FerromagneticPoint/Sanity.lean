import Canon.ToricCode.RandomBond.FerromagneticPoint
import Canon.ToricCode.RandomBond.Magnetisation.Sanity

/-!
# Tests for the ferromagnetic critical point

On the Nishimori line the random-bond Ising model is ferromagnetically ordered for
`0 < p ≤ 1 / 256`, and not for `1 / 4 ≤ p ≤ 3 / 4`.  Order at `p` is the same as order at `1 - p`,
and it is lost for good as `p` grows to `1 / 2`; so the critical point, which lies between `1 / 256`
and `1 / 4`, is the one value that parts the two phases.  The disordered phase is the one in which,
on large tori, almost all pairs of spins are nearly uncorrelated.  Without coupling there is no
order. -/

namespace ComparisonTheorems.RandomBond.FerromagneticPointSanity

open Filter Topology ToricCode MagnetisationSanity

variable {p q : ℝ}

/-! ### The ordered and the disordered phase -/

/-- Example: for `0 < p ≤ 1 / 256` the model on the Nishimori line is ferromagnetically ordered. -/
theorem isFerromagneticallyOrdered_of_le (h₀ : 0 < p) (h₁ : p ≤ 1 / 256) :
    IsFerromagneticallyOrdered (nishimoriCoupling p) p := fun h =>
  (liminf_pos_of_le h₀ h₁).ne' h.liminf_eq

/-- Non-example: for `1 / 4 ≤ p ≤ 3 / 4` the model on the Nishimori line is not ferromagnetically
ordered. -/
theorem not_isFerromagneticallyOrdered_of_mem (hp : p ∈ Set.Icc (1 / 4) (3 / 4)) :
    ¬IsFerromagneticallyOrdered (nishimoriCoupling p) p :=
  not_not_intro (meanSquaredMagnetisation_le_of_mem hp).2

/-- Property: the model is ordered at `1 - p` exactly when it is ordered at `p`. -/
theorem isFerromagneticallyOrdered_one_sub :
    IsFerromagneticallyOrdered (nishimoriCoupling (1 - p)) (1 - p) ↔
      IsFerromagneticallyOrdered (nishimoriCoupling p) p := by
  simp only [IsFerromagneticallyOrdered, MagnetisationSanity.meanSquaredMagnetisation_one_sub]

/-- Property: less noise keeps the order. -/
theorem isFerromagneticallyOrdered_of_lt (h₀ : 0 < q) (hqp : q ≤ p) (h₁ : p ≤ 1 / 2)
    (h : IsFerromagneticallyOrdered (nishimoriCoupling p) p) :
    IsFerromagneticallyOrdered (nishimoriCoupling q) q := fun hq =>
  h <| squeeze_zero
    (fun n => le_trans (by positivity)
      (meanSquaredMagnetisation_mem_Icc (L := n + 2) (h₀.trans_le hqp) (by linarith)).1)
    (fun n => meanSquaredMagnetisation_antitoneOn ⟨h₀, hqp.trans h₁⟩ ⟨h₀.trans_le hqp, h₁⟩ hqp) hq

/-- Property: order means that the mean squared magnetisation is above some positive constant on
arbitrarily large tori. -/
theorem isFerromagneticallyOrdered_iff (h₀ : 0 < p) (h₁ : p < 1) :
    IsFerromagneticallyOrdered (nishimoriCoupling p) p ↔ ∃ a > 0, ∃ᶠ n : ℕ in atTop,
      a ≤ meanSquaredMagnetisation (n + 2) (nishimoriCoupling p) p := by
  have hm : ∀ n : ℕ, 0 ≤ meanSquaredMagnetisation (n + 2) (nishimoriCoupling p) p := fun n =>
    le_trans (by positivity) (meanSquaredMagnetisation_mem_Icc (L := n + 2) h₀ h₁).1
  simp only [IsFerromagneticallyOrdered, Metric.tendsto_nhds, Real.dist_0_eq_abs,
    abs_of_nonneg (hm _), not_forall, exists_prop, Filter.Frequently, not_le]

/-- The share of the pairs of spins whose averaged correlation is at least `ε`. -/
noncomputable def correlatedShare (L : ℕ) [NeZero L] (p ε : ℝ) : ℝ :=
  ((Finset.univ.filter fun s : (ZMod L × ZMod L) × ZMod L × ZMod L =>
    ε ≤ MagnetisationSanity.correlation p s.1 s.2).card : ℝ) / ((L : ℝ) ^ 2) ^ 2

/-- The magnetisation and the share of correlated pairs bound each other. -/
theorem correlatedShare_le (L : ℕ) [NeZero L] (h₀ : 0 < p) (h₁ : p < 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ε * correlatedShare L p ε ≤ meanSquaredMagnetisation L (nishimoriCoupling p) p ∧
      meanSquaredMagnetisation L (nishimoriCoupling p) p ≤ ε + correlatedShare L p ε := by
  have hL : (0 : ℝ) < ((L : ℝ) ^ 2) ^ 2 := by
    have := NeZero.pos L
    positivity
  have hC := fun s : (ZMod L × ZMod L) × ZMod L × ZMod L => (correlation_mem_Icc h₀ h₁ s.1 s.2).1
  have hcard : ((Finset.univ : Finset ((ZMod L × ZMod L) × ZMod L × ZMod L)).card : ℝ) =
      ((L : ℝ) ^ 2) ^ 2 := by
    simp [Finset.card_univ]
    ring
  rw [meanSquaredMagnetisation_eq_sum, ← Fintype.sum_prod_type', correlatedShare, mul_div_assoc',
    Finset.card_filter]
  constructor
  · refine div_le_div_of_nonneg_right ?_ hL.le
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    split_ifs with h
    · simpa using h
    · simpa using (hC s).1
  · rw [← sub_le_iff_le_add, div_sub_div_same, div_le_iff₀ hL, ← hcard, sub_le_iff_le_add]
    push_cast
    rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    split_ifs with h
    · linarith [(hC s).2]
    · linarith [not_le.1 h]

/-- Link: the disordered phase is the one in which almost all pairs of spins of a large torus are
nearly uncorrelated. -/
theorem not_isFerromagneticallyOrdered_iff (h₀ : 0 < p) (h₁ : p < 1) :
    ¬IsFerromagneticallyOrdered (nishimoriCoupling p) p ↔
      ∀ ε > 0, Tendsto (fun n : ℕ => correlatedShare (n + 2) p ε) atTop (𝓝 0) := by
  have hpos : ∀ (n : ℕ) (ε : ℝ), 0 ≤ correlatedShare (n + 2) p ε := fun n ε => by
    unfold correlatedShare
    positivity
  rw [IsFerromagneticallyOrdered, not_not]
  refine ⟨fun h ε hε => squeeze_zero (hpos · ε) (fun n => (le_div_iff₀' hε).2
    (correlatedShare_le (n + 2) h₀ h₁ hε.le).1) (by simpa using h.div_const ε), fun h => ?_⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  refine ((h (ε / 2) (half_pos hε)).eventually_lt_const (half_pos hε)).mono fun n hn => ?_
  rw [Real.dist_0_eq_abs, abs_of_nonneg (le_trans (by positivity)
    (meanSquaredMagnetisation_mem_Icc (L := n + 2) h₀ h₁).1)]
  linarith [(correlatedShare_le (n + 2) h₀ h₁ (half_pos hε).le).2]

/-- Property: without coupling the spins are independent, and there is no order. -/
theorem not_isFerromagneticallyOrdered_zero (p : ℝ) : ¬IsFerromagneticallyOrdered 0 p := by
  have hm : ∀ (L : ℕ) [NeZero L], meanSquaredMagnetisation L 0 p = 1 / (L : ℝ) ^ 2 := fun L _ => by
    have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    have h : ∀ (i j : ZMod L × ZMod L) (τ : ZMod L × ZMod L × Fin 2 → ℤˣ),
        thermalMean L 0 τ (fun σ => ((σ i * σ j : ℤˣ) : ℤ)) = if i = j then 1 else 0 :=
      fun i j τ => by
        split_ifs with hij
        · subst hij
          rw [← (thermalMean_isMean 0 τ).2.2.1]
          exact congrArg _ (funext fun σ => by rw [Int.units_mul_self]; simp)
        · rw [thermalMean, div_eq_zero_iff]
          refine Or.inl (self_eq_neg.1 ?_)
          rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp (Equiv.mulRight (Pi.mulSingle i (-1)))]
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp [Pi.mulSingle_eq_of_ne' hij]
    simp only [meanSquaredMagnetisation, h, ← Finset.sum_mul, NoisyMemorySanity.sum_bernoulliWeight,
      one_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp
    field_simp
  refine not_not_intro ?_
  simp only [hm]
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))

/-! ### The critical point -/

/-- The probabilities below `1 / 2` at which the model is ordered are bounded, and there are
some. -/
theorem nonempty_and_bddAbove :
    {p ∈ Set.Ioo (0 : ℝ) (1 / 2) | IsFerromagneticallyOrdered (nishimoriCoupling p) p}.Nonempty ∧
      BddAbove {p ∈ Set.Ioo (0 : ℝ) (1 / 2) |
        IsFerromagneticallyOrdered (nishimoriCoupling p) p} :=
  ⟨⟨1 / 256, ⟨by norm_num, by norm_num⟩, isFerromagneticallyOrdered_of_le (by norm_num) le_rfl⟩,
    1 / 2, fun _ h => h.1.2.le⟩

/-- Value: the critical point lies between `1 / 256` and `1 / 4`. -/
theorem ferromagneticCriticalPoint_mem_Icc :
    ferromagneticCriticalPoint ∈ Set.Icc (1 / 256) (1 / 4) := by
  refine ⟨le_csSup nonempty_and_bddAbove.2 ⟨⟨by norm_num, by norm_num⟩,
    isFerromagneticallyOrdered_of_le (by norm_num) le_rfl⟩,
      csSup_le nonempty_and_bddAbove.1 fun p hp => le_of_not_gt fun h => ?_⟩
  exact not_isFerromagneticallyOrdered_of_mem ⟨h.le, by linarith [hp.1.2]⟩ hp.2

/-- Property: the model is ordered below the critical point and disordered between it and `1 / 2`,
and no other number in `[0, 1 / 2]` parts the two phases. -/
theorem ferromagneticCriticalPoint_unique :
    (∀ p ∈ Set.Ioo 0 (1 / 2),
      (p < ferromagneticCriticalPoint → IsFerromagneticallyOrdered (nishimoriCoupling p) p) ∧
      (ferromagneticCriticalPoint < p → ¬IsFerromagneticallyOrdered (nishimoriCoupling p) p)) ∧
    ∀ c ∈ Set.Icc (0 : ℝ) (1 / 2), (∀ p ∈ Set.Ioo 0 (1 / 2),
      (p < c → IsFerromagneticallyOrdered (nishimoriCoupling p) p) ∧
      (c < p → ¬IsFerromagneticallyOrdered (nishimoriCoupling p) p)) →
        c = ferromagneticCriticalPoint := by
  have h : ∀ p ∈ Set.Ioo 0 (1 / 2),
      (p < ferromagneticCriticalPoint → IsFerromagneticallyOrdered (nishimoriCoupling p) p) ∧
      (ferromagneticCriticalPoint < p →
        ¬IsFerromagneticallyOrdered (nishimoriCoupling p) p) := fun p hp => by
    refine ⟨fun h => ?_, fun h hord => h.not_ge (le_csSup nonempty_and_bddAbove.2 ⟨hp, hord⟩)⟩
    obtain ⟨q, hq, hpq⟩ := exists_lt_of_lt_csSup nonempty_and_bddAbove.1 h
    exact isFerromagneticallyOrdered_of_lt hp.1 hpq.le hq.1.2.le hq.2
  refine ⟨h, fun c hc hcp => ?_⟩
  have hF := ferromagneticCriticalPoint_mem_Icc
  rcases lt_trichotomy c ferromagneticCriticalPoint with hlt | heq | hlt
  · obtain ⟨p, h1, h2⟩ := exists_between hlt
    have hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hc.1.trans_lt h1, by linarith [hF.2]⟩
    exact absurd ((h p hp).1 h2) ((hcp p hp).2 h1)
  · exact heq
  · obtain ⟨p, h1, h2⟩ := exists_between hlt
    have hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hF.1], h2.trans_le hc.2⟩
    exact absurd ((hcp p hp).1 h2) ((h p hp).2 h1)

end ComparisonTheorems.RandomBond.FerromagneticPointSanity
