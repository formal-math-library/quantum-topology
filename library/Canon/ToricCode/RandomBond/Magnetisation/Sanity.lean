import Canon.Lemmas.ComparisonTheorems.RandomBond.FourFaces
import Canon.Lemmas.FurtherNotions.ToricCode.Magnetisation
import Canon.ToricCode.RandomBond.Magnetisation
import Canon.ToricCode.RandomBond.Sanity

/-!
# Tests for the magnetisation of the random-bond Ising model

The mean squared magnetisation per site is the mean of the square of the magnetisation per site, it
lies between `1 / L ^ 2` and `1`, and on the Nishimori line it is also the mean of the squared
correlations. It is the same at `p` and at `1 - p`, it falls as `p` grows to `1 / 2`, it tends to
`1` as `p` tends to `0`, and at `p = 1 / 2`, where the spins are independent, it is `1 / L ^ 2`, as
it is for every `p` at the coupling `0`. On large tori it stays above `1 / 2` for `0 < p ≤ 1 / 256`,
and for `1 / 4 ≤ p ≤ 3 / 4` it is at most `5 / L ^ 2`, since the correlations decay with the
distance. In these ranges it tells the same phases apart as the cost of the domain walls around the
torus.
-/

namespace ComparisonTheorems.RandomBond.MagnetisationSanity

open Filter Topology ToricCode TorusChain
open FurtherNotions.ToricCode hiding meanSquaredMagnetisation

variable {L : ℕ} [NeZero L]

/-! ### Thermal means -/

/-- Property: the thermal mean is additive and homogeneous, the mean of `1` is `1`, and the mean of
a non-negative function is not negative. -/
theorem thermalMean_isMean (β : ℝ) (τ : ZMod L × ZMod L × Fin 2 → ℤˣ) :
    (∀ A B : (ZMod L × ZMod L → ℤˣ) → ℝ,
      thermalMean L β τ (A + B) = thermalMean L β τ A + thermalMean L β τ B) ∧
    (∀ (a : ℝ) (A : (ZMod L × ZMod L → ℤˣ) → ℝ),
      thermalMean L β τ (a • A) = a * thermalMean L β τ A) ∧
    thermalMean L β τ 1 = 1 ∧
    ∀ A : (ZMod L × ZMod L → ℤˣ) → ℝ, 0 ≤ A → 0 ≤ thermalMean L β τ A := by
  have hZ := RandomBondSanity.randomBondPartition_pos (L := L) β τ
  refine ⟨fun A B => ?_, fun a A => ?_, ?_, fun A hA => ?_⟩
  · simp only [thermalMean, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_div]
  · simp only [thermalMean, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_div_assoc]
  · simp only [thermalMean, Pi.one_apply, one_mul]
    exact div_self hZ.ne'
  · exact div_nonneg (Finset.sum_nonneg fun σ _ => mul_nonneg (hA σ) (Real.exp_pos _).le) hZ.le

/-- The correlation of two spins on the Nishimori line, averaged over the bonds. -/
noncomputable def correlation (p : ℝ) (i j : ZMod L × ZMod L) : ℝ :=
  ∑ c : ZMod L × ZMod L × Fin 2 → ZMod 2, bernoulliWeight p c *
    thermalMean L (nishimoriCoupling p) (bondSigns L c) fun σ => ((σ i * σ j : ℤˣ) : ℤ)

/-- The mean squared magnetisation is the mean correlation of two spins. -/
theorem meanSquaredMagnetisation_eq_sum (p : ℝ) :
    meanSquaredMagnetisation L (nishimoriCoupling p) p =
      (∑ i, ∑ j, correlation (L := L) p i j) / ((L : ℝ) ^ 2) ^ 2 :=
  rfl

/-- Link: the magnetisation is that of the lemmas on small and on large `p`. -/
theorem meanSquaredMagnetisation_eq (p : ℝ) :
    meanSquaredMagnetisation L (nishimoriCoupling p) p =
      FurtherNotions.ToricCode.meanSquaredMagnetisation L p := by
  rw [meanSquaredMagnetisation_eq_sum, FurtherNotions.ToricCode.meanSquaredMagnetisation]
  congr 1
  simp only [correlation, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  rfl

/-- A chain of edges and the same chain with its edges named by sites and directions have one
probability. -/
theorem bernoulliWeight_eq (p : ℝ) (c : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    bernoulliWeight p c = bernoulliWeight p (toEdge c) :=
  ((Equiv.prodAssoc (ZMod L) (ZMod L) (Fin 2)).prod_comp fun e =>
    if c e = 0 then 1 - p else p).symm

/-- The probabilities of the lemmas are products over the edges. -/
theorem chainProb_eq (p : ℝ) (z : Edge L → ZMod 2) : chainProb p z = bernoulliWeight p z := by
  rw [chainProb_eq_prod, bernoulliWeight]
  refine Finset.prod_congr rfl fun e _ => ?_
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (z e) with h | h <;> simp [h]

/-- A sum over the chains, with the edges named in the other way. -/
theorem sum_toEdge (F : (Edge L → ZMod 2) → ℝ) :
    ∑ c : ZMod L × ZMod L × Fin 2 → ZMod 2, F (toEdge c) = ∑ z, F z :=
  Equiv.sum_comp (Equiv.arrowCongr (Equiv.prodAssoc (ZMod L) (ZMod L) (Fin 2)).symm
    (Equiv.refl (ZMod 2))) F

variable {p : ℝ}

/-- The correlation is that of the lemmas. -/
theorem correlation_eq (h₀ : 0 < p) (h₁ : p < 1) (i j : ZMod L × ZMod L) :
    correlation p i j = meanCorrelation p i j := by
  rw [correlation, meanCorrelation, ← sum_toEdge]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [chainProb_eq, bernoulliWeight_eq, ← spinCorrelation_eq h₀ h₁]
  rfl

/-- Property (Nishimori's identity): on the Nishimori line the averaged correlation of two spins is
the average of its square. -/
theorem correlation_eq_sum_sq (h₀ : 0 < p) (h₁ : p < 1) (i j : ZMod L × ZMod L) :
    correlation p i j = ∑ c : ZMod L × ZMod L × Fin 2 → ZMod 2, bernoulliWeight p c *
      thermalMean L (nishimoriCoupling p) (bondSigns L c)
        (fun σ => ((σ i * σ j : ℤˣ) : ℤ)) ^ 2 := by
  have h : ∀ c : ZMod L × ZMod L × Fin 2 → ZMod 2, thermalMean L (nishimoriCoupling p)
      (bondSigns L c) (fun σ => ((σ i * σ j : ℤˣ) : ℤ)) =
        spinSum p i j (toEdge c) / classWeight p (toEdge c) := fun c =>
      spinCorrelation_eq h₀ h₁ c i j
  have hcard : (Fintype.card (Site L → ZMod 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine mul_left_cancel₀ hcard ?_
  rw [correlation_eq h₀ h₁, card_mul_meanCorrelation]
  simp only [h, bernoulliWeight_eq]
  rw [sum_toEdge fun z => bernoulliWeight p z * (spinSum p i j z / classWeight p z) ^ 2,
    ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  have hy : ∀ y : Site L → ZMod 2, ∑ z : Edge L → ZMod 2,
      bernoulliWeight p z * (spinSum p i j z / classWeight p z) ^ 2 = ∑ z : Edge L → ZMod 2,
        chainProb p (z + faceBoundary y) * (spinSum p i j z / classWeight p z) ^ 2 := fun y => by
    rw [← Equiv.sum_comp (Equiv.addRight (faceBoundary y))]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Equiv.coe_addRight, spinSum_add, classWeight_add_faceBoundary, chainProb_eq, mul_div_assoc,
      mul_pow, ← sq_abs (spin _), abs_spin, one_pow, one_mul]
  rw [Finset.sum_congr rfl fun y _ => hy y, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_mul]
  change _ = classWeight p z * _
  have := (classWeight_pos h₀ h₁ z).ne'
  field_simp

/-- Property: the averaged correlation of two spins lies between `0` and `1`, and a spin is parallel
to itself. -/
theorem correlation_mem_Icc (h₀ : 0 < p) (h₁ : p < 1) (i j : ZMod L × ZMod L) :
    correlation p i j ∈ Set.Icc 0 1 ∧ correlation p i i = 1 := by
  have hw := fun c : ZMod L × ZMod L × Fin 2 → ZMod 2 => (FurtherNotions.RandomBond.bernoulliWeight_pos
    h₀ h₁ c).le
  have hself : correlation p i i = 1 := by
    have h : ∀ c : ZMod L × ZMod L × Fin 2 → ZMod 2, thermalMean L (nishimoriCoupling p)
        (bondSigns L c) (fun σ => ((σ i * σ i : ℤˣ) : ℤ)) = 1 := fun c => by
      rw [← (thermalMean_isMean (nishimoriCoupling p) (bondSigns L c)).2.2.1]
      exact congrArg _ (funext fun σ => by rw [Int.units_mul_self]; simp)
    simp only [correlation, h, mul_one]
    exact NoisyMemorySanity.sum_bernoulliWeight p
  refine ⟨⟨?_, hself ▸ Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (hw c)⟩, hself⟩
  · rw [correlation_eq_sum_sq h₀ h₁]
    exact Finset.sum_nonneg fun c _ => mul_nonneg (hw c) (sq_nonneg _)
  · refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_right ?_
      (Real.exp_pos _).le) (RandomBondSanity.randomBondPartition_pos _ _).le
    change (((σ i * σ j : ℤˣ) : ℤ) : ℝ) ≤ ((σ i * σ i : ℤˣ) : ℤ)
    rw [Int.units_mul_self]
    rcases Int.units_eq_one_or (σ i * σ j) with h | h <;> simp [h]

/-- Property: the mean squared magnetisation per site lies between `1 / L ^ 2`, the share of the
pairs of a spin with itself, and `1`. -/
theorem meanSquaredMagnetisation_mem_Icc (h₀ : 0 < p) (h₁ : p < 1) :
    meanSquaredMagnetisation L (nishimoriCoupling p) p ∈ Set.Icc (1 / (L : ℝ) ^ 2) 1 := by
  have hL : (0 : ℝ) < (L : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) 2
  have hcard : (Finset.univ : Finset (ZMod L × ZMod L)).card = L ^ 2 := by simp [sq]
  rw [meanSquaredMagnetisation_eq_sum]
  constructor
  · have h : ∑ _i : ZMod L × ZMod L, (1 : ℝ) ≤ ∑ i, ∑ j, correlation (L := L) p i j :=
      Finset.sum_le_sum fun i _ => (correlation_mem_Icc h₀ h₁ i i).2.symm.trans_le
        (Finset.single_le_sum (fun j _ => (correlation_mem_Icc h₀ h₁ i j).1.1) (Finset.mem_univ i))
    rw [Finset.sum_const, hcard, nsmul_one] at h
    push_cast at h
    rw [div_le_div_iff₀ hL (pow_pos hL 2), one_mul, sq ((L : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_right h hL.le
  · have h : ∑ i, ∑ j, correlation (L := L) p i j ≤
        ∑ _i : ZMod L × ZMod L, ∑ _j : ZMod L × ZMod L, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (correlation_mem_Icc h₀ h₁ i j).1.2
    simp only [Finset.sum_const, hcard, nsmul_eq_mul, mul_one] at h
    push_cast at h
    exact (div_le_one (pow_pos hL 2)).2 (h.trans_eq (sq _).symm)

/-- Link: the mean squared magnetisation is the thermal mean of the square of the magnetisation per
site, averaged over the bonds. -/
theorem meanSquaredMagnetisation_eq_thermalMean (p : ℝ) :
    meanSquaredMagnetisation L (nishimoriCoupling p) p =
      ∑ c : ZMod L × ZMod L × Fin 2 → ZMod 2, bernoulliWeight p c *
        thermalMean L (nishimoriCoupling p) (bondSigns L c)
          fun σ => ((∑ i, ((σ i : ℤ) : ℝ)) / (L : ℝ) ^ 2) ^ 2 := by
  rw [meanSquaredMagnetisation_eq, FurtherNotions.ToricCode.meanSquaredMagnetisation, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_div_assoc]
  congr 1
  simp only [FurtherNotions.ToricCode.spinCorrelation, ← Finset.sum_div, thermalMean]
  rw [div_right_comm, Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [← Finset.sum_mul, Units.val_mul, Int.cast_mul]
  rw [← Finset.sum_mul_sum, div_pow, ← sq, div_mul_eq_mul_div]

/-- Property: the magnetisation is the same for `p` and for `1 - p`. -/
theorem meanSquaredMagnetisation_one_sub (p : ℝ) :
    meanSquaredMagnetisation L (nishimoriCoupling (1 - p)) (1 - p) =
      meanSquaredMagnetisation L (nishimoriCoupling p) p := by
  have hβ : nishimoriCoupling (1 - p) = -nishimoriCoupling p := by
    rw [nishimoriCoupling, nishimoriCoupling, sub_sub_cancel, ← neg_div, ← Real.log_inv, inv_div]
  have hE : ∀ (β : ℝ) (τ : ZMod L × ZMod L × Fin 2 → ℤˣ) (σ : ZMod L × ZMod L → ℤˣ),
      -β * ∑ e, ((((-τ) e * σ (edgeFaces L e).1 * σ (edgeFaces L e).2 : ℤˣ) : ℤ) : ℝ) =
        β * ∑ e, (((τ e * σ (edgeFaces L e).1 * σ (edgeFaces L e).2 : ℤˣ) : ℤ) : ℝ) := by
    intro β τ σ
    rw [neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
    simp [neg_mul]
  have hm : ∀ (β : ℝ) (τ : ZMod L × ZMod L × Fin 2 → ℤˣ) (A : (ZMod L × ZMod L → ℤˣ) → ℝ),
      thermalMean L (-β) (-τ) A = thermalMean L β τ A := fun β τ A => by
    simp only [thermalMean, randomBondPartition, hE]
  rw [meanSquaredMagnetisation_eq_sum, meanSquaredMagnetisation_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Fintype.sum_equiv (Equiv.addRight (1 : EdgeChain L)) _ _ fun c => ?_
  have hb : bernoulliWeight p (c + 1) = bernoulliWeight (1 - p) c :=
    Finset.prod_congr rfl fun i _ => by
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (c i) with h | h <;>
        simp [h, show (1 : ZMod 2) + 1 = 0 from rfl]
  rw [Equiv.coe_addRight, hb, RandomBondSanity.bondSigns_add, RandomBondSanity.bondSigns_zero_one.2,
    mul_neg, mul_one, hβ, ← hm (nishimoriCoupling p), neg_neg]

/-- Property: more noise, less magnetisation: the mean squared magnetisation falls as the
probability of negative bonds grows to `1 / 2`. -/
theorem meanSquaredMagnetisation_antitoneOn :
    AntitoneOn (fun p => meanSquaredMagnetisation L (nishimoriCoupling p) p)
      (Set.Ioc 0 (1 / 2)) := by
  intro p hp q hq hpq
  rcases hpq.eq_or_lt with rfl | hlt
  · rfl
  have h2 : 0 < 1 - 2 * p := by linarith [hq.2]
  obtain ⟨d, hd0, hd1, hd⟩ : ∃ d, 0 < d ∧ d < 1 ∧ q = p * (1 - d) + (1 - p) * d := by
    refine ⟨(q - p) / (1 - 2 * p), div_pos (by linarith) h2,
      (div_lt_one h2).2 (by linarith [hq.2, hp.1]), ?_⟩
    linear_combination -div_mul_cancel₀ (q - p) h2.ne'
  have hp1 : p < 1 := by linarith [hp.2]
  have hq1 : q < 1 := by linarith [hq.2]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
    (by positivity)
  change correlation q i j ≤ correlation p i j
  rw [correlation_eq hp.1 hp1, correlation_eq hq.1 hq1]
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 Fintype.card_pos :
    (0 : ℝ) < Fintype.card (Site L → ZMod 2))
  rw [card_mul_meanCorrelation, card_mul_meanCorrelation]
  have hconv : ∀ z : Edge L → ZMod 2, chainProb q z = ∑ w, bernoulliWeight d w *
      chainProb p (z + w) := fun z => by
    simp only [chainProb_eq]
    exact (Checks.ToricThreshold.sum_bernoulliWeight_mul hd z).symm
  have hW : ∀ z : Edge L → ZMod 2, TorusChain.classWeight q z =
      ∑ w, bernoulliWeight d w * TorusChain.classWeight p (z + w) := fun z => by
    simp only [TorusChain.classWeight, hconv, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => by
      rw [add_right_comm]
  have hS : ∀ z, spinSum q i j z = ∑ w, bernoulliWeight d w * spinSum p i j (z + w) := fun z => by
    simp only [spinSum, hconv, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => by
      rw [add_right_comm, mul_assoc]
  calc _ ≤ ∑ z : Edge L → ZMod 2, ∑ w, bernoulliWeight d w *
        (spinSum p i j (z + w) ^ 2 / TorusChain.classWeight p (z + w)) := by
        refine Finset.sum_le_sum fun z _ => ?_
        have hpos := FurtherNotions.RandomBond.bernoulliWeight_pos (ι := Edge L) hd0 hd1
        rw [hS, hW]
        refine (Finset.sq_sum_div_le_sum_sq_div _ _ fun w _ =>
          mul_pos (hpos w) (TorusChain.classWeight_pos hp.1 hp1 _)).trans_eq
            (Finset.sum_congr rfl fun w _ => ?_)
        have := (hpos w).ne'
        have := (TorusChain.classWeight_pos hp.1 hp1 (z + w)).ne'
        field_simp
    _ = _ := by
        have hw : ∀ w : Edge L → ZMod 2, ∑ z : Edge L → ZMod 2,
            spinSum p i j (z + w) ^ 2 / TorusChain.classWeight p (z + w) =
              ∑ z, spinSum p i j z ^ 2 / TorusChain.classWeight p z := fun w =>
          Equiv.sum_comp (Equiv.addRight w)
            fun z => spinSum p i j z ^ 2 / TorusChain.classWeight p z
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hw]
        rw [← Finset.sum_mul, NoisyMemorySanity.sum_bernoulliWeight, one_mul]

/-! ### Decay of the correlations and the value at `1 / 2` -/

/-- The number of steps between two faces of the torus. -/
def steps (i j : ZMod L × ZMod L) : ℕ :=
  (i.1 - j.1).valMinAbs.natAbs + (i.2 - j.2).valMinAbs.natAbs

/-- A step to a neighbour changes the distance by at most one. -/
theorem natAbs_sub_one_le (a : ZMod L) :
    (a - 1).valMinAbs.natAbs ≤ a.valMinAbs.natAbs + 1 ∧
      a.valMinAbs.natAbs ≤ (a - 1).valMinAbs.natAbs + 1 := by
  have h1 : (1 : ZMod L).valMinAbs.natAbs ≤ 1 := by
    rw [ZMod.valMinAbs_natAbs_eq_min]
    exact (min_le_left _ _).trans ((ZMod.val_one_eq_one_mod L).trans_le (Nat.mod_le 1 L))
  have hadd : ∀ b c : ZMod L, c.valMinAbs.natAbs ≤ 1 →
      (b + c).valMinAbs.natAbs ≤ b.valMinAbs.natAbs + 1 := fun b c hc =>
    (ZMod.natAbs_valMinAbs_add_le b c).trans ((Int.natAbs_add_le _ _).trans (by omega))
  exact ⟨sub_eq_add_neg a 1 ▸ hadd a (-1) (by rwa [ZMod.natAbs_valMinAbs_neg]),
    by simpa using hadd (a - 1) 1 h1⟩

/-- A walk between two faces has at least as many edges as there are steps between them. -/
theorem steps_le_length {l : List (Edge L)} {i j : Site L}
    (h : EdgeTrail.IsWalk (fun e : Edge L => e.1) (fun e => e.1 - ![(0, 1), (1, 0)] e.2) i l j) :
    steps i j ≤ l.length := by
  induction l generalizing i with
  | nil =>
    obtain rfl : i = j := h
    simp [steps]
  | cons e l ih =>
    have h2 := ih h.2
    have h1 : steps i j ≤ steps (EdgeTrail.other (fun e : Edge L => e.1)
        (fun e => e.1 - ![(0, 1), (1, 0)] e.2) e i) j + 1 := by
      obtain ⟨u, b⟩ := e
      have hu : ∀ b : Fin 2, steps u j ≤ steps (u - ![(0, 1), (1, 0)] b) j + 1 ∧
          steps (u - ![(0, 1), (1, 0)] b) j ≤ steps u j + 1 := by
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · have := natAbs_sub_one_le (u.2 - j.2)
          simp only [steps, Matrix.cons_val_zero, Prod.fst_sub, Prod.snd_sub, sub_zero,
            sub_right_comm u.2 1]
          omega
        · have := natAbs_sub_one_le (u.1 - j.1)
          simp only [steps, Matrix.cons_val_one, Matrix.cons_val_zero, Prod.fst_sub, Prod.snd_sub,
            sub_zero, sub_right_comm u.1 1]
          omega
      unfold EdgeTrail.other
      split_ifs with hi
      · exact hi ▸ (hu b).1
      · exact h.1.resolve_left hi ▸ (hu b).2
    rw [List.length_cons]
    omega

/-- At most four bonds end at a face. -/
theorem card_bonds_le (v : Site L) :
    (Finset.univ.filter fun e : Edge L => e.1 = v ∨ e.1 - ![(0, 1), (1, 0)] e.2 = v).card ≤
      3 + 1 := by
  refine (Finset.card_le_card (t := {(v, 0), (v, 1), (v + (0, 1), 0), (v + (1, 0), 1)}) ?_).trans
    Finset.card_le_four
  rintro ⟨u, b⟩ hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff (x := (u, b))]
  rcases hu with rfl | hu
  · rcases (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1) b with rfl | rfl <;> simp
  · rw [sub_eq_iff_eq_add] at hu
    rcases (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1) b with rfl | rfl <;> simp [hu]

/-- The series of the weights of the trails of at least `d` bonds from a face. -/
theorem sum_long_le (N d : ℕ) :
    ∑ n ∈ Finset.range N, (((3 : ℕ) : ℝ) + 1) * ((3 : ℕ) : ℝ) ^ n *
        (if d ≤ n + 1 then (1 / 4 : ℝ) ^ (n + 1) else 0) +
      (if d ≤ 0 then (1 / 4 : ℝ) ^ 0 else 0) ≤ 16 / 3 * (3 / 4) ^ d := by
  have hterm : ∀ n : ℕ, (((3 : ℕ) : ℝ) + 1) * ((3 : ℕ) : ℝ) ^ n *
      (if d ≤ n + 1 then (1 / 4 : ℝ) ^ (n + 1) else 0) =
        if d ≤ n + 1 then (3 / 4 : ℝ) ^ n else 0 := fun n => by
    split_ifs
    · rw [show (3 / 4 : ℝ) = 3 * (1 / 4) by norm_num, mul_pow, pow_succ (1 / 4 : ℝ)]
      push_cast
      ring
    · rw [mul_zero]
  have hsum : ∑ n ∈ Finset.range N, (if d ≤ n + 1 then (3 / 4 : ℝ) ^ n else 0) +
      4 * (3 / 4) ^ max N (d - 1) ≤ 4 * (3 / 4) ^ (d - 1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      refine le_trans (le_of_eq ?_) ih
      rw [Finset.sum_range_succ]
      split_ifs with h
      · rw [max_eq_left (by omega), max_eq_left (by omega), pow_succ]
        ring
      · rw [max_eq_right (by omega), max_eq_right (by omega), add_zero]
  have hpos : (0 : ℝ) ≤ 4 * (3 / 4) ^ max N (d - 1) := by positivity
  simp only [hterm]
  rcases d with _ | d
  · simp only [Nat.zero_sub, pow_zero, le_refl, if_true] at hsum hpos ⊢
    linarith
  · rw [if_neg (by omega), pow_succ]
    rw [Nat.add_sub_cancel] at hsum hpos
    linarith

/-- Property: for `1 / 4 ≤ p ≤ 1 / 2` the correlation of two spins decays with their distance, on
all tori alike, as it has to in the disordered phase. -/
theorem correlation_le (h₀ : 1 / 4 ≤ p) (h₁ : p ≤ 1 / 2) (i j : ZMod L × ZMod L) :
    correlation p i j ≤ 16 / 3 * (3 / 4) ^ steps i j := by
  have hr0 : 0 ≤ (1 - 2 * p) ^ 2 := sq_nonneg _
  have hr : (1 - 2 * p) ^ 2 ≤ 1 / 4 := by nlinarith
  set d := steps i j with hd
  have hF : ∀ n, (0 : ℝ) ≤ if d ≤ n then (1 / 4) ^ n else 0 := fun n => by split_ifs <;> positivity
  rw [correlation_eq (by linarith) (by linarith)]
  refine (meanCorrelation_le (by linarith) h₁ i j).trans ?_
  calc _ ≤ ∑ q ∈ trails (fun e : Edge L => e.1) (fun e => e.1 - ![(0, 1), (1, 0)] e.2) i j,
        (if d ≤ q.length then (1 / 4 : ℝ) ^ q.length else 0) := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [if_pos (steps_le_length (mem_trails.1 hq).2)]
        exact pow_le_pow_left₀ hr0 hr _
    _ ≤ ∑ q ∈ trailsFrom (fun e : Edge L => e.1) (fun e => e.1 - ![(0, 1), (1, 0)] e.2) i,
        (if d ≤ q.length then (1 / 4 : ℝ) ^ q.length else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (trails_subset i j) fun q _ _ => hF q.length
    _ ≤ _ := sum_trailsFrom_le card_bonds_le hF i
    _ ≤ _ := sum_long_le _ _

/-- Value: at `p = 1 / 2` the spins are independent, so different spins are uncorrelated and the
mean squared magnetisation is `1 / L ^ 2`. -/
theorem meanSquaredMagnetisation_half :
    (∀ i j : ZMod L × ZMod L, i ≠ j → correlation (1 / 2) i j = 0) ∧
      meanSquaredMagnetisation L (nishimoriCoupling (1 / 2)) (1 / 2) = 1 / (L : ℝ) ^ 2 := by
  have hne : ∀ i j : ZMod L × ZMod L, i ≠ j → correlation (1 / 2) i j = 0 := fun i j hij => by
    refine le_antisymm ?_ (correlation_mem_Icc (by norm_num) (by norm_num) i j).1.1
    rw [correlation_eq (by norm_num) (by norm_num)]
    refine (meanCorrelation_le (by norm_num) le_rfl i j).trans_eq
      (Finset.sum_eq_zero fun q hq => ?_)
    have hq : q ≠ [] := by
      rintro rfl
      exact hij (mem_trails.1 hq).2
    norm_num [(List.length_pos_iff.2 hq).ne']
  refine ⟨hne, ?_⟩
  have hL : (L : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 (NeZero.ne L))
  have hcard : (Finset.univ : Finset (ZMod L × ZMod L)).card = L ^ 2 := by simp [sq]
  have h1 : ∀ i : ZMod L × ZMod L, ∑ j, correlation (1 / 2) i j = 1 := fun i =>
    (Finset.sum_eq_single i (fun j _ hj => hne i j hj.symm)
      fun h => absurd (Finset.mem_univ i) h).trans
        (correlation_mem_Icc (by norm_num) (by norm_num) i i).2
  rw [meanSquaredMagnetisation_eq_sum, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_const,
    hcard, nsmul_one, sq ((L : ℝ) ^ 2)]
  push_cast
  field_simp

/-- Value: on the torus with one face the only spin is parallel to itself. -/
theorem meanSquaredMagnetisation_one (h₀ : 0 < p) (h₁ : p < 1) :
    meanSquaredMagnetisation 1 (nishimoriCoupling p) p = 1 := by
  simpa using meanSquaredMagnetisation_mem_Icc (L := 1) h₀ h₁

/-- Value: on the torus with four faces, whose neighbouring spins are joined by two bonds each, the
mean squared magnetisation at `p = 1 / 5` is close to two thirds. The coupling there is `log 2`. -/
theorem meanSquaredMagnetisation_two :
    meanSquaredMagnetisation 2 (Real.log 2) (1 / 5) = 55728976361 / 84689119793 := by
  have hβ : Real.exp (2 * Real.log 2) = (4 : ℕ) := by
    rw [two_mul, Real.exp_add, Real.exp_log two_pos]
    norm_num
  simp only [show (1 / 5 : ℝ) = 1 / ((4 : ℕ) + 1) by norm_num, meanSquaredMagnetisation,
    thermalMean, FourFaces.bernoulliWeight_eq]
  rw [FourFaces.sum_correlation_eq hβ _ fun c => c, show ∑ c, _ =
    (16 * (55728976361 / 84689119793) : ℚ) from by decide +kernel]
  norm_num

/-- Value: at `p = 1 / 5` the coupling of the Nishimori line is `log 2`. -/
theorem nishimoriCoupling_fifth : nishimoriCoupling (1 / 5) = Real.log 2 := by
  rw [nishimoriCoupling, show (1 - 1 / 5 : ℝ) / (1 / 5) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

/-- Value: off the Nishimori line, for the same coupling `log 2` but more negative bonds, `p = 1 /
3`, the magnetisation on that torus is smaller. -/
theorem meanSquaredMagnetisation_two_third :
    meanSquaredMagnetisation 2 (Real.log 2) (1 / 3) = 37198497327 / 84689119793 := by
  have hβ : Real.exp (2 * Real.log 2) = (4 : ℕ) := by
    rw [two_mul, Real.exp_add, Real.exp_log two_pos]
    norm_num
  simp only [show (1 / 3 : ℝ) = 1 / ((2 : ℕ) + 1) by norm_num, meanSquaredMagnetisation,
    thermalMean, FourFaces.bernoulliWeight_eq]
  rw [FourFaces.sum_correlation_eq hβ _ fun c => c, show ∑ c, _ =
    (16 * (37198497327 / 84689119793) : ℚ) from by decide +kernel]
  norm_num

/-- Value: at the coupling `0` the spins are independent whatever the bonds are, so for every `p`
the mean squared magnetisation is `1 / L ^ 2`. -/
theorem meanSquaredMagnetisation_coupling_zero (p : ℝ) :
    meanSquaredMagnetisation L 0 p = 1 / (L : ℝ) ^ 2 := by
  have h : ∀ (τ : ZMod L × ZMod L × Fin 2 → ℤˣ) (i j : ZMod L × ZMod L),
      thermalMean L 0 τ (fun σ => ((σ i * σ j : ℤˣ) : ℤ)) = if i = j then 1 else 0 := by
    intro τ i j
    split_ifs with hij
    · subst hij
      rw [← (thermalMean_isMean 0 τ).2.2.1]
      exact congrArg _ (funext fun σ => by rw [Int.units_mul_self]; simp)
    · have hflip := Equiv.sum_comp (Equiv.mulLeft (Pi.mulSingle i (-1)))
        fun σ : ZMod L × ZMod L → ℤˣ => (((σ i * σ j : ℤˣ) : ℤ) : ℝ)
      simp only [Equiv.coe_mulLeft, Pi.mul_apply, Pi.mulSingle_eq_same,
        Pi.mulSingle_eq_of_ne (Ne.symm hij), one_mul, neg_mul, Units.val_neg, Int.cast_neg,
        Finset.sum_neg_distrib] at hflip
      simp only [thermalMean, zero_mul, Real.exp_zero, mul_one, self_eq_neg.1 hflip.symm, zero_div]
  have hL : (L : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 (NeZero.ne L))
  simp only [meanSquaredMagnetisation, h, ← Finset.sum_mul, NoisyMemorySanity.sum_bernoulliWeight,
    one_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, ZMod.card, nsmul_one]
  push_cast
  field_simp

/-- Property: on each torus the mean squared magnetisation is at least `1 - 8 * L ^ 2 * √p`. -/
theorem one_sub_le_meanSquaredMagnetisation (h₀ : 0 < p) (h₁ : p < 1) :
    1 - 8 * (L : ℝ) ^ 2 * √p ≤ meanSquaredMagnetisation L (nishimoriCoupling p) p := by
  classical
  have hL : (0 : ℝ) < (L : ℝ) ^ 4 := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) 4
  have hJ : ∀ x : Site L → ZMod 2, 0 ≤ ∑ z, joint p z x := fun x =>
    Finset.sum_nonneg fun z _ => joint_nonneg h₀ h₁ z x
  have hpairs : ∀ x : Site L → ZMod 2, 2 * (pairs x : ℝ) ≤ ∑ e : Edge L,
      if {e} ⊆ EdgeTrail.support (faceBoundary x) then (L : ℝ) ^ 4 else 0 := fun x => by
    have hnn : ∀ e : Edge L, (0 : ℝ) ≤
        if {e} ⊆ EdgeTrail.support (faceBoundary x) then (L : ℝ) ^ 4 else 0 := fun e => by
      split_ifs <;> positivity
    by_cases hx : ∃ e, faceBoundary x e = 1
    · obtain ⟨e, he⟩ := hx
      refine le_trans ?_ (Finset.single_le_sum (fun e _ => hnn e) (Finset.mem_univ e))
      rw [if_pos (by simpa [EdgeTrail.support] using he)]
      have h8 : ((8 * pairs x : ℕ) : ℝ) ≤ ((4 * L ^ 4 : ℕ) : ℝ) :=
        Nat.cast_le.2 (eight_mul_pairs_le_four_mul x)
      push_cast at h8
      linarith
    · have h0 : RandomBondSanity.facesBoundary x = 0 := funext fun e => by
        obtain ⟨a, b, d⟩ := e
        have h1 := fun d => not_exists.1 hx ((a, b), d)
        have h2 := fun d => ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1)
          (faceBoundary x ((a, b), d))).resolve_right (h1 d)
        revert d
        exact Fin.forall_fin_two.2 ⟨(by simpa [faceBoundary] using h2 0 :
          x (a, b) + x (a, b - 1) = 0), (by simpa [faceBoundary] using h2 1 :
          x (a, b) + x (a - 1, b) = 0)⟩
      have hc := RandomBondSanity.eq_of_facesBoundary_eq_zero h0
      have hp0 : pairs x = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2
        fun q _ h => h ((hc q.1).trans (hc q.2).symm))
      rw [hp0, Nat.cast_zero, mul_zero]
      exact Finset.sum_nonneg fun e _ => hnn e
  have hbound : 2 * ∑ x : Site L → ZMod 2, (∑ z, joint p z x) * pairs x ≤
      8 * (L : ℝ) ^ 2 * √p * (L : ℝ) ^ 4 := by
    calc _ ≤ ∑ x : Site L → ZMod 2, (∑ z, joint p z x) * ∑ e : Edge L,
          (if {e} ⊆ EdgeTrail.support (faceBoundary x) then (L : ℝ) ^ 4 else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ => ?_
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hpairs x) (hJ x)
      _ = ∑ e : Edge L, (L : ℝ) ^ 4 * ∑ x : Site L → ZMod 2
            with {e} ⊆ EdgeTrail.support (faceBoundary x), ∑ z, joint p z x := by
          simp only [Finset.mul_sum (s := (Finset.univ : Finset (Edge L)))]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
          exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      _ ≤ ∑ _e : Edge L, (L : ℝ) ^ 4 * (4 * √p) := by
          refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
            ((sum_joint_subset_le h₀ h₁ {e}).trans_eq ?_) hL.le
          rw [Finset.card_singleton]
          ring
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp
          ring
  rw [meanSquaredMagnetisation_eq, FurtherNotions.ToricCode.meanSquaredMagnetisation_eq h₀ h₁,
    sum_meanCorrelation_eq h₀ h₁, ← pow_mul, le_div_iff₀ hL]
  linarith

/-- Example: as the negative bonds become rare all spins of a torus become parallel. -/
theorem tendsto_meanSquaredMagnetisation_zero :
    Tendsto (fun p => meanSquaredMagnetisation L (nishimoriCoupling p) p) (𝓝[>] 0) (𝓝 1) := by
  have hev : ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < p ∧ p < 1 := Filter.Eventually.and eventually_mem_nhdsWithin
    (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds one_pos))
  have hlim : Tendsto (fun p : ℝ => 1 - 8 * (L : ℝ) ^ 2 * √p) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous fun p : ℝ => 1 - 8 * (L : ℝ) ^ 2 * √p := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    (hev.mono fun p hp => one_sub_le_meanSquaredMagnetisation hp.1 hp.2)
    (hev.mono fun p hp => (meanSquaredMagnetisation_mem_Icc hp.1 hp.2).2)

/-! ### The two phases -/

/-- The mean squared magnetisation is bounded below and above along the tori. -/
theorem isBounded_meanSquaredMagnetisation (h₀ : 0 < p) (h₁ : p < 1) :
    IsBoundedUnder (· ≥ ·) atTop
        (fun n : ℕ => meanSquaredMagnetisation (n + 2) (nishimoriCoupling p) p) ∧
      IsCoboundedUnder (· ≥ ·) atTop
        (fun n : ℕ => meanSquaredMagnetisation (n + 2) (nishimoriCoupling p) p) :=
  ⟨⟨0, eventually_map.2 (Eventually.of_forall fun n =>
      le_trans (by positivity) (meanSquaredMagnetisation_mem_Icc (L := n + 2) h₀ h₁).1)⟩,
    IsBoundedUnder.isCoboundedUnder_ge ⟨1, eventually_map.2 (Eventually.of_forall fun n =>
      (meanSquaredMagnetisation_mem_Icc (L := n + 2) h₀ h₁).2)⟩⟩

/-- Property: the lower limit of the mean squared magnetisation is positive exactly when it stays
above a positive constant on all large tori. -/
theorem liminf_pos_iff (h₀ : 0 < p) (h₁ : p < 1) :
    0 < liminf (fun n : ℕ => meanSquaredMagnetisation (n + 2) (nishimoriCoupling p) p) atTop ↔
      ∃ a > 0, ∀ᶠ n : ℕ in atTop,
        a ≤ meanSquaredMagnetisation (n + 2) (nishimoriCoupling p) p := by
  obtain ⟨hb, hc⟩ := isBounded_meanSquaredMagnetisation h₀ h₁
  constructor
  · intro h
    obtain ⟨a, ha, ha'⟩ := exists_between h
    exact ⟨a, ha, (eventually_lt_of_lt_liminf ha' hb).mono fun n hn => hn.le⟩
  · rintro ⟨a, ha, h⟩
    exact ha.trans_le (le_liminf_of_le hc h)

/-- Example: for `0 < p ≤ 1 / 256` the model is in its ferromagnetic phase. -/
theorem liminf_pos_of_le (h₀ : 0 < p) (h₁ : p ≤ 1 / 256) :
    0 < liminf (fun n : ℕ => meanSquaredMagnetisation (n + 2) (nishimoriCoupling p) p) atTop := by
  refine (liminf_pos_iff h₀ (by linarith)).2 ⟨1 / 2, by norm_num, ?_⟩
  simp only [meanSquaredMagnetisation_eq]
  exact eventually_le_meanSquaredMagnetisation h₀ h₁

/-- Non-example: for `1 / 4 ≤ p ≤ 3 / 4` the mean squared magnetisation is at most five times the
reciprocal of the number of spins, so it tends to `0`. -/
theorem meanSquaredMagnetisation_le_of_mem (hp : p ∈ Set.Icc (1 / 4) (3 / 4)) :
    (∀ (L : ℕ) [NeZero L], meanSquaredMagnetisation L (nishimoriCoupling p) p ≤ 5 / (L : ℝ) ^ 2) ∧
      Tendsto (fun n : ℕ => meanSquaredMagnetisation (n + 2) (nishimoriCoupling p) p) atTop
        (𝓝 0) := by
  have h : ∀ (L : ℕ) [NeZero L],
      meanSquaredMagnetisation L (nishimoriCoupling p) p ≤ 5 / (L : ℝ) ^ 2 := fun L _ => by
    rcases le_total p (1 / 2) with h | h
    · rw [meanSquaredMagnetisation_eq]
      exact meanSquaredMagnetisation_le hp.1 h
    · rw [← meanSquaredMagnetisation_one_sub, meanSquaredMagnetisation_eq]
      exact meanSquaredMagnetisation_le (by linarith [hp.2]) (by linarith)
  refine ⟨h, squeeze_zero (fun n => le_trans (by positivity) (meanSquaredMagnetisation_mem_Icc
    (L := n + 2) (by linarith [hp.1]) (by linarith [hp.2])).1) (fun n => h (n + 2))
      (tendsto_const_nhds.div_atTop ?_)⟩
  exact (tendsto_pow_atTop two_ne_zero).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))

/-- Link: for `p ≤ 1 / 256` and for `1 / 4 ≤ p ≤ 1 / 2`, and for the same values of `1 - p`, the
model is in its ferromagnetic phase exactly when the cost of the domain walls around the torus
diverges. -/
theorem isNishimoriOrdered_iff_liminf_pos (h₀ : 0 < p) (h₁ : p < 1)
    (hp : min p (1 - p) ≤ 1 / 256 ∨ 1 / 4 ≤ min p (1 - p)) :
    IsDomainWallOrdered p ↔
      0 < liminf (fun n : ℕ => meanSquaredMagnetisation (n + 2) (nishimoriCoupling p) p)
        atTop := by
  wlog hle : p ≤ 1 / 2 generalizing p
  · rw [← RandomBondSanity.isNishimoriOrdered_one_sub, this (sub_pos.2 h₁) (by linarith)
      (by rwa [sub_sub_cancel, min_comm]) (by linarith)]
    simp only [meanSquaredMagnetisation_one_sub]
  rw [min_eq_left (by linarith)] at hp
  rcases hp with hp | hp
  · exact iff_of_true (RandomBondSanity.isNishimoriOrdered_of_le h₀ hp) (liminf_pos_of_le h₀ hp)
  · refine iff_of_false (RandomBondSanity.not_ordered_of_ge hp hle).1 ?_
    rw [(meanSquaredMagnetisation_le_of_mem ⟨hp, by linarith⟩).2.liminf_eq]
    exact lt_irrefl 0

end ComparisonTheorems.RandomBond.MagnetisationSanity
