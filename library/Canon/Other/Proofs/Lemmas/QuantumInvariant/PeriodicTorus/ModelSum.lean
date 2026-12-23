import Canon.Other.Proofs.Lemmas.Analysis.PhaseExpansion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LinkColourValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.CurlSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.LevelChain

/-!
# The invariant of a model link as a lattice sum

At the level `k` of `SU(n)` the sum over the colours of a chain is its vector, and the number that
the model link of a Seifert manifold of Euler number zero gives in Witten's normalisation is a
power of `√r`, an exponential in `1 / r` and the lattice sum of the sectors at `r = k + n`.

## Main results

* `Canon.CartanDatum.suChainValue_mul`
* `Canon.SpatialFramedLink.exists_wittenSUFactor_mul_eq_latticeSum`,
  `Canon.ClosedOrientedManifold.exists_eventually_eq_latticeSum`
-/

noncomputable section

open Finset

namespace Canon

namespace CartanDatum

variable {m : ℕ} [NeZero m] {k : ℕ}

/-- The sum over the colours of a chain is its vector. -/
theorem suChainValue_mul {cs : List ℤ} (ht : ∀ t, t <:+ cs → chainMatrix t 0 0 ≠ 0)
    (b : Fin m → ℕ) :
    suChainValue (m + 1) k cs b *
        (levelPairing (k + (m + 1)) (staircaseWeight (m + 1)) (staircaseWeight (m + 1)) ^
          (cs.length + 1) * (((m + 1 : ℕ) : ℂ) ^ m * (k + (m + 1) : ℕ)) ^ cs.length) =
      expPiI (-(tracelessForm (staircaseWeight (m + 1)) (staircaseWeight (m + 1)) * cs.sum) /
          (k + (m + 1) : ℕ)) * chainVector m cs (k + (m + 1)) (levelVector b) := by
  set r := k + (m + 1) with hr
  set δ := staircaseWeight (m + 1) with hδ
  set D₀ := levelPairing r δ δ with hD
  set R := ((m + 1 : ℕ) : ℂ) ^ m * (r : ℂ)
  have hD₀ : D₀ ≠ 0 := levelPairing_staircase_self_ne_zero
  induction cs generalizing b with
  | nil =>
    rw [suChainValue, suQuantumDimension_eq, chainVector, ← levelPairing_staircase_eq_weilKernel]
    simp [← hr, div_mul_cancel₀ _ hD₀, D₀, δ]
  | cons c cs ih =>
    have ht' : ∀ t, t <:+ cs → chainMatrix t 0 0 ≠ 0 := fun t h =>
      ht t (h.trans (List.suffix_cons c cs))
    set ε := (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (m + 1))) : ℂ)
    have hε : ε * ε = 1 := by
      rcases Int.units_eq_one_or
        (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (m + 1)))) with e | e <;> simp [ε, e]
    set W := ∑ a ∈ levelWeights (m + 1) k,
      expPiI ((c : ℚ) * tracelessForm (levelVector a) (levelVector a) / r) *
        levelPairing r (levelVector a) (-levelVector b) * chainVector m cs r (levelVector a)
    have hW : R * W = ε * chainVector m (c :: cs) r (levelVector b) := by
      rw [← chainVector_neg ht (by omega : 0 < r),
        sum_levelWeights_pairing_mul_chainVector ht' c hr (-levelVector b)]
    have hterm : ∀ a, suTwistValue (m + 1) k a ^ c * suHopfValue (m + 1) k a b *
          suChainValue (m + 1) k cs a * (D₀ ^ (cs.length + 1 + 1) * R ^ (cs.length + 1)) =
        ε * R * expPiI (-(tracelessForm δ δ * (c + cs.sum : ℤ)) / r) *
          (expPiI ((c : ℚ) * tracelessForm (levelVector a) (levelVector a) / r) *
            levelPairing r (levelVector a) (-levelVector b) *
              chainVector m cs r (levelVector a)) := fun a => by
      have e : expPiI ((c : ℚ) *
            ((tracelessForm (levelVector a) (levelVector a) - tracelessForm δ δ) / r)) *
          expPiI (-(tracelessForm δ δ * (cs.sum : ℤ)) / r) =
          expPiI (-(tracelessForm δ δ * (c + cs.sum : ℤ)) / r) *
            expPiI ((c : ℚ) * tracelessForm (levelVector a) (levelVector a) / r) := by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        push_cast
        ring_nf
      rw [suTwistValue_eq, suHopfValue_eq, ← AddChar.map_zsmul_eq_zpow, zsmul_eq_mul, pow_succ D₀,
        pow_succ R]
      simp only [← hr, ← hδ, ← hD]
      calc _ = expPiI ((c : ℚ) *
              ((tracelessForm (levelVector a) (levelVector a) - tracelessForm δ δ) / r)) *
            (ε * levelPairing r (levelVector a) (-levelVector b)) * R *
              (suChainValue (m + 1) k cs a * (D₀ ^ (cs.length + 1) * R ^ cs.length)) := by
            generalize expPiI _ = z
            simp only [ε]
            field_simp
        _ = _ := by
            rw [ih ht' a]
            linear_combination (ε * levelPairing r (levelVector a) (-levelVector b) * R *
              chainVector m cs r (levelVector a)) * e
    rw [suChainValue, List.length_cons, List.sum_cons, sum_mul, sum_congr rfl fun a _ => hterm a,
      ← mul_sum]
    linear_combination (ε * expPiI (-(tracelessForm δ δ * (c + cs.sum : ℤ)) / r)) * hW +
      (expPiI (-(tracelessForm δ δ * (c + cs.sum : ℤ)) / r) *
        chainVector m (c :: cs) r (levelVector b)) * hε

/-- The quantum dimensions at the level do not vanish. -/
theorem suQuantumDimension_ne_zero {a : Fin m → ℕ} (ha : a ∈ levelWeights (m + 1) k) :
    suQuantumDimension (m + 1) k a ≠ 0 := by
  rw [suQuantumDimension_eq]
  exact div_ne_zero (levelPairing_levelVector_ne_zero ha) levelPairing_staircase_self_ne_zero

/-- The quantum dimensions at the level are real. -/
theorem conj_suQuantumDimension (a : Fin m → ℕ) :
    (starRingEnd ℂ) (suQuantumDimension (m + 1) k a) = suQuantumDimension (m + 1) k a := by
  rw [suQuantumDimension_eq, map_div₀, conj_levelPairing, conj_levelPairing,
    levelPairing_neg_staircase, levelPairing_neg_staircase, mul_div_mul_left]
  exact Int.cast_ne_zero.2 (Units.ne_zero _)

/-- The sum of the squares of the dimensions is the inverse square of the scale. -/
theorem sum_suQuantumDimension_sq :
    ∑ a ∈ levelWeights (m + 1) k, suQuantumDimension (m + 1) k a ^ 2 =
      ((levelScale (m + 1) k : ℝ) : ℂ)⁻¹ ^ 2 := by
  have h : levelScale (m + 1) k = (Real.sqrt (∑ w ∈ levelWeights (m + 1) k,
      ‖suQuantumDimension (m + 1) k w‖ ^ 2))⁻¹ := rfl
  rw [h, Complex.ofReal_inv, inv_inv, ← Complex.ofReal_pow,
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), Complex.ofReal_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, conj_suQuantumDimension, sq]

omit [NeZero m] in
/-- The size of the pairing of the staircase with itself is a fixed root of unity times it. -/
theorem norm_levelPairing_staircase_self (k : ℕ) :
    (‖levelPairing (k + (m + 1)) (staircaseWeight (m + 1)) (staircaseWeight (m + 1))‖ : ℂ) =
      Complex.I ^ (univ.filter fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2).card *
        levelPairing (k + (m + 1)) (staircaseWeight (m + 1)) (staircaseWeight (m + 1)) := by
  set r := k + (m + 1) with hr
  set W := ∏ p ∈ univ.filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2),
    2 * Real.sin (Real.pi * (((r : ℝ)⁻¹ • fun i => (staircaseWeight (m + 1) i : ℝ)) p.1 -
      ((r : ℝ)⁻¹ • fun i => (staircaseWeight (m + 1) i : ℝ)) p.2))
  have hW : weylSine ((r : ℝ)⁻¹ • fun i => (staircaseWeight (m + 1) i : ℝ)) = (W : ℂ) :=
    (Complex.ofReal_prod _ _).symm
  have hpos : 0 ≤ W := by
    refine prod_nonneg fun p hp => mul_nonneg zero_le_two ?_
    have hlt := Fin.lt_def.1 (mem_filter.1 hp).2
    have h2 := p.2.isLt
    have hd : (staircaseWeight (m + 1) p.1 : ℝ) - staircaseWeight (m + 1) p.2 =
        (((p.2 : ℕ) : ℝ) - ((p.1 : ℕ) : ℝ)) := by
      simp only [staircaseWeight]
      push_cast
      ring
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, hd]
    have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have h0 : (0 : ℝ) ≤ ((p.2 : ℕ) : ℝ) - (p.1 : ℕ) := sub_nonneg.2 (by exact_mod_cast hlt.le)
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (mul_le_of_le_one_right Real.pi_pos.le ?_)
    rw [inv_mul_le_one₀ hr0]
    have : ((p.2 : ℕ) : ℝ) ≤ r := by exact_mod_cast (by omega : (p.2 : ℕ) ≤ r)
    linarith [(Nat.cast_nonneg (p.1 : ℕ) : (0 : ℝ) ≤ _)]
  rw [levelPairing_staircase_eq_weylSine, hW, norm_mul, norm_pow, norm_neg, Complex.norm_I,
    one_pow, one_mul, Complex.norm_real, Real.norm_of_nonneg hpos, ← mul_assoc, ← mul_pow]
  simp

variable {s : ℕ}

/-- The value of the model as a sum over the weights of the centre of products of vectors of
chains, with the powers of the pairing of the staircase with itself cleared. -/
theorem suModelValue_mul (h : ℕ) (hs : 2 ≤ s + 2 * h) (cs : Fin s → List ℤ)
    (ht : ∀ i t, t <:+ cs i → chainMatrix t 0 0 ≠ 0) :
    suModelValue (m + 1) k (List.ofFn cs) h *
        (levelPairing (k + (m + 1)) (staircaseWeight (m + 1)) (staircaseWeight (m + 1)) ^
            (∑ i, (cs i).length + 2 + 2 * h) *
          (((m + 1 : ℕ) : ℂ) ^ m * (k + (m + 1) : ℕ)) ^ (∑ i, (cs i).length)) =
      ((∑ a ∈ levelWeights (m + 1) k, suQuantumDimension (m + 1) k a ^ 2) *
          levelPairing (k + (m + 1)) (staircaseWeight (m + 1)) (staircaseWeight (m + 1)) ^ 2) ^
            (2 * h) *
        expPiI (-(tracelessForm (staircaseWeight (m + 1)) (staircaseWeight (m + 1)) *
          (∑ i, (cs i).sum : ℤ)) / (k + (m + 1) : ℕ)) *
        ∑ a ∈ levelWeights (m + 1) k,
          (∏ i, chainVector m (cs i) (k + (m + 1)) (levelVector a)) /
            levelPairing (k + (m + 1)) (levelVector a) (staircaseWeight (m + 1)) ^
              (s + 2 * h - 2) := by
  set r := k + (m + 1) with hr
  set δ := staircaseWeight (m + 1) with hδ
  set D₀ := levelPairing r δ δ with hD
  set R := ((m + 1 : ℕ) : ℂ) ^ m * (r : ℂ)
  set T := ∑ a ∈ levelWeights (m + 1) k, suQuantumDimension (m + 1) k a ^ 2
  set E := expPiI (-(tracelessForm δ δ * (∑ i, (cs i).sum : ℤ)) / r) with hE
  have hD₀ : D₀ ≠ 0 := levelPairing_staircase_self_ne_zero
  rw [suModelValue, sum_mul, mul_sum]
  refine sum_congr rfl fun (a : Fin m → ℕ) ha => ?_
  rw [List.map_ofFn, List.prod_ofFn]
  simp only [Function.comp_apply, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  have hP : (∏ i, suChainValue (m + 1) k (cs i) a) *
      (D₀ ^ (∑ i, (cs i).length + s) * R ^ (∑ i, (cs i).length)) =
      E * ∏ i, chainVector m (cs i) r (levelVector a) := by
    have := prod_congr rfl fun i (_ : i ∈ univ) => suChainValue_mul (k := k) (ht i) a
    rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum,
      prod_pow_eq_pow_sum, sum_add_distrib, prod_expPiI] at this
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, ← hr, ← hδ,
      ← hD] at this
    rw [this, hE]
    congr 2
    push_cast
    rw [mul_sum, ← sum_neg_distrib, sum_div]
  generalize ∏ i, suChainValue (m + 1) k (cs i) a = P at hP ⊢
  generalize ∏ i, chainVector m (cs i) r (levelVector a) = V at hP ⊢
  generalize ∑ i, (cs i).length = L at hP ⊢
  obtain ⟨d, hd⟩ : ∃ d, s + 2 * h = d + 2 := ⟨s + 2 * h - 2, by omega⟩
  rw [show s + 2 * h - 2 = d by omega]
  have key : ∀ u T R : ℂ, u ≠ 0 → u ^ 2 * (T / u) ^ (2 * h) * (P / u ^ s) *
      (D₀ ^ (L + 2 + 2 * h) * R ^ L) =
      (T * D₀ ^ 2) ^ (2 * h) * (P * (D₀ ^ (L + s) * R ^ L)) / (u * D₀) ^ d := fun u T R hu => by
    calc _ = T ^ (2 * h) * P * R ^ L * (u ^ 2 * D₀ ^ (L + 2 + 2 * h)) / (u ^ (2 * h) * u ^ s) := by
          rw [div_pow]
          field_simp
      _ = T ^ (2 * h) * P * R ^ L * (u ^ 2 * D₀ ^ (L + 2 + 2 * h)) / (u ^ d * u ^ 2) := by
          rw [← pow_add, ← pow_add, show 2 * h + s = d + 2 by omega]
      _ = T ^ (2 * h) * P * R ^ L * D₀ ^ (L + 2 + 2 * h + d) / (u * D₀) ^ d := by
          rw [pow_add D₀ _ d, mul_pow]
          field_simp
      _ = _ := by
          rw [show L + 2 + 2 * h + d = 2 * (2 * h) + (L + s) by omega, pow_add, pow_mul]
          ring
  rw [key _ _ _ (suQuantumDimension_ne_zero ha), hP, suQuantumDimension_eq, ← hr, ← hδ, ← hD,
    div_mul_cancel₀ _ hD₀, mul_div_assoc', ← mul_assoc]

end CartanDatum

/-- A power of `√r` is a half power. -/
theorem sqrt_zpow_eq_halfPower {r : ℕ} (x : ℤ) :
    (Real.sqrt r : ℂ) ^ x = halfPower x r := by
  rw [halfPower, Real.sqrt_eq_rpow, ← Complex.ofReal_zpow]
  congr 1
  rw [← Real.rpow_intCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  ring_nf

namespace SpatialFramedLink

open CartanDatum

/-- In Witten's normalisation the value of the model link is a power of `√r`, an exponential in
`1 / r` and the lattice sum of the sectors. -/
theorem exists_wittenSUFactor_mul_eq_latticeSum {m s : ℕ} [NeZero m] (h : ℕ)
    (p : Fin s → ℕ) (q : Fin s → ℤ) (hs : 3 ≤ s + 2 * h) (hp : ∀ i, 0 < p i)
    (he : ∑ i, (q i : ℚ) / p i = 0) (cs : Fin s → List ℤ)
    (ht : ∀ i t, t <:+ cs i → chainMatrix t 0 0 ≠ 0)
    (hcol : ∀ i, (chainMatrix (cs i) 0 0).natAbs = p i ∧
      (chainMatrix (cs i) 0 0).sign * chainMatrix (cs i) 1 0 = q i)
    {L : SpatialFramedLink} (hnum : L.numComponents = seifertStrands (List.ofFn cs) h)
    (hval : ∀ k : ℕ, (typeA m).IsLinkColourValue (suLevelRoot (m + 1) k) L
      (fun _ => levelColour (m + 1) k) (suModelValue (m + 1) k (List.ofFn cs) h)) :
    ∃ (C a : ℂ) (x : ℤ), ∀ (k : ℕ) (y : ℂ),
      L.IsKirbyColourValue (typeA m) (suLevelRoot (m + 1) k) (levelColour (m + 1) k) y →
        L.wittenSUFactor (m + 1) k * y = C * halfPower x (k + (m + 1)) *
          Complex.exp (a / ((k + (m + 1) : ℕ) : ℂ)) *
          SeifertSumData.latticeSum (fun j : Fin (m + 1) =>
            SeifertSumData.sector (m + 1) h p q (Nat.le_of_succ_le hs) j) (k + (m + 1)) := by
  obtain ⟨C₁, κ, -, hchain⟩ := exists_sum_levelWeights_chainVector_eq_latticeSum p q h
    (Nat.le_of_succ_le hs) hp he (Or.inl (by omega)) cs ht hcol
  set Len := ∑ i, (cs i).length
  have hN : L.numComponents = 1 + Len + 2 * h := by
    rw [hnum, seifertStrands, List.length_flatten, List.map_ofFn,
      List.sum_ofFn]
    rfl
  have hσ : L.sigmaPos + L.sigmaNeg ≤ L.numComponents := by
    have := QuadraticForm.sigPos_add_sigNeg_add_radical
      (Q := IntegralForm.realForm L.linkingMatrix)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    simp only [SpatialFramedLink.sigmaPos, SpatialFramedLink.sigmaNeg]
    omega
  set sp := L.sigmaPos
  set sn := L.sigmaNeg
  set δ := staircaseWeight (m + 1) with hδ
  set θ : ℂ := Complex.I ^ (univ.filter fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2).card
  set sq : ℂ := ((Real.sqrt (m + 1 : ℕ) : ℝ) : ℂ)
  set c : ℤ → ℂ := fun ε => (if ε = 1 then 1 else
    (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (m + 1))) : ℂ)) * sq *
      Complex.exp (Real.pi * Complex.I / 4 * (ε * m : ℤ))
  set η : ℚ := κ - tracelessForm δ δ * (∑ i, (cs i).sum : ℤ) +
    3 * tracelessForm δ δ * ((sp : ℤ) - sn : ℤ)
  refine ⟨(θ / sq) ^ (1 + (L.numComponents - (sp + sn))) / (c 1 ^ sp * c (-1) ^ sn) *
    (sq / θ) ^ (4 * h) / (((m + 1 : ℕ) : ℂ) ^ m) ^ Len * C₁,
    Real.pi * Complex.I * (η : ℂ), 2 * (h : ℤ) * m - 2 * m - 2, fun k y hy => ?_⟩
  obtain ⟨y', u, hy', hu, rfl⟩ := hy
  rw [hy'.unique (hval k)]
  set r := k + (m + 1) with hr
  set D₀ := levelPairing r δ δ with hD
  set w : ℂ := ((Real.sqrt r : ℝ) : ℂ)
  have hr0 : 0 < r := by omega
  have hD₀ : D₀ ≠ 0 := levelPairing_staircase_self_ne_zero
  have hθ : θ ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hsq : sq ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by exact_mod_cast m.succ_pos)).ne'
  have hw : w ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by exact_mod_cast hr0)).ne'
  have hrw : (r : ℂ) = w ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  -- the curls and the scale
  have hu' : ∀ ε : ℤˣ, u ε = c ε * w ^ m *
      expPiI (-(3 * ((ε : ℤ) : ℚ) * tracelessForm δ δ) / r) / D₀ := fun ε => by
    obtain ⟨-, v, hv, e⟩ := (hu ε).2
    obtain ⟨-, v', hv', e'⟩ := isColourValue_curl_levelColour (m := m) (k := k) ε
    have huniq : u ε = ∑ a ∈ levelWeights (m + 1) k,
        suTwistValue (m + 1) k a ^ (ε : ℤ) * suQuantumDimension (m + 1) k a ^ 2 := by
      rw [e, e']
      exact sum_congr rfl fun g hg =>
        congrArg _ ((hv g hg).unique TypeA.isFiniteType (hv' g hg))
    rw [huniq, sum_twist_mul_dimension_sq_eq]
    simp only [c, sq, w, D₀, δ, ← hr, Units.val_eq_one]
  have hscale : ((levelScale (m + 1) k : ℝ) : ℂ) = θ * D₀ / (sq * w ^ m) := by
    rw [levelScale_eq, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      norm_levelPairing_staircase_self]
  -- the sum over the weights
  have hsum := hchain k r hr
  rw [← mul_sum] at hsum
  have hmodel := suModelValue_mul (m := m) (k := k) h (Nat.le_of_succ_le hs) cs ht
  have hT : (((levelScale (m + 1) k : ℝ) : ℂ))⁻¹ ^ 2 * D₀ ^ 2 = (sq / θ) ^ 2 * w ^ (2 * m) := by
    rw [hscale]
    field_simp
    ring
  simp only [← hr, ← hδ, ← hD, sum_suQuantumDimension_sq, hT] at hmodel
  rw [mul_pow ((sq / θ) ^ 2), ← pow_mul, ← pow_mul] at hmodel
  set E := expPiI (-(tracelessForm δ δ * (∑ i, (cs i).sum : ℤ)) / r)
  set F : ℤ → ℂ := fun ε => expPiI (-(3 * (ε : ℚ) * tracelessForm δ δ) / r) with hFdef
  have hF : ∀ ε, F ε ≠ 0 := fun ε => Complex.exp_ne_zero _
  have hEF : expPiI (η / r) * (F 1 ^ sp * F (-1) ^ sn) = E * expPiI (κ / r) := by
    simp only [E, F, η, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul, nsmul_eq_mul]
    push_cast
    ring_nf
  have hη : Complex.exp (Real.pi * Complex.I * (η : ℂ) / ((r : ℕ) : ℂ)) = expPiI (η / r) := by
    rw [expPiI_apply]
    push_cast
    ring_nf
  have hc : ∀ ε, c ε ≠ 0 := fun ε => by
    refine mul_ne_zero (mul_ne_zero ?_ hsq) (Complex.exp_ne_zero _)
    split_ifs
    · exact one_ne_zero
    · exact Int.cast_ne_zero.2 (Units.ne_zero _)
  have hn : ((m + 1 : ℕ) : ℂ) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 m.succ_ne_zero)
  have hx : w ^ (2 * (h : ℤ) * m - 2 * m - 2) =
      w ^ (2 * m * (2 * h) + (m + 2) * Len) / w ^ (m * (Len + 2 + 2 * h) + 2 * Len + 2) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hw]
    congr 1
    push_cast
    ring
  rw [wittenSUFactor, hscale, hu' 1, hu' (-1), hη, ← sqrt_zpow_eq_halfPower, hx, hN]
  simp only [show L.sigmaPos = sp from rfl, show L.sigmaNeg = sn from rfl]
  simp only [Units.val_one, Units.val_neg, ← congrFun hFdef]
  obtain ⟨ν, hν⟩ : ∃ ν, 1 + Len + 2 * h = ν + (sp + sn) := ⟨_, (Nat.sub_add_cancel (hN ▸ hσ)).symm⟩
  rw [show 1 + Len + 2 * h - (sp + sn) = ν by omega]
  have hM : Len + 2 + 2 * h = 1 + ν + sp + sn := by omega
  set S := ∑ a ∈ levelWeights (m + 1) k, (∏ i, chainVector m (cs i) r (levelVector a)) /
    levelPairing r (levelVector a) δ ^ (s + 2 * h - 2)
  generalize suModelValue (m + 1) k (List.ofFn cs) h = Y at hmodel ⊢
  generalize SeifertSumData.latticeSum (fun j : Fin (m + 1) =>
    SeifertSumData.sector (m + 1) h p q (Nat.le_of_succ_le hs) j) r = Z at hsum ⊢
  have hY : Y = (sq / θ) ^ (4 * h) * w ^ (2 * m * (2 * h)) * E * S /
      (D₀ ^ (Len + 2 + 2 * h) * (((m + 1 : ℕ) : ℂ) ^ m * w ^ 2) ^ Len) := by
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ hD₀)
      (pow_ne_zero _ (mul_ne_zero hn (pow_ne_zero _ hw)))), ← hrw,
      show 4 * h = 2 * (2 * h) by ring]
    exact hmodel
  have hS : S = C₁ * w ^ ((m + 2) * Len) * expPiI (κ / r) * Z / w ^ 2 := by
    rw [eq_div_iff (pow_ne_zero _ hw), ← hrw, mul_comm S]
    exact hsum
  rw [hY, hS, show E = expPiI (η / r) * (F 1 ^ sp * F (-1) ^ sn) / expPiI (κ / r) from
    (eq_div_iff (Complex.exp_ne_zero _)).2 hEF.symm, hM]
  have hK : expPiI (κ / r) ≠ 0 := Complex.exp_ne_zero _
  have h1 := hF 1
  have h2 := hF (-1)
  have h3 := hc 1
  have h4 := hc (-1)
  generalize F 1 = F₁ at *
  generalize F (-1) = F₂ at *
  generalize c 1 = c₁ at *
  generalize c (-1) = c₂ at *
  generalize expPiI (η / r) = e₁
  generalize expPiI (κ / r) = e₂ at hK ⊢
  generalize ((m + 1 : ℕ) : ℂ) ^ m = M at hn ⊢
  clear_value θ sq w D₀ Len sp sn
  simp only [div_pow, mul_pow, pow_add, ← pow_mul]
  field_simp
  ring

end SpatialFramedLink

open CartanDatum in
/-- The invariant of a manifold presented by a link with the value of the model is eventually a
power of `√r`, an exponential in `1 / r` and the lattice sum of the sectors. -/
theorem ClosedOrientedManifold.exists_eventually_eq_latticeSum (M : ClosedOrientedManifold 3)
    {m s : ℕ} [NeZero m] (h : ℕ) (p : Fin s → ℕ) (q : Fin s → ℤ) (hs : 3 ≤ s + 2 * h)
    (hp : ∀ i, 0 < p i) (he : ∑ i, (q i : ℚ) / p i = 0) (cs : Fin s → List ℤ)
    (ht : ∀ i t, t <:+ cs i → chainMatrix t 0 0 ≠ 0)
    (hcol : ∀ i, (chainMatrix (cs i) 0 0).natAbs = p i ∧
      (chainMatrix (cs i) 0 0).sign * chainMatrix (cs i) 1 0 = q i)
    {L : SpatialFramedLink} (hL : M.IsPresentedBy L)
    (hnum : L.numComponents = seifertStrands (List.ofFn cs) h)
    (hval : ∀ k : ℕ, (typeA m).IsLinkColourValue (suLevelRoot (m + 1) k) L
      (fun _ => levelColour (m + 1) k) (suModelValue (m + 1) k (List.ofFn cs) h))
    {Z : ℕ → ℂ} (hZ : ∀ k : ℕ, 1 ≤ k → M.IsWittenSUInvariant (m + 1) k (Z k)) :
    ∃ (C a : ℂ) (x : ℤ), ∀ᶠ k in Filter.atTop, Z k = C * halfPower x (k + (m + 1)) *
      Complex.exp (a / ((k + (m + 1) : ℕ) : ℂ)) *
      SeifertSumData.latticeSum (fun j : Fin (m + 1) =>
        SeifertSumData.sector (m + 1) h p q (Nat.le_of_succ_le hs) j) (k + (m + 1)) := by
  obtain ⟨C, a, x, hC⟩ := SpatialFramedLink.exists_wittenSUFactor_mul_eq_latticeSum h p q hs hp he
    cs ht hcol hnum hval
  refine ⟨C, a, x, Filter.eventually_atTop.2 ⟨1, fun k hk => ?_⟩⟩
  have hy : L.IsKirbyColourValue (typeA m) (suLevelRoot (m + 1) k) (levelColour (m + 1) k) _ :=
    ⟨_, _, hval k, fun ε => ⟨sum_twist_mul_dimension_sq_ne_zero (m := m) (k := k) ε,
      isColourValue_curl_levelColour ε⟩, rfl⟩
  rw [(hZ k hk).2 L _ hL hy]
  exact hC k _ hy

end Canon
