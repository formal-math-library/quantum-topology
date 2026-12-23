import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.Gluing
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.Module
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.Quantization
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.Tools

/-!
# The local piece

A small projection that quantises an almost invariant module supported below a projection `R` is
moved into a deeper relative commutant, and the supports of the module are packed there. The
resulting partial isometry below `R` intertwines the elements that almost preserve the module with
elements of that relative commutant, so it is a piece.

## Main results

* `Canon.Subfactor.PopaClassification.IsAmenableTunnel.exists_intertwiner`
* `Canon.Subfactor.PopaClassification.isPiece_of_intertwiner`
* `Canon.Subfactor.PopaClassification.IsAmenableTunnel.exists_piece`
-/

noncomputable section

universe u

namespace Canon.Subfactor.PopaClassification

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {S : ℕ → Subfactor M} {e : ℕ → M} {lam : ℝ}

/-- Elements of a relative commutant are independent of the deeper algebra for the trace. -/
theorem tr_mul_of_mem_relComm {i n : ℕ} {a b : M} (ha : a ∈ relComm S i n) (hb : b ∈ S n) :
    tr (a * b) = tr a * tr b := by
  rw [mem_relComm_iff] at ha
  set E := (S n).condExp a with hE
  have hc : E ∈ Set.center (S n) := Semigroup.mem_center_iff.2 fun y => by
    rw [hE, ← condExp_mul_left, ← condExp_mul_right, ha.2 y y.2]
  rw [IIOneFactor.center_eq] at hc
  obtain ⟨c, hc⟩ := hc
  have hcM : (E : M) = c • 1 := by
    rw [← hc, Algebra.algebraMap_eq_smul_one]; rfl
  have htra : tr a = c := by
    rw [← (S n).trace_condExp a, ← hE, hcM, map_smul, tr_one, smul_eq_mul, mul_one]
  have := (S n).trace_mul_condExp ⟨b, hb⟩ a
  rw [← hE, hcM, mul_smul_comm, mul_one, map_smul, smul_eq_mul] at this
  rw [tr_mul_comm, htra, ← this]

/-- Deep relative commutants contain projections of any given trace, up to a given error. -/
theorem IsAmenableTunnel.exists_projection_trace (h : IsAmenableTunnel S e lam) (n : ℕ) {t σ : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hσ : 0 < σ) :
    ∃ L ≥ n, ∃ q ∈ relComm S n L, IsStarProjection q ∧
      t - σ ≤ (tr q).re ∧ (tr q).re ≤ t := by
  classical
  obtain ⟨L, hL, r, q, hq, horth, hsum⟩ := h.small n σ hσ
  refine ⟨L, hL, ?_⟩
  set P : ℕ → M := fun s => ∑ k ∈ Finset.univ.filter fun k : Fin r => (k : ℕ) < s, q k with hP
  have hmem : ∀ s, P s ∈ relComm S n L := fun s => sum_mem fun k _ => (hq k).1
  have hproj : ∀ s, IsStarProjection (P s) := fun s => by
    refine ⟨?_, isSelfAdjoint_sum _ fun k _ => (hq k).2.1.isSelfAdjoint⟩
    rw [IsIdempotentElem, hP, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_eq_single_of_mem k hk fun b _ hb => horth k b hb.symm,
      (hq k).2.1.isIdempotentElem.eq]
  have hex : ∃ s, s ≤ r ∧ (tr (P s)).re ≤ t ∧ (s = r ∨ t < (tr (P (s + 1))).re) := by
    by_contra hc
    push Not at hc
    have : ∀ s, s ≤ r → (tr (P s)).re ≤ t := by
      intro s
      induction s with
      | zero => exact fun _ => by simp [hP, ht]
      | succ s ih => exact fun hs => (hc s (by omega) (ih (by omega))).2
    exact (hc r le_rfl (this r le_rfl)).1 rfl
  obtain ⟨s, hs, hle, hnext⟩ := hex
  refine ⟨P s, hmem s, hproj s, ?_, hle⟩
  rcases eq_or_lt_of_le hs with rfl | hsr
  · have : P s = 1 := by rw [← hsum, hP]; simp
    rw [this, tr_one, Complex.one_re]; linarith
  · have hlt := hnext.resolve_left hsr.ne
    have hsplit : P (s + 1) = q ⟨s, hsr⟩ + P s := by
      simp only [hP]
      rw [← Finset.sum_insert (by simp)]
      exact Finset.sum_congr (Finset.ext fun k => by simp [Fin.ext_iff]; omega) fun _ _ => rfl
    rw [hsplit, map_add, Complex.add_re] at hlt
    linarith [(hq ⟨s, hsr⟩).2.2]

/-- On elements of `S (i + 1)` the expectations onto `relComm S (i + 1) n` and `relComm S i n`
agree. -/
theorem isTraceExpectation_relComm (hS : ∀ j, (S (j + 1) : Set M) ⊆ S j) {i n : ℕ}
    (hin : i + 1 ≤ n) {y b : M} (hy : y ∈ S (i + 1)) (hb : b ∈ relComm S (i + 1) n)
    (h : ∀ z ∈ relComm S (i + 1) n, tr (z * b) = tr (z * y)) :
    IsTraceExpectation tr (relComm S i n) y b := by
  refine ⟨relComm_le_relComm hS i.le_succ le_rfl hb, fun z hz => ?_⟩
  have hzE : ((S (i + 1)).condExp z : M) ∈ relComm S (i + 1) n := by
    rw [mem_relComm_iff] at hz ⊢
    refine ⟨((S (i + 1)).condExp z).2, fun w hw => ?_⟩
    have hw' : w ∈ S (i + 1) :=
      antitone_nat_of_succ_le (f := fun j => (S j : Set M)) hS hin hw
    have h1 := congrArg Subtype.val ((S (i + 1)).condExp_mul_left ⟨w, hw'⟩ z)
    have h2 := congrArg Subtype.val ((S (i + 1)).condExp_mul_right z ⟨w, hw'⟩)
    simp only [MulMemClass.coe_mul] at h1 h2
    rw [← h1, ← h2, hz.2 w hw]
  have hmove : ∀ w ∈ S (i + 1), tr (z * w) = tr (((S (i + 1)).condExp z : M) * w) :=
    fun w hw => by
      rw [tr_mul_comm z, ← (S (i + 1)).trace_mul_condExp ⟨w, hw⟩ z, tr_mul_comm]
  rw [hmove b (mem_relComm_iff.1 hb).1, hmove y hy, h _ hzE]

omit [IIOneFactor M] in
/-- Among projections of trace `t` averaging to a scalar, one is good both for a given error and
for given elements on the left. -/
theorem exists_good_projection {c : ℕ} (hc : c ≠ 0) {t δ₁ B : ℝ} (ht : 0 < t) (hδ₁ : 0 < δ₁)
    (hB : 0 < B) {q : Fin c → M} (hq : ∀ j, IsStarProjection (q j))
    (hsum : ∑ j, q j = ((c * t : ℝ) : ℂ) • 1) (err : Fin c → ℝ) (herr0 : ∀ j, 0 ≤ err j)
    (herr : ∑ j, err j ≤ δ₁ * (c * t)) {ι : Type*} (s : Finset ι) (z : ι → M)
    (hz : ∑ k ∈ s, ‖toL2 (z k)‖ ^ 2 ≤ B) :
    ∃ j, err j ≤ 2 * δ₁ * t ∧ ∑ k ∈ s, ‖toL2 (q j * star (z k))‖ ^ 2 ≤ 2 * B * t := by
  have haverage : ∀ w : M, ∑ j, ‖toL2 (q j * star w)‖ ^ 2 = c * t * ‖toL2 w‖ ^ 2 := fun w => by
    have hterm : ∀ j, ‖toL2 (q j * star w)‖ ^ 2 = (tr (w * q j * star w)).re := fun j => by
      rw [norm_toL2_sq, star_mul, star_star, (hq j).isSelfAdjoint.star_eq,
        show w * q j * (q j * star w) = w * (q j * q j) * star w by simp only [mul_assoc],
        (hq j).isIdempotentElem.eq]
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Complex.re_sum, ← map_sum, ← Finset.sum_mul,
      ← Finset.mul_sum, hsum, mul_smul_comm, mul_one, smul_mul_assoc, map_smul, smul_eq_mul,
      Complex.re_ofReal_mul, ← norm_toL2_star w, norm_toL2_sq, star_star]
  set err' := fun j => ∑ k ∈ s, ‖toL2 (q j * star (z k))‖ ^ 2 with herr'
  have h2 : ∑ j, err' j ≤ c * t * B := by
    simp only [herr']
    rw [Finset.sum_comm, Finset.sum_congr rfl fun k _ => haverage (z k), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hz (by positivity)
  have : NeZero c := ⟨hc⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le (s := Finset.univ)
    (f := fun j => err j / δ₁ + err' j / B) (g := fun _ : Fin c => 2 * t)
    Finset.univ_nonempty (by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, show (c : ℝ) * (2 * t) = c * t + c * t
          by ring]
      refine add_le_add ((div_le_iff₀ hδ₁).2 ?_) ((div_le_iff₀ hB).2 h2)
      linarith)
  have h1 : 0 ≤ err j / δ₁ := div_nonneg (herr0 j) hδ₁.le
  have h3 : 0 ≤ err' j / B := div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) hB.le
  have e1 := (div_le_iff₀ hδ₁).1 (show err j / δ₁ ≤ 2 * t by linarith)
  have e2 := (div_le_iff₀ hB).1 (show err' j / B ≤ 2 * t by linarith)
  exact ⟨j, by linarith, by simp only [herr'] at e2; linarith⟩

/-- A partial isometry with range in a relative commutant that intertwines a set and its adjoints
with that relative commutant, up to `ε`, is a piece of the set. -/
theorem isPiece_of_intertwiner (hS : ∀ j, (S (j + 1) : Set M) ⊆ S j) {i N : ℕ} (hN : i + 1 ≤ N)
    {W : M} (hW : W ∈ S (i + 1)) (hP : W * star W ∈ relComm S (i + 1) N)
    (hPp : IsStarProjection (W * star W)) {F : Finset M} {δ ε : ℝ}
    (hεδ : 16 * ε ^ 2 ≤ δ * (tr (W * star W)).re)
    (hF : ∀ x ∈ F, (∃ A ∈ relComm S i N, ‖toL2 (x * star W - star W * A)‖ ≤ ε) ∧
      ∃ A ∈ relComm S i N, ‖toL2 (star x * star W - star W * A)‖ ≤ ε) :
    IsPiece S i F δ W := by
  refine ⟨hW, N, hN, hP, hPp, fun x hx => ?_⟩
  obtain ⟨⟨a, ha, ha1⟩, a', -, ha'⟩ := hF x hx
  have hε : 0 ≤ ε := (norm_nonneg _).trans ha1
  have hW1 : ‖W‖ ≤ 1 :=
    norm_le_one_of_isStarProjection_star_mul_self (isStarProjection_star_mul_self hPp)
  have hW1' : ‖star W‖ ≤ 1 := by rwa [norm_star]
  set P := W * star W with hPdef
  have hPW : P * W = W := mul_star_mul_self_of_isStarProjection hPp
  have hWP : star W * P = star W := by
    simpa [hPp.isSelfAdjoint.star_eq] using congrArg star hPW
  have hone : ‖(1 : M)‖ ≤ 1 := (IsStarProjection.one M).norm_le
  have hb1 : ‖toL2 (W * x * star W - P * a)‖ ≤ ε := by
    rw [show W * x * star W - P * a = W * (x * star W - star W * a) * 1 by
      simp only [hPdef, mul_sub, mul_one, mul_assoc]]
    exact (norm_toL2_mul_mul_le hW1 hone _).trans ha1
  have ha'1 : ‖toL2 (W * x - star a' * W)‖ ≤ ε := by
    rwa [← norm_toL2_star, star_sub, star_mul, star_mul, star_star]
  have hb2 : ‖toL2 (W * x * star W - star a' * P)‖ ≤ ε := by
    rw [show W * x * star W - star a' * P = 1 * (W * x - star a' * W) * star W by
      simp only [hPdef, sub_mul, one_mul, mul_assoc]]
    exact (norm_toL2_mul_mul_le hone hW1' _).trans ha'1
  have hsq : ∀ z : M, ‖toL2 z‖ ≤ 4 * ε → twoNorm z ^ 2 ≤ δ * (tr P).re := fun z hz => by
    rw [← norm_toL2]
    nlinarith [norm_nonneg (toL2 z)]
  refine ⟨hsq _ ?_, P * a, mul_mem (relComm_le_relComm hS i.le_succ le_rfl hP) ha,
    hsq _ (hb1.trans (by linarith))⟩
  have e1 : star W * (P * a * P) * W = star W * a * W :=
    calc _ = star W * P * a * (P * W) := by simp only [mul_assoc]
      _ = _ := by rw [hWP, hPW]
  have e2 : star W * (P * (star a' * P)) * W = star W * (star a' * W) :=
    calc _ = star W * P * (star a' * (P * W)) := by simp only [mul_assoc]
      _ = _ := by rw [hWP, hPW]
  have e3 : star W * (W * x * star W * P) * W = star W * (P * (W * x * star W)) * W :=
    calc _ = star W * (W * x * (star W * P)) * W := by simp only [mul_assoc]
      _ = star W * (P * W * x * star W) * W := by rw [hWP, hPW]
      _ = _ := by simp only [mul_assoc]
  have hsplit : x * (star W * W) - star W * W * x =
      (1 : M) * (x * star W - star W * a) * W +
      star W * ((P * a - W * x * star W) * P) * W +
      star W * (P * (W * x * star W - star a' * P)) * W +
      -(star W * (W * x - star a' * W) * 1) := by
    simp only [sub_mul, mul_sub, e1, e2, e3, one_mul, mul_one]
    simp only [mul_assoc]
    abel
  rw [hsplit, map_add, map_add, map_add, map_neg]
  refine (norm_add_le _ _).trans ((add_le_add norm_add₃_le (norm_neg _).le).trans ?_)
  have k1 := (norm_toL2_mul_mul_le hone hW1 (x * star W - star W * a)).trans ha1
  have k2 : ‖toL2 (star W * ((P * a - W * x * star W) * P) * W)‖ ≤ ε :=
    (norm_toL2_mul_mul_le hW1' hW1 _).trans ((norm_toL2_mul_le' _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hPp.norm_le).trans
        (by rwa [map_sub, norm_sub_rev, ← map_sub])))
  have k3 : ‖toL2 (star W * (P * (W * x * star W - star a' * P)) * W)‖ ≤ ε :=
    (norm_toL2_mul_mul_le hW1' hW1 _).trans ((norm_toL2_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hPp.norm_le).trans hb2))
  have k4 := (norm_toL2_mul_mul_le hW1' hone (W * x - star a' * W)).trans ha'1
  linarith

/-- Transport of a quantised module below `R`: for a small projection `q` that compresses the
inner products of the module to their expectations up to `ζ`, a partial isometry below `R` onto a
projection of a deeper relative commutant intertwines the elements that almost preserve the module
with elements of that relative commutant. -/
theorem IsAmenableTunnel.exists_intertwiner (h : IsAmenableTunnel S e lam) {i : ℕ} (hi : Even i)
    (hi2 : 2 ≤ i) {n D : ℕ} {p x : Fin D → M} {R : M} (hn : i + 1 ≤ n) (hR : R ∈ S (i + 1))
    (hRp : IsStarProjection R)
    (hp : ∀ j, p j ∈ relComm S (i + 1) n ∧ IsStarProjection (p j) ∧ x j ∈ S (i + 1) ∧
      x j * p j = x j ∧ R * x j = x j)
    {q : M} (hq : q ∈ S n) (hqp : IsStarProjection q) {t ζ : ℝ} (htq : (tr q).re = t)
    (htR : t * ∑ j, (tr (p j)).re ≤ (tr R).re) (hζ : 0 < ζ)
    (herr : ∀ j k,
      ‖toL2 (q * (star (x j) * x k) * q - (if j = k then p j else 0) * q)‖ ≤ ζ) :
    ∃ N, i + 1 ≤ N ∧ ∃ W ∈ S (i + 1), W * R = W ∧ W * star W ∈ relComm S (i + 1) N ∧
      IsStarProjection (W * star W) ∧
      t * ∑ j, (tr (p j)).re - 2 * (D : ℝ) * ζ ^ 2 ≤ (tr (W * star W)).re ∧
      ∀ (u : M) (a : Fin D → Fin D → M),
        (∀ k j, a k j ∈ relComm S i n ∧ p k * a k j = a k j) →
        ∃ A ∈ relComm S i N, ‖toL2 (u * star W - star W * A)‖ ≤
          √(∑ j, ‖toL2 (q * star (u * x j - ∑ k, x k * a k j))‖ ^ 2) +
            (∑ j, ∑ k, ‖x k‖ * ‖a k j‖ + (‖u‖ + ∑ j, ∑ k, ‖a k j‖) * (D : ℝ) ^ 2) * ζ := by
  classical
  have hle : ∀ {r : M}, IsStarProjection r → (tr r).re ≤ 1 := fun {r} hr => by
    have h1 := tr_re_isStarProjection hr.one_sub
    rw [map_sub, tr_one, Complex.sub_re, Complex.one_re] at h1
    nlinarith [sq_nonneg ‖toL2 (1 - r)‖]
  have hanti : ∀ {a b}, a ≤ b → (S b : Set M) ⊆ S a := fun hab =>
    antitone_nat_of_succ_le (f := fun j => (S j : Set M)) h.antitone hab
  have ht0 : 0 ≤ t := htq ▸ (tr_re_isStarProjection hqp).symm ▸ sq_nonneg _
  obtain ⟨L, hL, q', hq', hq'p, hq'lo, hq'hi⟩ :=
    h.exists_projection_trace n ht0 (htq ▸ hle hqp) (pow_pos hζ 2)
  have hq'S : q' ∈ S n := (mem_relComm_iff.1 hq').1
  obtain ⟨v, hv, hvv, hvq, -⟩ := exists_partialIsometry_polar_le (S n) (T := 0) (zero_mem _) hq'S
    hq'p (mul_zero _) hq hqp (zero_mul _) (htq ▸ hq'hi)
  have hqv : q * star v = star v := by
    simpa [hqp.isSelfAdjoint.star_eq] using congrArg star hvq
  have hq'v : q' * v = v := by
    rw [← hvv]; exact mul_star_mul_self_of_isStarProjection (hvv ▸ hq'p)
  have hvq' : star v * q' = star v := by
    simpa [hq'p.isSelfAdjoint.star_eq] using congrArg star hq'v
  have hv1 : ‖v‖ ≤ 1 :=
    norm_le_one_of_isStarProjection_star_mul_self (isStarProjection_star_mul_self (hvv ▸ hq'p))
  -- the supports moved down
  have hcomm : ∀ j, ∀ y ∈ S n, y * p j = p j * y := fun j => (mem_relComm_iff.1 (hp j).1).2
  have hPj : ∀ j, p j * q' ∈ relComm S (i + 1) L ∧ IsStarProjection (p j * q') := fun j =>
    ⟨mul_mem (relComm_le_relComm h.antitone le_rfl hL (hp j).1)
      (relComm_le_relComm h.antitone hn le_rfl hq'),
      (hp j).2.1.mul hq'p (hcomm j q' hq'S).symm⟩
  have htrPj : ∀ j, (tr (p j * q')).re = (tr (p j)).re * (tr q').re := fun j => by
    rw [tr_mul_of_mem_relComm (hp j).1 hq'S, tr_eq_re_of_isStarProjection hq'p,
      Complex.re_mul_ofReal, Complex.ofReal_re]
  have hp0 : ∀ j, 0 ≤ (tr (p j)).re := fun j =>
    (tr_re_isStarProjection (hp j).2.1).symm ▸ sq_nonneg _
  have hsumP : ∑ j, (tr (p j * q')).re ≤ t * ∑ j, (tr (p j)).re := by
    simp_rw [htrPj]
    rw [← Finset.sum_mul, mul_comm t]
    exact mul_le_mul_of_nonneg_left hq'hi (Finset.sum_nonneg fun j _ => hp0 j)
  obtain ⟨N, hLN, w, hw, hworth⟩ := h.packing i hi hi2 L (hn.trans hL) D (fun j => p j * q') hPj
    (hsumP.trans (htR.trans (hle hRp))) (ζ ^ 2) (pow_pos hζ 2)
  have hwS : ∀ j, w j ∈ S (i + 1) := fun j => (mem_relComm_iff.1 (hw j).1).1
  have hwP : ∀ j, w j * (p j * q') = w j := fun j =>
    mul_eq_self_of_packing (hPj j).2.isSelfAdjoint (hw j).2.1 (hw j).2.2.1
  have hwsub : ∀ j, IsStarProjection (p j * q' - star (w j) * w j) := fun j =>
    (hw j).2.1.sub_of_mul_eq_right (hPj j).2 (hw j).2.2.1
  have hwdef : ∀ j, ‖toL2 (p j * q' - star (w j) * w j)‖ ≤ ζ := fun j => by
    refine le_of_pow_le_pow_left₀ two_ne_zero hζ.le ?_
    rw [← tr_re_isStarProjection (hwsub j), map_sub, Complex.sub_re]
    exact (hw j).2.2.2
  have hwi : ∀ j, IsStarProjection (w j * star (w j)) := fun j => by
    simpa using isStarProjection_star_mul_self (v := star (w j)) (by simpa using (hw j).2.1)
  have hw1 : ∀ j, ‖w j‖ ≤ 1 := fun j =>
    norm_le_one_of_isStarProjection_star_mul_self (hw j).2.1
  have hw1' : ∀ j, ‖star (w j)‖ ≤ 1 := fun j => (norm_star _).trans_le (hw1 j)
  set P := ∑ j, w j * star (w j) with hPdef
  have hPw : ∀ j, P * w j = w j := fun j => by
    rw [hPdef, Finset.sum_mul, Finset.sum_eq_single j (fun k _ hk => by
      rw [mul_assoc, hworth k j hk, mul_zero]) (fun hj => absurd (Finset.mem_univ j) hj)]
    exact mul_star_mul_self_of_isStarProjection (hwi j)
  have hPp : IsStarProjection P :=
    ⟨by rw [IsIdempotentElem]
        nth_rw 2 [hPdef]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, hPw j],
      isSelfAdjoint_sum _ fun j _ => IsSelfAdjoint.mul_star_self _⟩
  have hPmem : P ∈ relComm S (i + 1) N :=
    sum_mem fun j _ => mul_mem (hw j).1 (star_mem (hw j).1)
  have htrP : (tr P).re = ∑ j, (tr (star (w j) * w j)).re := by
    rw [hPdef, map_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [tr_mul_comm]
  have hPhi : (tr P).re ≤ (tr R).re := by
    refine le_trans (htrP.trans_le (Finset.sum_le_sum fun j _ => ?_)) (hsumP.trans htR)
    have := tr_re_isStarProjection (hwsub j)
    rw [map_sub, Complex.sub_re] at this
    nlinarith [sq_nonneg ‖toL2 (p j * q' - star (w j) * w j)‖]
  have hPlo : t * ∑ j, (tr (p j)).re - 2 * (D : ℝ) * ζ ^ 2 ≤ (tr P).re := by
    have hone : ∀ j ∈ Finset.univ,
        (tr (p j)).re * t - 2 * ζ ^ 2 ≤ (tr (star (w j) * w j)).re := fun j _ => by
      have := (hw j).2.2.2
      rw [htrPj] at this
      nlinarith [mul_le_mul_of_nonneg_left hq'lo (hp0 j),
        mul_le_mul_of_nonneg_right (hle (hp j).2.1) (sq_nonneg ζ)]
    have := Finset.sum_le_sum hone
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← htrP] at this
    linarith
  set T := ∑ j, w j * v * star (x j) with hT
  have hTS : T ∈ S (i + 1) := sum_mem fun j _ =>
    mul_mem (mul_mem (hwS j) (hanti hn hv)) (star_mem (hp j).2.2.1)
  have hPT : P * T = T := by
    rw [hT, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, ← mul_assoc, hPw j]
  have hTR : T * R = T := by
    rw [hT, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, show star (x j) * R = star (x j) by
      simpa [hRp.isSelfAdjoint.star_eq] using congrArg star (hp j).2.2.2.2]
  have hTT : ‖toL2 (T * star T - P)‖ ≤ (D : ℝ) ^ 2 * ζ := by
    have hdiag : P = ∑ j, ∑ k, w j * v * ((if j = k then p j else 0) * q) *
        (star v * star (w k)) := by
      rw [hPdef]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j (fun k _ hk => by rw [if_neg hk.symm]; simp)
        (fun hj => absurd (Finset.mem_univ j) hj), if_pos rfl]
      calc w j * star (w j) = w j * (p j * (v * (q * star v))) * star (w j) := by
            rw [hqv, hvv, hwP j]
        _ = w j * (p j * v) * q * star v * star (w j) := by simp only [mul_assoc]
        _ = w j * v * (p j * q) * (star v * star (w j)) := by
          rw [← hcomm j v hv]; simp only [mul_assoc]
    have hexp : T * star T = ∑ j, ∑ k, w j * v * (q * (star (x j) * x k) * q) *
        (star v * star (w k)) := by
      rw [hT, star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      calc w j * v * star (x j) * star (w k * v * star (x k))
          = w j * (v * q) * (star (x j) * x k) * (q * star v * star (w k)) := by
            rw [hqv, hvq]; simp only [star_mul, star_star, mul_assoc]
        _ = _ := by simp only [mul_assoc]
    rw [hexp, hdiag, ← Finset.sum_sub_distrib, map_sum]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ => (D : ℝ) * ζ)
      fun j _ => ?_)).trans_eq ?_
    · rw [← Finset.sum_sub_distrib, map_sum]
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ => ζ)
        fun k _ => ?_)).trans_eq (by simp)
      rw [← sub_mul, ← mul_sub]
      refine (norm_toL2_mul_mul_le ?_ ?_ _).trans (herr j k)
      · exact (norm_mul_le _ _).trans (mul_le_one₀ (hw1 j) (norm_nonneg _) hv1)
      · exact (norm_mul_le _ _).trans
          (mul_le_one₀ ((norm_star _).trans_le hv1) (norm_nonneg _) (hw1' k))
    · simp; ring
  obtain ⟨W, hWS, hWW, hWR, hTW⟩ := exists_partialIsometry_polar_le (S (i + 1)) hTS
    (mem_relComm_iff.1 hPmem).1 hPp hPT hR hRp hTR hPhi
  rw [← norm_toL2, ← norm_toL2] at hTW
  have hη : ‖toL2 (T - W)‖ ≤ (D : ℝ) ^ 2 * ζ := hTW.trans hTT
  refine ⟨N, (hn.trans hL).trans hLN, W, hWS, hWR, by rwa [hWW], by rwa [hWW], by rwa [hWW],
    fun u a ha => ?_⟩
  have hxu : ∀ j k, a k j * star v = star v * a k j := fun j k =>
    ((mem_relComm_iff.1 (ha k j).1).2 _ (star_mem hv)).symm
  set A := ∑ j, ∑ k, w k * a k j * star (w j) with hA
  have hAmem : A ∈ relComm S i N := sum_mem fun j _ => sum_mem fun k _ =>
    mul_mem (mul_mem (relComm_le_relComm h.antitone i.le_succ le_rfl (hw k).1)
      (relComm_le_relComm h.antitone le_rfl (hL.trans hLN) (ha k j).1))
      (star_mem (relComm_le_relComm h.antitone i.le_succ le_rfl (hw j).1))
  refine ⟨A, hAmem, ?_⟩
  have hAn : ‖A‖ ≤ ∑ j, ∑ k, ‖a k j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hw1' j)).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hw1 k))))
  set E := fun j => u * x j - ∑ k, x k * a k j with hE
  have hTA : star T * A = ∑ j, ∑ k, x k * star v * (star (w k) * w k) * a k j * star (w j) := by
    rw [hA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hT, star_sum, Finset.sum_mul, Finset.sum_eq_single k (fun l _ hl => ?_)
      (fun hk => absurd (Finset.mem_univ k) hk)]
    · simp only [star_mul, star_star, mul_assoc]
    · simp only [star_mul, star_star, mul_assoc]
      rw [← mul_assoc (star (w l)), hworth l k hl]; simp
  have hkey : u * star T - star T * A = (∑ j, E j * star v * star (w j)) +
      ∑ j, ∑ k, x k * star v * (p k * q' - star (w k) * w k) * a k j * star (w j) := by
    have hfix : ∀ j k, x k * star v * (p k * q') * a k j * star (w j) =
        x k * a k j * star v * star (w j) := fun j k => by
      calc x k * star v * (p k * q') * a k j * star (w j)
          = x k * (star v * q') * (p k * a k j) * star (w j) := by
            rw [← hcomm k q' hq'S]; simp only [mul_assoc]
        _ = x k * (star v * a k j) * star (w j) := by
            rw [hvq', (ha k j).2]; simp only [mul_assoc]
        _ = _ := by rw [← hxu j k]; simp only [mul_assoc]
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, hfix, hE, ← hTA]
    rw [hT, star_sum, Finset.mul_sum]
    simp only [star_mul, star_star, Finset.sum_mul, mul_assoc]
    abel
  have hEsum : ‖toL2 (∑ j, E j * star v * star (w j))‖ ≤
      √(∑ j, ‖toL2 (q * star (E j))‖ ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_toL2_sum_sq _ _ fun j _ k _ hjk => by
      simp only [star_mul, star_star, mul_assoc]
      rw [← mul_assoc (star (w j)), hworth j k hjk]; simp]
    refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [← norm_toL2_star (q * star (E j)), star_mul, star_star, hqp.isSelfAdjoint.star_eq,
      ← hqv, show E j * (q * star v) * star (w j) = 1 * (E j * q) * (star v * star (w j)) by
        simp only [one_mul, mul_assoc]]
    exact norm_toL2_mul_mul_le (IsStarProjection.one M).norm_le
      ((norm_mul_le _ _).trans (mul_le_one₀ ((norm_star _).trans_le hv1) (norm_nonneg _)
        (hw1' j))) _
  have hrest : ‖toL2 (∑ j, ∑ k, x k * star v * (p k * q' - star (w k) * w k) * a k j *
      star (w j))‖ ≤ (∑ j, ∑ k, ‖x k‖ * ‖a k j‖) * ζ := by
    rw [map_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [map_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [show x k * star v * (p k * q' - star (w k) * w k) * a k j * star (w j) =
      (x k * star v) * (p k * q' - star (w k) * w k) * (a k j * star (w j)) by
        simp only [mul_assoc]]
    have h1 : ‖x k * star v‖ ≤ ‖x k‖ := (norm_mul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) ((norm_star _).trans_le hv1))
    have h2 : ‖a k j * star (w j)‖ ≤ ‖a k j‖ := (norm_mul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hw1' j))
    refine (norm_toL2_mul_le' _ _).trans ((mul_le_mul ((norm_toL2_mul_le _ _).trans
      (mul_le_mul h1 (hwdef k) (norm_nonneg _) (norm_nonneg _))) h2 (norm_nonneg _)
      (by positivity)).trans_eq ?_)
    ring
  have hWT : ‖toL2 (star (W - T))‖ ≤ (D : ℝ) ^ 2 * ζ := by
    rw [norm_toL2_star, map_sub, norm_sub_rev, ← map_sub]; exact hη
  calc ‖toL2 (u * star W - star W * A)‖
      = ‖toL2 ((u * star T - star T * A) + (u * star (W - T) - star (W - T) * A))‖ := by
        congr 2; rw [star_sub, mul_sub, sub_mul]; abel
    _ ≤ ‖toL2 (u * star T - star T * A)‖ + (‖toL2 (u * star (W - T))‖ +
        ‖toL2 (star (W - T) * A)‖) := by
        rw [map_add, map_sub (toL2 (M := M)) (u * star (W - T))]
        exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    _ ≤ (√(∑ j, ‖toL2 (q * star (E j))‖ ^ 2) + (∑ j, ∑ k, ‖x k‖ * ‖a k j‖) * ζ) +
        (‖u‖ * ((D : ℝ) ^ 2 * ζ) + ((D : ℝ) ^ 2 * ζ) * ∑ j, ∑ k, ‖a k j‖) := by
        refine add_le_add ?_ (add_le_add ((norm_toL2_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left hWT (norm_nonneg _))) ((norm_toL2_mul_le' _ _).trans
            (mul_le_mul hWT hAn (norm_nonneg _) (by positivity))))
        rw [hkey, map_add]
        exact (norm_add_le _ _).trans (add_le_add hEsum hrest)
    _ = _ := by ring

/-- The local piece: below every nonzero projection `R` of `S (i + 1)` that commutes with a finite
set of `S i` there is a nonzero piece of that set. -/
theorem IsAmenableTunnel.exists_piece (h : IsAmenableTunnel S e lam) {i : ℕ} (hi : Even i)
    (hi2 : 2 ≤ i) (F : Finset M) (hF : ∀ u ∈ F, u ∈ S i) (R : M) (hR : R ∈ S (i + 1))
    (hRp : IsStarProjection R) (hR0 : R ≠ 0) (hFR : ∀ u ∈ F, R * u = u * R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V, IsPiece S i F δ V ∧ V * R = V ∧ V ≠ 0 := by
  classical
  have hpos : ∀ {p : M}, IsStarProjection p → p ≠ 0 → 0 < (tr p).re := fun hp h0 => by
    rw [tr_re_isStarProjection hp]
    exact pow_pos (norm_pos_iff.2 fun he => h0 (toL2_injective (by rw [he, map_zero]))) 2
  set G := F ∪ F.image star with hGdef
  have hG : ∀ u ∈ G, u ∈ S i ∧ R * u = u * R := fun u hu => by
    rcases Finset.mem_union.1 hu with hu | hu
    · exact ⟨hF u hu, hFR u hu⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
      refine ⟨star_mem (hF v hv), ?_⟩
      simpa [hRp.isSelfAdjoint.star_eq] using (congrArg star (hFR v hv)).symm
  set c₀ := δ / 256 with hc₀
  have hc₀pos : 0 < c₀ := by positivity
  obtain ⟨n, D, p, x, hn, hD, hp, hgram, hmod⟩ := h.exists_module hi hi2 G (fun u hu => (hG u hu).1)
    R hR hRp hR0 (fun u hu => (hG u hu).2) (δ := c₀ / (G.card + 1)) (by positivity)
  choose! a ha herr using hmod
  set E : M → Fin D → M := fun u j => u * x j - ∑ k, x k * a u k j with hE
  set P0 := ∑ j, (tr (p j)).re with hP0
  have : NeZero D := ⟨hD⟩
  have hP0pos : 0 < P0 := Finset.sum_pos (fun j _ => hpos (hp j).2.1 (hp j).2.2.1)
    Finset.univ_nonempty
  have hRpos := hpos hRp hR0
  set K := ∑ u ∈ G, (∑ j, ∑ k, ‖x k‖ * ‖a u k j‖ +
    (‖u‖ + ∑ j, ∑ k, ‖a u k j‖) * (D : ℝ) ^ 2) with hK
  have hD0 : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD
  set δ₁ := min (δ * P0 / (256 * (K ^ 2 + 1))) (min (P0 / (8 * D)) ((tr R).re / P0)) with hδ₁
  have hδ₁pos : 0 < δ₁ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  set l := fun s : Fin (D * D) => finProdFinEquiv.symm s with hl
  set y := fun s => star (x (l s).1) * x (l s).2 with hy
  set b := fun s => if (l s).1 = (l s).2 then p (l s).1 else 0 with hb
  have hyS : ∀ s, y s ∈ S (i + 1) := fun s =>
    mul_mem (star_mem (hp _).2.2.2.1) (hp _).2.2.2.1
  have hexp : ∀ s, IsTraceExpectation tr (relComm S i n) (y s) (b s) := fun s => by
    refine isTraceExpectation_relComm h.antitone hn (hyS s) ?_ fun z hz => ?_
    · simp only [hb]
      split_ifs
      exacts [(hp _).1, zero_mem _]
    · simp only [hy, hb]
      rw [hgram _ _ _ hz]
      split_ifs
      · rfl
      · rw [mul_zero, map_zero]
  obtain ⟨c, t, q, hc, ht, htδ, hq, hsum, hqerr⟩ := h.exists_quantization (by omega : i ≤ n) y b
    (fun s => h.antitone i (hyS s)) hexp hδ₁pos
  simp only [← norm_toL2] at hqerr herr
  have hEsum : ∑ v ∈ G ×ˢ (Finset.univ : Finset (Fin D)), ‖toL2 (E v.1 v.2)‖ ^ 2 ≤ c₀ * P0 := by
    rw [Finset.sum_product]
    refine (Finset.sum_le_card_nsmul _ _ _ fun u hu => herr u hu).trans ?_
    rw [nsmul_eq_mul, ← mul_assoc, mul_div_assoc']
    refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).2 ?_) hP0pos.le
    nlinarith
  set err := fun j => ∑ s, ‖toL2 (q j * y s * q j - b s * q j)‖ ^ 2 with herr₁
  have herr0 : ∀ j, 0 ≤ err j := fun j => Finset.sum_nonneg fun s _ => sq_nonneg _
  have hgood := exists_good_projection hc ht hδ₁pos (mul_pos hc₀pos hP0pos)
    (fun j => (hq j).2.1) hsum err herr0 hqerr (ι := M × Fin D)
  obtain ⟨j, hj1, hj2⟩ := hgood (G ×ˢ (Finset.univ : Finset (Fin D))) (fun v => E v.1 v.2) hEsum
  rw [Finset.sum_product] at hj2
  set ζ := √(2 * δ₁ * t) with hζdef
  have hζ2 : ζ ^ 2 = 2 * δ₁ * t := Real.sq_sqrt (by positivity)
  have htR : t * P0 ≤ (tr R).re := by
    rw [← le_div_iff₀ hP0pos]
    exact htδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨N, hN, W, hW, hWR, hP, hPp, hlo, hint⟩ := h.exists_intertwiner hi hi2 hn hR hRp
    (fun k => ⟨(hp k).1, (hp k).2.1, (hp k).2.2.2.1, (hp k).2.2.2.2.1, (hp k).2.2.2.2.2⟩)
    (hq j).1 (hq j).2.1 (hq j).2.2 htR (Real.sqrt_pos.2 (by positivity) : 0 < ζ) (fun k k' => by
      refine Real.le_sqrt_of_sq_le (le_trans ?_ hj1)
      have := Finset.single_le_sum (f := fun s => ‖toL2 (q j * y s * q j - b s * q j)‖ ^ 2)
        (fun s _ => sq_nonneg _) (Finset.mem_univ (finProdFinEquiv (k, k')))
      simpa only [hy, hb, hl, Equiv.symm_apply_apply] using this)
  have hδ₁K : 256 * K ^ 2 * δ₁ ≤ δ * P0 := by
    have h1 : δ₁ * (256 * (K ^ 2 + 1)) ≤ δ * P0 :=
      (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
    nlinarith
  have hδ₁D : 8 * D * δ₁ ≤ P0 := by
    have h1 : δ₁ * (8 * (D : ℝ)) ≤ P0 :=
      (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have htrW : t * P0 / 2 ≤ (tr (W * star W)).re := by
    rw [hζ2] at hlo
    nlinarith
  set ε := √(2 * (c₀ * P0) * t) + K * ζ with hεdef
  have hint' : ∀ u ∈ G, ∃ A ∈ relComm S i N, ‖toL2 (u * star W - star W * A)‖ ≤ ε := fun u hu => by
    obtain ⟨A, hA, hAe⟩ := hint u (a u) (fun k l => ⟨(ha u hu k l).1, (ha u hu k l).2.1⟩)
    refine ⟨A, hA, hAe.trans (add_le_add (Real.sqrt_le_sqrt (le_trans ?_ hj2))
      (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)))⟩
    · exact Finset.single_le_sum (f := fun v => ∑ k, ‖toL2 (q j * star (E v k))‖ ^ 2)
        (fun v _ => Finset.sum_nonneg fun k _ => sq_nonneg _) hu
    · exact Finset.single_le_sum (f := fun v => ∑ j, ∑ k, ‖x k‖ * ‖a v k j‖ +
        (‖v‖ + ∑ j, ∑ k, ‖a v k j‖) * (D : ℝ) ^ 2) (fun v _ => by positivity) hu
  refine ⟨W, isPiece_of_intertwiner h.antitone hN hW hP hPp (ε := ε) ?_ (fun u hu =>
    ⟨hint' u (Finset.mem_union_left _ hu),
      hint' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem star hu))⟩), hWR, fun hW0 => ?_⟩
  · clear_value ε ζ K P0 c₀
    have h1 : √(2 * (c₀ * P0) * t) ^ 2 = 2 * (c₀ * P0) * t := Real.sq_sqrt (by positivity)
    have h2 : ∀ r₁ r₂ : ℝ, 16 * (r₁ + r₂) ^ 2 ≤ 32 * (r₁ ^ 2 + r₂ ^ 2) := fun r₁ r₂ => by
      linarith [two_mul_le_add_sq r₁ r₂, add_sq r₁ r₂]
    calc 16 * ε ^ 2 ≤ 32 * (√(2 * (c₀ * P0) * t) ^ 2 + (K * ζ) ^ 2) := hεdef ▸ h2 _ _
      _ ≤ δ * (t * P0 / 2) := by
          rw [h1, mul_pow, hζ2, hc₀]
          linarith [mul_le_mul_of_nonneg_right hδ₁K ht.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left htrW hδ.le
  · rw [hW0, zero_mul, map_zero, Complex.zero_re] at htrW
    nlinarith [mul_pos ht hP0pos]

end Canon.Subfactor.PopaClassification

end
