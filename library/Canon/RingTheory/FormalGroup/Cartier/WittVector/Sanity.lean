import Canon.RingTheory.FormalGroup.Cartier.WittVector
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace PadicInt.WittVectorSanity

open PadicInt

/-- `γ +_F δ ≡ γ + δ` modulo `t^{2m}` when `γ ≡ δ ≡ 0` modulo `t^m`, for any
one-dimensional law `F` (only `F(X, Y) ≡ X + Y` modulo degree `2` is used).
See more: Hazewinkel, Formal Groups and Applications, §15.4, unnumbered (following Lemma (15.4.6)).
Catalogue: ht-def-ring-of-p-typical-witt-vectors. -/
theorem coeff_add_curve {A : Type*} [CommRing A] (G : MvFormalGroup A 1) (γ δ : G.Curve) (m : ℕ)
    (hγ : (m : ℕ∞) ≤ (γ.toFun 0).order) (hδ : (m : ℕ∞) ≤ (δ.toFun 0).order) (n : ℕ)
    (hn : n < 2 * m) :
    PowerSeries.coeff n ((γ + δ).toFun 0) =
      PowerSeries.coeff n (γ.toFun 0) + PowerSeries.coeff n (δ.toFun 0) := by
  set g : Fin 2 × Fin 1 → MvPowerSeries Unit A := fun q ↦ ![γ.toFun, δ.toFun] q.1 q.2 with hg
  have hg0 : ∀ q, MvPowerSeries.constantCoeff (g q) = 0 := by
    rintro ⟨k, j⟩
    fin_cases k
    exacts [γ.constantCoeff_eq_zero j, δ.constantCoeff_eq_zero j]
  have ha : MvPowerSeries.HasSubst g := MvPowerSeries.hasSubst_of_constantCoeff_zero hg0
  rw [PowerSeries.order_eq_order] at hγ hδ
  have hgm : (m : ℕ∞) ≤ ⨅ q, (g q).order := by
    refine le_iInf fun q ↦ ?_
    obtain ⟨k, j⟩ := q
    fin_cases k <;> fin_cases j
    exacts [hγ, hδ]
  set L : MvPowerSeries (Fin 2 × Fin 1) A := MvPowerSeries.X (0, 0) + MvPowerSeries.X (1, 0)
    with hL
  have hR : (2 : ℕ∞) ≤ (G.toFun 0 - L).order := by
    refine MvPowerSeries.le_order fun d hd ↦ ?_
    have hd' : d.degree < 2 := by exact_mod_cast hd
    rw [map_sub, ← MvPowerSeries.coeff_truncTotal (G.toFun 0) hd',
      ← MvPowerSeries.coeff_truncTotal L hd', G.truncTotal_two 0, sub_self]
  have hlt : (n : ℕ∞) < PowerSeries.order ((G.toFun 0 - L).subst g : PowerSeries A) := by
    rw [PowerSeries.order_eq_order]
    refine lt_of_lt_of_le ?_ ((mul_le_mul' hgm hR).trans (MvPowerSeries.le_order_subst ha _))
    exact_mod_cast (by omega : n < m * 2)
  have hLg : L.subst g = γ.toFun 0 + δ.toFun 0 := by
    rw [hL, MvPowerSeries.subst_add ha, MvPowerSeries.subst_X ha, MvPowerSeries.subst_X ha]
    rfl
  have e : (γ + δ).toFun 0 = (G.toFun 0).subst g := rfl
  have hsplit : G.toFun 0 = L + (G.toFun 0 - L) := by ring
  rw [e, hsplit, MvPowerSeries.subst_add ha, hLg, map_add, map_add,
    PowerSeries.coeff_of_lt_order n hlt, add_zero]

/-- `γ +_F δ ≡ 0` modulo `t^m` when `γ ≡ δ ≡ 0` modulo `t^m`.
See more: Hazewinkel, Formal Groups and Applications, §15.4, unnumbered (following Lemma (15.4.6)).
Catalogue: ht-def-ring-of-p-typical-witt-vectors. -/
theorem le_order_add_curve {A : Type*} [CommRing A] (G : MvFormalGroup A 1) (γ δ : G.Curve)
    (m : ℕ) (hγ : (m : ℕ∞) ≤ (γ.toFun 0).order) (hδ : (m : ℕ∞) ≤ (δ.toFun 0).order) :
    (m : ℕ∞) ≤ ((γ + δ).toFun 0).order := by
  refine PowerSeries.le_order _ _ fun i hi ↦ ?_
  rw [coeff_add_curve G γ δ m hγ hδ i (by have h : i < m := ENat.natCast_lt_natCast.mp hi; omega),
    PowerSeries.coeff_of_lt_order i (hi.trans_le hγ),
    PowerSeries.coeff_of_lt_order i (hi.trans_le hδ), add_zero]

/-- Every curve is `≡ 0` modulo `t`.
See more: Hazewinkel, Formal Groups and Applications, §15.4, unnumbered (following Lemma (15.4.6)).
Catalogue: ht-def-ring-of-p-typical-witt-vectors. -/
theorem one_le_order_curve {A : Type*} [CommRing A] {G : MvFormalGroup A 1} (γ : G.Curve) :
    (1 : ℕ∞) ≤ (γ.toFun 0).order := by
  refine PowerSeries.le_order _ _ fun i hi ↦ ?_
  have hi' : i < 1 := by exact_mod_cast hi
  obtain rfl : i = 0 := by omega
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact γ.constantCoeff_eq_zero 0

/-- Every truncated `F`-sum `Σ^F_{i ≤ k} bᵢ t^{qⁱ}` is `≡ b₀ t` modulo `t²`.
See more: Hazewinkel, Formal Groups and Applications, §15.4, unnumbered (following Lemma (15.4.6)).
Catalogue: ht-def-ring-of-p-typical-witt-vectors. -/
theorem coeff_one_go {A : Type*} [CommRing A] (G : MvFormalGroup A 1) {q : ℕ} (hq : 2 ≤ q)
    (b : ℕ → A) (k : ℕ) :
    PowerSeries.coeff 1 ((MvFormalGroup.wittToCurve.go G hq b k).toFun 0) = b 0 := by
  induction k with
  | zero =>
    simp only [MvFormalGroup.wittToCurve.go]
    rw [PowerSeries.coeff_C_mul_X_pow, if_pos (pow_zero q).symm]
  | succ k ih =>
    have h1 : ¬ (1 = q ^ (k + 1)) := (Nat.one_lt_pow k.succ_ne_zero (by omega)).ne
    rw [MvFormalGroup.wittToCurve.go, coeff_add_curve G _ _ 1 (one_le_order_curve _)
      (one_le_order_curve _) 1 (by norm_num), ih]
    simp only [PowerSeries.coeff_C_mul_X_pow, h1, ↓reduceIte, add_zero]

/-- If `b₀ = 0`, the truncated `F`-sum `Σ^F_{i ≤ k} bᵢ t^{qⁱ}` is `≡ 0` modulo `t^q`, and its
coefficient of `t^q` is `b₁` once `k ≥ 1`.
See more: Hazewinkel, Formal Groups and Applications, §15.4, unnumbered (following Lemma (15.4.6)).
Catalogue: ht-def-ring-of-p-typical-witt-vectors. -/
theorem coeff_q_go {A : Type*} [CommRing A] (G : MvFormalGroup A 1) {q : ℕ} (hq : 2 ≤ q)
    (b : ℕ → A) (hb : b 0 = 0) (k : ℕ) :
    (q : ℕ∞) ≤ ((MvFormalGroup.wittToCurve.go G hq b k).toFun 0).order ∧
      PowerSeries.coeff q ((MvFormalGroup.wittToCurve.go G hq b k).toFun 0) =
        if k = 0 then 0 else b 1 := by
  induction k with
  | zero =>
    simp only [MvFormalGroup.wittToCurve.go, hb, map_zero, zero_mul, PowerSeries.order_zero,
      le_top, true_and, ↓reduceIte]
  | succ k ih =>
    have ht : (q : ℕ∞) ≤ PowerSeries.order
        (PowerSeries.C (b (k + 1)) * PowerSeries.X ^ q ^ (k + 1)) := by
      refine PowerSeries.le_order _ _ fun i hi ↦ ?_
      have hi' : i < q := by exact_mod_cast hi
      have hqk : q ≤ q ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero q
      rw [PowerSeries.coeff_C_mul_X_pow, if_neg (by omega)]
    rw [MvFormalGroup.wittToCurve.go]
    refine ⟨le_order_add_curve G _ _ q ih.1 ht, ?_⟩
    rw [coeff_add_curve G _ _ q ih.1 ht q (by omega), ih.2]
    simp only [PowerSeries.coeff_C_mul_X_pow]
    rcases k with _ | k
    · simp only [↓reduceIte, zero_add, pow_one, one_ne_zero]
    · have hlt : q ^ 1 < q ^ (k + 1 + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      rw [pow_one] at hlt
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hlt.ne, add_zero]

variable (p : ℕ) [Fact p.Prime]

/-- Test (`w_{p^n}(a + b) = w_{p^n}(a) + w_{p^n}(b)` for `n = 0, 1`, in coordinates): in
`W_{p^∞}(ℤ_p)`, `(a + b)₀ = a₀ + b₀` and `p (a + b)₁ = p (a₁ + b₁) + a₀^p + b₀^p - (a₀ + b₀)^p`.
See more: Hazewinkel, Formal Groups and Applications, §15.4, unnumbered (following Lemma (15.4.6)).
Catalogue: ht-def-ring-of-p-typical-witt-vectors. -/
theorem add_coeff_zero_one (a b : WittVector p ℤ_[p]) :
    (a + b).coeff 0 = a.coeff 0 + b.coeff 0 ∧
      (p : ℤ_[p]) * (a + b).coeff 1 =
        p * (a.coeff 1 + b.coeff 1) + a.coeff 0 ^ p + b.coeff 0 ^ p - (a.coeff 0 + b.coeff 0) ^ p := by
  have h0 (x : WittVector p ℤ_[p]) : WittVector.ghostComponent 0 x = x.coeff 0 := by
    rw [WittVector.ghostComponent_apply, wittPolynomial_zero, MvPolynomial.aeval_X]
  have h1 (x : WittVector p ℤ_[p]) :
      WittVector.ghostComponent 1 x = x.coeff 0 ^ p + p * x.coeff 1 := by
    rw [WittVector.ghostComponent_apply, wittPolynomial_one]
    simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_X, map_natCast]
    ring
  have hadd0 := map_add (WittVector.ghostComponent 0) a b
  have hadd1 := map_add (WittVector.ghostComponent 1) a b
  simp only [h0] at hadd0
  simp only [h1, hadd0] at hadd1
  exact ⟨hadd0, by linear_combination hadd1⟩

/-- `E(a) ≡ a₀ t` modulo `t²`: the coefficient of `t` in `Σ^F aᵢ t^{pⁱ}` is `a₀`.
See more: Hazewinkel, Formal Groups and Applications, §15.4, unnumbered (following Lemma (15.4.6)).
Catalogue: ht-def-ring-of-p-typical-witt-vectors. -/
theorem coeff_one_wittVectorCurve (a : WittVector p ℤ_[p]) :
    PowerSeries.coeff 1 ((wittVectorCurve p a).toFun 0) = a.coeff 0 := by
  simp only [wittVectorCurve, MvFormalGroup.wittToCurve, PowerSeries.coeff_mk]
  exact coeff_one_go _ _ a.coeff 1

/-- `E(0, a₁, a₂, …) ≡ a₁ t^p` modulo `t^{p+1}`: with `a₀ = 0`, the coefficient of `t^p` in
`Σ^F aᵢ t^{pⁱ}` is the Witt coordinate `a₁`.
See more: Hazewinkel, Formal Groups and Applications, §15.4, unnumbered (following Lemma (15.4.6)).
Catalogue: ht-def-ring-of-p-typical-witt-vectors. -/
theorem coeff_p_wittVectorCurve (a : WittVector p ℤ_[p]) (ha : a.coeff 0 = 0) :
    PowerSeries.coeff p ((wittVectorCurve p a).toFun 0) = a.coeff 1 := by
  simp only [wittVectorCurve, MvFormalGroup.wittToCurve, PowerSeries.coeff_mk]
  rw [(coeff_q_go _ _ a.coeff ha p).2, if_neg (Fact.out : p.Prime).ne_zero]

end PadicInt.WittVectorSanity
