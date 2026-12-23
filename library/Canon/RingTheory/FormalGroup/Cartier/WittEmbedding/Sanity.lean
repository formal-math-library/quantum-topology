import Canon.RingTheory.FormalGroup.Cartier.WittEmbedding
import Canon.RingTheory.FormalGroup.Cartier.Ring.Sanity
import Canon.RingTheory.LambdaRing.Basic.Sanity

noncomputable section

open CategoryTheory

universe u v

namespace WittEmbeddingSanity

section ArtinHasseWhaplesWitt

open PowerSeries

/-- Agreement: for `d = (1, 0, 0, …)`, `d(X) = X` and `exp(d(X))` is the exponential series
`exp(X) = Σ Xⁿ/n!`, for every prime `p`.
Catalogue: ht-con-artin-hasse-whaples-witt-exponential. -/
theorem artinHasseWhaplesWittExp_single_zero (p : ℕ) [Fact p.Prime] :
    artinHasseWhaplesWittExp p (Pi.single 0 1) = exp ℚ := by
  have h : artinHasseWhaplesWittArg p (Pi.single 0 1) = X := by
    ext n
    rw [artinHasseWhaplesWittArg, coeff_mk, coeff_X]
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n <;> simp only [Nat.log_zero_right, Nat.log_one_right, pow_zero,
        one_ne_zero, zero_ne_one, ↓reduceIte, Pi.single_eq_same]
    · rw [if_neg (show n ≠ 1 by omega)]
      split_ifs with h
      · have hl : Nat.log p n ≠ 0 := by
          intro h0
          rw [h0, pow_zero] at h
          omega
        simp only [ne_eq, hl, not_false_eq_true, Pi.single_eq_of_ne]
      · rfl
  rw [artinHasseWhaplesWittExp, h, X_subst]

/-- For `p = 3` and `d = (0, 1, 0, …)`, `d(X) = X³`, so `exp(d(X)) = exp(X³)` has
`c_3 = 1` and `c_1 = 0` (the term `d_1` sits at `X^p`, not at `X²`).
Catalogue: ht-con-artin-hasse-whaples-witt-exponential. -/
theorem coeff_artinHasseWhaplesWittExp_three_single_one :
    coeff 3 (artinHasseWhaplesWittExp 3 (Pi.single 1 1)) = 1 ∧
      coeff 1 (artinHasseWhaplesWittExp 3 (Pi.single 1 1)) = 0 := by
  have h3 : Nat.log 3 3 = 1 := by simpa only [pow_one] using Nat.log_pow (b := 3) (by norm_num) 1
  have h : artinHasseWhaplesWittArg 3 (Pi.single 1 1) = X ^ 3 := by
    ext n
    rw [artinHasseWhaplesWittArg, coeff_mk, coeff_X_pow]
    by_cases hn : n = 3
    · subst hn
      simp only [h3, pow_one, ↓reduceIte, Pi.single_eq_same]
    · rw [if_neg hn]
      split_ifs with h1
      · have hl : Nat.log 3 n ≠ 1 := by
          intro hl
          rw [hl, pow_one] at h1
          exact hn h1.symm
        simp only [ne_eq, hl, not_false_eq_true, Pi.single_eq_of_ne]
      · rfl
  rw [artinHasseWhaplesWittExp, h, coeff_subst_X_pow (by norm_num : (3 : ℕ) ≠ 0),
    coeff_subst_X_pow (by norm_num : (3 : ℕ) ≠ 0)]
  norm_num [coeff_exp]

end ArtinHasseWhaplesWitt

section LambdaLambda

open PowerSeries

variable {A : Type*} [CommRing A]

/-- The additive inverse `-g` in `Λ(A)` (the power series inverse) has `t`-coefficient
`-b_1` when `g = 1 + b_1 t + ⋯`. -/
private lemma coeff_one_neg (g : Lambda A) :
    coeff 1 (((-g : Lambda A) : A⟦X⟧ˣ) : A⟦X⟧) = -coeff 1 ((g : A⟦X⟧ˣ) : A⟦X⟧) := by
  have h0 : constantCoeff ((g : A⟦X⟧ˣ) : A⟦X⟧) = 1 := g.2
  have h0' : constantCoeff (((-g : Lambda A) : A⟦X⟧ˣ) : A⟦X⟧) = 1 := (-g).2
  have hmul : ((g : A⟦X⟧ˣ) : A⟦X⟧) * (((-g : Lambda A) : A⟦X⟧ˣ) : A⟦X⟧) = 1 :=
    (g : A⟦X⟧ˣ).mul_inv
  have h := congrArg (coeff 1) hmul
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton, coeff_zero_eq_constantCoeff_apply, h0, h0',
    coeff_one, one_ne_zero, if_false, Nat.sub_zero, Nat.sub_self] at h
  linear_combination h

/-- Degenerate case: the constant term of `L_A(f)` is `λ^0 f = 1 - t`, the unit element of `Λ(A)`.
Catalogue: ht-def-canonical-ring-homomorphism-l-a-a-a. -/
theorem lambdaLambdaSeries_apply_zero (f : Lambda A) :
    lambdaLambdaSeries f (Finsupp.single () 0) = lambdaLinear A 1 := by
  change ((-1 : ℤ) ^ ((Finsupp.single () 0 : Unit →₀ ℕ) ())) •
    lambdaOp ((Finsupp.single () 0 : Unit →₀ ℕ) ()) f = _
  rw [Finsupp.single_eq_same, pow_zero, one_smul]
  exact LambdaRingSanity.lambdaOp_zero f

/-- Sign convention: the coefficient of `t` in `L_A(f)` is `-λ^1(f)` (the additive inverse in
`Λ(A)`), whose own `t`-coefficient is `-a_1` for `f = 1 + a_1 t + ⋯`.
Catalogue: ht-def-canonical-ring-homomorphism-l-a-a-a. -/
theorem coeff_one_lambdaLambdaSeries_apply_one (f : Lambda A) :
    coeff 1 (((lambdaLambdaSeries f (Finsupp.single () 1) : Lambda A) : A⟦X⟧ˣ) : A⟦X⟧) =
      -coeff 1 ((f : A⟦X⟧ˣ) : A⟦X⟧) := by
  have e : lambdaLambdaSeries f (Finsupp.single () 1) = -lambdaOp 1 f := by
    change ((-1 : ℤ) ^ ((Finsupp.single () 1 : Unit →₀ ℕ) ())) •
      lambdaOp ((Finsupp.single () 1 : Unit →₀ ℕ) ()) f = _
    rw [Finsupp.single_eq_same, pow_one, neg_smul, one_smul]
  rw [e, coeff_one_neg, LambdaRingSanity.coeff_one_lambdaOp_one]

end LambdaLambda

section WittSubring

open MvPowerSeries InfiniteDimFormalGroup InfiniteDimFormalGroup.FGA

attribute [local instance] FGA.isComm

/-- Degenerate case: the zero operator lies in `R(A)` (all `a_n = 0`: every `V_n⟨0⟩` kills every
curve, and `0 +_F 0 = 0`).
Catalogue: ht-con-the-subring-r-a-cart-a. -/
theorem zero_mem_wittSubring (A : Type u) [CommRing A] :
    (0 : CartierRing.{u, v} A) ∈ CartierRing.wittSubring.{u, v} A := by
  refine ⟨0, fun F M γ ↦ ?_⟩
  have hterm (n : ℕ+) (δ : F.law.Curve) :
      NatTrans.app (verschiebungOperator.{u, v} (A := A) n *
        homothetyOperator ((0 : ℕ+ → A) n)) F δ = (0 : F.law.Curve) := by
    have h1 : NatTrans.app (homothetyOperator.{u, v} ((0 : ℕ+ → A) n)) F δ =
        (0 : F.law.Curve) := by
      refine Mor.ext (funext fun k ↦ ?_)
      change (Mor.toFun δ k).subst (fun _ : Unit ↦ C ((0 : ℕ+ → A) n) * X ()) = 0
      simp only [Pi.zero_apply, map_zero, zero_mul]
      exact subst_zero_of_constantCoeff_zero (δ.constantCoeff_eq_zero k)
    change NatTrans.app (verschiebungOperator.{u, v} (A := A) n) F
      (NatTrans.app (homothetyOperator.{u, v} ((0 : ℕ+ → A) n)) F δ) = _
    rw [h1]
    exact Mor.ext (CurveOperator.app_zero _ F)
  have hadd : Mor.add F.law (0 : F.law.Curve) 0 = 0 := by
    have h : ((0 : Mor A Unit F.ι).pair 0) = 0 :=
      Mor.ext (funext fun | (0, _) => rfl | (1, _) => rfl)
    change F.law.lawMor.comp ((0 : Mor A Unit F.ι).pair 0) = 0
    rw [h]
    exact Mor.ext (funext fun k ↦
      subst_zero_of_constantCoeff_zero (F.law.lawMor.constantCoeff_eq_zero k))
  have hsum (l : List ℕ) : l.foldr (fun i (σ : F.law.Curve) ↦ Mor.add F.law
      (NatTrans.app (verschiebungOperator.{u, v} (A := A) i.succPNat *
        homothetyOperator ((0 : ℕ+ → A) i.succPNat)) F (M.frobenius i.succPNat γ)) σ)
      (0 : F.law.Curve) = 0 := by
    induction l with
    | nil => rfl
    | cons i l ih => exact (congrArg₂ (Mor.add F.law) (hterm _ _) ih).trans hadd
  exact Filter.Tendsto.congr (fun N ↦ (hsum (List.range N)).symm) tendsto_const_nhds

/-- The curve `t ∈ 𝒞(Ĝ_a; ℚ)`. -/
def tCurve : (addLawOver ℚ Unit).Curve := (Mor.id : Mor ℚ Unit Unit)

/-- On `Ĝ_a` the curve sum `+_F` is the componentwise sum. -/
private lemma add_toFun_addLawOver (α β : (addLawOver ℚ Unit).Curve) :
    Mor.toFun (Mor.add (addLawOver ℚ Unit) α β) () = Mor.toFun α () + Mor.toFun β () := by
  have e : (X (0, ()) + X (1, ()) : MvPowerSeries (Fin 2 × Unit) ℚ) =
      ((MvPolynomial.X (0, ()) + MvPolynomial.X (1, ()) : MvPolynomial (Fin 2 × Unit) ℚ) :
        MvPowerSeries (Fin 2 × Unit) ℚ) := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_X]
  change subst₂ (fun i : Unit ↦ (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × Unit) ℚ))
    (Mor.toFun α) (Mor.toFun β) () = _
  simp only [subst₂]
  rw [e, subst_coe]
  simp only [Fin.isValue, map_add, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- `f_1 t = t` on `Ĝ_a` over `ℚ`. -/
private lemma frobAdd_one_tCurve : Curve.frobAdd (Nat.succPNat 0) tCurve = tCurve := by
  refine Mor.ext (funext fun k ↦ MvPowerSeries.ext fun d ↦ ?_)
  rw [Curve.coeff_frobAdd]
  simp only [Nat.succPNat_coe, Nat.succ_eq_add_one, zero_add, Nat.cast_one, one_smul, one_mul]

/-- `f_n t = 0` on `Ĝ_a` over `ℚ` for `n ≥ 2`. -/
private lemma frobAdd_tCurve_eq_zero (n : ℕ+) (hn : 2 ≤ (n : ℕ)) :
    Curve.frobAdd n tCurve = 0 := by
  refine Mor.ext (funext fun k ↦ MvPowerSeries.ext fun d ↦ ?_)
  rw [Curve.coeff_frobAdd]
  change ((n : ℕ) : ℚ) * coeff ((n : ℕ) • d) (X ()) = coeff d 0
  rw [coeff_X, if_neg, mul_zero, map_zero]
  intro h
  have h' := congrArg (fun e : Unit →₀ ℕ ↦ e ()) h
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same] at h'
  have := Nat.dvd_one.mp ⟨d (), h'.symm⟩
  omega

/-- `V_1⟨a⟩ t = a t` has no `t²` term. -/
private lemma coeff_two_term_zero (a : ℚ) :
    coeff (Finsupp.single () 2) (Mor.toFun (NatTrans.app (verschiebungOperator.{0, 0} (A := ℚ)
      (Nat.succPNat 0) * homothetyOperator a) (gaUnit ℚ) tCurve) ()) = 0 := by
  have ha : HasSubst fun _ : Unit ↦ (C a * X () : MvPowerSeries Unit ℚ) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ by
      simp only [map_mul, constantCoeff_C, constantCoeff_X, mul_zero]
  have h1 : HasSubst fun _ : Unit ↦
      (X () ^ ((Nat.succPNat 0 : ℕ+) : ℕ) : MvPowerSeries Unit ℚ) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ by
      simp only [Nat.succPNat_coe, Nat.succ_eq_add_one, zero_add, pow_one, constantCoeff_X]
  change coeff _ (((X () : MvPowerSeries Unit ℚ).subst fun _ : Unit ↦ C a * X ()).subst
    (fun _ : Unit ↦ X () ^ ((Nat.succPNat 0 : ℕ+) : ℕ))) = 0
  rw [subst_X ha, subst_mul h1, subst_C, subst_X h1, coeff_C_mul, Nat.succPNat_coe, pow_one,
    coeff_X, if_neg, mul_zero]
  intro h
  have h' := congrArg (fun e : Unit →₀ ℕ ↦ e ()) h
  simp only [Finsupp.single_eq_same, OfNat.ofNat_ne_one] at h'

/-- The partial `Ĝ_a`-sums of curves without `t²` term have no `t²` term. -/
private lemma coeff_two_foldr (t : ℕ → Mor ℚ Unit Unit)
    (ht : ∀ i, coeff (Finsupp.single () 2) (Mor.toFun (t i) ()) = 0) (l : List ℕ) :
    coeff (Finsupp.single () 2) (Mor.toFun (l.foldr (fun i (σ : (addLawOver ℚ Unit).Curve) ↦
      Mor.add (addLawOver ℚ Unit) (t i) σ) (0 : (addLawOver ℚ Unit).Curve)) ()) = 0 := by
  induction l with
  | nil => exact map_zero _
  | cons i l ih =>
    refine (congrArg (coeff (Finsupp.single () 2)) (add_toFun_addLawOver (t i) _)).trans ?_
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) (ht i) ih).trans (add_zero 0))

/-- Non-instance: the Verschiebung `V_2 = V_2⟨1⟩f_1` is not in `R(ℚ)`. On `t ∈ 𝒞(Ĝ_a; ℚ)`,
`f_1 t = t` and `f_n t = 0` for `n ≥ 2`, so every `Σ V_n⟨a_n⟩ f_n` sends `t` to `a_1 t`, while
`V_2 t = t²`.
Catalogue: ht-con-the-subring-r-a-cart-a. -/
theorem verschiebungOperator_two_not_mem_wittSubring :
    verschiebungOperator.{0, 0} (A := ℚ) 2 ∉ CartierRing.wittSubring.{0, 0} ℚ := by
  rintro ⟨a, ha⟩
  have h := ha (gaUnit ℚ) (CartierDieudonneModule.additive Unit) tCurve
  have hU := Mor.isOpen_setOf_coeff_eq
    (NatTrans.app (verschiebungOperator.{0, 0} (A := ℚ) 2) (gaUnit ℚ) tCurve : Mor ℚ Unit Unit)
    (Finsupp.single () 2)
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.1 (Filter.mem_map.1 (h (hU.mem_nhds fun _ ↦ rfl)))
  have hmem := Set.mem_preimage.1 (hN N le_rfl)
  have hterm (i : ℕ) : coeff (Finsupp.single () 2) (Mor.toFun
      (NatTrans.app (verschiebungOperator.{0, 0} (A := ℚ) i.succPNat *
        homothetyOperator (a i.succPNat)) (gaUnit ℚ)
        ((CartierDieudonneModule.additive Unit).frobenius i.succPNat tCurve)) ()) = 0 := by
    change coeff _ (Mor.toFun (NatTrans.app (verschiebungOperator.{0, 0} (A := ℚ) i.succPNat *
      homothetyOperator (a i.succPNat)) (gaUnit ℚ) (Curve.frobAdd i.succPNat tCurve)) ()) = 0
    cases i with
    | zero =>
      rw [frobAdd_one_tCurve]
      exact coeff_two_term_zero _
    | succ j =>
      rw [frobAdd_tCurve_eq_zero (j + 1).succPNat (by rw [Nat.succPNat_coe]; omega)]
      exact (congrArg (coeff (Finsupp.single () 2)) (congrFun (CurveOperator.app_zero
        (verschiebungOperator.{0, 0} (A := ℚ) (j + 1).succPNat *
          homothetyOperator (a (j + 1).succPNat)) (gaUnit ℚ)) ())).trans (map_zero _)
  have hS := coeff_two_foldr _ hterm (List.range N)
  have hV : coeff (Finsupp.single () 2) (Mor.toFun
      (NatTrans.app (verschiebungOperator.{0, 0} (A := ℚ) 2) (gaUnit ℚ) tCurve) ()) = 1 := by
    have h2 : HasSubst fun _ : Unit ↦ (X () ^ ((2 : ℕ+) : ℕ) : MvPowerSeries Unit ℚ) :=
      hasSubst_of_constantCoeff_zero fun _ ↦ by
        simp only [PNat.val_ofNat, map_pow, constantCoeff_X, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
    change coeff _ ((X () : MvPowerSeries Unit ℚ).subst
      (fun _ : Unit ↦ X () ^ ((2 : ℕ+) : ℕ))) = 1
    rw [subst_X h2]
    simp only [PNat.val_ofNat, coeff_X_pow, ↓reduceIte]
  exact zero_ne_one (hS.symm.trans ((hmem ()).trans hV))

end WittSubring

end WittEmbeddingSanity
