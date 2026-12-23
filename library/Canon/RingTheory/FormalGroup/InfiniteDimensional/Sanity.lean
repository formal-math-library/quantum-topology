import Canon.RingTheory.FormalGroup.FormalAModule.Frobenius.Sanity
import Canon.RingTheory.FormalGroup.InfiniteDimensional
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

open MvPowerSeries InfiniteDimFormalGroup

private theorem subst₂_additive {I τ : Type*} (a b : I → MvPowerSeries τ ℤ) :
    subst₂ (fun i ↦ (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × I) ℤ)) a b = a + b := by
  funext i
  have e : (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × I) ℤ) =
      ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × I) ℤ) :
        MvPowerSeries (Fin 2 × I) ℤ) := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_X]
  simp only [subst₂]
  rw [e, subst_coe]
  simp only [Fin.isValue, map_add, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply]

private theorem subst₂_affine {τ : Type*} (a b : ℕ → MvPowerSeries τ ℤ) :
    subst₂ (fun i ↦ (X (0, i) + X (1, i) + X (0, 0) * X (1, i) : MvPowerSeries (Fin 2 × ℕ) ℤ))
      a b = fun i ↦ a i + b i + a 0 * b i := by
  funext i
  have e : (X (0, i) + X (1, i) + X (0, 0) * X (1, i) : MvPowerSeries (Fin 2 × ℕ) ℤ) =
      ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) + MvPolynomial.X (0, 0) *
        MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × ℕ) ℤ) : MvPowerSeries (Fin 2 × ℕ) ℤ) := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_X,
      MvPolynomial.coe_X, MvPolynomial.coe_X]
  simp only [subst₂]
  rw [e, subst_coe]
  simp only [Fin.isValue, map_add, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- `Prod.snd` of the support of `d` contains every index `i` at which `d` is `X_i`, `Y_i` or
`X_0 Y_i`; used for (9.6.3) of the helper laws. -/
private theorem mem_snd_support {I : Type*} {d : Fin 2 × I →₀ ℕ} {i : I} {k : Fin 2}
    (h : d (k, i) ≠ 0) : i ∈ Prod.snd '' (d.support : Set (Fin 2 × I)) :=
  ⟨(k, i), by simpa using h, rfl⟩

private theorem coeff_X_mul_X {σ : Type*} (d : σ →₀ ℕ) (s t : σ) [DecidableEq σ] :
    coeff d (X s * X t : MvPowerSeries σ ℤ) =
      if d = Finsupp.single s 1 + Finsupp.single t 1 then 1 else 0 := by
  rw [X_def, X_def, monomial_mul_monomial, coeff_monomial, mul_one]

/-- The additive law `X + Y` with index set `I` over `ℤ`. -/
def additiveLaw (I : Type*) : InfiniteDimFormalGroup ℤ I where
  law i := X (0, i) + X (1, i)
  modEqDegree_law _ _ _ := rfl
  hasSubst_law := by
    classical
    refine ⟨fun s ↦ ?_, fun d ↦ (d.support.finite_toSet.image Prod.snd).subset fun i hi ↦ ?_⟩
    · rw [map_add, constantCoeff_X, constantCoeff_X, add_zero]
      exact IsNilpotent.zero
    · by_contra hn
      apply hi
      rw [map_add, coeff_X, coeff_X, if_neg, if_neg, add_zero]
      · exact fun hd ↦ hn (mem_snd_support (k := 1) (by simp [hd]))
      · exact fun hd ↦ hn (mem_snd_support (k := 0) (by simp [hd]))
  assoc := by simp only [subst₂_additive, add_assoc]

/-- The law `F(i)(X, Y) = X_i + Y_i + X_0 Y_i` with index set `ℕ` over `ℤ`. -/
def affineLaw : InfiniteDimFormalGroup ℤ ℕ where
  law i := X (0, i) + X (1, i) + X (0, 0) * X (1, i)
  modEqDegree_law i e he := by
    classical
    rw [map_add, coeff_X_mul_X, if_neg, add_zero]
    intro h
    have := congrArg Finsupp.degree h
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at this
    omega
  hasSubst_law := by
    classical
    refine ⟨fun s ↦ ?_, fun d ↦ (d.support.finite_toSet.image Prod.snd).subset fun i hi ↦ ?_⟩
    · rw [show constantCoeff (X (0, s) + X (1, s) + X (0, 0) * X (1, s) :
          MvPowerSeries (Fin 2 × ℕ) ℤ) = 0 by simp]
      exact IsNilpotent.zero
    · by_contra hn
      apply hi
      rw [map_add, map_add, coeff_X, coeff_X, coeff_X_mul_X, if_neg, if_neg, if_neg, add_zero,
        add_zero]
      · exact fun hd ↦ hn (mem_snd_support (k := 1) (by simp [hd]))
      · exact fun hd ↦ hn (mem_snd_support (k := 1) (by simp [hd]))
      · exact fun hd ↦ hn (mem_snd_support (k := 0) (by simp [hd]))
  assoc := by
    rw [subst₂_affine, subst₂_affine, subst₂_affine, subst₂_affine]
    funext i
    ring

/-- For a finite index set `Fin n`, an `I`-vector is a formal group law with index set
`Fin n` exactly when it is an `n`-dimensional formal group law of §9.1.
See more: Hazewinkel, Formal Groups and Applications, Definition (9.6.1).
Catalogue: ht-def-infinite-dimensional-formal-group-law. -/
theorem InfiniteDimFormalGroup.exists_iff_mvFormalGroup {A : Type*} [CommRing A] {n : ℕ}
    (P : Fin n → MvPowerSeries (Fin 2 × Fin n) A) :
    (∃ F : MvFormalGroup A n, F.toFun = P) ↔ ∃ G : InfiniteDimFormalGroup A (Fin n), G.law = P := by
  have key : ∀ i, truncTotal 2 (P i) =
      truncTotal 2 (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × Fin n) A) ↔
      ModEqDegree 2 (P i) (X (0, i) + X (1, i)) := by
    intro i
    constructor
    · intro h e he
      have := congrArg (MvPolynomial.coeff e) h
      rwa [coeff_truncTotal _ he, coeff_truncTotal _ he] at this
    · intro h
      ext e
      rw [coeff_truncTotal_eq_ite, coeff_truncTotal_eq_ite]
      split_ifs with he
      · exact h e he
      · rfl
  constructor
  · rintro ⟨F, rfl⟩
    refine ⟨⟨F.toFun, fun i ↦ (key i).1 (F.truncTotal_two i), ?_, F.assoc⟩, rfl⟩
    refine hasSubst_of_constantCoeff_zero fun i ↦ ?_
    have := (key i).1 (F.truncTotal_two i) 0 (by simp)
    rwa [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_add,
      constantCoeff_X, constantCoeff_X, add_zero] at this
  · rintro ⟨G, rfl⟩
    exact ⟨⟨G.law, fun i ↦ (key i).2 (G.modEqDegree_law i), G.assoc⟩, rfl⟩

/-- Instance: with the infinite index set `ℕ`, `X + Y` is a commutative formal group law, and
`X_i + Y_i + X_0 Y_i` is a formal group law that is not commutative.
See more: Hazewinkel, Formal Groups and Applications, Definition (9.6.1).
Catalogue: ht-def-infinite-dimensional-formal-group-law. -/
theorem InfiniteDimFormalGroup.additive_isComm_and_affine_not_isComm :
    (additiveLaw ℕ).IsComm ∧ ¬ affineLaw.IsComm := by
  refine ⟨⟨by rw [additiveLaw, subst₂_additive]; funext i; exact add_comm _ _⟩, fun h ↦ ?_⟩
  classical
  have h1 := congrArg (fun F ↦ coeff (Finsupp.single (1, 0) 1 + Finsupp.single (0, 1) 1) (F 1))
    h.comm
  simp only [affineLaw, subst₂_affine] at h1
  have hne : ∀ c : Fin 2 × ℕ →₀ ℕ, c (1, 0) = 0 →
      Finsupp.single (1, 0) 1 + Finsupp.single (0, 1) 1 ≠ c := fun c hc hd ↦ by
    have := DFunLike.congr_fun hd (1, 0)
    simp [hc] at this
  rw [map_add, map_add, map_add, map_add, coeff_X_mul_X, coeff_X_mul_X, coeff_X, coeff_X,
    if_neg (hne (Finsupp.single (1, 1) 1) (by simp)),
    if_neg (hne (Finsupp.single (0, 1) 1) (by simp)), if_pos rfl,
    if_neg (hne (Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1) (by simp))] at h1
  norm_num at h1

/-- Instance: the additive law `X + Y` with the infinite index set `ℕ` over `ℤ` is commutative
(9.6.5).
See more: Hazewinkel, Formal Groups and Applications, Definition (9.6.1).
Catalogue: ht-def-infinite-dimensional-formal-group-law. -/
theorem InfiniteDimFormalGroup.additiveLaw_nat_isComm : (additiveLaw ℕ).IsComm :=
  InfiniteDimFormalGroup.additive_isComm_and_affine_not_isComm.1

/-- Non-instance: `X_i + Y_i + X_0 Y_0` (`i ∈ ℕ`) satisfies (9.6.2) but not the finite-support
condition (9.6.3): the monomial `X_0 Y_0` occurs in every component.
See more: Hazewinkel, Formal Groups and Applications, Definition (9.6.1).
Catalogue: ht-def-infinite-dimensional-formal-group-law. -/
theorem InfiniteDimFormalGroup.not_exists_of_infinite_support :
    ¬ ∃ G : InfiniteDimFormalGroup ℤ ℕ,
      G.law = fun i ↦ X (0, i) + X (1, i) + X (0, 0) * X (1, 0) := by
  classical
  rintro ⟨G, hG⟩
  have hfin := G.hasSubst_law.coeff_zero (Finsupp.single (0, 0) 1 + Finsupp.single (1, 0) 1)
  refine Set.infinite_univ (α := ℕ) (hfin.subset fun i _ ↦ ?_)
  show coeff _ (G.law i) ≠ 0
  rw [hG, map_add, map_add, coeff_X_mul_X, coeff_X, coeff_X, if_pos rfl, if_neg, if_neg]
  · norm_num
  all_goals
    intro hd
    have := congrArg Finsupp.degree hd
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single, Finsupp.degree_single] at this
    omega

/-- Characterisation: the linear coefficients of `f_U` carry no `U`: `a_{e(j)}(i) = δ_{ij}`, so
`f_U(X) ≡ X` modulo degree `2` in `X`.
See more: Hazewinkel, Formal Groups and Applications, Remark (9.6.8), equations (9.6.9)-(9.6.11).
Catalogue: ht-con-the-substitute-i-vector-f-u-x-y-for-a-universal-infinite-dim. -/
theorem InfiniteDimFormalGroup.substituteLogCoeff_single {I : Type*} [DecidableEq I]
    (χ : MvFormalGroup.HazewinkelChoice) (i j : I) :
    substituteLogCoeff χ (Finsupp.single j 1) i = if i = j then 1 else 0 := by
  classical
  have hS : {x : List ℕ × (I →₀ ℕ) | (∀ q ∈ x.1, IsPrimePow q) ∧
      x.2 ∈ Finsupp.nonPrimePowerIndices I ∧ x.1.prod • x.2 = Finsupp.single j 1} =
      {([], Finsupp.single j 1)} := by
    ext ⟨l, d⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hl, -, hd⟩
      have hj := DFunLike.congr_fun hd j
      rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same] at hj
      have hl0 : l = [] := by
        cases l with
        | nil => rfl
        | cons q l' =>
          rw [List.prod_cons, mul_assoc] at hj
          exact absurd (Nat.dvd_one.1 (Dvd.intro _ hj)) (hl q List.mem_cons_self).one_lt.ne'
      subst hl0
      exact ⟨rfl, by simpa using hd⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨by simp, ⟨by simp, fun k m hm h ↦ ?_⟩, by simp⟩
      have := congrArg Finsupp.degree h
      rw [Finsupp.degree_single, Finsupp.degree_single] at this
      exact not_isPrimePow_one (this ▸ hm)
  rw [substituteLogCoeff, hS, finsum_mem_singleton]
  have hdeg : ¬ 2 ≤ (Finsupp.single j 1 : I →₀ ℕ).degree := by
    rw [Finsupp.degree_single]; omega
  simp only [MvFormalGroup.HazewinkelChoice.seqCoeff, one_smul, substituteMonomial,
    substituteU, hdeg, dite_false, Finsupp.single_left_inj one_ne_zero, eq_comm]

/-- Characterisation: in the joint variables, the coefficient of `X_j` in `f_U(X)_i` is `δ_{ij}`
(`X_j` is `Sum.inr j`, not a `U`).
See more: Hazewinkel, Formal Groups and Applications, Remark (9.6.8), equations (9.6.9)-(9.6.11).
Catalogue: ht-con-the-substitute-i-vector-f-u-x-y-for-a-universal-infinite-dim. -/
theorem InfiniteDimFormalGroup.coeff_substituteLog_single {I : Type*} [DecidableEq I]
    (χ : MvFormalGroup.HazewinkelChoice) (i j : I) :
    coeff (Finsupp.single (Sum.inr j) 1) (substituteLog χ i) = if i = j then 1 else 0 := by
  classical
  have hp : Finsupp.sumFinsuppEquivProdFinsupp
      (Finsupp.single (Sum.inr j : SubstituteIndex I ⊕ I) 1) = (0, Finsupp.single j 1) := by
    ext x
    · simp
    · simp [Finsupp.single_apply]
  change coeff (Finsupp.sumFinsuppEquivProdFinsupp _).1
    (substituteLogCoeff χ (Finsupp.sumFinsuppEquivProdFinsupp _).2 i) = _
  rw [hp, substituteLogCoeff_single]
  split_ifs <;> simp

/-- Characterisation: `F_U` solves `f_U(F_U) = f_U(X) + f_U(Y)` (with (9.6.9)) whenever some
`I`-vector does (the existence is Hazewinkel's result).
See more: Hazewinkel, Formal Groups and Applications, Remark (9.6.8), equations (9.6.9)-(9.6.11).
Catalogue: ht-con-the-substitute-i-vector-f-u-x-y-for-a-universal-infinite-dim. -/
theorem InfiniteDimFormalGroup.substitute_spec {I : Type*} (χ : MvFormalGroup.HazewinkelChoice)
    (h : ∃ F : I → MvPowerSeries (SubstituteIndex I ⊕ (Fin 2 × I)) ℤ, HasSubst F ∧ ∀ i,
      (substituteLog χ i).subst (Sum.elim (fun u ↦ X (.inl u)) fun j ↦
          (F j).map (Int.castRingHom ℚ)) =
        (substituteLog χ i).subst (Sum.elim (fun u ↦ X (.inl u)) fun j ↦
            (X (.inr (0, j)) : MvPowerSeries (SubstituteIndex I ⊕ (Fin 2 × I)) ℚ)) +
          (substituteLog χ i).subst (Sum.elim (fun u ↦ X (.inl u)) fun j ↦
            (X (.inr (1, j)) : MvPowerSeries (SubstituteIndex I ⊕ (Fin 2 × I)) ℚ))) :
    HasSubst (substitute (I := I) χ) ∧ ∀ i,
      (substituteLog χ i).subst (Sum.elim (fun u ↦ X (.inl u)) fun j ↦
          (substitute χ j).map (Int.castRingHom ℚ)) =
        (substituteLog χ i).subst (Sum.elim (fun u ↦ X (.inl u)) fun j ↦
            (X (.inr (0, j)) : MvPowerSeries (SubstituteIndex I ⊕ (Fin 2 × I)) ℚ)) +
          (substituteLog χ i).subst (Sum.elim (fun u ↦ X (.inl u)) fun j ↦
            (X (.inr (1, j)) : MvPowerSeries (SubstituteIndex I ⊕ (Fin 2 × I)) ℚ)) :=
  Classical.epsilon_spec h

/-- Characterisation: the first nonlinear coefficient of `f_U` is `a_{2e(j)}(i) = d(2) U(i, 2e(j))`
(its only decomposition is `([2], e(j))`); this reaches the `t ≥ 1` branch of
`substituteMonomial`, the coefficientwise sum over `j ∈ I`.
See more: Hazewinkel, Formal Groups and Applications, Remark (9.6.8), equations (9.6.9)-(9.6.11).
Catalogue: ht-con-the-substitute-i-vector-f-u-x-y-for-a-universal-infinite-dim. -/
theorem InfiniteDimFormalGroup.substituteLogCoeff_single_two {I : Type*}
    (χ : MvFormalGroup.HazewinkelChoice) (i j : I) :
    substituteLogCoeff χ (Finsupp.single j 2) i =
      χ.seqCoeff [2] • X (i, ⟨Finsupp.single j 2, by simp⟩) := by
  classical
  have hS : {x : List ℕ × (I →₀ ℕ) | (∀ q ∈ x.1, IsPrimePow q) ∧
      x.2 ∈ Finsupp.nonPrimePowerIndices I ∧ x.1.prod • x.2 = Finsupp.single j 2} =
      {([2], Finsupp.single j 1)} := by
    ext ⟨l, d⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hl, ⟨hd0, hdp⟩, hd⟩
      have hj := DFunLike.congr_fun hd j
      rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same] at hj
      cases l with
      | nil =>
        exact absurd (by simpa using hd) (hdp j 2 (Nat.prime_two.isPrimePow))
      | cons q l' =>
        have hq := hl q List.mem_cons_self
        have hl' : ∀ r ∈ l', IsPrimePow r := fun r hr ↦ hl r (List.mem_cons_of_mem _ hr)
        have hpos : 0 < l'.prod := List.prod_pos fun r hr ↦ (hl' r hr).pos
        rw [List.prod_cons] at hj
        have hq2 : q ≤ 2 := Nat.le_of_dvd two_pos (Dvd.intro _ ((mul_assoc _ _ _).symm.trans hj))
        have hq2' : q = 2 := by have := hq.two_le; omega
        subst hq2'
        have hrest : l'.prod * d j = 1 :=
          Nat.eq_of_mul_eq_mul_left two_pos
            (((mul_assoc _ _ _).symm.trans hj).trans (mul_one 2).symm)
        have hl'1 : l'.prod = 1 := Nat.eq_one_of_mul_eq_one_right hrest
        have hdj1 : d j = 1 := Nat.eq_one_of_mul_eq_one_left hrest
        have hl'0 : l' = [] := by
          cases l' with
          | nil => rfl
          | cons r l'' =>
            rw [List.prod_cons] at hl'1
            exact absurd (Nat.eq_one_of_mul_eq_one_right hl'1)
              (hl' r List.mem_cons_self).one_lt.ne'
        subst hl'0
        refine ⟨rfl, ?_⟩
        ext k
        have hk := DFunLike.congr_fun hd k
        simp only [List.prod_cons, List.prod_nil, mul_one, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_apply] at hk ⊢
        split_ifs at hk ⊢ with h
        · subst h; exact hdj1
        · omega
    · rintro ⟨rfl, rfl⟩
      refine ⟨by simpa using Nat.prime_two.isPrimePow, ⟨by simp, fun k m hm h ↦ ?_⟩, ?_⟩
      · have := congrArg Finsupp.degree h
        rw [Finsupp.degree_single, Finsupp.degree_single] at this
        exact not_isPrimePow_one (this ▸ hm)
      · ext k
        simp [Finsupp.single_apply]
  rw [substituteLogCoeff, hS, finsum_mem_singleton]
  congr 1
  have h1 : ∀ k, ¬ 2 ≤ (Finsupp.single k 1 : I →₀ ℕ).degree := fun k ↦ by
    rw [Finsupp.degree_single]; omega
  have h2 : ∀ k, 2 ≤ (2 • Finsupp.single k 1 : I →₀ ℕ).degree := fun k ↦ by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.degree_single]
  have hs1 : ((1 : MvPowerSeries (SubstituteIndex I) ℚ).subst
      fun u ↦ (X u : MvPowerSeries (SubstituteIndex I) ℚ) ^ 2) = 1 := by
    rw [← MvPolynomial.coe_one, subst_coe, map_one, MvPolynomial.coe_one]
  have hs0 : ((0 : MvPowerSeries (SubstituteIndex I) ℚ).subst
      fun u ↦ (X u : MvPowerSeries (SubstituteIndex I) ℚ) ^ 2) = 0 := by
    rw [← MvPolynomial.coe_zero, subst_coe, map_zero, MvPolynomial.coe_zero]
  ext e
  rw [substituteMonomial]
  change ∑ᶠ k, coeff e _ = _
  rw [finsum_eq_single _ j]
  · simp only [substituteMonomial, substituteU, h1, h2, dite_false, dite_true, if_true, hs1,
      mul_one]
    congr 3
    simp [Finsupp.smul_single]
  · intro k hk
    simp only [substituteMonomial, substituteU, h1, dite_false,
      Finsupp.single_left_inj one_ne_zero, if_neg (Ne.symm hk), hs0, mul_zero, map_zero]

/-- Characterisation: `a_{2e(j)}(i) = U(i, 2e(j))/2` for every admissible choice, as `n(2) = 1`.
See more: Hazewinkel, Formal Groups and Applications, Remark (9.6.8), equations (9.6.9)-(9.6.11).
Catalogue: ht-con-the-substitute-i-vector-f-u-x-y-for-a-universal-infinite-dim. -/
theorem InfiniteDimFormalGroup.substituteLogCoeff_single_two_eq_half {I : Type*}
    (χ : MvFormalGroup.HazewinkelChoice) (i j : I) :
    substituteLogCoeff χ (Finsupp.single j 2) i =
      (1 / 2 : ℚ) • X (i, ⟨Finsupp.single j 2, by simp⟩) := by
  rw [substituteLogCoeff_single_two, MvFormalGroup.HazewinkelChoice.seqCoeff,
    MvFormalGroup.HazewinkelChoice.seqCoeff, χ.n_singleton 2 Nat.prime_two.isPrimePow,
    Nat.prime_two.minFac_eq, mul_one, Int.cast_one, Nat.cast_ofNat]

/-- The power series with no term of degree `≤ N` among the monomials satisfying `p` (an ideal
when `p` is closed downwards). -/
private def lowIdeal {σ R : Type*} [CommRing R] (p : (σ →₀ ℕ) → Prop)
    (hp : ∀ a b, a ≤ b → p b → p a) (N : ℕ) : Ideal (MvPowerSeries σ R) where
  carrier := {P | ∀ e, p e → e.degree ≤ N → coeff e P = 0}
  add_mem' {P Q} hP hQ e he hN := by
    rw [map_add, hP e he hN, hQ e he hN, add_zero]
  zero_mem' _ _ _ := map_zero _
  smul_mem' c P hP e he hN := by
    classical
    rw [smul_eq_mul, coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    have hd := congrArg Finsupp.degree hx
    rw [map_add] at hd
    rw [hP x.2 (hp _ _ (hx ▸ le_add_self) he) (by omega), mul_zero]

private theorem mem_lowIdeal {σ R : Type*} [CommRing R] {p : (σ →₀ ℕ) → Prop}
    {hp : ∀ a b, a ≤ b → p b → p a} {N : ℕ} {P : MvPowerSeries σ R} :
    P ∈ lowIdeal p hp N ↔ ∀ e, p e → e.degree ≤ N → coeff e P = 0 := Iff.rfl

private theorem mul_mem_lowIdeal_succ {σ R : Type*} [CommRing R] {p : (σ →₀ ℕ) → Prop}
    {hp : ∀ a b, a ≤ b → p b → p a} {N : ℕ} {P Q : MvPowerSeries σ R}
    (hP : P ∈ lowIdeal p hp N) (hQ : constantCoeff Q = 0) :
    P * Q ∈ lowIdeal p hp (N + 1) := by
  classical
  intro e he hN
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  have hd := congrArg Finsupp.degree hx
  rw [map_add] at hd
  by_cases h1 : x.1.degree ≤ N
  · rw [mem_lowIdeal.1 hP x.1 (hp _ _ (hx ▸ le_self_add) he) h1, zero_mul]
  · rw [(Finsupp.degree_eq_zero_iff x.2).1 (by omega), coeff_zero_eq_constantCoeff_apply, hQ,
      mul_zero]

/-- The degree of the `β`-part (the `X`-`Y`-part) of a monomial in `α ⊕ β`. -/
private abbrev xyDeg {α β : Type*} (e : α ⊕ β →₀ ℕ) : ℕ :=
  (Finsupp.sumFinsuppEquivProdFinsupp e).2.degree

private theorem xyDeg_add {α β : Type*} (a b : α ⊕ β →₀ ℕ) :
    xyDeg (a + b) = xyDeg a + xyDeg b := by
  rw [xyDeg, xyDeg, xyDeg, ← map_add]
  congr 1
  ext x
  simp

private theorem xyDeg_single_inr {α β : Type*} (t : β) :
    xyDeg (Finsupp.single (Sum.inr t : α ⊕ β) 1) = 1 := by
  classical
  rw [xyDeg, show (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inr t : α ⊕ β) 1)).2 =
    Finsupp.single t 1 by ext x; simp [Finsupp.single_apply], Finsupp.degree_single]

private theorem xyDeg_zero {α β : Type*} : xyDeg (0 : α ⊕ β →₀ ℕ) = 0 := by
  simp [xyDeg]

private theorem xyDeg_le_one_of_le {α β : Type*} (a b : α ⊕ β →₀ ℕ) (h : a ≤ b)
    (hb : xyDeg b ≤ 1) : xyDeg a ≤ 1 := by
  obtain ⟨c, rfl⟩ := exists_add_of_le h
  rw [xyDeg_add] at hb
  omega

private theorem xyDeg_eq_zero_of_le {α β : Type*} (a b : α ⊕ β →₀ ℕ) (h : a ≤ b)
    (hb : xyDeg b = 0) : xyDeg a = 0 := by
  obtain ⟨c, rfl⟩ := exists_add_of_le h
  rw [xyDeg_add] at hb
  omega

private theorem mul_mem_lowIdeal_xyDeg {α β R : Type*} [CommRing R] {N : ℕ}
    {P Q : MvPowerSeries (α ⊕ β) R}
    (hP : P ∈ lowIdeal (fun e ↦ xyDeg e = 0) xyDeg_eq_zero_of_le N)
    (hQ : Q ∈ lowIdeal (fun e ↦ xyDeg e = 0) xyDeg_eq_zero_of_le N) :
    P * Q ∈ lowIdeal (fun e ↦ xyDeg e ≤ 1) xyDeg_le_one_of_le (N + 1) := by
  classical
  intro e he hN
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  have hd := congrArg Finsupp.degree hx
  have hw := congrArg xyDeg hx
  rw [map_add] at hd
  rw [xyDeg_add] at hw
  have he' : xyDeg e ≤ 1 := he
  rcases Nat.eq_zero_or_pos (xyDeg x.1) with h1 | h1
  · by_cases hN1 : x.1.degree ≤ N
    · rw [mem_lowIdeal.1 hP x.1 h1 hN1, zero_mul]
    · have h2 : x.2 = 0 := (Finsupp.degree_eq_zero_iff x.2).1 (by omega)
      rw [mem_lowIdeal.1 hQ x.2 (by rw [h2, xyDeg_zero]) (by rw [h2, map_zero]; omega), mul_zero]
  · have h2 : xyDeg x.2 = 0 := by omega
    by_cases hN2 : x.2.degree ≤ N
    · rw [mem_lowIdeal.1 hQ x.2 h2 hN2, mul_zero]
    · have h1' : x.1 = 0 := (Finsupp.degree_eq_zero_iff x.1).1 (by omega)
      rw [h1', xyDeg_zero] at h1
      omega

private theorem substituteLogCoeff_zero {I : Type*} (χ : MvFormalGroup.HazewinkelChoice) (i : I) :
    substituteLogCoeff χ 0 i = 0 := by
  have hS : {x : List ℕ × (I →₀ ℕ) | (∀ q ∈ x.1, IsPrimePow q) ∧
      x.2 ∈ Finsupp.nonPrimePowerIndices I ∧ x.1.prod • x.2 = 0} = ∅ := by
    ext ⟨l, d⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hl, ⟨hd0, -⟩, hd⟩
    rcases smul_eq_zero.1 hd with h | h
    · exact List.prod_ne_zero (fun h0 ↦ (hl 0 h0).ne_zero rfl) h
    · exact hd0 h
  rw [substituteLogCoeff, hS, finsum_mem_empty]

/-- Every monomial of `f_U(X)_i` other than `X_i` either has coefficient `0` or is divisible by
a product `X_j X_k`. -/
private theorem coeff_substituteLog_eq_zero_or {I : Type*} (χ : MvFormalGroup.HazewinkelChoice)
    (i : I) (d : SubstituteIndex I ⊕ I →₀ ℕ) (hd : d ≠ Finsupp.single (.inr i) 1) :
    coeff d (substituteLog χ i) = 0 ∨ ∃ (d' : SubstituteIndex I ⊕ I →₀ ℕ) (j k : I),
      d = d' + Finsupp.single (.inr k) 1 + Finsupp.single (.inr j) 1 := by
  classical
  change coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
    (substituteLogCoeff χ (Finsupp.sumFinsuppEquivProdFinsupp d).2 i) = 0 ∨ _
  by_cases h0 : ∀ j, d (.inr j) = 0
  · left
    rw [show (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 by ext j; simp [h0],
      substituteLogCoeff_zero, map_zero]
  push Not at h0
  obtain ⟨j, hj⟩ := h0
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + Finsupp.single (.inr j) 1 :=
    ⟨d - Finsupp.single (.inr j) 1,
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))).symm⟩
  by_cases h1 : ∀ k, d' (.inr k) = 0
  · left
    have hn : (Finsupp.sumFinsuppEquivProdFinsupp (d' + Finsupp.single (.inr j) 1)).2 =
        Finsupp.single j 1 := by
      ext k; simp [h1, Finsupp.single_apply]
    rw [hn, substituteLogCoeff_single]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, coeff_one, if_neg]
      intro hc
      apply hd
      refine Finsupp.ext fun v ↦ ?_
      rcases v with u | k
      · simpa using DFunLike.congr_fun hc u
      · simp [h1 k]
    · rw [if_neg hij, map_zero]
  · right
    push Not at h1
    obtain ⟨k, hk⟩ := h1
    obtain ⟨d'', rfl⟩ : ∃ d'', d' = d'' + Finsupp.single (.inr k) 1 :=
      ⟨d' - Finsupp.single (.inr k) 1,
        (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))).symm⟩
    exact ⟨d'', j, k, rfl⟩

private theorem prod_add_single_add_single {σ R : Type*} [CommSemiring R] (a : σ → R)
    (d : σ →₀ ℕ) (s t : σ) :
    ((d + Finsupp.single s 1 + Finsupp.single t 1).prod fun v m ↦ a v ^ m) =
      (d.prod fun v m ↦ a v ^ m) * (a s * a t) := by
  rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), pow_one, pow_one,
    mul_assoc]

private theorem hasSubst_sumElim {α β τ R : Type*} [CommRing R] {f : α → MvPowerSeries τ R}
    {g : β → MvPowerSeries τ R} (hf : HasSubst f) (hg : HasSubst g) : HasSubst (Sum.elim f g) :=
  ⟨fun s ↦ by rcases s with s | s; exacts [hf.const_coeff s, hg.const_coeff s],
    fun d ↦ (((hf.coeff_zero d).image Sum.inl).union ((hg.coeff_zero d).image Sum.inr)).subset
      fun s hs ↦ by
        rcases s with s | s
        · exact Or.inl ⟨s, hs, rfl⟩
        · exact Or.inr ⟨s, hs, rfl⟩⟩

private theorem hasSubst_X_comp {σ τ R : Type*} [CommRing R] (f : σ → τ)
    (hf : Function.Injective f) : HasSubst (fun s ↦ (X (f s) : MvPowerSeries τ R)) := by
  classical
  refine ⟨fun s ↦ by simp, fun d ↦ ((Set.finite_singleton d).preimage
    (f := fun s ↦ Finsupp.single (f s) 1) fun s _ t _ h ↦
      hf (Finsupp.single_left_injective one_ne_zero h)).subset fun s hs ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, coeff_X] at hs
  split_ifs at hs with h
  · exact h.symm
  · exact absurd rfl hs

private theorem hasSubst_map {σ τ : Type*} {a : σ → MvPowerSeries τ ℤ} (ha : HasSubst a) :
    HasSubst fun s ↦ (a s).map (Int.castRingHom ℚ) :=
  ⟨fun s ↦ by rw [constantCoeff_map]; exact (ha.const_coeff s).map _,
    fun d ↦ (ha.coeff_zero d).subset fun s hs h ↦ hs (by rw [coeff_map, h, map_zero])⟩

private theorem constantCoeff_map_eq_zero {σ τ : Type*} {a : σ → MvPowerSeries τ ℤ}
    (ha : HasSubst a) (s : σ) : constantCoeff ((a s).map (Int.castRingHom ℚ)) = 0 := by
  rw [constantCoeff_map, (ha.const_coeff s).eq_zero, map_zero]

/-- Below `X`-`Y`-degree `2`, `f_U(G)_i` has the coefficients of `G_i`, provided no `G_j` has a
pure-`U` term of degree `≤ N`. -/
private theorem coeff_subst_substituteLog_low {I : Type*} (χ : MvFormalGroup.HazewinkelChoice)
    (G : I → MvPowerSeries (SubstituteIndex I ⊕ (Fin 2 × I)) ℚ)
    (hG : HasSubst (Sum.elim (fun u ↦ X (.inl u)) G)) {N : ℕ}
    (hW : ∀ j, G j ∈ lowIdeal (fun e ↦ xyDeg e = 0) xyDeg_eq_zero_of_le N) (i : I)
    (e : SubstituteIndex I ⊕ (Fin 2 × I) →₀ ℕ) (he : xyDeg e ≤ 1) (hN : e.degree ≤ N + 1) :
    coeff e ((substituteLog χ i).subst (Sum.elim (fun u ↦ X (.inl u)) G)) = coeff e (G i) := by
  classical
  rw [coeff_subst hG, finsum_eq_single _ (Finsupp.single (.inr i) 1)]
  · rw [coeff_substituteLog_single, if_pos rfl, one_smul, Finsupp.prod_single_index (by simp),
      pow_one, Sum.elim_inr]
  · intro d hd
    rcases coeff_substituteLog_eq_zero_or χ i d hd with h | ⟨d', j, k, rfl⟩
    · rw [h, zero_smul]
    · rw [prod_add_single_add_single, Sum.elim_inr, Sum.elim_inr,
        mem_lowIdeal.1 (Ideal.mul_mem_left _ _ (mul_mem_lowIdeal_xyDeg (hW k) (hW j))) e he hN,
        smul_zero]

/-- If two substitutions agree below degree `N + 1` on the monomials satisfying `p`, so do the
images of `f_U`, up to the linear term. -/
private theorem coeff_subst_substituteLog_sub {I : Type*} (χ : MvFormalGroup.HazewinkelChoice)
    {p : (SubstituteIndex I ⊕ (Fin 2 × I) →₀ ℕ) → Prop} {hp : ∀ a b, a ≤ b → p b → p a} {N : ℕ}
    (a b : SubstituteIndex I ⊕ I → MvPowerSeries (SubstituteIndex I ⊕ (Fin 2 × I)) ℚ)
    (ha : HasSubst a) (hb : HasSubst b) (ha0 : ∀ s, constantCoeff (a s) = 0)
    (hb0 : ∀ s, constantCoeff (b s) = 0) (hab : ∀ s, a s - b s ∈ lowIdeal p hp N) (i : I)
    (e : SubstituteIndex I ⊕ (Fin 2 × I) →₀ ℕ) (he : p e) (hN : e.degree ≤ N + 1) :
    coeff e ((substituteLog χ i).subst a) - coeff e ((substituteLog χ i).subst b) =
      coeff e (a (.inr i)) - coeff e (b (.inr i)) := by
  classical
  rw [coeff_subst ha, coeff_subst hb,
    ← finsum_sub_distrib (coeff_subst_finite ha _ _) (coeff_subst_finite hb _ _),
    finsum_eq_single _ (Finsupp.single (.inr i) 1)]
  · rw [coeff_substituteLog_single, if_pos rfl, one_smul, one_smul,
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), pow_one, pow_one]
  · intro d hd
    rw [← smul_sub, ← map_sub]
    rcases coeff_substituteLog_eq_zero_or χ i d hd with h | ⟨d', j, k, rfl⟩
    · rw [h, zero_smul]
    · rw [prod_add_single_add_single, prod_add_single_add_single]
      have hd' : (d'.prod fun v m ↦ a v ^ m) - (d'.prod fun v m ↦ b v ^ m) ∈
          lowIdeal p hp N := by
        rw [← Ideal.Quotient.eq, map_finsuppProd, map_finsuppProd]
        simp only [map_pow, Ideal.Quotient.eq.2 (hab _)]
      have key : (d'.prod fun v m ↦ a v ^ m) * (a (.inr k) * a (.inr j)) -
          (d'.prod fun v m ↦ b v ^ m) * (b (.inr k) * b (.inr j)) =
          ((d'.prod fun v m ↦ a v ^ m) - (d'.prod fun v m ↦ b v ^ m)) * a (.inr k) *
              a (.inr j) +
            (d'.prod fun v m ↦ b v ^ m) * ((a (.inr k) - b (.inr k)) * a (.inr j) +
              (a (.inr j) - b (.inr j)) * b (.inr k)) := by ring
      rw [key, mem_lowIdeal.1 (Ideal.add_mem _
        (Ideal.mul_mem_right _ _ (mul_mem_lowIdeal_succ hd' (ha0 _)))
        (Ideal.mul_mem_left _ _ (Ideal.add_mem _ (mul_mem_lowIdeal_succ (hab _) (ha0 _))
          (mul_mem_lowIdeal_succ (hab _) (hb0 _))))) e he hN, smul_zero]

/-- Characterisation (9.6.10), first half, given that some `I`-vector solves the defining equation
(Hazewinkel's existence result): `F_U(X, Y) ≡ X + Y` modulo degree `2` in `X` and `Y`, i.e. at
every monomial `U^a X^m Y^n` with `|m| + |n| < 2`, whatever the `U`-part `U^a`.
See more: Hazewinkel, Formal Groups and Applications, Remark (9.6.8), equations (9.6.9)-(9.6.11).
Catalogue: ht-con-the-substitute-i-vector-f-u-x-y-for-a-universal-infinite-dim. -/
theorem InfiniteDimFormalGroup.substitute_modEqDegree {I : Type*}
    (χ : MvFormalGroup.HazewinkelChoice)
    (h : ∃ F : I → MvPowerSeries (SubstituteIndex I ⊕ (Fin 2 × I)) ℤ, HasSubst F ∧ ∀ i,
      (substituteLog χ i).subst (Sum.elim (fun u ↦ X (.inl u)) fun j ↦
          (F j).map (Int.castRingHom ℚ)) =
        (substituteLog χ i).subst (Sum.elim (fun u ↦ X (.inl u)) fun j ↦
            (X (.inr (0, j)) : MvPowerSeries (SubstituteIndex I ⊕ (Fin 2 × I)) ℚ)) +
          (substituteLog χ i).subst (Sum.elim (fun u ↦ X (.inl u)) fun j ↦
            (X (.inr (1, j)) : MvPowerSeries (SubstituteIndex I ⊕ (Fin 2 × I)) ℚ)))
    (i : I) (e : SubstituteIndex I ⊕ (Fin 2 × I) →₀ ℕ)
    (he : (Finsupp.sumFinsuppEquivProdFinsupp e).2.degree < 2) :
    coeff e (substitute χ i) = coeff e (X (.inr (0, i)) + X (.inr (1, i)) :
      MvPowerSeries (SubstituteIndex I ⊕ (Fin 2 × I)) ℤ) := by
  classical
  obtain ⟨hS, hEq⟩ := substitute_spec χ h
  have hsub : ∀ G : I → MvPowerSeries (SubstituteIndex I ⊕ (Fin 2 × I)) ℚ, HasSubst G →
      HasSubst (Sum.elim (fun u ↦ X (.inl u)) G) := fun G hG ↦
    hasSubst_sumElim (hasSubst_X_comp _ Sum.inl_injective) hG
  have hZ : ∀ k : Fin 2, HasSubst fun j : I ↦
      (X (.inr (k, j)) : MvPowerSeries (SubstituteIndex I ⊕ (Fin 2 × I)) ℚ) := fun k ↦
    hasSubst_X_comp _ fun a b hab ↦ by simpa using hab
  have hZW : ∀ (k : Fin 2) N j, (X (.inr (k, j)) :
      MvPowerSeries (SubstituteIndex I ⊕ (Fin 2 × I)) ℚ) ∈
        lowIdeal (fun e ↦ xyDeg e = 0) xyDeg_eq_zero_of_le N := by
    intro k N j e he _
    rw [coeff_X, if_neg]
    rintro rfl
    rw [xyDeg_single_inr] at he
    exact one_ne_zero he
  have key : ∀ N j e, xyDeg e ≤ 1 → e.degree ≤ N →
      coeff e ((substitute χ j).map (Int.castRingHom ℚ)) =
        coeff e (X (.inr (0, j)) + X (.inr (1, j)) :
          MvPowerSeries (SubstituteIndex I ⊕ (Fin 2 × I)) ℚ) := by
    intro N
    induction N with
    | zero =>
      intro j e _ hN
      rw [(Finsupp.degree_eq_zero_iff e).1 (by omega), coeff_zero_eq_constantCoeff_apply,
        coeff_zero_eq_constantCoeff_apply, constantCoeff_map_eq_zero hS, map_add,
        constantCoeff_X, constantCoeff_X, add_zero]
    | succ N ih =>
      have hW : ∀ j : I, (substitute χ j).map (Int.castRingHom ℚ) ∈
          lowIdeal (fun e ↦ xyDeg e = 0) xyDeg_eq_zero_of_le N := by
        intro j e he hN
        rw [ih j e (by omega) hN]
        exact mem_lowIdeal.1 (Ideal.add_mem _ (hZW 0 N j) (hZW 1 N j)) e he hN
      intro j e he hN
      have h1 := coeff_subst_substituteLog_low χ _ (hsub _ (hasSubst_map hS)) hW j e he hN
      have h2 := coeff_subst_substituteLog_low χ _ (hsub _ (hZ 0)) (hZW 0 N) j e he hN
      have h3 := coeff_subst_substituteLog_low χ _ (hsub _ (hZ 1)) (hZW 1 N) j e he hN
      rw [← h1, hEq j, map_add, h2, h3, map_add]
  have := key e.degree i e (by unfold xyDeg; omega) le_rfl
  rw [coeff_map, eq_intCast] at this
  simp only [map_add, coeff_X] at this ⊢
  exact_mod_cast this

/-- Characterisation: `F_U` is the unique integral `I`-vector with (9.6.9) solving
`f_U(F) = f_U(X) + f_U(Y)` over `ℚ` (`f_U ≡ X` modulo degree `2` is invertible).
See more: Hazewinkel, Formal Groups and Applications, Remark (9.6.8), equations (9.6.9)-(9.6.11).
Catalogue: ht-con-the-substitute-i-vector-f-u-x-y-for-a-universal-infinite-dim. -/
theorem InfiniteDimFormalGroup.eq_substitute {I : Type*} (χ : MvFormalGroup.HazewinkelChoice)
    (F : I → MvPowerSeries (SubstituteIndex I ⊕ (Fin 2 × I)) ℤ) (hF : HasSubst F)
    (hFeq : ∀ i, (substituteLog χ i).subst (Sum.elim (fun u ↦ X (.inl u)) fun j ↦
        (F j).map (Int.castRingHom ℚ)) =
      (substituteLog χ i).subst (Sum.elim (fun u ↦ X (.inl u)) fun j ↦
          (X (.inr (0, j)) : MvPowerSeries (SubstituteIndex I ⊕ (Fin 2 × I)) ℚ)) +
        (substituteLog χ i).subst (Sum.elim (fun u ↦ X (.inl u)) fun j ↦
          (X (.inr (1, j)) : MvPowerSeries (SubstituteIndex I ⊕ (Fin 2 × I)) ℚ))) :
    F = substitute χ := by
  classical
  obtain ⟨hS, hSeq⟩ := substitute_spec χ ⟨F, hF, hFeq⟩
  have hsub : ∀ G : I → MvPowerSeries (SubstituteIndex I ⊕ (Fin 2 × I)) ℚ, HasSubst G →
      HasSubst (Sum.elim (fun u ↦ X (.inl u)) G) := fun G hG ↦
    hasSubst_sumElim (hasSubst_X_comp _ Sum.inl_injective) hG
  have h0 : ∀ (G : I → MvPowerSeries (SubstituteIndex I ⊕ (Fin 2 × I)) ℤ), HasSubst G →
      ∀ s, constantCoeff (Sum.elim (fun u ↦ X (.inl u))
        (fun j ↦ (G j).map (Int.castRingHom ℚ)) s) = 0 := by
    rintro G hG (u | j)
    · exact constantCoeff_X _
    · exact constantCoeff_map_eq_zero hG j
  have key : ∀ N j e, e.degree ≤ N → coeff e ((F j).map (Int.castRingHom ℚ)) =
      coeff e ((substitute χ j).map (Int.castRingHom ℚ)) := by
    intro N
    induction N with
    | zero =>
      intro j e hN
      rw [(Finsupp.degree_eq_zero_iff e).1 (by omega), coeff_zero_eq_constantCoeff_apply,
        coeff_zero_eq_constantCoeff_apply, constantCoeff_map_eq_zero hS,
        constantCoeff_map_eq_zero hF]
    | succ N ih =>
      intro j e hN
      have := coeff_subst_substituteLog_sub χ (p := fun _ ↦ True) (hp := fun _ _ _ _ ↦ trivial)
        (N := N) _ _ (hsub _ (hasSubst_map hF)) (hsub _ (hasSubst_map hS)) (h0 F hF)
        (h0 _ hS) (by
          rintro (u | k) e' - he'
          · rw [Sum.elim_inl, Sum.elim_inl, sub_self, map_zero]
          · rw [Sum.elim_inr, Sum.elim_inr, map_sub, sub_eq_zero]
            exact ih k e' he') j e trivial hN
      rw [hFeq j, hSeq j, sub_self, Sum.elim_inr, Sum.elim_inr] at this
      exact sub_eq_zero.1 this.symm
  funext j
  ext e
  exact Int.cast_injective (by simpa only [coeff_map, eq_intCast] using key e.degree j e le_rfl)

/-- Characterisation: in `F_{U,K}` only finitely many indeterminates `U(n, i)` survive for each
multi-index `n` (those with `i ∈ K(n)`), which is what makes (9.6.3) possible.
See more: Hazewinkel, Formal Groups and Applications, (9.6.12).
Catalogue: ht-con-genuine-infinite-dimensional-formal-group-laws-obtained-by-t. -/
theorem InfiniteDimFormalGroup.finite_truncatedIndex {I : Type*} (K : (I →₀ ℕ) → Finset I)
    (n : I →₀ ℕ) : {u : TruncatedIndex K | u.1.2.1 = n}.Finite := by
  refine Set.Finite.of_finite_image (f := fun u : TruncatedIndex K ↦ u.1.1)
    ((K n).finite_toSet.subset ?_) ?_
  · rintro _ ⟨u, hu, rfl⟩
    rw [Finset.mem_coe, ← (hu : u.1.2.1 = n)]
    exact u.2
  · intro u hu v hv huv
    exact Subtype.ext (Prod.ext huv
      (Subtype.ext ((hu : u.1.2.1 = n).trans (hv : v.1.2.1 = n).symm)))

/-- Degenerate: with every `K(n) = ∅` all the `U(n, i)` are set to `0`.
See more: Hazewinkel, Formal Groups and Applications, (9.6.12).
Catalogue: ht-con-genuine-infinite-dimensional-formal-group-laws-obtained-by-t. -/
theorem InfiniteDimFormalGroup.isEmpty_truncatedIndex_empty (I : Type*) :
    IsEmpty (TruncatedIndex fun _ : I →₀ ℕ ↦ (∅ : Finset I)) :=
  ⟨fun u ↦ Finset.notMem_empty _ u.2⟩

/-- For an injective `ι`, the substitution `ι t ↦ X t`, every other variable `↦ 0`, sends a
monomial `X^d` either to `0` or to `X^m` with `d = m.mapDomain ι`. -/
private theorem prod_pow_killing {σ τ R : Type*} [CommSemiring R] (ι : τ → σ)
    (a : σ → MvPowerSeries τ R) (ha : ∀ t, a (ι t) = X t)
    (ha0 : ∀ s, s ∉ Set.range ι → a s = 0) (d : σ →₀ ℕ) :
    (d.prod fun s k ↦ a s ^ k) = 0 ∨
      ∃ m : τ →₀ ℕ, d = m.mapDomain ι ∧ (d.prod fun s k ↦ a s ^ k) = monomial m 1 := by
  classical
  induction d using Finsupp.induction with
  | zero => exact Or.inr ⟨0, by simp, by simp⟩
  | single_add s k d hs hk ih =>
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      show ((Finsupp.single s k).prod fun x ↦ HPow.hPow (a x)) = a s ^ k from
        Finsupp.prod_single_index (pow_zero _)]
    by_cases hsr : s ∈ Set.range ι
    · obtain ⟨t, rfl⟩ := hsr
      rcases ih with h | ⟨m, rfl, h⟩
      · exact Or.inl (by rw [h, mul_zero])
      · refine Or.inr ⟨Finsupp.single t k + m, ?_, ?_⟩
        · rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
        · rw [h, ha, X_pow_eq, monomial_mul_monomial, mul_one]
    · exact Or.inl (by rw [ha0 s hsr, zero_pow hk, zero_mul])

open scoped Classical in
/-- Characterisation (9.6.12): `F_{U,K}` is the image of `F_U` under the substitution `U(n, i) ↦ 0`
for `i ∉ K(n)`, fixing the surviving `U(n, i)` and the `X`, `Y` (`MvPowerSeries.subst`).
See more: Hazewinkel, Formal Groups and Applications, (9.6.12).
Catalogue: ht-con-genuine-infinite-dimensional-formal-group-laws-obtained-by-t. -/
theorem InfiniteDimFormalGroup.truncatedSubstitute_eq_subst {I : Type*}
    (χ : MvFormalGroup.HazewinkelChoice) (K : (I →₀ ℕ) → Finset I) (i : I) :
    truncatedSubstitute χ K i = (substitute χ i).subst
      (Sum.elim (fun u ↦ if h : u.1 ∈ K u.2.1 then X (.inl ⟨u, h⟩) else 0)
        fun p ↦ (X (.inr p) : MvPowerSeries (TruncatedIndex K ⊕ (Fin 2 × I)) ℤ)) := by
  set ι : TruncatedIndex K ⊕ (Fin 2 × I) → SubstituteIndex I ⊕ (Fin 2 × I) :=
    Sum.map Subtype.val id with hι
  set a : SubstituteIndex I ⊕ (Fin 2 × I) → MvPowerSeries (TruncatedIndex K ⊕ (Fin 2 × I)) ℤ :=
    Sum.elim (fun u ↦ if h : u.1 ∈ K u.2.1 then X (.inl ⟨u, h⟩) else 0) fun p ↦ X (.inr p)
    with ha
  have hιinj : Function.Injective ι := Sum.map_injective.2 ⟨Subtype.val_injective, fun _ _ h ↦ h⟩
  have haι : ∀ t, a (ι t) = X t := by
    rintro (⟨u, hu⟩ | p)
    · simp [ha, hι, hu]
    · rfl
  have ha0 : ∀ s, s ∉ Set.range ι → a s = 0 := by
    rintro (u | p) hs
    · have hu : u.1 ∉ K u.2.1 := fun hu ↦ hs ⟨.inl ⟨u, hu⟩, rfl⟩
      simp [ha, hu]
    · exact absurd ⟨.inr p, rfl⟩ hs
  have hsub : HasSubst a := by
    refine ⟨fun s ↦ ?_, fun d ↦ ?_⟩
    · rcases s with u | p
      · by_cases hu : u.1 ∈ K u.2.1 <;> simp [ha, hu]
      · simp [ha]
    · refine ((Set.finite_singleton (d.mapDomain ι)).preimage
        (f := fun s ↦ Finsupp.single s 1) fun s _ t _ h ↦ Finsupp.single_left_injective
          one_ne_zero h).subset fun s hs ↦ ?_
      simp only [Set.mem_ofPred_eq] at hs
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      by_cases hsr : s ∈ Set.range ι
      · obtain ⟨t, rfl⟩ := hsr
        rw [haι, coeff_X] at hs
        split_ifs at hs with hd
        · rw [hd, Finsupp.mapDomain_single]
        · exact absurd rfl hs
      · rw [ha0 s hsr, map_zero] at hs
        exact absurd rfl hs
  funext e
  change coeff (e.mapDomain ι) (substitute χ i) = coeff e (subst a (substitute χ i))
  rw [coeff_subst hsub, finsum_eq_single _ (e.mapDomain ι)]
  · rw [Finsupp.prod_mapDomain_index_inj hιinj]
    simp only [haι]
    rw [← monomial_one_eq, coeff_monomial_same, smul_eq_mul, mul_one]
  · intro d hd
    rcases prod_pow_killing ι a haι ha0 d with h | ⟨m, rfl, h⟩
    · rw [h, map_zero, smul_zero]
    · rw [h, coeff_monomial, if_neg, smul_zero]
      rintro rfl
      exact hd rfl

/-- Degenerate: for finite `I` and every `K(n) = I` nothing is killed, and `F_{U,K}` is `F_U` with
its variables renamed along `SubstituteIndex I ≃ TruncatedIndex K`.
See more: Hazewinkel, Formal Groups and Applications, (9.6.12).
Catalogue: ht-con-genuine-infinite-dimensional-formal-group-laws-obtained-by-t. -/
theorem InfiniteDimFormalGroup.truncatedSubstitute_univ {I : Type*} [Fintype I]
    (χ : MvFormalGroup.HazewinkelChoice) (i : I) (e : SubstituteIndex I ⊕ (Fin 2 × I) →₀ ℕ) :
    coeff (e.mapDomain (Sum.map (fun u ↦ ⟨u, Finset.mem_univ _⟩) id))
        (truncatedSubstitute χ (fun _ ↦ Finset.univ) i) = coeff e (substitute χ i) := by
  change coeff (Finsupp.mapDomain _ (Finsupp.mapDomain _ e)) _ = _
  rw [← Finsupp.mapDomain_comp, show (Sum.map Subtype.val id ∘ _ : _ → _) = id from
    funext fun v ↦ by rcases v <;> rfl, Finsupp.mapDomain_id]
  rfl

private theorem bigWittStructureRat_eq (Φ : MvPolynomial (Fin 2) ℚ) (m : ℕ+) :
    bigWittStructureRat Φ m = MvPolynomial.C (((m : ℕ) : ℚ)⁻¹) *
      (MvPolynomial.bind₁ (fun i ↦ MvPolynomial.rename (Prod.mk i) (bigWittPolynomial ℚ m)) Φ -
        ∑ d ∈ (m : ℕ).properDivisors,
          MvPolynomial.C (d : ℚ) * bigWittStructureRat Φ d.toPNat' ^ ((m : ℕ) / d)) := by
  conv_lhs => rw [bigWittStructureRat]
  congr 2
  exact Finset.sum_attach _
    (fun d : ℕ ↦ MvPolynomial.C (d : ℚ) * bigWittStructureRat Φ d.toPNat' ^ ((m : ℕ) / d))

private theorem bigWittPolynomial_one' : bigWittPolynomial ℚ 1 = MvPolynomial.X 1 := by
  show ∑ d ∈ Nat.divisors 1, MvPolynomial.C (d : ℚ) * MvPolynomial.X d.toPNat' ^ (1 / d) =
    MvPolynomial.X 1
  have h1 : Nat.toPNat' 1 = 1 := rfl
  simp [h1]

private theorem bigWittPolynomial_two' :
    bigWittPolynomial ℚ 2 = MvPolynomial.X 1 ^ 2 + 2 * MvPolynomial.X 2 := by
  show ∑ d ∈ Nat.divisors 2, MvPolynomial.C (d : ℚ) * MvPolynomial.X d.toPNat' ^ (2 / d) =
    MvPolynomial.X 1 ^ 2 + 2 * MvPolynomial.X 2
  have h1 : Nat.toPNat' 1 = 1 := rfl
  have h2 : Nat.toPNat' 2 = 2 := rfl
  rw [Nat.prime_two.divisors, Finset.sum_pair (by decide)]
  simp [h1, h2]
  exact map_ofNat _ 2

private theorem bigWittStructureRat_one (Φ : MvPolynomial (Fin 2) ℚ) :
    bigWittStructureRat Φ 1 = MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X (i, 1)) Φ := by
  rw [bigWittStructureRat_eq]
  simp [bigWittPolynomial_one']

private theorem bigWittStructureRat_two (Φ : MvPolynomial (Fin 2) ℚ) :
    bigWittStructureRat Φ 2 = MvPolynomial.C (2⁻¹ : ℚ) *
      (MvPolynomial.bind₁ (fun i ↦ MvPolynomial.rename (Prod.mk i)
        (MvPolynomial.X 1 ^ 2 + 2 * MvPolynomial.X 2)) Φ -
        MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X (i, 1)) Φ ^ 2) := by
  rw [bigWittStructureRat_eq, bigWittPolynomial_two']
  have h1 : Nat.toPNat' 1 = 1 := rfl
  simp only [PNat.val_ofNat, Nat.prime_two.properDivisors, Finset.sum_singleton, h1,
    bigWittStructureRat_one, Nat.cast_one, MvPolynomial.C_1, one_mul, Nat.div_one, Nat.cast_ofNat]

private theorem coeff_preimageCoeffs {σ : Type*} (P : MvPolynomial σ ℚ) (m : σ →₀ ℕ) :
    MvPolynomial.coeff m (P.preimageCoeffs ℤ) =
      @ite _ (MvPolynomial.coeff m P = 0) (Classical.propDecidable _) 0
        (Function.invFun (algebraMap ℤ ℚ) (MvPolynomial.coeff m P)) := rfl

private theorem preimageCoeffs_map_int {σ : Type*} (Q : MvPolynomial σ ℤ) :
    (MvPolynomial.map (algebraMap ℤ ℚ) Q).preimageCoeffs ℤ = Q := by
  ext m
  rw [coeff_preimageCoeffs, MvPolynomial.coeff_map]
  have h : Function.Injective (algebraMap ℤ ℚ) := RingHom.injective_int _
  split_ifs with h0
  · exact (h (h0.trans (map_zero _).symm)).symm
  · exact Function.leftInverse_invFun h _

/-- The first component of `W(X, Y)` is `L_1 = X_1 + Y_1`, over any ring.
See more: Hazewinkel, Formal Groups and Applications, (17.1.18).
Catalogue: ht-con-the-formal-group-law-w-x-y-of-big-witt-vectors. -/
theorem BigWittVector.formalGroupLaw_one (A : Type*) [CommRing A] :
    BigWittVector.formalGroupLaw A 1 = X (0, 1) + X (1, 1) := by
  have h : BigWittVector.wittAdd 1 = MvPolynomial.X (0, 1) + MvPolynomial.X (1, 1) := by
    rw [BigWittVector.wittAdd, bigWittStructureRat_one]
    rw [show (MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X (i, (1 : ℕ+)))
        (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)) =
        MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X (0, 1) + MvPolynomial.X (1, 1)) by
      simp, preimageCoeffs_map_int]
  rw [BigWittVector.formalGroupLaw, h]
  simp only [map_add, MvPolynomial.map_X, MvPolynomial.coe_add, MvPolynomial.coe_X]

/-- Over `ℤ` the second component of `W(X, Y)` is `L_2 = X_2 + Y_2 − X_1 Y_1`, not the
additive `X_2 + Y_2`.
See more: Hazewinkel, Formal Groups and Applications, (17.1.18).
Catalogue: ht-con-the-formal-group-law-w-x-y-of-big-witt-vectors. -/
theorem BigWittVector.formalGroupLaw_two :
    BigWittVector.formalGroupLaw ℤ 2 = ((MvPolynomial.X (0, 2) + MvPolynomial.X (1, 2) -
      MvPolynomial.X (0, 1) * MvPolynomial.X (1, 1) : MvPolynomial (Fin 2 × ℕ+) ℤ) :
        MvPowerSeries (Fin 2 × ℕ+) ℤ) := by
  have hC : (MvPolynomial.C (2⁻¹ : ℚ) : MvPolynomial (Fin 2 × ℕ+) ℚ) * 2 = 1 := by
    rw [← map_ofNat (MvPolynomial.C (σ := Fin 2 × ℕ+)) 2, ← MvPolynomial.C_mul]
    norm_num
  have h : BigWittVector.wittAdd 2 = MvPolynomial.X (0, 2) + MvPolynomial.X (1, 2) -
      MvPolynomial.X (0, 1) * MvPolynomial.X (1, 1) := by
    rw [BigWittVector.wittAdd, bigWittStructureRat_two]
    rw [show (MvPolynomial.C (2⁻¹ : ℚ) * (MvPolynomial.bind₁ (fun i ↦ MvPolynomial.rename
        (Prod.mk i) (MvPolynomial.X 1 ^ 2 + 2 * MvPolynomial.X 2))
          (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) -
        MvPolynomial.bind₁ (fun i ↦ MvPolynomial.X (i, (1 : ℕ+)))
          (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ 2)) =
        MvPolynomial.map (algebraMap ℤ ℚ) (MvPolynomial.X (0, 2) + MvPolynomial.X (1, 2) -
          MvPolynomial.X (0, 1) * MvPolynomial.X (1, 1)) by
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.bind₁_X_right,
        MvPolynomial.rename_X, MvPolynomial.map_X]
      linear_combination (MvPolynomial.X (0, 2) + MvPolynomial.X (1, 2) -
        MvPolynomial.X (0, 1) * MvPolynomial.X (1, 1) : MvPolynomial (Fin 2 × ℕ+) ℚ) * hC,
      preimageCoeffs_map_int]
  rw [BigWittVector.formalGroupLaw, h]
  congr 1
  simp only [map_add, map_sub, map_mul, MvPolynomial.map_X]

/-- Degenerate: congruence modulo `π = 0` is equality.
See more: Hazewinkel, Formal Groups and Applications, (25.6.15) Remark on notation.
Catalogue: ht-not-notation-for-congruence-of-curves-mod-n-and-mod-n-f. -/
theorem InfiniteDimFormalGroup.curveModEq_zero_iff {B I : Type*} [CommRing B]
    (γ δ : I → PowerSeries B) : CurveModEq (0 : B) γ δ ↔ γ = δ := by
  simp only [CurveModEq, Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot, sub_eq_zero]
  exact ⟨fun h ↦ funext fun i ↦ PowerSeries.ext (h i), fun h i n ↦ h ▸ rfl⟩

/-- Instance and non-instance over `ℤ`: `3t ≡ t mod 2`, but `2t ≢ t mod 2`.
See more: Hazewinkel, Formal Groups and Applications, (25.6.15) Remark on notation.
Catalogue: ht-not-notation-for-congruence-of-curves-mod-n-and-mod-n-f. -/
theorem InfiniteDimFormalGroup.curveModEq_two :
    CurveModEq (2 : ℤ) (fun _ : Unit ↦ PowerSeries.X + PowerSeries.X + PowerSeries.X)
      (fun _ ↦ PowerSeries.X) ∧
    ¬ CurveModEq (2 : ℤ) (fun _ : Unit ↦ PowerSeries.X + PowerSeries.X)
      (fun _ ↦ PowerSeries.X) := by
  refine ⟨fun _ n ↦ Ideal.mem_span_singleton'.2 ⟨PowerSeries.coeff n PowerSeries.X, ?_⟩,
    fun h ↦ ?_⟩
  · simp only [map_add]; ring
  · have := Ideal.mem_span_singleton.1 (h () 1)
    simp only [map_add, PowerSeries.coeff_X, add_sub_cancel_right] at this
    norm_num at this

private theorem subst_two_X (ε : Unit → PowerSeries ℤ) (i : Unit) :
    (X i + X i : MvPowerSeries Unit ℤ).subst ε = ε i + ε i := by
  have e : (X i + X i : MvPowerSeries Unit ℤ) =
      ((MvPolynomial.X i + MvPolynomial.X i : MvPolynomial Unit ℤ) : MvPowerSeries Unit ℤ) := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_X]
  rw [e, subst_coe]
  simp only [map_add, MvPolynomial.aeval_X]

/-- Instance and non-instance for the additive law and `[2](X) = 2X`: `3t ≡ t mod [2]𝒞`, but
`2t ≢ t mod [2]𝒞` (`t = 2ε(t)` has no solution over `ℤ`).
See more: Hazewinkel, Formal Groups and Applications, (25.6.15) Remark on notation.
Catalogue: ht-not-notation-for-congruence-of-curves-mod-n-and-mod-n-f. -/
theorem InfiniteDimFormalGroup.curveModEqSMul_two :
    CurveModEqSMul (additiveLaw Unit) (fun i ↦ X i + X i)
      (fun _ ↦ PowerSeries.X + PowerSeries.X + PowerSeries.X) (fun _ ↦ PowerSeries.X) ∧
    ¬ CurveModEqSMul (additiveLaw Unit) (fun i ↦ X i + X i)
      (fun _ ↦ PowerSeries.X + PowerSeries.X) (fun _ ↦ PowerSeries.X) := by
  refine ⟨⟨fun _ ↦ PowerSeries.constantCoeff_X,
    hasSubst_of_constantCoeff_zero fun _ ↦ PowerSeries.constantCoeff_X,
    hasSubst_of_constantCoeff_zero fun _ ↦ by rw [map_add, constantCoeff_X, add_zero],
    fun _ ↦ PowerSeries.X, fun _ ↦ PowerSeries.constantCoeff_X,
    hasSubst_of_constantCoeff_zero fun _ ↦ PowerSeries.constantCoeff_X, ?_⟩, ?_⟩
  · rw [additiveLaw, subst₂_additive]
    funext u
    simp only [Pi.add_apply, subst_two_X]
    exact add_assoc _ _ _
  · rintro ⟨-, -, -, ε, -, -, h⟩
    rw [additiveLaw, subst₂_additive] at h
    have h1 := congrArg (fun f ↦ PowerSeries.coeff 1 (f ())) h
    have h2 : PowerSeries.coeff 1 (PowerSeries.X + PowerSeries.X : PowerSeries ℤ) =
        PowerSeries.coeff 1 (PowerSeries.X : PowerSeries ℤ) +
          (PowerSeries.coeff 1 (ε ()) + PowerSeries.coeff 1 (ε ())) := by
      simpa only [Pi.add_apply, subst_two_X, map_add] using h1
    rw [map_add, PowerSeries.coeff_X, if_pos rfl] at h2
    have h3 : (2 : ℤ) ∣ 1 := ⟨PowerSeries.coeff 1 (ε ()), by linear_combination h2⟩
    norm_num at h3

section FormalAModuleCurves

open FormalAModule.FrobeniusSanity

/-- In the additive module `G_a`, `[a]_F(ε(t)) = a ε(t)`. -/
private theorem curveSMul_additiveModule_toFun {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (a : A) (ε : (additiveModule A B 1).law.Curve) :
    ((additiveModule A B 1).curveSMul a ε).toFun = algebraMap A B a • ε.toFun := by
  funext i
  exact subst_smul_X (algebraMap A B a) i ε.toFun

/-- In the additive module `G_a`, `γ +_F δ = γ + δ`. -/
private theorem add_toFun_additiveModule {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (γ δ : (additiveModule A B 1).law.Curve) : (γ + δ).toFun = γ.toFun + δ.toFun :=
  additive_add_toFun (n := 1) γ δ

/-- The curve `c t` in `G_a` over `ℤ`. -/
private def linearCurve (c : ℤ) : (additiveModule ℤ ℤ 1).law.Curve :=
  ⟨fun _ ↦ PowerSeries.C c * PowerSeries.X, fun _ ↦ by simp⟩

/-- The curve `t³` in `G_a` over `ℚ`. -/
private def cubeCurve : (additiveModule ℚ ℚ 1).law.Curve :=
  ⟨fun _ ↦ PowerSeries.X ^ 3, fun _ ↦ by simp⟩

/-- Instance and non-instance for `G_a` over `ℤ` with `[2](X) = 2X`: `3t ≡ t mod [2]𝒞(F; ℤ)`,
but `t ≢ 0 mod [2]𝒞(F; ℤ)` (`t = 2ε(t)` has no solution over `ℤ`).
See more: Hazewinkel, Formal Groups and Applications, (25.6.15) Remark on notation.
Catalogue: ht-not-notation-for-congruence-of-curves-mod-n-and-mod-n-f. -/
theorem MvFormalAModule.curveModEqSMul_two :
    (additiveModule ℤ ℤ 1).CurveModEqSMul 2 (linearCurve 3) (linearCurve 1) ∧
    ¬ (additiveModule ℤ ℤ 1).CurveModEqSMul 2 (linearCurve 1) 0 := by
  refine ⟨⟨linearCurve 1, ?_⟩, ?_⟩
  · refine MvFormalGroup.Curve.ext ?_
    rw [add_toFun_additiveModule, curveSMul_additiveModule_toFun]
    funext i
    simp only [linearCurve, Pi.add_apply, Pi.smul_apply, Algebra.algebraMap_self, map_ofNat,
      map_one, one_mul]
    ring
  · rintro ⟨ε, h⟩
    have h1 := congrArg (fun γ : (additiveModule ℤ ℤ 1).law.Curve ↦
      PowerSeries.coeff 1 (γ.toFun 0)) h
    have h0 : PowerSeries.coeff 1 ((linearCurve 1).toFun 0) = 1 := by simp [linearCurve]
    have hz : (0 : (additiveModule ℤ ℤ 1).law.Curve).toFun 0 = 0 := rfl
    simp only [add_toFun_additiveModule, curveSMul_additiveModule_toFun, Pi.add_apply,
      Pi.smul_apply, hz, h0, zero_add, Algebra.algebraMap_self,
      RingHom.id_apply, PowerSeries.coeff_smul, smul_eq_mul] at h1
    have h3 : (2 : ℤ) ∣ 1 := ⟨_, h1⟩
    norm_num at h3

/-- Instance and non-instance for `G_a` over `ℚ`, `q = 2`: `γ ≡ γ mod [π]𝒞_2(F; ℚ)` for every
curve `γ` (`ε = 0` is 2-typical); `t³ ≡ 0 mod [1]𝒞(F; ℚ)`, but `t³ ≢ 0 mod [1]𝒞_2(F; ℚ)`, since
the only `ε` with `t³ = [1]_F ε` is `t³`, which is not 2-typical.
See more: Hazewinkel, Formal Groups and Applications, (25.6.15) Remark on notation.
Catalogue: ht-not-notation-for-congruence-of-curves-mod-n-and-mod-n-f. -/
theorem MvFormalAModule.curveModEqSMulQTypical_additive :
    (∀ (π : ℚ) (γ : (additiveModule ℚ ℚ 1).law.Curve),
      (additiveModule ℚ ℚ 1).CurveModEqSMulQTypical ℚ π (le_refl 2) γ γ) ∧
    (additiveModule ℚ ℚ 1).CurveModEqSMul 1 cubeCurve 0 ∧
    ¬ (additiveModule ℚ ℚ 1).CurveModEqSMulQTypical ℚ 1 (le_refl 2) cubeCurve 0 := by
  refine ⟨fun π γ ↦ ⟨0, zero_mem_qTypicalCurves π (le_refl 2) 1, ?_⟩, ⟨cubeCurve, ?_⟩, ?_⟩
  · refine MvFormalGroup.Curve.ext ?_
    rw [add_toFun_additiveModule, curveSMul_additiveModule_toFun]
    change γ.toFun = γ.toFun + algebraMap ℚ ℚ π • (0 : Fin 1 → PowerSeries ℚ)
    rw [smul_zero, add_zero]
  · refine MvFormalGroup.Curve.ext ?_
    rw [add_toFun_additiveModule, curveSMul_additiveModule_toFun, map_one, one_smul]
    exact (zero_add _).symm
  · rintro ⟨ε, hε, h⟩
    have hε' : ε.toFun = fun _ ↦ PowerSeries.X ^ 3 := by
      have h1 := congrArg MvFormalGroup.Curve.toFun h
      rw [add_toFun_additiveModule, curveSMul_additiveModule_toFun, map_one, one_smul] at h1
      exact (h1.trans (zero_add _)).symm
    exact not_mem_qTypicalCurves_X_pow_three 1 ε hε' hε

end FormalAModuleCurves

end
