import Canon.Skein.QuantumTorus.ChekhovFock.Center.RankTwo


namespace LinearMap.BilinForm.QuantumTorus

variable (R : Type*) [CommRing R]

theorem rankTwo_monomial_mul (q : Rˣ) (a b : Fin 2 → ℤ) :
    (monomial R q rankTwoForm a * monomial R q rankTwoForm b : RankTwo R q) =
      ((q ^ rankTwoForm a b : Rˣ) : R) • monomial R q rankTwoForm (a + b) := by
  have h := RingQuot.mkAlgHom_rel R (s := fun x y : FreeAlgebra R (Fin 2 → ℤ) =>
    (∃ a b, x = .ι R a * .ι R b ∧ y = algebraMap R _ ↑(q ^ rankTwoForm a b) * .ι R (a + b)) ∨
      (x = .ι R 0 ∧ y = 1)) (Or.inl ⟨a, b, rfl, rfl⟩)
  rw [map_mul, map_mul, AlgHom.commutes] at h
  rw [Algebra.smul_def]
  exact h

theorem rankTwo_monomial_zero (q : Rˣ) : (monomial R q rankTwoForm 0 : RankTwo R q) = 1 :=
  (RingQuot.mkAlgHom_rel R (s := fun x y : FreeAlgebra R (Fin 2 → ℤ) =>
    (∃ a b, x = .ι R a * .ι R b ∧ y = algebraMap R _ ↑(q ^ rankTwoForm a b) * .ι R (a + b)) ∨
      (x = .ι R 0 ∧ y = 1)) (Or.inr ⟨rfl, rfl⟩)).trans (map_one _)

theorem rankTwoForm_apply (a b : Fin 2 → ℤ) : rankTwoForm a b = a 0 * b 1 := rfl

theorem isUnit_rankTwo_monomial (q : Rˣ) (a : Fin 2 → ℤ) (ha : rankTwoForm a a = 0) :
    IsUnit (monomial R q rankTwoForm a : RankTwo R q) := by
  refine ⟨⟨monomial R q rankTwoForm a, monomial R q rankTwoForm (-a), ?_, ?_⟩, rfl⟩
  · rw [rankTwo_monomial_mul, map_neg, ha, neg_zero, zpow_zero, Units.val_one, one_smul,
      add_neg_cancel, rankTwo_monomial_zero]
  · rw [rankTwo_monomial_mul, map_neg, LinearMap.neg_apply, ha, neg_zero, zpow_zero,
      Units.val_one, one_smul, neg_add_cancel, rankTwo_monomial_zero]

theorem rankTwo_monomial_unit_inv (q : Rˣ) (a : Fin 2 → ℤ) (ha : rankTwoForm a a = 0) :
    (((isUnit_rankTwo_monomial R q a ha).unit⁻¹ : (RankTwo R q)ˣ) : RankTwo R q) =
      monomial R q rankTwoForm (-a) := by
  apply Units.inv_eq_of_mul_eq_one_right
  rw [IsUnit.unit_spec, rankTwo_monomial_mul, map_neg, ha, neg_zero, zpow_zero, Units.val_one,
    one_smul, add_neg_cancel, rankTwo_monomial_zero]

theorem rankTwo_monomial_unit_zpow (q : Rˣ) (a : Fin 2 → ℤ) (ha : rankTwoForm a a = 0)
    (k : ℤ) :
    (((isUnit_rankTwo_monomial R q a ha).unit ^ k : (RankTwo R q)ˣ) : RankTwo R q) =
      monomial R q rankTwoForm (k • a) := by
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, Units.val_one, zero_smul, rankTwo_monomial_zero]
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, rankTwo_monomial_mul, map_zsmul,
      LinearMap.smul_apply, ha, smul_zero, zpow_zero, Units.val_one, one_smul, add_smul,
      one_smul]
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih, rankTwo_monomial_unit_inv R q a ha, rankTwo_monomial_mul,
      map_neg, map_zsmul, LinearMap.smul_apply, ha, smul_zero, neg_zero, zpow_zero,
      Units.val_one, one_smul, sub_smul, one_smul, sub_eq_add_neg]


theorem rankTwoForm_monomial_single_mul (q : Rˣ) :
    (monomial R q rankTwoForm (Pi.single 0 1) * monomial R q rankTwoForm (Pi.single 1 1) :
        RankTwo R q) =
      (q : R) • (monomial R q rankTwoForm (Pi.single 1 1) *
        monomial R q rankTwoForm (Pi.single 0 1)) := by
  rw [rankTwo_monomial_mul, rankTwo_monomial_mul, smul_smul, add_comm (Pi.single 1 1 : Fin 2 → ℤ),
    rankTwoForm_apply, rankTwoForm_apply]
  simp

theorem rankTwoForm_monomial_vec_mul (q : Rˣ) :
    (monomial R q rankTwoForm ![1, 0] * monomial R q rankTwoForm ![0, 1] : RankTwo R q) =
      (q : R) • (monomial R q rankTwoForm ![0, 1] * monomial R q rankTwoForm ![1, 0]) := by
  have h0 : (![1, 0] : Fin 2 → ℤ) = Pi.single 0 1 := by
    funext i; fin_cases i <;> rfl
  have h1 : (![0, 1] : Fin 2 → ℤ) = Pi.single 1 1 := by
    funext i; fin_cases i <;> rfl
  rw [h0, h1]
  exact rankTwoForm_monomial_single_mul R q

theorem rankTwoForm_monomial_single_one_mul (q : Rˣ) :
    (monomial R q rankTwoForm (Pi.single 1 1) * monomial R q rankTwoForm (Pi.single 0 1) :
        RankTwo R q) =
      ((q⁻¹ : Rˣ) : R) • (monomial R q rankTwoForm (Pi.single 0 1) *
        monomial R q rankTwoForm (Pi.single 1 1)) := by
  rw [rankTwoForm_monomial_single_mul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    one_smul]


theorem RankTwo.X_mul_Y (q : Rˣ) :
    (monomial R q rankTwoForm (Pi.single 0 1) * monomial R q rankTwoForm (Pi.single 1 1) :
        RankTwo R q) =
      (q : R) • (monomial R q rankTwoForm (Pi.single 1 1) *
        monomial R q rankTwoForm (Pi.single 0 1)) :=
  rankTwoForm_monomial_single_mul R q

theorem RankTwo.monomial_eq_Y_zpow_mul_X_zpow (q : Rˣ) (m n : ℤ) :
    (monomial R q rankTwoForm ![m, n] : RankTwo R q) =
      (((isUnit_rankTwo_monomial R q (Pi.single 1 1) (by simp [rankTwoForm_apply])).unit ^ n *
        (isUnit_rankTwo_monomial R q (Pi.single 0 1) (by simp [rankTwoForm_apply])).unit ^ m :
          (RankTwo R q)ˣ) : RankTwo R q) := by
  rw [Units.val_mul, rankTwo_monomial_unit_zpow, rankTwo_monomial_unit_zpow, rankTwo_monomial_mul,
    show rankTwoForm (n • Pi.single 1 1) (m • Pi.single 0 1) = 0 by simp [rankTwoForm_apply],
    zpow_zero, Units.val_one, one_smul]
  congr 1
  funext i
  fin_cases i <;> simp
  all_goals simp [rankTwoForm_apply]

theorem RankTwo.monomial_eq_X_zpow_mul_Y_zpow (q : Rˣ) (m n : ℤ) :
    (monomial R q rankTwoForm ![m, n] : RankTwo R q) =
      ((q ^ (-(m * n)) : Rˣ) : R) •
        (((isUnit_rankTwo_monomial R q (Pi.single 0 1) (by simp [rankTwoForm_apply])).unit ^ m *
          (isUnit_rankTwo_monomial R q (Pi.single 1 1) (by simp [rankTwoForm_apply])).unit ^ n :
            (RankTwo R q)ˣ) : RankTwo R q) := by
  rw [Units.val_mul, rankTwo_monomial_unit_zpow, rankTwo_monomial_unit_zpow, rankTwo_monomial_mul,
    smul_smul, ← Units.val_mul, ← zpow_add,
    show rankTwoForm (m • Pi.single 0 1) (n • Pi.single 1 1) = m * n by simp [rankTwoForm_apply],
    neg_add_cancel, zpow_zero, Units.val_one, one_smul]
  congr 1
  funext i
  fin_cases i <;> simp
  all_goals simp [rankTwoForm_apply]


theorem rankTwo_zpow_mul_zpow_of_mul_eq {G : Type*} [Group G] (x y Q : G)
    (hQ : ∀ g, Commute Q g) (h : x * y = Q * (y * x)) (m n : ℤ) :
    x ^ m * y ^ n = Q ^ (m * n) * (y ^ n * x ^ m) := by
  have h0 : SemiconjBy x y (Q * y) := by
    unfold SemiconjBy; rw [h, mul_assoc]
  have h1 : x * y ^ n = Q ^ n * (y ^ n * x) := by
    have := h0.zpow_right n
    unfold SemiconjBy at this
    rw [this, (hQ y).mul_zpow, mul_assoc]
  have h2 : SemiconjBy (y ^ n) x ((Q ^ n)⁻¹ * x) := by
    unfold SemiconjBy
    rw [mul_assoc, h1, ← mul_assoc, inv_mul_cancel, one_mul]
  have h3 := h2.zpow_right m
  unfold SemiconjBy at h3
  rw [(((hQ x).zpow_left n).inv_left).mul_zpow] at h3
  rw [h3, ← mul_assoc, ← mul_assoc, ← zpow_neg, ← zpow_mul, ← zpow_add,
    show m * n + -n * m = 0 by ring, zpow_zero, one_mul]

theorem RankTwo.exists_algHom_of_units {A : Type*} [Semiring A] [Algebra R A] (q : Rˣ)
    (x y : Aˣ) (h : (x : A) * y = algebraMap R A q * (y * x)) :
    ∃ φ : RankTwo R q →ₐ[R] A,
      ∀ a, φ (monomial R q rankTwoForm a) = ((y ^ a 1 * x ^ a 0 : Aˣ) : A) := by
  set Q : Aˣ := Units.map (algebraMap R A : R →* A) q with hQdef
  have hQ : ∀ g : Aˣ, Commute Q g := fun g => Units.ext (Algebra.commutes (q : R) (g : A))
  have hxy : x * y = Q * (y * x) := Units.ext (by simpa [Q] using h)
  refine ⟨RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R
    (fun a => ((y ^ a 1 * x ^ a 0 : Aˣ) : A)), ?_⟩, ?_⟩
  · rintro _ _ (⟨a, b, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply]
      rw [← Units.val_mul, show algebraMap R A ((q ^ rankTwoForm a b : Rˣ) : R) =
        ((Q ^ (a 0 * b 1) : Aˣ) : A) by
          rw [rankTwoForm_apply, hQdef, ← map_zpow, Units.coe_map]; rfl, ← Units.val_mul]
      congr 1
      rw [Pi.add_apply, Pi.add_apply, zpow_add, zpow_add, mul_assoc, ← mul_assoc (x ^ a 0),
        rankTwo_zpow_mul_zpow_of_mul_eq x y Q hQ hxy]
      simp only [mul_assoc]
      rw [← mul_assoc (y ^ a 1), ← ((hQ (y ^ a 1)).zpow_left _).eq]
      simp only [mul_assoc]
    · simp
  · intro a
    simp [monomial, RingQuot.liftAlgHom_mkAlgHom_apply]

theorem RankTwo.exists_algEquiv_presentation (q : Rˣ) :
    ∃ e : RingQuot (fun x y : FreeAlgebra R (Fin 4) =>
        (x = .ι R 0 * .ι R 1 ∧ y = 1) ∨ (x = .ι R 1 * .ι R 0 ∧ y = 1) ∨
        (x = .ι R 2 * .ι R 3 ∧ y = 1) ∨ (x = .ι R 3 * .ι R 2 ∧ y = 1) ∨
        (x = .ι R 0 * .ι R 2 ∧ y = algebraMap R _ (q : R) * (.ι R 2 * .ι R 0))) ≃ₐ[R]
          RankTwo R q,
      e (RingQuot.mkAlgHom R _ (.ι R 0)) = monomial R q rankTwoForm (Pi.single 0 1) ∧
      e (RingQuot.mkAlgHom R _ (.ι R 1)) = monomial R q rankTwoForm (-Pi.single 0 1) ∧
      e (RingQuot.mkAlgHom R _ (.ι R 2)) = monomial R q rankTwoForm (Pi.single 1 1) ∧
      e (RingQuot.mkAlgHom R _ (.ι R 3)) = monomial R q rankTwoForm (-Pi.single 1 1) := by
  set s := fun x y : FreeAlgebra R (Fin 4) =>
    (x = .ι R 0 * .ι R 1 ∧ y = 1) ∨ (x = .ι R 1 * .ι R 0 ∧ y = 1) ∨
      (x = .ι R 2 * .ι R 3 ∧ y = 1) ∨ (x = .ι R 3 * .ι R 2 ∧ y = 1) ∨
      (x = .ι R 0 * .ι R 2 ∧ y = algebraMap R _ (q : R) * (.ι R 2 * .ι R 0)) with hs
  have r0 : RingQuot.mkAlgHom R s (.ι R 0) * RingQuot.mkAlgHom R s (.ι R 1) = 1 := by
    rw [← map_mul]
    exact (RingQuot.mkAlgHom_rel R (s := s) (Or.inl ⟨rfl, rfl⟩)).trans (map_one _)
  have r1 : RingQuot.mkAlgHom R s (.ι R 1) * RingQuot.mkAlgHom R s (.ι R 0) = 1 := by
    rw [← map_mul]
    exact (RingQuot.mkAlgHom_rel R (s := s) (Or.inr (Or.inl ⟨rfl, rfl⟩))).trans (map_one _)
  have r2 : RingQuot.mkAlgHom R s (.ι R 2) * RingQuot.mkAlgHom R s (.ι R 3) = 1 := by
    rw [← map_mul]
    exact (RingQuot.mkAlgHom_rel R (s := s)
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).trans (map_one _)
  have r3 : RingQuot.mkAlgHom R s (.ι R 3) * RingQuot.mkAlgHom R s (.ι R 2) = 1 := by
    rw [← map_mul]
    exact (RingQuot.mkAlgHom_rel R (s := s)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))).trans (map_one _)
  have r4 : RingQuot.mkAlgHom R s (.ι R 0) * RingQuot.mkAlgHom R s (.ι R 2) =
      algebraMap R _ (q : R) *
        (RingQuot.mkAlgHom R s (.ι R 2) * RingQuot.mkAlgHom R s (.ι R 0)) := by
    rw [← map_mul, ← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R s), ← map_mul]
    exact RingQuot.mkAlgHom_rel R (s := s) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  set xP : (RingQuot s)ˣ := ⟨_, _, r0, r1⟩ with hxP
  set yP : (RingQuot s)ˣ := ⟨_, _, r2, r3⟩ with hyP
  obtain ⟨φ, hφ⟩ := RankTwo.exists_algHom_of_units R q xP yP r4
  set g : Fin 4 → RankTwo R q := ![monomial R q rankTwoForm (Pi.single 0 1),
    monomial R q rankTwoForm (-Pi.single 0 1), monomial R q rankTwoForm (Pi.single 1 1),
    monomial R q rankTwoForm (-Pi.single 1 1)] with hg
  have hrel : ∀ ⦃x y⦄, s x y → FreeAlgebra.lift R g x = FreeAlgebra.lift R g y := by
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, map_one, hg]
      simp [rankTwo_monomial_mul, rankTwoForm_apply, rankTwo_monomial_zero]
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, map_one, hg]
      simp [rankTwo_monomial_mul, rankTwoForm_apply, rankTwo_monomial_zero]
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, map_one, hg]
      simp [rankTwo_monomial_mul, rankTwoForm_apply, rankTwo_monomial_zero]
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, map_one, hg]
      simp [rankTwo_monomial_mul, rankTwoForm_apply, rankTwo_monomial_zero]
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, AlgHom.commutes, hg]
      rw [← Algebra.smul_def]
      exact RankTwo.X_mul_Y R q
  set ψ : RingQuot s →ₐ[R] RankTwo R q := RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R g, hrel⟩
    with hψ
  have hψmk : ∀ i, ψ (RingQuot.mkAlgHom R s (.ι R i)) = g i := fun i => by
    rw [hψ, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  have hψu : ∀ (u : (RingQuot s)ˣ) (k : ℤ),
      ψ ((u ^ k : (RingQuot s)ˣ) : RingQuot s) =
        ((Units.map (ψ : RingQuot s →* RankTwo R q) u ^ k : (RankTwo R q)ˣ) : RankTwo R q) := by
    intro u k
    rw [← map_zpow, Units.coe_map]
    rfl
  have hX : Units.map (ψ : RingQuot s →* RankTwo R q) xP =
      (isUnit_rankTwo_monomial R q (Pi.single 0 1) (by simp [rankTwoForm_apply])).unit :=
    Units.ext (hψmk 0)
  have hY : Units.map (ψ : RingQuot s →* RankTwo R q) yP =
      (isUnit_rankTwo_monomial R q (Pi.single 1 1) (by simp [rankTwoForm_apply])).unit :=
    Units.ext (hψmk 2)
  have hψφ : ψ.comp φ = AlgHom.id R (RankTwo R q) := by
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext a
    change ψ (φ (monomial R q rankTwoForm a)) = monomial R q rankTwoForm a
    rw [hφ, Units.val_mul, map_mul, hψu, hψu, hX, hY, ← Units.val_mul,
      ← RankTwo.monomial_eq_Y_zpow_mul_X_zpow]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hφψ : φ.comp ψ = AlgHom.id R (RingQuot s) := by
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext i
    change φ (ψ (RingQuot.mkAlgHom R s (.ι R i))) = RingQuot.mkAlgHom R s (.ι R i)
    rw [hψmk]
    fin_cases i <;> simp [hg, hφ, hxP, hyP]
  exact ⟨AlgEquiv.ofAlgHom ψ φ hψφ hφψ, hψmk 0, hψmk 1, hψmk 2, hψmk 3⟩


theorem rankTwoInvolution_monomial (q : Rˣ) (a : Fin 2 → ℤ) :
    rankTwoInvolution R q (monomial R q rankTwoForm a) = monomial R q rankTwoForm (-a) := by
  simp [rankTwoInvolution, map, monomial]

theorem rankTwoInvolution_monomial_single_mul_self (q : Rˣ) (i : Fin 2) :
    rankTwoInvolution R q (monomial R q rankTwoForm (Pi.single i 1)) *
        monomial R q rankTwoForm (Pi.single i 1) = 1 := by
  rw [rankTwoInvolution_monomial, rankTwo_monomial_mul, neg_add_cancel, rankTwo_monomial_zero,
    show rankTwoForm (-Pi.single i 1) (Pi.single i 1) = 0 by
      fin_cases i <;> simp [rankTwoForm_apply],
    zpow_zero, Units.val_one, one_smul]

theorem rankTwoInvolution_monomial_single (q : Rˣ) (i : Fin 2) :
    rankTwoInvolution R q (monomial R q rankTwoForm (Pi.single i 1)) =
      monomial R q rankTwoForm (-Pi.single i 1) :=
  rankTwoInvolution_monomial R q _

theorem rankTwoInvolution_monomial_single_eq_inv (q : Rˣ) (i : Fin 2) :
    rankTwoInvolution R q (monomial R q rankTwoForm (Pi.single i 1)) =
      (((isUnit_rankTwo_monomial R q (Pi.single i 1)
        (by fin_cases i <;> simp [rankTwoForm_apply])).unit⁻¹ : (RankTwo R q)ˣ) :
          RankTwo R q) := by
  rw [rankTwoInvolution_monomial, rankTwo_monomial_unit_inv]
  fin_cases i <;> simp [rankTwoForm_apply]

theorem rankTwoInvolution_comp_self (q : Rˣ) :
    (rankTwoInvolution R q).comp (rankTwoInvolution R q) = AlgHom.id R (RankTwo R q) := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext a
  change rankTwoInvolution R q (rankTwoInvolution R q (monomial R q rankTwoForm a)) =
    monomial R q rankTwoForm a
  rw [rankTwoInvolution_monomial, rankTwoInvolution_monomial, neg_neg]

theorem rankTwoInvolution_involutive (q : Rˣ) :
    Function.Involutive (rankTwoInvolution R q) := fun z => by
  simpa using congrArg (fun f => f z) (rankTwoInvolution_comp_self R q)

theorem rankTwoInvolution_exists_algEquiv (q : Rˣ) :
    ∃ e : RankTwo R q ≃ₐ[R] RankTwo R q, ⇑e = ⇑(rankTwoInvolution R q) ∧ e.symm = e :=
  ⟨AlgEquiv.ofAlgHom _ _ (rankTwoInvolution_comp_self R q) (rankTwoInvolution_comp_self R q),
    rfl, rfl⟩


theorem mem_rankTwoEven_iff (q : Rˣ) (z : RankTwo R q) :
    z ∈ rankTwoEven R q ↔ rankTwoInvolution R q z = z := by
  rw [rankTwoEven, LinearMap.mem_ker, LinearMap.sub_apply, AlgHom.toLinearMap_apply,
    LinearMap.id_apply, sub_eq_zero]

theorem mem_rankTwoOdd_iff (q : Rˣ) (z : RankTwo R q) :
    z ∈ rankTwoOdd R q ↔ rankTwoInvolution R q z = -z := by
  rw [rankTwoOdd, LinearMap.mem_ker, LinearMap.add_apply, AlgHom.toLinearMap_apply,
    LinearMap.id_apply, add_eq_zero_iff_eq_neg]

theorem isCompl_rankTwoEven_rankTwoOdd (q : Rˣ) (h2 : IsUnit (2 : R)) :
    IsCompl (rankTwoEven R q) (rankTwoOdd R q) := by
  obtain ⟨u, hu⟩ := h2
  have hc : ((u⁻¹ : Rˣ) : R) * 2 = 1 := by rw [← hu, Units.inv_mul]
  have hΘ := rankTwoInvolution_involutive R q
  constructor
  · rw [Submodule.disjoint_def]
    intro z he ho
    rw [mem_rankTwoEven_iff] at he
    rw [mem_rankTwoOdd_iff, he] at ho
    have h : (2 : R) • z = 0 := by rw [two_smul]; nth_rewrite 1 [ho]; exact neg_add_cancel z
    rw [← one_smul R z, ← hc, ← smul_smul, h, smul_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro z _
    set Θ := rankTwoInvolution R q
    refine Submodule.mem_sup.mpr ⟨((u⁻¹ : Rˣ) : R) • (z + Θ z), ?_,
      ((u⁻¹ : Rˣ) : R) • (z - Θ z), ?_, ?_⟩
    · rw [mem_rankTwoEven_iff, map_smul, map_add, hΘ z, add_comm]
    · rw [mem_rankTwoOdd_iff, map_smul, map_sub, hΘ z]
      simp [Θ, smul_sub]
    · rw [← smul_add, show z + Θ z + (z - Θ z) = (2 : R) • z by rw [two_smul]; abel, smul_smul,
        hc, one_smul]

theorem isCompl_rankTwoEven_rankTwoOdd_of_invertible (q : Rˣ) [Invertible (2 : R)] :
    IsCompl (rankTwoEven R q) (rankTwoOdd R q) :=
  isCompl_rankTwoEven_rankTwoOdd R q (isUnit_of_invertible 2)

theorem rankTwoEven_eq_rankTwoOdd_of_two_eq_zero (q : Rˣ) (h2 : (2 : R) = 0) :
    rankTwoEven R q = rankTwoOdd R q := by
  ext z
  have hneg : ∀ w : RankTwo R q, -w = w := fun w => by
    rw [neg_eq_iff_add_eq_zero, ← two_smul R w, h2, zero_smul]
  rw [mem_rankTwoEven_iff, mem_rankTwoOdd_iff, hneg]

end LinearMap.BilinForm.QuantumTorus
