import Canon.Skein.QuantumTrace.StateSum


noncomputable section

open CombinatorialTriangulation LinearMap.BilinForm LinearMap.BilinForm.QuantumTorus

namespace StateSumFurtherChecks

variable (R : Type*) [CommRing R] {E : Type*} [AddCommGroup E] {ω : Rˣ}
  {B : LinearMap.BilinForm ℤ E}

theorem monomial_mul (a b : E) :
    monomial R ω B a * monomial R ω B b = algebraMap R _ ↑(ω ^ B a b) * monomial R ω B (a + b) := by
  simp only [monomial]
  rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
  exact RingQuot.mkAlgHom_rel R (Or.inl ⟨a, b, rfl, rfl⟩)

theorem monomial_zero : monomial R ω B 0 = 1 :=
  Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)

theorem monomial_nsmul (a : E) (ha : B a a = 0) (n : ℕ) :
    monomial R ω B (n • a) = monomial R ω B a ^ n := by
  induction n with
  | zero => simp only [zero_nsmul, monomial_zero, pow_zero]
  | succ n ih =>
    rw [pow_succ, ← ih, monomial_mul, succ_nsmul]
    simp only [map_nsmul, LinearMap.smul_apply, ha, nsmul_zero, zpow_ofNat, pow_zero,
      Units.val_one, map_one, one_mul]

theorem monomial_mul_monomial_neg (a : E) (ha : B a a = 0) :
    monomial R ω B a * monomial R ω B (-a) = 1 := by
  rw [monomial_mul, add_neg_cancel, monomial_zero]
  simp only [map_neg, ha, neg_zero, zpow_ofNat, pow_zero, Units.val_one, map_one, mul_one]

theorem monomial_neg_mul_monomial (a : E) (ha : B a a = 0) :
    monomial R ω B (-a) * monomial R ω B a = 1 := by
  rw [monomial_mul, neg_add_cancel, monomial_zero]
  simp only [map_neg, LinearMap.neg_apply, ha, neg_zero, zpow_ofNat, pow_zero, Units.val_one,
    map_one, mul_one]

theorem exists_unit_monomial_zsmul (a : E) (ha : B a a = 0) :
    ∃ u : (QuantumTorus R ω B)ˣ, (u : QuantumTorus R ω B) = monomial R ω B a ∧
      ∀ n : ℤ, monomial R ω B (n • a) = ↑(u ^ n) := by
  refine ⟨⟨monomial R ω B a, monomial R ω B (-a), monomial_mul_monomial_neg R a ha,
    monomial_neg_mul_monomial R a ha⟩, rfl, fun n => ?_⟩
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [natCast_zsmul, monomial_nsmul R a ha, zpow_natCast, Units.val_pow_eq_pow_val]
  · have hna : B (-a) (-a) = 0 := by simp only [map_neg, LinearMap.neg_apply, ha, neg_zero]
    rw [neg_smul, natCast_zsmul, ← smul_neg, monomial_nsmul R (-a) hna, zpow_neg, zpow_natCast,
      ← inv_pow, Units.val_pow_eq_pow_val]
    rfl

theorem weilPetersson_self (Δ : CombinatorialTriangulation) (k : Δ.Edge → ℤ) :
    Δ.weilPetersson k k = 0 := by
  simp only [weilPetersson, Fin.isValue, Finset.sum_sub_distrib, LinearMap.sub_apply,
    LinearMap.coe_sum, Finset.sum_apply, LinearMap.compl₁₂_apply, LinearMap.coe_proj, Function.eval,
    LinearMap.mul_apply_apply, mul_comm, sub_self]

theorem weilPetersson_skew (Δ : CombinatorialTriangulation) (x y : Δ.Edge → ℤ) :
    Δ.weilPetersson y x = -Δ.weilPetersson x y := by
  have h := weilPetersson_self Δ (x + y)
  simp only [map_add, LinearMap.add_apply, weilPetersson_self] at h
  linarith

theorem bwSigma_eq_neg_weilPetersson (Δ : CombinatorialTriangulation) (k l : Δ.Edge) :
    ((Finset.univ.filter fun p : Δ.Face × Fin 3 =>
          Δ.side p.1 (p.2 + 1) = k ∧ Δ.side p.1 p.2 = l).card : ℤ) -
        ((Finset.univ.filter fun p : Δ.Face × Fin 3 =>
          Δ.side p.1 (p.2 + 1) = l ∧ Δ.side p.1 p.2 = k).card : ℤ) =
      -Δ.weilPetersson (Pi.single k 1) (Pi.single l 1) := by
  rw [Finset.card_filter, Finset.card_filter]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fintype.sum_prod_type,
    weilPetersson, LinearMap.coe_sum, Finset.sum_apply, LinearMap.sub_apply,
    LinearMap.compl₁₂_apply, LinearMap.coe_proj, Function.eval, LinearMap.mul_apply',
    Pi.single_apply, ite_zero_mul_ite_zero, mul_one, Finset.sum_sub_distrib, neg_sub]
  congr 1
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun i _ => ?_
  exact if_congr and_comm rfl rfl

theorem bw_generator_relation (Δ : CombinatorialTriangulation) (ω : Rˣ) (k l : Δ.Edge) :
    monomial R ω⁻¹ Δ.weilPetersson (Pi.single k 1) *
        monomial R ω⁻¹ Δ.weilPetersson (Pi.single l 1) =
      algebraMap R _ ↑(ω ^ (2 * (((Finset.univ.filter fun p : Δ.Face × Fin 3 =>
          Δ.side p.1 (p.2 + 1) = k ∧ Δ.side p.1 p.2 = l).card : ℤ) -
        ((Finset.univ.filter fun p : Δ.Face × Fin 3 =>
          Δ.side p.1 (p.2 + 1) = l ∧ Δ.side p.1 p.2 = k).card : ℤ)))) *
        (monomial R ω⁻¹ Δ.weilPetersson (Pi.single l 1) *
          monomial R ω⁻¹ Δ.weilPetersson (Pi.single k 1)) := by
  rw [bwSigma_eq_neg_weilPetersson, monomial_mul, monomial_mul,
    weilPetersson_skew Δ (Pi.single k 1), add_comm (Pi.single l (1 : ℤ) : Δ.Edge → ℤ),
    ← mul_assoc, ← map_mul, ← Units.val_mul]
  simp only [inv_zpow', ← zpow_add]
  congr 4
  ring

theorem weylOrdering_eq_monomial (Δ : CombinatorialTriangulation) (ω : Rˣ)
    (l : List (Δ.Edge × ℤ)) :
    Δ.weylOrdering R ω l =
      monomial R ω Δ.weilPetersson (l.map fun x => x.2 • Pi.single x.1 (1 : ℤ)).sum := by
  induction l with
  | nil =>
    simp only [weylOrdering, List.tails, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, neg_zero, zpow_ofNat, pow_zero, Units.val_one, map_one, zsmul_eq_mul, List.prod_nil,
      mul_one, monomial_zero]
  | cons x r ih =>
    have key : Δ.weilPetersson (x.2 • Pi.single x.1 1)
        (r.map fun y => y.2 • Pi.single y.1 (1 : ℤ)).sum =
          (r.map fun y => x.2 * y.2 * Δ.weilPetersson (Pi.single x.1 1) (Pi.single y.1 1)).sum := by
      rw [map_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun y _ => ?_
      simp only [Function.comp_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
      ring
    have h1 : Δ.weylOrdering R ω (x :: r) =
        algebraMap R _ ↑(ω ^ (-(r.map fun y =>
          x.2 * y.2 * Δ.weilPetersson (Pi.single x.1 1) (Pi.single y.1 1)).sum)) *
          (monomial R ω Δ.weilPetersson (x.2 • Pi.single x.1 1) * Δ.weylOrdering R ω r) := by
      simp only [weylOrdering, List.tails, List.map_cons, List.sum_cons, List.prod_cons, neg_add,
        zpow_add, Units.val_mul, map_mul, mul_assoc]
      congr 1
      rw [← mul_assoc, ← mul_assoc]
      congr 1
      exact Algebra.commutes _ _
    rw [h1, ih, monomial_mul, key, ← mul_assoc, ← map_mul, ← Units.val_mul, ← zpow_add,
      neg_add_cancel, zpow_zero, Units.val_one, map_one, one_mul, List.map_cons, List.sum_cons]

theorem weylOrdering_perm (Δ : CombinatorialTriangulation) (ω : Rˣ)
    {l l' : List (Δ.Edge × ℤ)} (h : l.Perm l') :
    Δ.weylOrdering R ω l = Δ.weylOrdering R ω l' := by
  rw [weylOrdering_eq_monomial, weylOrdering_eq_monomial, (h.map _).sum_eq]

theorem exists_unit_monomial_zsmul_single (Δ : CombinatorialTriangulation) (ω : Rˣ)
    (e : Δ.Edge) :
    ∃ u : (QuantumTorus R ω Δ.weilPetersson)ˣ,
      (u : QuantumTorus R ω Δ.weilPetersson) = monomial R ω Δ.weilPetersson (Pi.single e 1) ∧
        ∀ n : ℤ, monomial R ω Δ.weilPetersson (n • Pi.single e 1) = ↑(u ^ n) :=
  exists_unit_monomial_zsmul R _ (weilPetersson_self Δ _)

theorem monomial_zsmul_single_of_neg (Δ : CombinatorialTriangulation) (ω : Rˣ) (e : Δ.Edge)
    {n : ℤ} (hn : n < 0) :
    monomial R ω Δ.weilPetersson (n • Pi.single e 1) *
        monomial R ω Δ.weilPetersson (Pi.single e 1) ^ n.natAbs = 1 ∧
      monomial R ω Δ.weilPetersson (Pi.single e 1) ^ n.natAbs *
        monomial R ω Δ.weilPetersson (n • Pi.single e 1) = 1 := by
  obtain ⟨u, hu, hz⟩ := exists_unit_monomial_zsmul_single R Δ ω e
  have habs : ((n.natAbs : ℕ) : ℤ) = -n := Int.ofNat_natAbs_of_nonpos hn.le
  rw [hz, ← hu, ← Units.val_pow_eq_pow_val, ← zpow_natCast, habs, ← Units.val_mul,
    ← Units.val_mul, ← zpow_add, ← zpow_add, add_neg_cancel, neg_add_cancel, zpow_zero,
    Units.val_one]
  exact ⟨rfl, rfl⟩

theorem monomial_natCast_zsmul_single (Δ : CombinatorialTriangulation) (ω : Rˣ) (e : Δ.Edge)
    (n : ℕ) :
    monomial R ω Δ.weilPetersson ((n : ℤ) • Pi.single e 1) =
      monomial R ω Δ.weilPetersson (Pi.single e 1) ^ n := by
  rw [natCast_zsmul]
  exact monomial_nsmul R _ (weilPetersson_self Δ _) n

theorem list_sum_map_neg {α : Type*} (f : α → ℤ) (l : List α) :
    (l.map fun y => -f y).sum = -(l.map f).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, neg_zero]
  | cons y r ih => simp only [List.map_cons, List.sum_cons, ih, neg_add]

theorem weylOrdering_inv_eq_bw (Δ : CombinatorialTriangulation) (ω : Rˣ)
    (l : List (Δ.Edge × ℤ)) :
    Δ.weylOrdering R ω⁻¹ l =
      algebraMap R _ ↑(ω ^ (-((l.tails.map fun
          | [] => 0
          | x :: r => (r.map fun y => x.2 * y.2 *
              (((Finset.univ.filter fun p : Δ.Face × Fin 3 =>
                  Δ.side p.1 (p.2 + 1) = x.1 ∧ Δ.side p.1 p.2 = y.1).card : ℤ) -
                ((Finset.univ.filter fun p : Δ.Face × Fin 3 =>
                  Δ.side p.1 (p.2 + 1) = y.1 ∧ Δ.side p.1 p.2 = x.1).card : ℤ))).sum).sum : ℤ))) *
        (l.map fun x => monomial R ω⁻¹ Δ.weilPetersson (x.2 • Pi.single x.1 1)).prod := by
  simp only [weylOrdering, inv_zpow', bwSigma_eq_neg_weilPetersson, mul_neg, neg_neg]
  congr 5
  induction l with
  | nil => rfl
  | cons x r ih =>
    simp only [List.tails, List.map_cons, List.sum_cons]
    rw [ih, list_sum_map_neg, neg_add, neg_neg]

end StateSumFurtherChecks
