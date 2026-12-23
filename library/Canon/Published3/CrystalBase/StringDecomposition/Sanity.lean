/-
Tests for the string decompositions of the negative part and of integrable modules.
-/
import Canon.Published3.CrystalBase.StringDecomposition
import Canon.Lemmas.Links3.CrystalBase.StringDecomposition
import Canon.Lemmas.Crystal.KashiwaraOperator
import Canon.StandardForms.CanonicalBasis.Sanity
import Canon.QuantumGroup.Verma.Sanity

/-!
# Tests for the string decompositions

* Both maps are isomorphisms, the second for integrable modules, and give direct sum decompositions
  into the spaces `θ_i^(n) Ker e'_i` and `F_i^(n) (Ker E_i ∩ V_ν)`.
* Kashiwara's operators move the terms by one step.
* Values: the terms of the divided powers `θ_i^(n)` and of `θ_j θ_i`; the string of the highest
  weight vector of `V(λ)`.
* For a Verma module of negative highest weight, which is not integrable, the map is zero.
-/

namespace Published3.CrystalBase.StringDecompositionSanity

open QuantumGroup StandardForms.CanonicalBasis

section Negative

variable {I : Type*} (C : CartanDatum I) (i : I)

/-- The term `u` in degree `n` goes to `θ_i^(n) u`. -/
theorem negStringMap_term (n : ℕ) (u : LinearMap.ker (LusztigAlgebraB.der C i)) :
    negStringMap C i (DirectSum.lof (RatFunc ℚ) ℕ (fun _ => LinearMap.ker (LusztigAlgebraB.der C i))
      n u) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) n * u :=
  negStringMap_lof C i n u

/-- Every element of the negative part is in exactly one way a finite sum `∑ n, θ_i^(n) u_n` with
`e'_i (u_n) = 0`. -/
theorem bijective_negStringMap : Function.Bijective (negStringMap C i) :=
  negStringMap_bijective C i

/-- The negative part is the direct sum of its subspaces `θ_i^(n) Ker e'_i`, `n ≥ 0`. -/
theorem isInternal_negative : DirectSum.IsInternal fun n : ℕ =>
    (LinearMap.ker (LusztigAlgebraB.der C i)).map (LinearMap.mulLeft (RatFunc ℚ)
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) n)) := by
  have h := isInternal_range_of_bijective_toModule _ (negStringMap_bijective C i)
  simpa only [LinearMap.range_comp, Submodule.range_subtype] using h

/-- The operator `f̃_i` moves every term one step down its string. -/
theorem kashiwaraF_negStringMap (n : ℕ) (u : LinearMap.ker (LusztigAlgebraB.der C i)) :
    LusztigAlgebraB.kashiwaraF C i (negStringMap C i (DirectSum.lof (RatFunc ℚ) ℕ
      (fun _ => LinearMap.ker (LusztigAlgebraB.der C i)) n u)) =
      negStringMap C i (DirectSum.lof (RatFunc ℚ) ℕ
        (fun _ => LinearMap.ker (LusztigAlgebraB.der C i)) (n + 1) u) := by
  rw [negStringMap_lof, negStringMap_lof]
  exact LusztigAlgebraB.kashiwaraF_dividedPower_mul C i n u.2

/-- The operator `ẽ_i` moves every term one step up its string, and kills the terms with `n = 0`. -/
theorem kashiwaraE_negStringMap (n : ℕ) (u : LinearMap.ker (LusztigAlgebraB.der C i)) :
    LusztigAlgebraB.kashiwaraE C i (negStringMap C i (DirectSum.lof (RatFunc ℚ) ℕ
      (fun _ => LinearMap.ker (LusztigAlgebraB.der C i)) (n + 1) u)) =
        negStringMap C i (DirectSum.lof (RatFunc ℚ) ℕ
          (fun _ => LinearMap.ker (LusztigAlgebraB.der C i)) n u) ∧
      LusztigAlgebraB.kashiwaraE C i (negStringMap C i (DirectSum.lof (RatFunc ℚ) ℕ
        (fun _ => LinearMap.ker (LusztigAlgebraB.der C i)) 0 u)) = 0 := by
  rw [negStringMap_lof, negStringMap_lof, negStringMap_lof]
  refine ⟨LusztigAlgebraB.kashiwaraE_dividedPower_succ_mul C i n u.2, ?_⟩
  rw [dividedPower_zero, one_mul]
  exact LusztigAlgebraB.kashiwaraE_apply_of_der_eq_zero C i u.2

/-- The element `1` is killed by `e'_i`, and its string consists of the divided powers `θ_i^(n)`;
the second one is `θ_i² / (q_i + q_i⁻¹)`. -/
theorem negStringMap_one (n : ℕ) :
    negStringMap C i (DirectSum.lof (RatFunc ℚ) ℕ (fun _ => LinearMap.ker (LusztigAlgebraB.der C i))
        n ⟨1, LusztigAlgebraB.der_one C i⟩) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) n ∧
    negStringMap C i (DirectSum.lof (RatFunc ℚ) ℕ (fun _ => LinearMap.ker (LusztigAlgebraB.der C i))
        2 ⟨1, LusztigAlgebraB.der_one C i⟩) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i + ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ •
        LusztigAlgebraB.theta C i ^ 2 := by
  refine ⟨(negStringMap_lof C i n _).trans (mul_one _), (negStringMap_lof C i 2 _).trans ?_⟩
  rw [mul_one, dividedPower_two, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0]

/-- For `j ≠ i` the element `θ_j` is killed by `e'_i`, and its term for `n = 1` is `θ_i θ_j`. -/
theorem negStringMap_theta {j : I} (h : j ≠ i) :
    negStringMap C i (DirectSum.lof (RatFunc ℚ) ℕ (fun _ => LinearMap.ker (LusztigAlgebraB.der C i))
        1 ⟨_, LusztigAlgebraB.der_theta_of_ne C h⟩) =
      LusztigAlgebraB.theta C i * LusztigAlgebraB.theta C j := by
  rw [negStringMap_lof, LusztigAlgebraB.dividedPower_theta_one]

/-- For `j ≠ i` the string decomposition of `θ_j θ_i` has the two terms
`θ_j θ_i - q ^ (-i·j) θ_i θ_j`, for `n = 0`, and `q ^ (-i·j) θ_j`, for `n = 1`. -/
theorem negStringMap_theta_mul_theta {j : I} (h : j ≠ i) :
    negStringMap C i
        (DirectSum.lof (RatFunc ℚ) ℕ (fun _ => LinearMap.ker (LusztigAlgebraB.der C i)) 0
            ⟨_, LusztigAlgebraB.der_theta_mul_theta_sub C h⟩ +
          (RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j) •
            DirectSum.lof (RatFunc ℚ) ℕ (fun _ => LinearMap.ker (LusztigAlgebraB.der C i)) 1
              ⟨_, LusztigAlgebraB.der_theta_of_ne C h⟩) =
      LusztigAlgebraB.theta C j * LusztigAlgebraB.theta C i := by
  rw [map_add, map_smul, negStringMap_lof, negStringMap_lof, dividedPower_zero, one_mul,
    LusztigAlgebraB.dividedPower_theta_one]
  exact sub_add_cancel _ _

end Negative

section Module

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
variable (V : Type*) [AddCommGroup V] [Module (RatFunc ℚ) V] [Module (RationalQuantumGroup R) V]
  [IsScalarTower (RatFunc ℚ) (RationalQuantumGroup R) V]

open scoped Classical in
/-- The term `u` of the pair `(n, ν)` goes to `F_i^(n) u`. -/
theorem stringMap_term (i : I) (p : ℕ × (Λ →+ ℤ))
    (u : stringTerm (genericParameter ℚ) R V i p) :
    stringMap (genericParameter ℚ) R V i (DirectSum.lof (RatFunc ℚ) (ℕ × (Λ →+ ℤ))
      (fun p => stringTerm (genericParameter ℚ) R V i p) p u) =
      dividedPowerB (genericParameter ℚ ^ C.d i) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) p.1 •
        (u : V) :=
  stringMap_lof i p u

/-- The terms of `(n, ν)` are the vectors of weight `ν` killed by `E_i` when `d_i n ≤ ν (root i)`,
and only `0` when `ν (root i) < d_i n`. -/
theorem mem_stringTerm_iff (i : I) (p : ℕ × (Λ →+ ℤ)) (u : V) :
    u ∈ stringTerm (genericParameter ℚ) R V i p ↔
      u = 0 ∨ ((C.d i : ℤ) * p.1 ≤ p.2 (R.root i) ∧
        Uq.E (RatFunc ℚ) (genericParameter ℚ) R i • u = 0 ∧
        ∀ μ, Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ • u =
          ((genericParameter ℚ ^ p.2 μ : (RatFunc ℚ)ˣ) : RatFunc ℚ) • u) := by
  rcases le_or_gt ((C.d i : ℤ) * p.1) (p.2 (R.root i)) with h | h
  · rw [stringTerm_of_le h]
    refine ⟨fun hu => Or.inr ⟨h, hu.1, hu.2⟩, ?_⟩
    rintro (rfl | ⟨-, hE, hK⟩)
    · exact zero_mem _
    · exact ⟨hE, hK⟩
  · rw [stringTerm_of_lt h, Submodule.mem_bot]
    exact ⟨Or.inl, fun hu => hu.resolve_right fun hu => absurd hu.1 h.not_ge⟩

variable {V}

/-- Every vector of an integrable module is in exactly one way a finite sum `∑ F_i^(n) u_(n, ν)`
with `u_(n, ν)` in `Ker E_i ∩ V_ν` and `n ≤ ⟨h_i, ν⟩`. -/
theorem bijective_stringMap (hV : IsIntegrable R V) (i : I) :
    Function.Bijective (stringMap (genericParameter ℚ) R V i) :=
  stringMap_bijective mk0_X_zpow_ne_one i hV.typeOne (hV.nilpotent_E i) (hV.nilpotent_F i)

open scoped Classical in
/-- An integrable module is the direct sum of its subspaces `F_i^(n) (Ker E_i ∩ V_ν)`, `n ≥ 0`,
`n ≤ ⟨h_i, ν⟩`. -/
theorem isInternal_integrable (hV : IsIntegrable R V) (i : I) :
    DirectSum.IsInternal fun p : {p : ℕ × (Λ →+ ℤ) // (C.d i : ℤ) * p.1 ≤ p.2 (R.root i)} =>
      (LinearMap.ker (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) V
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i)) ⊓
        weightSpace (genericParameter ℚ) R V p.1.2).map
      (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) V (dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) p.1.1)) := by
  obtain ⟨hind, hsup⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
    (isInternal_range_of_bijective_toModule _ (bijective_stringMap R hV i))
  simp only [LinearMap.range_comp, Submodule.range_subtype] at hind hsup
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨(hind.comp Subtype.val_injective).mono fun p => Submodule.map_mono (stringTerm_of_le p.2).ge,
      eq_top_iff.mpr (hsup.ge.trans (iSup_le fun p => ?_))⟩
  rcases le_or_gt ((C.d i : ℤ) * p.1) (p.2 (R.root i)) with h | h
  · exact (Submodule.map_mono (stringTerm_of_le h).le).trans (le_iSup_of_le ⟨p, h⟩ le_rfl)
  · rw [stringTerm_of_lt h, Submodule.map_bot]
    exact bot_le

open scoped Classical in
/-- On an integrable module `f̃_i` moves the term `F_i^(n) u` to `F_i^(n+1) u`, and `ẽ_i` moves
`F_i^(n+1) u` to `F_i^(n) u` and kills `u`. -/
theorem kashiwara_stringMap (hV : IsIntegrable R V) (i : I) (n : ℕ) (ν : Λ →+ ℤ)
    (u : stringTerm (genericParameter ℚ) R V i (n, ν))
    (w : stringTerm (genericParameter ℚ) R V i (n + 1, ν))
    (z : stringTerm (genericParameter ℚ) R V i (0, ν)) :
    Uq.kashiwaraF (genericParameter ℚ) R V i (stringMap (genericParameter ℚ) R V i
        (DirectSum.lof (RatFunc ℚ) (ℕ × (Λ →+ ℤ))
          (fun p => stringTerm (genericParameter ℚ) R V i p) (n, ν) u)) =
        dividedPowerB (genericParameter ℚ ^ C.d i) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i)
          (n + 1) • (u : V) ∧
      Uq.kashiwaraE (genericParameter ℚ) R V i (stringMap (genericParameter ℚ) R V i
        (DirectSum.lof (RatFunc ℚ) (ℕ × (Λ →+ ℤ))
          (fun p => stringTerm (genericParameter ℚ) R V i p) (n + 1, ν) w)) =
        dividedPowerB (genericParameter ℚ ^ C.d i) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i)
          n • (w : V) ∧
      Uq.kashiwaraE (genericParameter ℚ) R V i (stringMap (genericParameter ℚ) R V i
        (DirectSum.lof (RatFunc ℚ) (ℕ × (Λ →+ ℤ))
          (fun p => stringTerm (genericParameter ℚ) R V i p) (0, ν) z)) = 0 := by
  have hq := Uq.zpow_ne_one_of_not_root (C := C) mk0_X_zpow_ne_one i
  have key (d : ℤ) (p : ℕ × (Λ →+ ℤ)) (u : stringTerm (genericParameter ℚ) R V i p) :=
    Uq.stringShift_dividedF i hq hV.typeOne (hV.nilpotent_E i) (hV.nilpotent_F i) d p.1
      (stringTerm_le_stringHead mk0_X_zpow_ne_one i (hV.nilpotent_E i) (hV.nilpotent_F i) p u.2)
  simp only [stringMap_lof, dividedPower_F_smul]
  refine ⟨key 1 _ u, (key (-1) _ w).trans ?_, (key (-1) _ z).trans ?_⟩
  · rw [Nat.cast_succ, add_neg_cancel_right]
  · rw [Uq.dividedF_eq, Crystal.dividedPowerInt_of_neg _ _ (by norm_num), LinearMap.zero_apply]

omit [AddCommGroup V] [Module (RatFunc ℚ) V] [Module (RationalQuantumGroup R) V]
  [IsScalarTower (RatFunc ℚ) (RationalQuantumGroup R) V] in
/-- In rank one, the Verma module of a weight `λ` with `⟨h, λ⟩ < 0`, which is not integrable, has no
vector killed by `E` of a weight `ν` with `⟨h, ν⟩ ≥ 0`: the map is zero and misses the generator. -/
theorem stringMap_vermaModule [Unique I] (wt : Λ →+ ℤ) (h : wt (R.root default) < 0) :
    stringMap (genericParameter ℚ) R (VermaModuleB (genericParameter ℚ) R wt) default = 0 ∧
      vermaVac (genericParameter ℚ) R wt ∉ LinearMap.range
        (stringMap (genericParameter ℚ) R (VermaModuleB (genericParameter ℚ) R wt) default) := by
  classical
  have h0 : stringMap (genericParameter ℚ) R (VermaModuleB (genericParameter ℚ) R wt) default =
      0 := by
    refine DirectSum.linearMap_ext _ fun p => LinearMap.ext fun u => ?_
    rw [LinearMap.comp_apply, stringMap_lof]
    rcases lt_or_ge (p.2 (R.root default)) ((C.d default : ℤ) * p.1) with hp | hp
    · rw [(Submodule.mem_bot _).mp ((stringTerm_of_lt hp).le u.2), smul_zero]
      rfl
    have hu : (u : VermaModuleB (genericParameter ℚ) R wt) ∈
        weightSpace (genericParameter ℚ) R (VermaModuleB (genericParameter ℚ) R wt) p.2 :=
      (stringTerm_le _ _ u.2).2
    rw [VermaSanity.weightSpace_vermaModule_eq_bot (genericParameter ℚ) R wt
      Sanity.genericParameter_pow_ne_one fun j hj => ?_, Submodule.mem_bot] at hu
    · rw [hu, smul_zero]
      rfl
    · have h2 : (0 : ℤ) ≤ (C.d default : ℤ) * p.1 := by positivity
      have h3 : R.pairing default (R.root default) = (C.d default : ℤ) * 2 := by
        rw [R.pairing_root, C.cartan_diag]
      have h4 : (0 : ℤ) ≤ j * ((C.d default : ℤ) * 2) := by positivity
      rw [hj, AddMonoidHom.sub_apply, AddMonoidHom.nsmul_apply, h3, nsmul_eq_mul] at hp
      omega
  refine ⟨h0, fun hm => ?_⟩
  rw [h0, LinearMap.range_zero, Submodule.mem_bot] at hm
  exact VermaSanity.vermaVac_ne_zero _ R wt hm

end Module

section HighestWeight

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]
variable (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-- For an element `λ` of a weight lattice the condition on the pair `(n, λ)` is `n ≤ ⟨h_i, λ⟩`. -/
theorem le_eval_root_iff (i : I) (n : ℕ) :
    (C.d i : ℤ) * n ≤ AddMonoidHom.eval lam (W.torusDatum.root i) ↔ (n : ℤ) ≤ W.coroot i lam := by
  have h : AddMonoidHom.eval lam (W.torusDatum.root i) = (C.d i : ℤ) * W.coroot i lam := by
    rw [IntegrableModuleSanity.torusDatum_root, map_nsmul, nsmul_eq_mul]
    rfl
  rw [h]
  exact mul_le_mul_iff_right₀ (by exact_mod_cast C.d_pos i)

/-- The highest weight vector `u_λ` of `V(λ)` is a term of the pairs `(n, λ)` with `n ≤ ⟨h_i, λ⟩`,
and of no pair `(n, λ)` with a larger `n`. -/
theorem vector_mem_stringTerm_iff (i : I) (n : ℕ) :
    IntegrableModule.vector W lam hlam ∈ stringTerm (genericParameter ℚ) W.torusDatum
      (IntegrableModule W lam hlam) i (n, AddMonoidHom.eval lam) ↔ (n : ℤ) ≤ W.coroot i lam := by
  rw [mem_stringTerm_iff, or_iff_right (IntegrableModuleSanity.vector_ne_zero W lam hlam),
    le_eval_root_iff]
  exact and_iff_left ⟨IntegrableModuleSanity.uq_E_smul_vector W lam hlam i,
    (IntegrableModuleSanity.isHighestWeightVector_vector_and_span W lam hlam).1.2.1⟩

open scoped Classical in
/-- The terms of the highest weight vector `u_λ` of `V(λ)` are the vectors `F_i^(n) u_λ` with
`n ≤ ⟨h_i, λ⟩`, and none of them is zero. -/
theorem stringMap_vector (i : I) (n : ℕ) (hn : (n : ℤ) ≤ W.coroot i lam) :
    stringMap (genericParameter ℚ) W.torusDatum (IntegrableModule W lam hlam) i
        (DirectSum.lof (RatFunc ℚ) (ℕ × ((P →+ ℤ) →+ ℤ))
          (fun p => stringTerm (genericParameter ℚ) W.torusDatum (IntegrableModule W lam hlam) i p)
          (n, AddMonoidHom.eval lam) ⟨_, (vector_mem_stringTerm_iff W lam hlam i n).mpr hn⟩) =
        dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i) n •
            IntegrableModule.vector W lam hlam ∧
      dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i) n •
            IntegrableModule.vector W lam hlam ≠ 0 := by
  have h0 := stringMap_lof (q := genericParameter ℚ) (V := IntegrableModule W lam hlam) i
    (n, AddMonoidHom.eval lam) ⟨_, (vector_mem_stringTerm_iff W lam hlam i n).mpr hn⟩
  refine ⟨h0, fun h => ?_⟩
  have hinj := (bijective_stringMap W.torusDatum
    (Sanity.isIntegrable_integrableModule W lam hlam) i).1
  have h2 := DFinsupp.single_eq_zero.mp (hinj ((h0.trans h).trans (map_zero _).symm))
  exact IntegrableModuleSanity.vector_ne_zero W lam hlam (congrArg Subtype.val h2)

end HighestWeight

end Published3.CrystalBase.StringDecompositionSanity
