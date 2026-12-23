import Canon.RepresentationTheory.QuantumGroup.LusztigForm.Core

/-!
# Tests for Lusztig's form at a unit

The parameter is the variable `v` inside the integral form and becomes `q` in `U_q^L`; the divided
powers start with `X^(0) = 1` and `X^(1) = X`; the counit kills the positive divided powers and
sends each `K_i` to `1`, so none of `K_i` and `1` vanish at `q`. The divided powers multiply by
`E E^(n) = [n + 1] E^(n+1)`; for `sl₂` at `q = i` this gives `E² = 0`, while `E^(2) ≠ 0`.
-/

noncomputable section

namespace QuantumGroup.LusztigCoreSanity

variable (k : Type) [Field k] {I : Type} (A : Matrix I I ℤ) (d : I → ℕ)

/-! ### The parameter -/

/-- The parameter is `v`, as an element of the rational quantum group. -/
theorem coe_lusztigParam :
    (lusztigParam k A d : Uvrat k A d) = algebraMap (RatFunc k) (Uvrat k A d) RatFunc.X :=
  rfl

/-- The parameter commutes with every element of the integral form. -/
theorem commute_lusztigParam (x : lusztigForm k A d) : Commute (lusztigParam k A d) x :=
  Subtype.ext (Algebra.commutes (RatFunc.X : RatFunc k) (x : Uvrat k A d))

/-- The parameter is invertible in the integral form. -/
theorem isUnit_lusztigParam : IsUnit (lusztigParam k A d) := by
  refine ⟨⟨lusztigParam k A d, ⟨algebraMap _ _ (RatFunc.X⁻¹ : RatFunc k),
    Algebra.subset_adjoin (Or.inl (Or.inr rfl))⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
  · change algebraMap (RatFunc k) (Uvrat k A d) RatFunc.X * algebraMap _ _ RatFunc.X⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ RatFunc.X_ne_zero, map_one]
  · change algebraMap (RatFunc k) (Uvrat k A d) RatFunc.X⁻¹ * algebraMap _ _ RatFunc.X = 1
    rw [← map_mul, inv_mul_cancel₀ RatFunc.X_ne_zero, map_one]

/-- At `q` the parameter becomes the scalar `q`. -/
theorem mk_lusztigParam (q : kˣ) :
    RingQuot.mkAlgHom k _ (lusztigParam k A d) = algebraMap k (LusztigAt k A d q) (q : k) := by
  refine (RingQuot.mkAlgHom_rel k (y := algebraMap k _ (q : k)) ⟨rfl, ?_⟩).trans
    (AlgHom.commutes _ _)
  rfl

/-! ### The divided powers at `q` -/

/-- A generator of the integral form is a divided power of the rational quantum group: the letter
itself to the power `n`, divided by the balanced factorial for `E_i`. -/
theorem coe_lusztigGen_E (i : I) (n : ℕ) :
    (lusztigGen k A d (.E i) n : Uvrat k A d) =
      (balancedFactorial (ratParam k ^ d i) n)⁻¹ • UqAt.gen A d (ratParam k) (.E i) ^ n :=
  rfl

/-- The divided power of exponent zero is `1`. -/
theorem gen_zero (q : kˣ) (g : Gen I) : LusztigAt.gen k A d q g 0 = 1 := by
  have h : lusztigGen k A d g 0 = 1 := by
    refine Subtype.ext ?_
    change Uvrat.dividedPower k A d g 0 = 1
    cases g <;> simp [Uvrat.dividedPower, balancedFactorial]
  rw [LusztigAt.gen, h, map_one]

/-- The first divided power of a letter is the letter. -/
theorem gen_one (q : kˣ) (g : Gen I) :
    ∃ h : UqAt.gen A d (ratParam k) g ∈ lusztigForm k A d,
      LusztigAt.gen k A d q g 1 = RingQuot.mkAlgHom k _ (⟨_, h⟩ : lusztigForm k A d) := by
  have e : Uvrat.dividedPower k A d g 1 = UqAt.gen A d (ratParam k) g := by
    cases g <;> simp [Uvrat.dividedPower, balancedFactorial, balancedInt]
  refine ⟨e ▸ (lusztigGen k A d g 1).2, ?_⟩
  rw [LusztigAt.gen]
  congr 1
  exact Subtype.ext e

/-! ### The counit -/

/-- The counit of a divided power is the evaluation of the counit of the rational form. -/
theorem counit_gen (q : kˣ) (g : Gen I) (n : ℕ) :
    counit k A d q (LusztigAt.gen k A d q g n) =
      RatFunc.eval (RingHom.id k) (q : k) (ratCounit k A d (Uvrat.dividedPower k A d g n)) := by
  rw [counit, LusztigAt.gen, RingQuot.liftAlgHom_mkAlgHom_apply]
  rfl

theorem ratCounit_gen (g : Gen I) :
    ratCounit k A d (UqAt.gen A d (ratParam k) g) =
      match g with | .E _ => 0 | .F _ => 0 | .K _ => 1 | .Kinv _ => 1 := by
  rw [UqAt.gen, ratCounit, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  cases g <;> rfl

/-- The counit sends every power of `K_i` to `1`. -/
theorem counit_K (q : kˣ) (i : I) (n : ℕ) :
    counit k A d q (LusztigAt.gen k A d q (.K i) n) = 1 := by
  rw [counit_gen]
  simp only [Uvrat.dividedPower, map_pow, ratCounit_gen, one_pow, RatFunc.eval_one]

/-- The counit sends every power of `K_i⁻¹` to `1`. -/
theorem counit_Kinv (q : kˣ) (i : I) (n : ℕ) :
    counit k A d q (LusztigAt.gen k A d q (.Kinv i) n) = 1 := by
  rw [counit_gen]
  simp only [Uvrat.dividedPower, map_pow, ratCounit_gen, one_pow, RatFunc.eval_one]

/-- The counit kills every divided power of `E_i` of positive exponent. -/
theorem counit_E (q : kˣ) (i : I) (n : ℕ) :
    counit k A d q (LusztigAt.gen k A d q (.E i) (n + 1)) = 0 := by
  rw [counit_gen]
  simp only [Uvrat.dividedPower, map_smul, map_pow, ratCounit_gen, smul_eq_mul, ne_eq,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, mul_zero,
    RatFunc.eval_zero]

/-- The counit kills every divided power of `F_i` of positive exponent. -/
theorem counit_F (q : kˣ) (i : I) (n : ℕ) :
    counit k A d q (LusztigAt.gen k A d q (.F i) (n + 1)) = 0 := by
  rw [counit_gen]
  simp only [Uvrat.dividedPower, map_smul, map_pow, ratCounit_gen, smul_eq_mul, ne_eq,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, mul_zero,
    RatFunc.eval_zero]

/-- The counit sends the parameter to `q`. -/
theorem counit_lusztigParam (q : kˣ) :
    counit k A d q (RingQuot.mkAlgHom k _ (lusztigParam k A d)) = (q : k) := by
  rw [mk_lusztigParam, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

/-- A first divided power of `E_i` is neither `1` nor a power of `K_i`. -/
theorem gen_E_ne (q : kˣ) (i : I) (n : ℕ) :
    LusztigAt.gen k A d q (.E i) 1 ≠ 1 ∧
      LusztigAt.gen k A d q (.E i) 1 ≠ LusztigAt.gen k A d q (.K i) n := by
  constructor <;> intro h <;> have h' := congrArg (counit k A d q) h
  · rw [counit_E k A d q i 0, map_one] at h'
    exact zero_ne_one h'
  · rw [counit_E k A d q i 0, counit_K] at h'
    exact zero_ne_one h'

/-! ### Multiplication of divided powers -/

/-- `v^n + v^(n-2) + ⋯ + v^(-n)`, for a unit of any ring. -/
def powSum {R : Type*} [Semiring R] (u : Rˣ) (n : ℕ) : R :=
  ∑ j ∈ Finset.range (n + 1), ((u ^ ((n : ℤ) - 2 * j) : Rˣ) : R)

theorem map_powSum {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (u : Rˣ) (n : ℕ) :
    f (powSum u n) = powSum (Units.map (f : R →* S) u) n := by
  simp only [powSum, map_sum, ← map_zpow, Units.coe_map, MonoidHom.coe_coe]

theorem balancedInt_succ {R : Type*} [CommRing R] (v : Rˣ) (n : ℕ) :
    balancedInt v ((n : ℤ) + 1) = powSum v n := by
  have h : ((n : ℤ) + 1).natAbs = n + 1 := by omega
  have h' : ((n : ℤ) + 1).sign = 1 := Int.sign_eq_one_of_pos (by omega)
  rw [balancedInt, h, h', Int.cast_one, one_mul, powSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  push_cast
  ring

/-- A balanced integer at a positive power of `v` is not zero in `k(v)`, in any characteristic. -/
theorem powSum_ratParam_ne_zero {e : ℕ} (he : 0 < e) (n : ℕ) :
    powSum (ratParam k ^ e) n ≠ 0 := by
  intro h
  have key : algebraMap (Polynomial k) (RatFunc k)
      (∑ j ∈ Finset.range (n + 1), Polynomial.X ^ (2 * e * (n - j))) = 0 := by
    rw [map_sum]
    rw [powSum] at h
    have h2 := congrArg (fun x => (((ratParam k ^ e) ^ (n : ℤ) : (RatFunc k)ˣ) : RatFunc k) * x) h
    simp only [Finset.mul_sum, mul_zero] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [map_pow, RatFunc.algebraMap_X, ← Units.val_mul, ← zpow_add,
      show (n : ℤ) + ((n : ℤ) - 2 * j) = ((2 * (n - j) : ℕ) : ℤ) by omega, zpow_natCast,
      ← pow_mul, Units.val_pow_eq_pow_val]
    change RatFunc.X ^ _ = RatFunc.X ^ _
    congr 1
    ring
  rw [map_eq_zero_iff _ (RatFunc.algebraMap_injective k)] at key
  have hc := congrArg (fun p => Polynomial.coeff p 0) key
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single n] at hc
  · simp at hc
  · intro j hj hne
    have hj' : j < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hne
    have : 0 < 2 * e * (n - j) := Nat.mul_pos (by omega) (by omega)
    rw [if_neg this.ne]
  · simp

/-- The parameter as a unit of the integral form. -/
def paramUnit : (lusztigForm k A d)ˣ :=
  (isUnit_lusztigParam k A d).unit

/-- In `U_v` the divided powers satisfy `E_i · E_i^(n) = [n + 1]_(v_i) E_i^(n+1)`, with
`v_i = v^(d_i)`: the factorial is the balanced one, at `v_i`. -/
theorem coe_lusztigGen_E_one_mul (i : I) (hi : 0 < d i) (n : ℕ) :
    (lusztigGen k A d (.E i) 1 : Uvrat k A d) * (lusztigGen k A d (.E i) n : Uvrat k A d) =
      balancedInt (ratParam k ^ d i) ((n : ℤ) + 1) •
        (lusztigGen k A d (.E i) (n + 1) : Uvrat k A d) := by
  rw [coe_lusztigGen_E, coe_lusztigGen_E, coe_lusztigGen_E]
  have h1 : balancedFactorial (ratParam k ^ d i) 1 = 1 := by
    simp [balancedFactorial, balancedInt]
  rw [h1, inv_one, one_smul, pow_one, mul_smul_comm, ← pow_succ', smul_smul,
    balancedFactorial, balancedFactorial, Finset.prod_range_succ, balancedInt_succ]
  rw [mul_inv, mul_left_comm, mul_inv_cancel₀ (powSum_ratParam_ne_zero k hi n), mul_one]

/-- The same identity inside the integral form, the balanced integer `v_i^n + ⋯ + v_i^(-n)` being
formed there. -/
theorem lusztigGen_E_one_mul (i : I) (hi : 0 < d i) (n : ℕ) :
    (lusztigGen k A d (.E i) 1 * lusztigGen k A d (.E i) n : lusztigForm k A d) =
      powSum (paramUnit k A d ^ d i) n * lusztigGen k A d (.E i) (n + 1) := by
  refine Subtype.ext ?_
  have hu : Units.map ((lusztigForm k A d).val.toRingHom : _ →* Uvrat k A d)
      (paramUnit k A d ^ d i) =
        Units.map ((algebraMap (RatFunc k) (Uvrat k A d) : _ →+* _) : _ →* _)
          (ratParam k ^ d i) := by
    rw [map_pow, map_pow]
    congr 1
    exact Units.ext rfl
  have hS : ((powSum (paramUnit k A d ^ d i) n : lusztigForm k A d) : Uvrat k A d) =
      algebraMap (RatFunc k) (Uvrat k A d) (powSum (ratParam k ^ d i) n) := by
    refine (map_powSum (lusztigForm k A d).val.toRingHom _ n).trans ?_
    rw [hu, ← map_powSum]
  push_cast
  rw [hS, ← Algebra.smul_def, coe_lusztigGen_E_one_mul k A d i hi n, balancedInt_succ]

/-- At `q`, `E_i · E_i^(n) = [n + 1]_(q_i) E_i^(n+1)`. -/
theorem gen_E_one_mul (q : kˣ) (i : I) (hi : 0 < d i) (n : ℕ) :
    LusztigAt.gen k A d q (.E i) 1 * LusztigAt.gen k A d q (.E i) n =
      algebraMap k (LusztigAt k A d q) (balancedInt (q ^ d i) ((n : ℤ) + 1)) *
        LusztigAt.gen k A d q (.E i) (n + 1) := by
  simp only [LusztigAt.gen]
  rw [← map_mul, lusztigGen_E_one_mul k A d i hi n, map_mul, balancedInt_succ]
  congr 1
  refine (map_powSum (RingQuot.mkAlgHom k _ : lusztigForm k A d →ₐ[k] _).toRingHom _ n).trans ?_
  rw [map_powSum, map_pow, map_pow]
  congr 2
  exact Units.ext (mk_lusztigParam k A d q)

/-- The power `E_i^n` at `q` is `[n]_(q_i)! E_i^(n)`; so it vanishes when `[n]_(q_i)! = 0`, as at
a root of unity it does, while the divided power need not (`gen_E_two_I`). -/
theorem gen_E_one_pow (q : kˣ) (i : I) (hi : 0 < d i) (n : ℕ) :
    LusztigAt.gen k A d q (.E i) 1 ^ n =
      algebraMap k (LusztigAt k A d q) (balancedFactorial (q ^ d i) n) *
        LusztigAt.gen k A d q (.E i) n := by
  induction n with
  | zero => simp [balancedFactorial, gen_zero]
  | succ n ih =>
    rw [pow_succ', ih, ← mul_assoc, ← Algebra.commutes, mul_assoc, gen_E_one_mul k A d q i hi n,
      ← mul_assoc, ← map_mul, balancedFactorial, balancedFactorial, Finset.prod_range_succ]

/-- The three-dimensional module of `U_v(sl₂)` on the basis `u, F u, F^(2) u`. -/
def threeMatrix : Gen Unit → Matrix (Fin 3) (Fin 3) (RatFunc k)
  | .E _ => !![0, 1, 0; 0, 0, RatFunc.X + RatFunc.X⁻¹; 0, 0, 0]
  | .F _ => !![0, 0, 0; RatFunc.X + RatFunc.X⁻¹, 0, 0; 0, 1, 0]
  | .K _ => !![RatFunc.X ^ 2, 0, 0; 0, 1, 0; 0, 0, (RatFunc.X ^ 2)⁻¹]
  | .Kinv _ => !![(RatFunc.X ^ 2)⁻¹, 0, 0; 0, 1, 0; 0, 0, RatFunc.X ^ 2]

theorem exists_threeRep :
    ∃ f : Uvratsl2 k →ₐ[RatFunc k] Matrix (Fin 3) (Fin 3) (RatFunc k),
      ∀ g, f (UqAt.gen _ _ _ g) = threeMatrix k g := by
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  refine ⟨RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) (threeMatrix k), ?_⟩,
    fun g => by rw [UqAt.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]⟩
  intro x y h
  cases h with
  | E_F_ne i j hne => exact absurd (Subsingleton.elim i j) hne
  | serre_E i j hne => exact absurd (Subsingleton.elim i j) hne
  | serre_F i j hne => exact absurd (Subsingleton.elim i j) hne
  | _ =>
    simp only [map_mul, map_one, map_sub, map_smul, FreeAlgebra.lift_ι_apply, threeMatrix]
    all_goals ext a b
    all_goals fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, ratParam, zpow_ofNat] <;> field_simp <;> ring

/-- For `sl₂` the divided square is nonzero at every `q`, roots of unity included: on the
three-dimensional module it takes `F^(2) u` to `u`. -/
theorem gen_E_two_ne_zero (q : kˣ) :
    LusztigAt.gen k (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 q (.E ()) 2 ≠ 0 := by
  let A₂ : Matrix Unit Unit ℤ := .of fun _ _ => 2
  obtain ⟨f, hf⟩ := exists_threeRep k
  let R := regularAt k (q : k)
  have hinj : Function.Injective (R.val.mapMatrix (m := Fin 3)) := fun M N h => by
    ext a b
    exact congrArg (fun P : Matrix (Fin 3) (Fin 3) (RatFunc k) => P a b) h
  let T := (R.val.mapMatrix (m := Fin 3)).range
  have hXm : (RatFunc.X : RatFunc k) ∈ R := by
    change Polynomial.eval₂ _ _ (RatFunc.denom _) ≠ 0
    simp
  have hXi : (RatFunc.X : RatFunc k)⁻¹ ∈ R := fun h => by
    have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _
      (RatFunc.denom_inv_dvd RatFunc.X_ne_zero) h
    simp [q.ne_zero] at this
  have mk : ∀ M : Matrix (Fin 3) (Fin 3) (RatFunc k), (∀ a b, M a b ∈ R) → M ∈ T := fun M h =>
    ⟨Matrix.of fun a b => ⟨M a b, h a b⟩, by ext; rfl⟩
  have hgen : ∀ g, threeMatrix k g ∈ T := fun g => mk _ fun a b => by
    cases g <;> fin_cases a <;> fin_cases b <;>
      simp [threeMatrix, ← inv_pow, hXm, hXi, zero_mem, one_mem, add_mem, pow_mem]
  have hc : (RatFunc.X : RatFunc k) + RatFunc.X⁻¹ ≠ 0 := by
    simpa [powSum, Finset.sum_range_succ, ratParam] using
      powSum_ratParam_ne_zero k one_pos 1
  have h2 : balancedFactorial (ratParam k) 2 = RatFunc.X + RatFunc.X⁻¹ := by
    simp [balancedFactorial, balancedInt, Finset.sum_range_succ, Finset.prod_range_succ,
      ratParam]
  have hsq : (RatFunc.X + RatFunc.X⁻¹ : RatFunc k)⁻¹ • threeMatrix k (.E ()) ^ 2 =
      !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [threeMatrix, sq, hc]
  have hle : lusztigForm k A₂ 1 ≤ T.comap (f.restrictScalars k) := by
    refine Algebra.adjoin_le ?_
    rintro y ((rfl | rfl) | ⟨⟨g, n⟩, rfl⟩)
    · change f (algebraMap (RatFunc k) _ RatFunc.X) ∈ T
      rw [AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
      refine mk _ fun a b => ?_
      fin_cases a <;> fin_cases b <;> simp [hXm, zero_mem]
    · change f (algebraMap (RatFunc k) _ RatFunc.X⁻¹) ∈ T
      rw [AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
      refine mk _ fun a b => ?_
      fin_cases a <;> fin_cases b <;> simp [hXi, zero_mem]
    · change f (Uvrat.dividedPower k A₂ 1 g n) ∈ T
      have hdiv : ∀ g : Gen Unit, g = .E () ∨ g = .F () → ∀ n,
          (balancedFactorial (ratParam k) n)⁻¹ • threeMatrix k g ^ n ∈ T := by
        intro g hg n
        rcases n with _ | _ | _ | n
        · simp [balancedFactorial, one_mem]
        · simpa [balancedFactorial, balancedInt] using hgen g
        · refine mk _ fun a b => ?_
          rw [h2]
          rcases hg with rfl | rfl <;> fin_cases a <;> fin_cases b <;>
            simp [threeMatrix, sq, hc, zero_mem, one_mem]
        · have hcube : threeMatrix k g ^ 3 = 0 := by
            rcases hg with rfl | rfl <;> ext a b <;> fin_cases a <;> fin_cases b <;>
              simp [threeMatrix, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
          rw [show n + 1 + 1 + 1 = 3 + n by omega, pow_add, hcube, zero_mul, smul_zero]
          exact zero_mem T
      rcases g with i | i | i | i <;>
        simp only [Uvrat.dividedPower, map_smul, map_pow, Pi.one_apply, pow_one, A₂]
      · erw [hf]; exact hdiv _ (Or.inl rfl) n
      · erw [hf]; exact hdiv _ (Or.inr rfl) n
      · erw [hf]; exact pow_mem (hgen _) n
      · erw [hf]; exact pow_mem (hgen _) n
  let e := AlgEquiv.ofInjective _ hinj
  let r : lusztigForm k A₂ 1 →ₐ[k] T :=
    ((f.restrictScalars k).comp (lusztigForm k A₂ 1).val).codRestrict T fun x => hle x.2
  let φ : lusztigForm k A₂ 1 →ₐ[k] Matrix (Fin 3) (Fin 3) k :=
    ((evalAt k (q : k)).mapMatrix).comp (e.symm.toAlgHom.comp r)
  have val : ∀ x : lusztigForm k A₂ 1, ∀ M : Matrix (Fin 3) (Fin 3) R,
      R.val.mapMatrix M = f (x : Uvrat k A₂ 1) → φ x = (evalAt k (q : k)).mapMatrix M := by
    intro x M hM
    have he : e.symm (r x) = M := e.injective (by
      rw [e.apply_symm_apply]; exact Subtype.ext hM.symm)
    change (evalAt k (q : k)).mapMatrix (e.symm (r x)) = _
    rw [he]
  let Φ : LusztigAt k A₂ 1 q →ₐ[k] Matrix (Fin 3) (Fin 3) k := RingQuot.liftAlgHom k ⟨φ, by
    rintro a b ⟨ha, hb⟩
    rw [show b = algebraMap k _ (q : k) from Subtype.ext hb, AlgHom.commutes,
      val a (algebraMap R _ ⟨RatFunc.X, hXm⟩) (by
        rw [ha, AlgHom.commutes, Matrix.algebraMap_eq_diagonal, Matrix.algebraMap_eq_diagonal]
        ext a b; fin_cases a <;> fin_cases b <;> simp)]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.algebraMap_matrix_apply, evalAt]⟩
  intro h0
  have h1 := congrArg Φ h0
  rw [map_zero, LusztigAt.gen, RingQuot.liftAlgHom_mkAlgHom_apply,
    val _ !![0, 0, 1; 0, 0, 0; 0, 0, 0] (by
      rw [coe_lusztigGen_E, map_smul, map_pow]
      erw [hf]
      rw [Pi.one_apply, pow_one, h2, hsq]
      ext a b; fin_cases a <;> fin_cases b <;> simp)] at h1
  have := congrArg (fun M : Matrix (Fin 3) (Fin 3) k => M 0 2) h1
  simp at this

/-- At `q = i`, where `q²` has order `2`: `E² = 0` but `E^(2) ≠ 0`. -/
theorem gen_E_two_I :
    let q : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
    LusztigAt.gen ℂ (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 q (.E ()) 1 ^ 2 = 0 ∧
      LusztigAt.gen ℂ (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 q (.E ()) 2 ≠ 0 := by
  intro q
  refine ⟨?_, gen_E_two_ne_zero ℂ q⟩
  rw [gen_E_one_pow ℂ _ _ q () one_pos 2]
  have h : balancedFactorial (q ^ (1 : Unit → ℕ) ()) 2 = 0 := by
    simp [q, balancedFactorial, balancedInt, Finset.sum_range_succ, Finset.prod_range_succ]
  rw [h, map_zero, zero_mul]

end QuantumGroup.LusztigCoreSanity

end
