import Canon.RepresentationTheory.Categorification.TwoKacMoody.QuantumGroup
import Canon.Lemmas.LinearAlgebra.SmallCartanMatrix
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.MonoidAlgebra.Grading

noncomputable section

open QuantumGroup LaurentPolynomial

namespace QuantumGroup.Sanity

/-- The Cartan matrix `(2)` of `sl₂`. -/
abbrev cartanSl2 : Matrix Unit Unit ℤ := Matrix.of fun _ _ => 2

/-- The `SL₂` root datum: `X = ℤ`, `Y = ℤ^* `, `α = 2`, `α^∨ = id`. -/
def sl2Datum : cartanSl2.RootDatum ℤ (Module.Dual ℤ ℤ) where
  isGeneralizedCartan := ⟨fun _ => rfl, fun _ _ h => (h (Subsingleton.elim _ _)).elim,
    fun _ _ => Iff.rfl⟩
  free_X := inferInstance
  finite_X := inferInstance
  free_Y := inferInstance
  finite_Y := inferInstance
  pairing := LinearMap.id
  isPerfPair := inferInstance
  simpleRoot := fun _ => 2
  simpleCoroot := fun _ => LinearMap.id
  injective_simpleRoot := Function.injective_of_subsingleton _
  injective_simpleCoroot := Function.injective_of_subsingleton _
  pairing_simpleCoroot_simpleRoot := fun _ _ => rfl

/-- The Cartan matrix of `sl₃`. -/
abbrev cartanSl3 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

/-- The symmetriser `d = 1` of the `sl₂` Cartan matrix. -/
abbrev dSl2 : cartanSl2.Symmetriser := ⟨fun _ => 1, fun _ => Nat.one_pos, fun _ _ => rfl⟩

/-- The symmetriser `d = 1` of the `sl₃` Cartan matrix. -/
abbrev dSl3 : cartanSl3.Symmetriser :=
  ⟨fun _ => 1, fun _ => Nat.one_pos, fun i j => by fin_cases i <;> fin_cases j <;> rfl⟩

@[simp] lemma dSl2_apply (i : Unit) : dSl2 i = 1 := rfl

@[simp] lemma dSl3_apply (i : Fin 2) : dSl3 i = 1 := rfl

/-- The Cartan matrix of `B₂`. -/
abbrev cartanB2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -2; -1, 2]

/-- `d = (1, 2)` symmetrises the `B₂` Cartan matrix. -/
def dB2 : cartanB2.Symmetriser where
  toFun := ![1, 2]
  pos := fun i => by fin_cases i <;> decide
  symm := fun i j => by fin_cases i <;> fin_cases j <;> decide

/-- The zero function is not a symmetriser (of any matrix over a nonempty index set). -/
theorem symmetriser_ne_zero {I : Type*} [Inhabited I] (C : Matrix I I ℤ) (d : C.Symmetriser) :
    (d : I → ℕ) ≠ 0 := fun h => by
  have := d.pos default
  simp [h] at this

/-- `d = (1, 1)` is not a symmetriser of the `B₂` Cartan matrix: `1 · (-2) ≠ 1 · (-1)`. -/
theorem symmetriser_B2_ne_one (d : cartanB2.Symmetriser) : (d : Fin 2 → ℕ) ≠ 1 := fun h => by
  have := d.symm 0 1
  simp [h] at this

/-- For every symmetriser `d` and every `i`, the coefficient `[2]_{v_i}` of the `E_F` relation at
`⟨α_i^∨, λ⟩ = 2` is `v^{d_i} + v^{-d_i} ≠ 2`: it is never the classical integer `2`. -/
theorem balancedInt_two_ne_two {I : Type*} (k : Type*) [Field k] (C : Matrix I I ℤ)
    (d : C.Symmetriser) (i : I) : balancedInt (ratParam k ^ d i) 2 ≠ 2 := by
  intro h
  have hs : (2 : ℤ).sign = 1 := by decide
  have hn : (2 : ℤ).natAbs = 2 := by decide
  simp only [balancedInt, hs, hn, Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_one,
    one_mul, zero_add] at h
  set y : RatFunc k := ((ratParam k ^ d i : (RatFunc k)ˣ) : RatFunc k) with hy
  have hy0 : y ≠ 0 := Units.ne_zero _
  have h1 : y + y⁻¹ = 2 := by
    simpa [hy, zpow_neg, Units.val_inv_eq_inv_val] using h
  have h2 : (y - 1) ^ 2 = 0 := by
    have := congrArg (· * y) h1
    simp only [add_mul, inv_mul_cancel₀ hy0] at this
    linear_combination this
  have h3 : y = 1 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
    exact sub_eq_zero.mp this
  have h4 : (RatFunc.X : RatFunc k) ^ d i = 1 := by
    simpa [hy, ratParam] using h3
  have h5 : (Polynomial.X : Polynomial k) ^ d i = 1 := by
    apply RatFunc.algebraMap_injective k
    simpa [RatFunc.algebraMap_X] using h4
  have h6 := congrArg Polynomial.natDegree h5
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h6
  exact (d.pos i).ne' h6

lemma ratParam_val : ((ratParam ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) = RatFunc.X := rfl

lemma balancedInt_two_ratParam : balancedInt (ratParam ℚ ^ (1 : ℕ)) 2 = RatFunc.X + RatFunc.X⁻¹ := by
  simp [balancedInt, Finset.sum_range_succ, ratParam_val, show Int.sign 2 = 1 from rfl]

lemma X_add_X_inv_ne_zero : (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℚ) ≠ 0 := by
  intro h
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h2 : (RatFunc.X : RatFunc ℚ) ^ 2 + 1 = 0 := by
    have := congrArg (· * (RatFunc.X : RatFunc ℚ)) h
    simp only [add_mul, inv_mul_cancel₀ hX, zero_mul] at this
    linear_combination this
  have h3 : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ 2 + 1) = 0 := by
    simpa [RatFunc.algebraMap_X] using h2
  have h4 : (Polynomial.X ^ 2 + 1 : Polynomial ℚ) = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ))).mp h3
  have := congrArg (Polynomial.eval 0) h4
  simp at this

/-- A matrix has a symmetriser exactly when it is symmetrizable in the sense of
`Matrix.IsSymmetrizable`: a `Symmetriser` is the same condition with the `d_i` kept as data.
Catalogue: qt-def-symmetrizable-cartan-matrix. -/
theorem nonempty_symmetriser_iff {I : Type*} (C : Matrix I I ℤ) :
    Nonempty C.Symmetriser ↔ C.IsSymmetrizable := by
  constructor
  · rintro ⟨d⟩
    exact ⟨fun i => (d i : ℤ), fun i => Int.natCast_pos.mpr (d.pos i), d.symm⟩
  · rintro ⟨d, hpos, hsymm⟩
    refine ⟨⟨fun i => (d i).toNat, fun i => by have := hpos i; omega, fun i j => ?_⟩⟩
    rw [Int.toNat_of_nonneg (hpos i).le, Int.toNat_of_nonneg (hpos j).le]
    exact hsymm i j

/-- The generator `θ_i` of `'U⁺_v(B₂)`, for the symmetriser `d = (1, 2)`.
Catalogue: qt-def-quantum-serre-relations. -/
def thetaB2 (i : Fin 2) : PositiveHalf ℚ cartanB2 dB2 :=
  RingQuot.mkAlgHom (RatFunc ℚ) (PositiveHalf.Rel ℚ cartanB2 dB2) (FreeAlgebra.ι _ i)

/-- The quantum Serre relation of `B₂` at `(i, j) = (1, 0)` (`a₁₀ = -1`, `d₁ = 2`), in divided
powers: `θ₀ θ₁^{(2)} - θ₁ θ₀ θ₁ + θ₁^{(2)} θ₀ = 0`, where `θ^{(2)} = θ² / [2]_{v²}` and
`[2]_{v²} = v² + v⁻²`. Multiplied by `[2]_{v²}` it is
`θ₁² θ₀ - (v² + v⁻²) θ₁ θ₀ θ₁ + θ₀ θ₁² = 0`.
Catalogue: qt-def-quantum-serre-relations. -/
theorem serre_B2_one_zero :
    (balancedInt (ratParam ℚ ^ 2) 2)⁻¹ • (thetaB2 0 * thetaB2 1 ^ 2) -
      thetaB2 1 * thetaB2 0 * thetaB2 1 +
      (balancedInt (ratParam ℚ ^ 2) 2)⁻¹ • (thetaB2 1 ^ 2 * thetaB2 0) = 0 := by
  have h := RingQuot.mkAlgHom_rel (RatFunc ℚ)
    (PositiveHalf.Rel.serre (k := ℚ) (C := cartanB2) (d := dB2) 1 0 (by decide))
  have hr : (2 - cartanB2 1 0).toNat = 3 := rfl
  have hc : (1 - cartanB2 1 0).toNat = 2 := rfl
  have hd : dB2 1 = 2 := rfl
  rw [quantumSerre, hr, hc, hd, map_zero] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_add, map_smul, map_mul,
    balancedDividedPower, map_pow, balancedFactorial, Finset.prod_range_succ,
    Finset.prod_range_zero, zero_add] at h
  simp only [zpow_natCast] at h
  have h1 : balancedInt (ratParam ℚ ^ 2) (((0 : ℕ) : ℤ) + 1) = 1 := by simp [balancedInt]
  simp only [h1, Nat.cast_one, one_add_one_eq_two, one_mul, inv_one, one_smul, pow_zero, pow_one,
    Nat.sub_zero, Nat.sub_self, Finset.range_zero, Finset.prod_empty, mul_one, Nat.add_one_sub_one,
    smul_mul_assoc, mul_smul_comm, neg_one_sq] at h
  rw [thetaB2, thetaB2, sub_eq_add_neg, ← h]
  congr 2

/-- The coefficient `[2]_{v²} = v² + v⁻²` of the `B₂` Serre relation at `d₁ = dB2 1 = 2` is not
`[2]_v = v + v⁻¹`, the coefficient that `d₁ = 1` would give.
Catalogue: qt-def-quantum-serre-relations. -/
theorem balancedInt_B2_ne :
    balancedInt (ratParam ℚ ^ dB2 1) 2 ≠ balancedInt (ratParam ℚ) 2 := by
  show balancedInt (ratParam ℚ ^ 2) 2 ≠ _
  simp only [balancedInt, show Int.sign 2 = 1 from rfl, show Int.natAbs 2 = 2 from rfl,
    Finset.sum_range_succ, Finset.sum_range_zero]
  simp [ratParam_val]
  intro h
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h2 : (RatFunc.X : RatFunc ℚ) ^ 4 + 1 - (RatFunc.X ^ 3 + RatFunc.X) = 0 := by
    field_simp at h
    linear_combination h
  have h3 : algebraMap (Polynomial ℚ) (RatFunc ℚ)
      (Polynomial.X ^ 4 + 1 - (Polynomial.X ^ 3 + Polynomial.X)) = 0 := by
    simpa [RatFunc.algebraMap_X] using h2
  have h4 := (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ))).mp h3
  have := congrArg (Polynomial.eval 0) h4
  simp at this

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Chevalley generators of `sl₂(ℚ)`. -/
def eMat : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
/-- `f`. -/
def fMat : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]
/-- `h`. -/
def hMat : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, -1]

/-- The assignment `e ↦ e`, `f ↦ f`, `h_y ↦ y(1) h` on the generators. -/
def sl2Assign : Matrix.RootDatum.KacMoodyGen Unit (Module.Dual ℤ ℤ) → Matrix (Fin 2) (Fin 2) ℚ
  | .H y => ((y 1 : ℤ) : ℚ) • hMat
  | .E _ => eMat
  | .F _ => fMat

/-- The defining representation `e ↦ e`, `f ↦ f`, `h_y ↦ y(1) h` of `sl₂` kills every relation
of the Kac–Moody algebra of the `SL₂` root datum (so it factors through `g`). -/
theorem kacMoody_sl2_defining_rep :
    (LieSubmodule.lieSpan ℚ _ (sl2Datum.kacMoodyRelations ℚ) :
        LieIdeal ℚ (FreeLieAlgebra ℚ _)) ≤ (FreeLieAlgebra.lift ℚ sl2Assign).ker := by
  rw [LieSubmodule.lieSpan_le]
  have hy : ∀ y : Module.Dual ℤ ℤ, y 2 = 2 * y 1 := fun y => by
    simpa using y.map_smul (2 : ℤ) 1
  rintro r (⟨y, y', rfl⟩ | ⟨y, y', rfl⟩ | ⟨y, i, rfl⟩ | ⟨y, i, rfl⟩ | ⟨i, j, rfl⟩ |
    ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
  · simp [sl2Assign, add_smul]
  · simp [sl2Assign]
  · simp only [SetLike.mem_coe, LieHom.mem_ker]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [sl2Assign, sl2Datum, Ring.lie_def, hy, eMat, hMat]
    ring
  · simp only [SetLike.mem_coe, LieHom.mem_ker]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [sl2Assign, sl2Datum, Ring.lie_def, hy, fMat, hMat]
    ring
  · simp only [SetLike.mem_coe, LieHom.mem_ker]
    simp [sl2Assign, sl2Datum, Ring.lie_def]
    ext a b; fin_cases a <;> fin_cases b <;> simp [eMat, fMat, hMat]
  · exact absurd (Subsingleton.elim i j) hij
  · exact absurd (Subsingleton.elim i j) hij

/-- The Cartan part is `Y`-linear: `h_{y + y'} = h_y + h_{y'}` in `g`. -/
theorem kacMoody_H_add (y y' : Module.Dual ℤ ℤ) :
    Matrix.RootDatum.KacMoodyAlgebra.gen sl2Datum ℚ (.H (y + y')) =
      Matrix.RootDatum.KacMoodyAlgebra.gen sl2Datum ℚ (.H y) +
        Matrix.RootDatum.KacMoodyAlgebra.gen sl2Datum ℚ (.H y') := by
  have h := (LieSubmodule.Quotient.mk_eq_zero (N := (LieSubmodule.lieSpan ℚ _
    (sl2Datum.kacMoodyRelations ℚ) : LieIdeal ℚ (FreeLieAlgebra ℚ _)))).mpr
    (LieSubmodule.subset_lieSpan (Or.inl ⟨y, y', rfl⟩))
  rw [map_sub, map_sub, sub_sub, sub_eq_zero] at h
  exact h

/-- Degenerate Serre case: for `i ≠ j` with `a_ij = 0` (exponent `1 - a_ij = 1`),
`[e_i, e_j] = 0` in `g`. -/
theorem kacMoody_E_comm {I X Y : Type*} [DecidableEq I] [DecidableEq X] {C : Matrix I I ℤ}
    [AddCommGroup X] [AddCommGroup Y] (D : C.RootDatum X Y) (R : Type*) [CommRing R] (i j : I)
    (hij : i ≠ j) (hC : C i j = 0) :
    ⁅Matrix.RootDatum.KacMoodyAlgebra.gen D R (.E i),
      Matrix.RootDatum.KacMoodyAlgebra.gen D R (.E j)⁆ = 0 := by
  unfold Matrix.RootDatum.KacMoodyAlgebra.gen
  rw [← LieSubmodule.Quotient.mk_bracket, LieSubmodule.Quotient.mk_eq_zero']
  exact LieSubmodule.subset_lieSpan (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨i, j, hij, by simp [hC]⟩))))))

/-- The generator `e_i` of `'U⁺_v(sl₃)`. -/
abbrev eSl3 (i : Fin 2) : PositiveHalf ℚ cartanSl3 dSl3 :=
  RingQuot.mkAlgHom (RatFunc ℚ) _ (FreeAlgebra.ι (RatFunc ℚ) i)

/-- In type `A₂`, `e₁² e₂ - (v + v⁻¹) e₁ e₂ e₁ + e₂ e₁² = 0`. -/
theorem quantumSerre_sl3 :
    eSl3 0 ^ 2 * eSl3 1 - (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℚ) • (eSl3 0 * eSl3 1 * eSl3 0) +
      eSl3 1 * eSl3 0 ^ 2 = 0 := by
  have h := RingQuot.mkAlgHom_rel (RatFunc ℚ)
    (PositiveHalf.Rel.serre (k := ℚ) (C := cartanSl3) (d := dSl3) 0 1 (by decide))
  have h2 : balancedFactorial (ratParam ℚ ^ (1 : ℤ)) 2 = RatFunc.X + RatFunc.X⁻¹ := by
    simp [balancedFactorial, balancedInt, Finset.prod_range_succ, Finset.sum_range_succ,
      ratParam_val]
  simp only [quantumSerre, balancedDividedPower, map_sum, map_smul, map_mul, map_pow, map_zero,
    Nat.cast_one] at h
  simp only [show (2 - cartanSl3 0 1).toNat = 3 by decide,
    show (1 - cartanSl3 0 1).toNat = 2 by decide, Finset.sum_range_succ, Finset.sum_range_zero,
    h2] at h
  simp [balancedFactorial, balancedInt] at h
  have hne := X_add_X_inv_ne_zero
  have := congrArg ((RatFunc.X + RatFunc.X⁻¹ : RatFunc ℚ) • ·) h
  simp only [smul_add, smul_smul, mul_inv_cancel₀ hne, one_smul, smul_zero] at this
  rw [← this]
  simp only [pow_two, mul_assoc, mul_neg, mul_one, neg_smul]
  abel

/-- `e_i^{(2)} = e_i² / (v + v⁻¹)` lies in the integral form `U⁺_v(sl₃)`. -/
theorem dividedPower_mem_integralForm :
    balancedDividedPower (ratParam ℚ) (dSl3 0) (eSl3 0) 2 ∈
      PositiveHalf.integralForm ℚ cartanSl3 dSl3 :=
  Subring.subset_closure (Or.inr ⟨(0, 2), rfl⟩)

/-- Degenerate case: for `i ≠ j` with `C i j = 0` (exponent `1 - C i j = 1`), `e_i e_j = e_j e_i`
in `'U⁺_v(g)`. -/
theorem positiveHalf_commute {I : Type*} (k : Type*) [Field k] (C : Matrix I I ℤ)
    (d : C.Symmetriser) (i j : I) (hij : i ≠ j) (hC : C i j = 0) :
    RingQuot.mkAlgHom (RatFunc k) (PositiveHalf.Rel k C d) (FreeAlgebra.ι (RatFunc k) i) *
        RingQuot.mkAlgHom (RatFunc k) (PositiveHalf.Rel k C d) (FreeAlgebra.ι (RatFunc k) j) =
      RingQuot.mkAlgHom (RatFunc k) (PositiveHalf.Rel k C d) (FreeAlgebra.ι (RatFunc k) j) *
        RingQuot.mkAlgHom (RatFunc k) (PositiveHalf.Rel k C d) (FreeAlgebra.ι (RatFunc k) i) := by
  have h := RingQuot.mkAlgHom_rel (RatFunc k)
    (PositiveHalf.Rel.serre (k := k) (C := C) (d := d) i j hij)
  have hs : quantumSerre k (d i) 0 (FreeAlgebra.ι (RatFunc k)) i j =
      FreeAlgebra.ι (RatFunc k) j * FreeAlgebra.ι (RatFunc k) i -
        FreeAlgebra.ι (RatFunc k) i * FreeAlgebra.ι (RatFunc k) j := by
    simp [quantumSerre, Finset.sum_range_succ, balancedDividedPower, balancedFactorial,
      balancedInt, sub_eq_add_neg]
  rw [hC, hs, map_zero, map_sub, map_mul, map_mul, sub_eq_zero] at h
  exact h.symm

open Matrix.RootDatum

/-- `E^{(2)} = E² / [2]` lies in Lusztig's form of `U_q(sl₂)` (not in the De Concini–Kac form). -/
theorem E_two_mem_lusztigIntegralForm :
    balancedDividedPower (ratParam ℚ) (cartanSl2 () () / 2)
        (DrinfeldJimbo.E () : UqRoot ℚ cartanSl2) 2 ∈
      DrinfeldJimbo.lusztigIntegralForm ℚ cartanSl2 cartanSl2 1 :=
  Subring.subset_closure (Or.inr ⟨(true, (), 2), rfl⟩)

/-- For `sl₂`, `(K_α - K_{-α}) / (v - v⁻¹) = E F - F E` lies in Lusztig's form (through the
`E_F` relation: it is not a generator). -/
theorem K_sub_K_mem_lusztigIntegralForm :
    (RatFunc.X - RatFunc.X⁻¹ : RatFunc ℚ)⁻¹ •
        (DrinfeldJimbo.K (fun _ => 1) - DrinfeldJimbo.K (fun _ => -1) : UqRoot ℚ cartanSl2) ∈
      DrinfeldJimbo.lusztigIntegralForm ℚ cartanSl2 cartanSl2 1 := by
  have hgen : ∀ b : Bool, balancedDividedPower (ratParam ℚ) (cartanSl2 () () / 2)
      (if b then DrinfeldJimbo.E () else DrinfeldJimbo.F ()) 1 ∈
        DrinfeldJimbo.lusztigIntegralForm ℚ cartanSl2 cartanSl2 1 := fun b =>
    Subring.subset_closure (Or.inr ⟨(b, (), 1), rfl⟩)
  have hdp : ∀ x : UqRoot ℚ cartanSl2, balancedDividedPower (ratParam ℚ) 1 x 1 = x := fun x => by
    simp [balancedDividedPower, balancedFactorial, balancedInt]
  have hE := hgen true
  have hF := hgen false
  simp only [if_true, Bool.false_eq_true, if_false, show cartanSl2 () () / 2 = 1 from rfl, hdp]
    at hE hF
  have h := RingQuot.mkAlgHom_rel (RatFunc ℚ)
    (DrinfeldJimbo.Rel.E_F (k := ℚ) (A := cartanSl2) (P := cartanSl2) (C := 1) () ())
  have hC : ∀ s : ℤ, (s • (1 : Matrix Unit Unit ℤ) ()) = fun _ => s := fun s => by
    funext u; simp
  simp only [map_sub, map_mul, if_true, map_smul] at h
  have hmem := sub_mem (mul_mem hE hF) (mul_mem hF hE)
  convert hmem using 1
  rw [h]
  simp [ratParam_val, zpow_neg, ← hC 1, ← hC (-1)]

/-- The trivial representation of `U_q(sl₂)`: `E, F ↦ 0`, `K_μ ↦ 1`. -/
def trivialAssign : DrinfeldJimbo.Generator Unit Unit → RatFunc ℚ
  | .K _ => 1
  | _ => 0

/-- The algebra map `U_q(sl₂) → k(v)` of `trivialAssign`. -/
def trivialRep : UqRoot ℚ cartanSl2 →ₐ[RatFunc ℚ] RatFunc ℚ :=
  RingQuot.liftAlgHom (RatFunc ℚ) ⟨FreeAlgebra.lift (RatFunc ℚ) trivialAssign, by
    intro x y h
    cases h with
    | K_zero => simp [trivialAssign]
    | K_add μ ν => simp [trivialAssign]
    | K_E μ i => simp [trivialAssign]
    | K_F μ i => simp [trivialAssign]
    | E_F i j => simp [trivialAssign]
    | serre_E i j h => exact absurd (Subsingleton.elim i j) h
    | serre_F i j h => exact absurd (Subsingleton.elim i j) h⟩

/-- `k(v)` with the trivial action `trivialRep`. -/
abbrev TrivialModule : Type := RatFunc ℚ

instance : Module (UqRoot ℚ cartanSl2) TrivialModule :=
  Module.compHom (RatFunc ℚ) trivialRep.toRingHom

lemma trivialModule_smul (u : UqRoot ℚ cartanSl2) (m : TrivialModule) :
    u • m = trivialRep u * m := rfl

section K₀

universe u

variable {R : Type u} [Ring R] (𝒜 : ℤ → AddSubgroup R) [GradedRing 𝒜]

/-- The zero graded right module. -/
abbrev zeroModule : GradedRing.RightModule 𝒜 where
  carrier := PUnit.{u + 1}
  grading := fun _ => ⊥
  isInternal := ⟨fun a b _ => Subsingleton.elim a b, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  smul_mem := fun _ _ => AddSubgroup.mem_bot.mpr (Subsingleton.elim _ _)

/-- The zero module as a f.g. projective graded module. -/
abbrev zeroFGP : {M : GradedRing.RightModule 𝒜 // Module.Finite Rᵐᵒᵖ M.carrier ∧
    Module.Projective Rᵐᵒᵖ M.carrier} :=
  ⟨zeroModule 𝒜, inferInstanceAs (Module.Finite Rᵐᵒᵖ PUnit),
    inferInstanceAs (Module.Projective Rᵐᵒᵖ PUnit)⟩

/-- Degenerate case: the class of the zero module in `K₀(R)` is `0`. -/
theorem K₀_zero : (Submodule.Quotient.mk (.single (zeroFGP 𝒜) 1) : GradedRing.K₀ 𝒜) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero]
  have h : Finsupp.single (zeroFGP 𝒜) (1 : ℤ[T;T⁻¹]) - .single (zeroFGP 𝒜) 1 -
      .single (zeroFGP 𝒜) 1 ∈ GradedRing.k₀Relations 𝒜 :=
    Submodule.subset_span (Or.inl ⟨zeroFGP 𝒜, zeroFGP 𝒜, zeroFGP 𝒜, LinearEquiv.ofSubsingleton _ _,
      fun n => by simp [zeroFGP, zeroModule], rfl⟩)
  simpa using neg_mem h

/-- The grading shift: if `N ≅ M(i)` (`N_n ≅ M_{i+n}`), then `[N] = q^i [M]` in `K₀(R)`. -/
theorem K₀_shift (M N : {M : GradedRing.RightModule 𝒜 // Module.Finite Rᵐᵒᵖ M.carrier ∧
    Module.Projective Rᵐᵒᵖ M.carrier}) (i : ℤ) (e : M.1.carrier ≃ₗ[Rᵐᵒᵖ] N.1.carrier)
    (he : ∀ n, (M.1.grading (i + n)).map e.toAddMonoidHom = N.1.grading n) :
    (Submodule.Quotient.mk (.single N 1) : GradedRing.K₀ 𝒜) =
      (T i : ℤ[T;T⁻¹]) • Submodule.Quotient.mk (.single M 1) := by
  rw [← Submodule.Quotient.mk_smul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inr ⟨M, N, i, e, he, rfl⟩)

/-- Shifts compose: if `N ≅ M(i)` and `P ≅ N(j)` (so `P ≅ M(i)(j) = M(i + j)`), then
`[P] = q^{i+j} [M]` in `K₀(R)`. -/
theorem K₀_shift_shift (M N P : {M : GradedRing.RightModule 𝒜 // Module.Finite Rᵐᵒᵖ M.carrier ∧
    Module.Projective Rᵐᵒᵖ M.carrier}) (i j : ℤ) (e : M.1.carrier ≃ₗ[Rᵐᵒᵖ] N.1.carrier)
    (he : ∀ n, (M.1.grading (i + n)).map e.toAddMonoidHom = N.1.grading n)
    (e' : N.1.carrier ≃ₗ[Rᵐᵒᵖ] P.1.carrier)
    (he' : ∀ n, (N.1.grading (j + n)).map e'.toAddMonoidHom = P.1.grading n) :
    (Submodule.Quotient.mk (.single P 1) : GradedRing.K₀ 𝒜) =
      (T (i + j) : ℤ[T;T⁻¹]) • Submodule.Quotient.mk (.single M 1) := by
  rw [K₀_shift 𝒜 N P j e' he', K₀_shift 𝒜 M N i e he, smul_smul, ← T_add, add_comm j i]

end K₀

/-- The degree grading `R_n = ℚ·T^n` of `ℚ[T^{±1}] = AddMonoidAlgebra ℚ ℤ`, as additive
subgroups. -/
noncomputable abbrev laurentGrading_prepWitness (n : ℤ) : AddSubgroup (AddMonoidAlgebra ℚ ℤ) :=
  (AddMonoidAlgebra.grade ℚ n : Submodule ℚ (AddMonoidAlgebra ℚ ℤ)).toAddSubgroup

theorem laurentGrading_isInternal_prepWitness :
    DirectSum.IsInternal laurentGrading_prepWitness :=
  DirectSum.Decomposition.isInternal (AddMonoidAlgebra.grade ℚ : ℤ → Submodule ℚ _)

instance laurentGradedMonoid_prepWitness : SetLike.GradedMonoid laurentGrading_prepWitness where
  one_mem := SetLike.GradedOne.one_mem (A := (AddMonoidAlgebra.grade ℚ : ℤ → Submodule ℚ _))
  mul_mem := fun _ _ _ _ ha hb =>
    SetLike.GradedMul.mul_mem (A := (AddMonoidAlgebra.grade ℚ : ℤ → Submodule ℚ _)) ha hb

/-- `ℚ[T^{±1}]` as a `ℤ`-graded ring. -/
noncomputable instance laurentGradedRing_prepWitness : GradedRing laurentGrading_prepWitness :=
  { laurentGradedMonoid_prepWitness,
    laurentGrading_isInternal_prepWitness.chooseDecomposition with }

section RightModuleWitness

universe u

/-- The regular graded right module `R_R` over a graded ring `R`: `M_n = R_n`, and
`M_j · R_i ⊆ M_{j+i}` is `R_j R_i ⊆ R_{j+i}`.
Catalogue: qt-def-grothendieck-group-of-a-graded-ring. -/
def regularModule_prepWitness {R : Type u} [Ring R] (𝒜 : ℤ → AddSubgroup R) [GradedRing 𝒜] :
    GradedRing.RightModule 𝒜 where
  carrier := R
  grading := 𝒜
  isInternal := DirectSum.Decomposition.isInternal 𝒜
  smul_mem := fun ha hm => by
    rw [op_smul_eq_mul]
    exact SetLike.GradedMul.mul_mem hm ha

/-- The regular graded right module of the Laurent polynomial ring `ℚ[T^{±1}]` graded by
degree (`M_n = ℚ·T^n`, every piece non-zero); its class is the generator `[R]` of `K₀`.
See more: Webster, *Knot invariants and higher representation theory*, p. 6, Notation (prose).
Catalogue: qt-def-grothendieck-group-of-a-graded-ring. -/
noncomputable def laurentRegularModule_prepWitness :
    GradedRing.RightModule laurentGrading_prepWitness :=
  regularModule_prepWitness laurentGrading_prepWitness

/-- Non-degeneracy of the witness: its degree-`1` piece contains `T ≠ 0`.
Catalogue: qt-def-grothendieck-group-of-a-graded-ring. -/
theorem laurentRegularModule_grading_one_nontrivial_prepWitness :
    ∃ m : laurentRegularModule_prepWitness.carrier,
      m ≠ 0 ∧ m ∈ laurentRegularModule_prepWitness.grading 1 :=
  ⟨AddMonoidAlgebra.single 1 1, AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero,
    AddMonoidAlgebra.single_mem_grade 1 (1 : ℚ)⟩

end RightModuleWitness

/-- Shifting the degrees of an internal direct sum decomposition gives one again. -/
theorem isInternal_shift {A : Type*} [AddCommGroup A] {ℳ : ℤ → AddSubgroup A}
    (h : DirectSum.IsInternal ℳ) (i : ℤ) : DirectSum.IsInternal fun n => ℳ (i + n) := by
  let ψ : (DirectSum ℤ fun n => ℳ (i + n)) →+ DirectSum ℤ fun n => ℳ n :=
    DirectSum.toAddMonoid fun k => DirectSum.of (fun n => ℳ n) (i + k)
  have hψ : ∀ x, DirectSum.coeAddMonoidHom ℳ (ψ x) =
      DirectSum.coeAddMonoidHom (fun n => ℳ (i + n)) x := fun x => by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of k a => simp [ψ]
    | add x y hx hy => simp [map_add, hx, hy]
  have hψk : ∀ x k, (ψ x) (i + k) = x k := fun x k => by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of l a =>
      simp only [ψ, DirectSum.toAddMonoid_of]
      rcases eq_or_ne l k with rfl | hlk
      · simp
      · rw [DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_of_ne _ _ _ (by omega)]
    | add x y hx hy => simp [map_add, hx, hy]
  refine ⟨fun x y hxy => ?_, fun m => ?_⟩
  · have := h.injective ((hψ x).trans (hxy.trans (hψ y).symm))
    exact DFinsupp.ext fun k => by rw [← hψk x k, ← hψk y k, this]
  · obtain ⟨z, rfl⟩ := h.surjective m
    induction z using DirectSum.induction_on with
    | zero => exact ⟨0, by simp⟩
    | of n a =>
      obtain ⟨k, rfl⟩ : ∃ k, n = i + k := ⟨n - i, by omega⟩
      exact ⟨DirectSum.of (fun n => ℳ (i + n)) k a, by simp⟩
    | add x y hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hy
      exact ⟨u + v, by rw [map_add, map_add, hu, hv]⟩

/-- The shift `M(i)`, `M(i)_n = M_{i+n}`, of a graded right module. -/
def shiftModule {R : Type*} [Ring R] {𝒜 : ℤ → AddSubgroup R} [GradedRing 𝒜]
    (M : GradedRing.RightModule 𝒜) (i : ℤ) : GradedRing.RightModule 𝒜 where
  carrier := M.carrier
  grading := fun n => M.grading (i + n)
  isInternal := isInternal_shift M.isInternal i
  smul_mem := fun {a b _ _} ha hm => by simpa only [add_assoc] using M.smul_mem ha hm

/-- The regular module `R = ℚ[T^{±1}]` is finitely generated and projective, and so is its
shift `R(1)`, whose degree `0` piece contains `T`; their classes satisfy `[R(1)] = q [R]` in
`K₀(R)`. -/
theorem laurentRegularModule_shift :
    (Module.Finite (AddMonoidAlgebra ℚ ℤ)ᵐᵒᵖ laurentRegularModule_prepWitness.carrier ∧
      Module.Projective (AddMonoidAlgebra ℚ ℤ)ᵐᵒᵖ laurentRegularModule_prepWitness.carrier) ∧
    (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ) : AddMonoidAlgebra ℚ ℤ) ∈
      (shiftModule laurentRegularModule_prepWitness 1).grading 0 ∧
    ∀ h : Module.Finite (AddMonoidAlgebra ℚ ℤ)ᵐᵒᵖ laurentRegularModule_prepWitness.carrier ∧
        Module.Projective (AddMonoidAlgebra ℚ ℤ)ᵐᵒᵖ laurentRegularModule_prepWitness.carrier,
      (Submodule.Quotient.mk (.single ⟨shiftModule laurentRegularModule_prepWitness 1, h⟩ 1) :
          GradedRing.K₀ laurentGrading_prepWitness) =
        (T 1 : ℤ[T;T⁻¹]) • Submodule.Quotient.mk
          (.single ⟨laurentRegularModule_prepWitness, h⟩ 1) := by
  refine ⟨?_, AddMonoidAlgebra.single_mem_grade 1 (1 : ℚ), fun h => ?_⟩
  · let e : (AddMonoidAlgebra ℚ ℤ)ᵐᵒᵖ ≃ₗ[(AddMonoidAlgebra ℚ ℤ)ᵐᵒᵖ] AddMonoidAlgebra ℚ ℤ :=
      { MulOpposite.opAddEquiv.symm with map_smul' := fun _ _ => rfl }
    exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩
  · exact K₀_shift laurentGrading_prepWitness ⟨laurentRegularModule_prepWitness, h⟩
      ⟨shiftModule laurentRegularModule_prepWitness 1, h⟩ 1 (LinearEquiv.refl _ _)
      fun n => AddSubgroup.map_id _

/-- The degree law `M_j · R_i ⊆ M_{j+i}`: over `ℚ[T^{±1}]` no non-zero module lies in degree
`0` alone, since `T` carries `M_0` into `M_1` and is invertible. So the regular module with
everything put in degree `0` is no graded module. -/
theorem rightModule_subsingleton_of_grading_zero_eq_top :
    ∀ M : GradedRing.RightModule laurentGrading_prepWitness,
      M.grading 0 = ⊤ → M.grading 1 = ⊥ → Subsingleton M.carrier := by
  intro M h0 h1
  refine subsingleton_of_forall_eq 0 fun m => ?_
  have hm : MulOpposite.op (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ) : AddMonoidAlgebra ℚ ℤ) • m
      ∈ M.grading (0 + 1) :=
    M.smul_mem (AddMonoidAlgebra.single_mem_grade 1 (1 : ℚ)) (h0 ▸ AddSubgroup.mem_top m)
  rw [zero_add, h1, AddSubgroup.mem_bot] at hm
  have h := congrArg
    (fun x => MulOpposite.op (AddMonoidAlgebra.single (-1 : ℤ) (1 : ℚ) : AddMonoidAlgebra ℚ ℤ) • x)
    hm
  simp only [smul_zero, smul_smul] at h
  rwa [← MulOpposite.op_mul, AddMonoidAlgebra.single_mul_single, mul_one,
    add_neg_cancel, ← AddMonoidAlgebra.one_def, MulOpposite.op_one, one_smul] at h

/-- A graded module is the sum of its pieces: a graded right module over `ℚ[T^{±1}]` whose
pieces are all zero is the zero module. So a module with the zero "grading" is no graded
module unless it is zero.
Catalogue: qt-def-grothendieck-group-of-a-graded-ring. -/
theorem rightModule_subsingleton_of_grading_eq_bot :
    ∀ M : GradedRing.RightModule laurentGrading_prepWitness,
      (∀ n, M.grading n = ⊥) → Subsingleton M.carrier := by
  intro M h
  refine subsingleton_of_forall_eq 0 fun m => ?_
  obtain ⟨x, rfl⟩ := M.isInternal.surjective m
  have hx : x = 0 := by
    refine DFinsupp.ext fun n => Subtype.ext ?_
    exact AddSubgroup.mem_bot.mp (h n ▸ (x n).2)
  simp [hx]

/-- For `c = 1` the only natural numbers with `a + b = 1 - c` are `a = b = 0`, and the Serre
element is `x_j`. No off-diagonal entry of a Cartan matrix is `1`.
Catalogue: qt-def-quantum-serre-relations. -/
theorem quantumSerre_one (k : Type*) [Field k] {I B : Type*} [Ring B] [Algebra (RatFunc k) B]
    (e : ℕ) (x : I → B) (i j : I) : quantumSerre k e 1 x i j = x j := by
  simp [quantumSerre, balancedDividedPower, balancedFactorial]

/-- For `c ≥ 2` there are no natural numbers with `a + b = 1 - c`, and the Serre element is `0`.
No off-diagonal entry of a Cartan matrix is `2` or more.
Catalogue: qt-def-quantum-serre-relations. -/
theorem quantumSerre_of_two_le (k : Type*) [Field k] {I B : Type*} [Ring B]
    [Algebra (RatFunc k) B] (e : ℕ) {c : ℤ} (hc : 2 ≤ c) (x : I → B) (i j : I) :
    quantumSerre k e c x i j = 0 := by
  have h0 : (2 - c).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
  simp [quantumSerre, h0]

/-- The `d_i` are not normalised: `d = 2` symmetrises the `sl₂` Cartan matrix `(2)` as well as
`d = 1` does, so `v_i = v^{d_i}` depends on the chosen symmetriser, not on `C` alone.
Catalogue: qt-def-symmetrizable-cartan-matrix. -/
theorem symmetriser_sl2_two : ∃ d : cartanSl2.Symmetriser, d () = 2 :=
  ⟨{ toFun := fun _ => 2, pos := fun _ => two_pos, symm := fun _ _ => rfl }, rfl⟩

/-- `d = (1, 2)` symmetrises the `B₂` Cartan matrix, and every symmetriser of it is a multiple of
this one: `d₁ = 2 d₀`. -/
theorem symmetriser_B2 :
    (∃ d : cartanB2.Symmetriser, d 0 = 1 ∧ d 1 = 2) ∧
      ∀ d : cartanB2.Symmetriser, d 1 = 2 * d 0 := by
  refine ⟨⟨dB2, rfl, rfl⟩, fun d => ?_⟩
  have h := d.symm 0 1
  simp only [cartanB2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
  change (d 0 : ℤ) * (-2) = (d 1 : ℤ) * (-1) at h
  omega

/-- The generalized Cartan matrix of the triangle whose edges are weighted `-1` in one direction
of rotation and `-2` in the other. -/
abbrev cartanTriangle : Matrix (Fin 3) (Fin 3) ℤ := !![2, -1, -2; -2, 2, -1; -1, -2, 2]

/-- Non-example: `cartanTriangle` is a generalized Cartan matrix without any symmetriser: one
would satisfy `d₀ = 2 d₁ = 4 d₂ = 8 d₀` with `d₀ > 0`. -/
theorem isEmpty_symmetriser_cartanTriangle :
    cartanTriangle.IsGeneralizedCartan ∧ IsEmpty cartanTriangle.Symmetriser := by
  refine ⟨⟨fun i => ?_, fun i j hij => ?_, fun i j => ?_⟩, ⟨fun d => ?_⟩⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> first | decide | exact absurd rfl hij
  · fin_cases i <;> fin_cases j <;> decide
  have h01 : (d 0 : ℤ) * (-1) = (d 1 : ℤ) * (-2) := d.symm 0 1
  have h12 : (d 1 : ℤ) * (-1) = (d 2 : ℤ) * (-2) := d.symm 1 2
  have h20 : (d 2 : ℤ) * (-1) = (d 0 : ℤ) * (-2) := d.symm 2 0
  have hp := d.pos 0
  omega

end QuantumGroup.Sanity

namespace Matrix.Symmetriser

/-- Every symmetriser is `n` times a primitive one: `d_i = n d'_i` with no common divisor of the
`d'_i` but `1`. Uniqueness of `d'` is not claimed (for diag(2,2), both (1,2) and (1,3) are
primitive). No normalisation is a field of `Matrix.Symmetriser`; cf. ⸤lcm({d_i}) = 1⸥, Rouquier
p. 28.
Catalogue: qt-def-symmetrizable-cartan-matrix. -/
theorem exists_primitive {I : Type*} [Nonempty I] {C : Matrix I I ℤ} (d : C.Symmetriser) :
    ∃ (n : ℕ) (d' : C.Symmetriser), (∀ i, d i = n * d' i) ∧
      ∀ m : ℕ, (∀ i, m ∣ d' i) → m = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  set S : Set ℕ := {n | ∀ i, n ∣ d i} with hS
  have hbdd : BddAbove S := ⟨d i₀, fun n hn => Nat.le_of_dvd (d.pos i₀) (hn i₀)⟩
  have h1 : 1 ∈ S := fun i => one_dvd _
  set n := sSup S with hn_def
  have hn : n ∈ S := Nat.sSup_mem ⟨1, h1⟩ hbdd
  have hnpos : 0 < n := lt_of_lt_of_le one_pos (le_csSup hbdd h1)
  have hdiv : ∀ i, d i = n * (d i / n) := fun i => (Nat.mul_div_cancel' (hn i)).symm
  have hqpos : ∀ i, 0 < d i / n := fun i => Nat.div_pos (Nat.le_of_dvd (d.pos i) (hn i)) hnpos
  refine ⟨n, { toFun := fun i => d i / n, pos := hqpos, symm := ?_ }, fun i => hdiv i, ?_⟩
  · intro i j
    have h := d.symm i j
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hnpos.ne'
    have ei : ((d i : ℕ) : ℤ) = n * ((d i / n : ℕ) : ℤ) := by exact_mod_cast hdiv i
    have ej : ((d j : ℕ) : ℤ) = n * ((d j / n : ℕ) : ℤ) := by exact_mod_cast hdiv j
    apply mul_left_cancel₀ hn'
    show (n : ℤ) * (((d i / n : ℕ) : ℤ) * C i j) = (n : ℤ) * (((d j / n : ℕ) : ℤ) * C j i)
    rw [← mul_assoc, ← mul_assoc, ← ei, ← ej]
    exact h
  · intro m hm
    have hmn : m * n ∈ S := fun i => by
      rw [hdiv i, mul_comm m n]
      exact Nat.mul_dvd_mul_left n (hm i)
    have hle : m * n ≤ n := le_csSup hbdd hmn
    have hm0 : m ≠ 0 := by
      rintro rfl
      have h0 := hm i₀
      rw [zero_dvd_iff] at h0
      exact (hqpos i₀).ne' h0
    have hm1 : m ≤ 1 := by
      by_contra hc
      have h2 : 2 * n ≤ m * n := Nat.mul_le_mul_right n (by omega)
      omega
    omega

end Matrix.Symmetriser

/-! ### The positive half `'U⁺_v(g)` and its integral form `U⁺_v(g)`

Tests of `QuantumGroup.PositiveHalf.Rel` and `QuantumGroup.PositiveHalf.integralForm`: modules of
the presented algebra, members and non-members of the integral form. -/

namespace QuantumGroup.Sanity

/-- The ring `ℤ[v, v⁻¹]` of Laurent polynomials with integer coefficients, inside `ℚ(v)`. -/
def laurentRing : Subring (RatFunc ℚ) := Subring.closure {RatFunc.X, RatFunc.X⁻¹}

/-- An element of `ℤ[v, v⁻¹]` times a power of `v` is a polynomial with integer coefficients. -/
theorem exists_pow_mul_eq_of_mem_laurentRing {f : RatFunc ℚ} (hf : f ∈ laurentRing) :
    ∃ (n : ℕ) (p : Polynomial ℤ), RatFunc.X ^ n * f =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) := by
  induction hf using Subring.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨0, Polynomial.X, by simp [RatFunc.algebraMap_X]⟩
    · exact ⟨1, 1, by simp [RatFunc.X_ne_zero]⟩
  | zero => exact ⟨0, 0, by simp⟩
  | one => exact ⟨0, 1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, p, hp⟩ := hx
    obtain ⟨m, q, hq⟩ := hy
    refine ⟨n + m, Polynomial.X ^ m * p + Polynomial.X ^ n * q, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      map_add, map_mul, map_pow, RatFunc.algebraMap_X, ← hp, ← hq]
    ring
  | neg x _ hx =>
    obtain ⟨n, p, hp⟩ := hx
    exact ⟨n, -p, by simp [← hp]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n, p, hp⟩ := hx
    obtain ⟨m, q, hq⟩ := hy
    refine ⟨n + m, p * q, ?_⟩
    simp only [Polynomial.map_mul, map_mul, ← hp, ← hq]
    ring

/-- `1/2` is not a Laurent polynomial with integer coefficients. -/
theorem inv_two_not_mem_laurentRing : (2 : RatFunc ℚ)⁻¹ ∉ laurentRing := by
  intro h
  obtain ⟨n, p, hp⟩ := exists_pow_mul_eq_of_mem_laurentRing h
  have h1 : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ n) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (2 * p.map (Int.castRingHom ℚ)) := by
    rw [map_mul, ← hp, map_pow, RatFunc.algebraMap_X, map_ofNat]
    field_simp
  have h2 : (Polynomial.X ^ n : Polynomial ℚ).coeff n =
      (2 * p.map (Int.castRingHom ℚ)).coeff n := by
    rw [RatFunc.algebraMap_injective ℚ h1]
  have h3 : (2 : Polynomial ℚ) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
  rw [Polynomial.coeff_X_pow, if_pos rfl, h3, Polynomial.coeff_C_mul, Polynomial.coeff_map] at h2
  have h4 : (1 : ℚ) = ((2 * p.coeff n : ℤ) : ℚ) := by simpa using h2
  have h5 : (1 : ℤ) = 2 * p.coeff n := by exact_mod_cast h4
  omega

/-- A rational function `f` with `f g = h`, where the polynomial `g` vanishes at a nonzero
complex number at which `h` does not, is not a Laurent polynomial with integer coefficients. -/
theorem not_mem_laurentRing_of_aeval {f : RatFunc ℚ} {g h : Polynomial ℚ}
    (hf : f * algebraMap (Polynomial ℚ) (RatFunc ℚ) g = algebraMap (Polynomial ℚ) (RatFunc ℚ) h)
    {z : ℂ} (hz : z ≠ 0) (hg : Polynomial.aeval z g = 0) (hh : Polynomial.aeval z h ≠ 0) :
    f ∉ laurentRing := by
  intro hmem
  obtain ⟨n, p, hp⟩ := exists_pow_mul_eq_of_mem_laurentRing hmem
  have h1 : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ n * h) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (p.map (Int.castRingHom ℚ) * g) := by
    rw [map_mul, map_mul, ← hp, ← hf]
    simp only [map_pow, RatFunc.algebraMap_X]
    ring
  have h2 := congrArg (Polynomial.aeval z) (RatFunc.algebraMap_injective ℚ h1)
  rw [map_mul, map_mul, hg, mul_zero, map_pow, Polynomial.aeval_X] at h2
  exact mul_ne_zero (pow_ne_zero n hz) hh h2

/-- A polynomial with nonzero constant term is nonzero as a rational function. -/
lemma algebraMap_ne_zero_of_eval {p : Polynomial ℚ} (hp : p.eval 0 ≠ 0) :
    algebraMap (Polynomial ℚ) (RatFunc ℚ) p ≠ 0 := by
  intro h
  have h4 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mp h
  exact hp (by simp [h4])

lemma X_pow_add_one_ne_zero {n : ℕ} (hn : n ≠ 0) : (RatFunc.X ^ n + 1 : RatFunc ℚ) ≠ 0 := by
  have h := algebraMap_ne_zero_of_eval (p := Polynomial.X ^ n + 1) (by simp [hn])
  rwa [map_add, map_pow, map_one, RatFunc.algebraMap_X] at h

lemma X_ne_one : (RatFunc.X : RatFunc ℚ) ≠ 1 := by
  have h := algebraMap_ne_zero_of_eval (p := Polynomial.X - 1) (by simp)
  rw [map_sub, map_one, RatFunc.algebraMap_X] at h
  exact fun h1 => h (sub_eq_zero.2 h1)

/-- `[2]⁻¹ = (v + v⁻¹)⁻¹` is not a Laurent polynomial. -/
theorem inv_balancedInt_two_not_mem_laurentRing :
    (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℚ)⁻¹ ∉ laurentRing := by
  refine not_mem_laurentRing_of_aeval (g := Polynomial.X ^ 2 + 1) (h := Polynomial.X)
    (z := Complex.I) ?_ Complex.I_ne_zero (by simp) (by simp)
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h0 : (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℚ) ≠ 0 := X_add_X_inv_ne_zero
  have h1 : (RatFunc.X ^ 2 + 1 : RatFunc ℚ) ≠ 0 := X_pow_add_one_ne_zero (by norm_num)
  simp only [map_add, map_pow, map_one, RatFunc.algebraMap_X]
  field_simp

/-- `[2]_{v²} / [2]_v = (v² + v⁻²) / (v + v⁻¹)` is not a Laurent polynomial. -/
theorem balancedInt_sq_div_not_mem_laurentRing :
    (RatFunc.X ^ 2 + RatFunc.X⁻¹ ^ 2 : RatFunc ℚ) * (RatFunc.X + RatFunc.X⁻¹)⁻¹ ∉ laurentRing := by
  refine not_mem_laurentRing_of_aeval (g := Polynomial.X * (Polynomial.X ^ 2 + 1))
    (h := Polynomial.X ^ 4 + 1) (z := Complex.I) ?_ Complex.I_ne_zero (by simp) ?_
  · have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    have h0 : (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℚ) ≠ 0 := X_add_X_inv_ne_zero
    have h1 : (RatFunc.X ^ 2 + 1 : RatFunc ℚ) ≠ 0 := X_pow_add_one_ne_zero (by norm_num)
    simp only [map_add, map_mul, map_pow, map_one, RatFunc.algebraMap_X]
    field_simp
  · simp only [map_add, map_pow, Polynomial.aeval_X, map_one]
    norm_num [Complex.I_pow_four]

lemma balancedFactorial_two (v : (RatFunc ℚ)ˣ) : balancedFactorial v 2 = balancedInt v 2 := by
  simp [balancedFactorial, Finset.prod_range_succ, balancedInt, show Int.sign 2 = 1 from rfl]

lemma balancedInt_two (e : ℕ) :
    balancedInt (ratParam ℚ ^ (e : ℤ)) 2 = RatFunc.X ^ e + RatFunc.X⁻¹ ^ e := by
  simp [balancedInt, Finset.sum_range_succ, ratParam_val, show Int.sign 2 = 1 from rfl]

/-- The quantum Serre element is carried along algebra homomorphisms. -/
theorem map_quantumSerre {I : Type*} {k : Type*} [Field k] {B B' : Type*} [Ring B]
    [Algebra (RatFunc k) B] [Ring B'] [Algebra (RatFunc k) B'] (f : B →ₐ[RatFunc k] B') (e : ℕ)
    (c : ℤ) (x : I → B) (i j : I) :
    f (quantumSerre k e c x i j) = quantumSerre k e c (fun l => f (x l)) i j := by
  simp [quantumSerre, balancedDividedPower]

/-- The quantum Serre element for `a_ij = -1` in an algebra over `ℚ(v)`:
`[2]⁻¹ x_j x_i² - x_i x_j x_i + [2]⁻¹ x_i² x_j`, with `[2] = v^e + v^{-e}`. -/
theorem quantumSerre_of_toNat_eq_two {I B : Type*} [Ring B] [Algebra (RatFunc ℚ) B] (e : ℕ)
    {c : ℤ} (hc : (1 - c).toNat = 2) (x : I → B) (i j : I) :
    quantumSerre ℚ e c x i j =
      (RatFunc.X ^ e + RatFunc.X⁻¹ ^ e : RatFunc ℚ)⁻¹ • (x j * x i ^ 2) - x i * x j * x i +
        (RatFunc.X ^ e + RatFunc.X⁻¹ ^ e : RatFunc ℚ)⁻¹ • (x i ^ 2 * x j) := by
  have hr : (2 - c).toNat = 3 := by omega
  have h0 : balancedFactorial (ratParam ℚ ^ (e : ℤ)) 0 = 1 := by simp [balancedFactorial]
  have h1 : balancedFactorial (ratParam ℚ ^ (e : ℤ)) 1 = 1 := by
    simp [balancedFactorial, balancedInt]
  simp only [quantumSerre, hr, hc, Finset.sum_range_succ, Finset.sum_range_zero, balancedDividedPower,
    h0, h1, balancedFactorial_two, balancedInt_two, zero_add, pow_zero, pow_one, inv_one, one_smul,
    Nat.sub_zero, Nat.sub_self, Nat.add_one_sub_one, one_mul, mul_one, neg_one_sq, neg_smul,
    smul_mul_assoc, mul_smul_comm]
  abel

/-- The quantum Serre element vanishes when `x_i² = 0` and `1 - a_ij ≥ 3`: every summand
contains `x_i²`. -/
theorem quantumSerre_eq_zero_of_sq_eq_zero {I B : Type*} [Ring B] [Algebra (RatFunc ℚ) B]
    (e : ℕ) {c : ℤ} (hc : 3 ≤ (1 - c).toNat) (x : I → B) (i j : I) (hx : x i ^ 2 = 0) :
    quantumSerre ℚ e c x i j = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases h2 : 2 ≤ a
  · simp [balancedDividedPower, pow_eq_zero_of_le h2 hx]
  · have h3 : 2 ≤ (1 - c).toNat - a := by omega
    simp [balancedDividedPower, pow_eq_zero_of_le h3 hx]

section PositiveHalfForm

variable {I : Type*} (C : Matrix I I ℤ) (d : C.Symmetriser)

/-- Elements `x_i` of a `ℚ(v)`-algebra which satisfy the quantum Serre relations define an
algebra map out of `'U⁺_v(g)`: the presentation is used as a presentation. -/
def positiveHalfLift {B : Type*} [Ring B] [Algebra (RatFunc ℚ) B] (x : I → B)
    (h : ∀ i j, i ≠ j → quantumSerre ℚ (d i) (C i j) x i j = 0) :
    PositiveHalf ℚ C d →ₐ[RatFunc ℚ] B :=
  RingQuot.liftAlgHom (RatFunc ℚ) ⟨FreeAlgebra.lift (RatFunc ℚ) x, by
    rintro _ _ ⟨i, j, hij⟩
    rw [map_quantumSerre, map_zero]
    simpa using h i j hij⟩

/-- The generator `e_i` of `'U⁺_v(g)` over `ℚ(v)`. -/
abbrev ePos (i : I) : PositiveHalf ℚ C d :=
  RingQuot.mkAlgHom (RatFunc ℚ) (PositiveHalf.Rel ℚ C d) (FreeAlgebra.ι (RatFunc ℚ) i)

@[simp] theorem positiveHalfLift_ePos {B : Type*} [Ring B] [Algebra (RatFunc ℚ) B] (x : I → B)
    (h : ∀ i j, i ≠ j → quantumSerre ℚ (d i) (C i j) x i j = 0) (i : I) :
    positiveHalfLift C d x h (ePos C d i) = x i := by
  simp [positiveHalfLift, ePos]

/-- A matrix whose off-diagonal entries are at least `2`, and so no Cartan matrix unless `I` has at
most one element, has no Serre relations: every family of elements `x_i` of an algebra is the image
of the generators `e_i`. -/
theorem exists_algHom_of_two_le (hC : ∀ i j, i ≠ j → 2 ≤ C i j) {B : Type*} [Ring B]
    [Algebra (RatFunc ℚ) B] (x : I → B) :
    ∃ f : PositiveHalf ℚ C d →ₐ[RatFunc ℚ] B, ∀ i, f (ePos C d i) = x i :=
  ⟨positiveHalfLift C d x fun i j hij => quantumSerre_of_two_le ℚ (d i) (hC i j hij) x i j,
    positiveHalfLift_ePos C d x _⟩

/-- The augmentation `'U⁺_v(g) → ℚ(v)`, `e_i ↦ 0`. -/
def augmentation : PositiveHalf ℚ C d →ₐ[RatFunc ℚ] RatFunc ℚ :=
  positiveHalfLift C d (fun _ => 0) fun i j _ => by simp [quantumSerre]

/-- The augmentation maps the integral form `U⁺_v(g)` into `ℤ[v, v⁻¹]`. -/
theorem augmentation_mem_laurentRing {u : PositiveHalf ℚ C d}
    (hu : u ∈ PositiveHalf.integralForm ℚ C d) : augmentation C d u ∈ laurentRing := by
  have h : PositiveHalf.integralForm ℚ C d ≤
      laurentRing.comap (augmentation C d : PositiveHalf ℚ C d →+* RatFunc ℚ) := by
    refine Subring.closure_le.2 ?_
    rintro _ ((rfl | rfl) | ⟨⟨i, a⟩, rfl⟩)
    · have hX : (RatFunc.X : RatFunc ℚ) ∈ laurentRing := Subring.subset_closure (Or.inl rfl)
      simpa using hX
    · have hX : (RatFunc.X⁻¹ : RatFunc ℚ) ∈ laurentRing := Subring.subset_closure (Or.inr rfl)
      simpa using hX
    · rcases a with _ | a
      · simp [balancedDividedPower, balancedFactorial]
      · simp [balancedDividedPower, augmentation]
  exact h hu

/-- `(1/2) · 1` is not in the integral form `U⁺_v(g)`: the form is a proper subring, over the
Laurent polynomials with integer coefficients. -/
theorem inv_two_smul_one_not_mem_integralForm :
    (2 : RatFunc ℚ)⁻¹ • (1 : PositiveHalf ℚ C d) ∉ PositiveHalf.integralForm ℚ C d := fun h =>
  inv_two_not_mem_laurentRing (by simpa using augmentation_mem_laurentRing C d h)

/-- `[2]⁻¹ · 1 = (v + v⁻¹)⁻¹ · 1` is not in the integral form: the quantum integers are not
inverted, only the powers `e_i^a` are divided by `[a]!`. -/
theorem inv_balancedInt_smul_one_not_mem_integralForm :
    (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℚ)⁻¹ • (1 : PositiveHalf ℚ C d) ∉
      PositiveHalf.integralForm ℚ C d := fun h =>
  inv_balancedInt_two_not_mem_laurentRing (by simpa using augmentation_mem_laurentRing C d h)

/-- The integral form is not the whole algebra. -/
theorem integralForm_ne_top : PositiveHalf.integralForm ℚ C d ≠ ⊤ := fun h =>
  inv_two_smul_one_not_mem_integralForm C d (h ▸ Subring.mem_top _)

/-- The generators `e_i = e_i^{(1)}` lie in the integral form. -/
theorem ePos_mem_integralForm (i : I) : ePos C d i ∈ PositiveHalf.integralForm ℚ C d :=
  Subring.subset_closure (Or.inr ⟨(i, 1), by simp [balancedDividedPower, balancedFactorial,
    balancedInt]⟩)

/-- The integral form generates `'U⁺_v(g)` as an algebra over `ℚ(v)`: it is a form. -/
theorem adjoin_integralForm :
    Algebra.adjoin (RatFunc ℚ) (PositiveHalf.integralForm ℚ C d : Set (PositiveHalf ℚ C d)) =
      ⊤ := by
  have h1 : Algebra.adjoin (RatFunc ℚ) (Set.range (ePos C d)) = ⊤ := by
    have h2 : Set.range (ePos C d) = RingQuot.mkAlgHom (RatFunc ℚ) (PositiveHalf.Rel ℚ C d) ''
        Set.range (FreeAlgebra.ι (RatFunc ℚ)) := by
      rw [← Set.range_comp]
      rfl
    rw [h2, ← AlgHom.map_adjoin, FreeAlgebra.adjoin_range_ι, Algebra.map_top,
      AlgHom.range_eq_top]
    exact RingQuot.mkAlgHom_surjective _ _
  refine top_le_iff.1 (h1 ▸ Algebra.adjoin_mono ?_)
  rintro _ ⟨i, rfl⟩
  exact ePos_mem_integralForm C d i

end PositiveHalfForm

/-- The matrix with all entries `2`, which is no Cartan matrix. -/
abbrev matrixTwos : Matrix (Fin 2) (Fin 2) ℤ := !![2, 2; 2, 2]

/-- The symmetriser `d = 1` of the matrix with all entries `2`. -/
abbrev dTwos : matrixTwos.Symmetriser :=
  ⟨fun _ => 1, fun _ => Nat.one_pos, fun i j => by fin_cases i <;> fin_cases j <;> rfl⟩

/-- The empty sum imposes no relation: for the matrix with all entries `2` the generator `e_1` is
not zero. -/
theorem ePos_matrixTwos_ne_zero : ePos matrixTwos dTwos 1 ≠ 0 := fun h => by
  obtain ⟨f, hf⟩ := exists_algHom_of_two_le matrixTwos dTwos
    (fun i j _ => by fin_cases i <;> fin_cases j <;> exact le_rfl) fun _ => (1 : RatFunc ℚ)
  simpa [h] using hf 1

/-- The matrices `diag(v, 1)` and `E₁₂`. -/
def sl3Gen : Fin 2 → Matrix (Fin 2) (Fin 2) (RatFunc ℚ) :=
  ![!![RatFunc.X, 0; 0, 1], !![0, 1; 0, 0]]

/-- A module of `'U⁺_v(sl₃)` on `ℚ(v)²`: `e₀ ↦ diag(v, 1)`, `e₁ ↦ E₁₂`. -/
def sl3Model : PositiveHalf ℚ cartanSl3 dSl3 →ₐ[RatFunc ℚ] Matrix (Fin 2) (Fin 2) (RatFunc ℚ) :=
  positiveHalfLift cartanSl3 dSl3 sl3Gen (by
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    have h1 : (RatFunc.X ^ 2 + 1 : RatFunc ℚ) ≠ 0 := X_pow_add_one_ne_zero (by norm_num)
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · show quantumSerre ℚ (dSl3 0) (cartanSl3 0 1) sl3Gen 0 1 = 0
      rw [quantumSerre_of_toNat_eq_two _ (by decide)]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [sl3Gen, pow_two]
      field_simp
      ring
    · show quantumSerre ℚ (dSl3 1) (cartanSl3 1 0) sl3Gen 1 0 = 0
      rw [quantumSerre_of_toNat_eq_two _ (by decide)]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [sl3Gen, pow_two]
    · exact absurd rfl hij)

theorem sl3Model_eSl3 (i : Fin 2) : sl3Model (eSl3 i) = sl3Gen i :=
  positiveHalfLift_ePos cartanSl3 dSl3 sl3Gen _ i

/-- `'U⁺_v(sl₃)` is not commutative: `e₀ e₁ ≠ e₁ e₀`. -/
theorem eSl3_mul_ne : eSl3 0 * eSl3 1 ≠ eSl3 1 * eSl3 0 := by
  intro h
  have h1 := congrFun (congrFun (congrArg sl3Model h) 0) 1
  simp [sl3Model_eSl3, sl3Gen] at h1
  exact X_ne_one h1

/-- The monomial `e₁ e₀²` of the Serre relation of `sl₃` is not zero by itself. -/
theorem eSl3_mul_sq_ne_zero : eSl3 1 * eSl3 0 ^ 2 ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun (congrArg sl3Model h) 0) 1
  simp [sl3Model_eSl3, sl3Gen, pow_two] at h1

/-- The signs of the Serre relation matter: in `'U⁺_v(sl₃)` the sum
`e₀² e₁ + (v + v⁻¹) e₀ e₁ e₀ + e₁ e₀²` with all signs positive is not zero. -/
theorem quantumSerre_sl3_sign :
    eSl3 0 ^ 2 * eSl3 1 + (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℚ) • (eSl3 0 * eSl3 1 * eSl3 0) +
      eSl3 1 * eSl3 0 ^ 2 ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun (congrArg sl3Model h) 0) 1
  simp [sl3Model_eSl3, sl3Gen, pow_two] at h1
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h2 : (RatFunc.X ^ 2 + 1 : RatFunc ℚ) ≠ 0 := X_pow_add_one_ne_zero (by norm_num)
  apply h2
  field_simp at h1
  linear_combination h1 / 2

/-- The matrices `E₁₂` and `diag(v², 1)`. -/
def b2Gen : Fin 2 → Matrix (Fin 2) (Fin 2) (RatFunc ℚ) :=
  ![!![0, 1; 0, 0], !![RatFunc.X ^ 2, 0; 0, 1]]

/-- A module of `'U⁺_v(B₂)` on `ℚ(v)²`: `θ₀ ↦ E₁₂`, `θ₁ ↦ diag(v², 1)`. -/
def b2Model : PositiveHalf ℚ cartanB2 dB2 →ₐ[RatFunc ℚ] Matrix (Fin 2) (Fin 2) (RatFunc ℚ) :=
  positiveHalfLift cartanB2 dB2 b2Gen (by
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · show quantumSerre ℚ (dB2 0) (cartanB2 0 1) b2Gen 0 1 = 0
      refine quantumSerre_eq_zero_of_sq_eq_zero _ (by decide) _ _ _ ?_
      ext a b
      fin_cases a <;> fin_cases b <;> simp [b2Gen, pow_two]
    · show quantumSerre ℚ (dB2 1) (cartanB2 1 0) b2Gen 1 0 = 0
      rw [quantumSerre_of_toNat_eq_two _ (by decide)]
      have hd : dB2 1 = 2 := rfl
      rw [hd]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [b2Gen, pow_two]
      have h4 : (RatFunc.X ^ 4 + 1 : RatFunc ℚ) ≠ 0 := X_pow_add_one_ne_zero (by norm_num)
      field_simp
      ring
    · exact absurd rfl hij)

theorem b2Model_thetaB2 (i : Fin 2) : b2Model (thetaB2 i) = b2Gen i :=
  positiveHalfLift_ePos cartanB2 dB2 b2Gen _ i

/-- The parameter of the divided powers matters: in `'U⁺_v(B₂)` the Serre expression at
`(i, j) = (1, 0)` written with `[2]_v = v + v⁻¹` in place of `[2]_{v²}` (that is, with `d₁ = 1`
instead of `d₁ = 2`) is not zero.  Compare `serre_B2_one_zero`. -/
theorem serre_B2_one_zero_parameter :
    (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℚ)⁻¹ • (thetaB2 0 * thetaB2 1 ^ 2) -
      thetaB2 1 * thetaB2 0 * thetaB2 1 +
      (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℚ)⁻¹ • (thetaB2 1 ^ 2 * thetaB2 0) ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun (congrArg b2Model h) 0) 1
  simp [b2Model_thetaB2, b2Gen, pow_two] at h1
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have h0 : (RatFunc.X ^ 2 + 1 : RatFunc ℚ) ≠ 0 := X_pow_add_one_ne_zero (by norm_num)
  have h2 := algebraMap_ne_zero_of_eval
    (p := Polynomial.X ^ 4 + 1 - Polynomial.X ^ 3 - Polynomial.X) (by simp)
  simp only [map_sub, map_add, map_pow, map_one, RatFunc.algebraMap_X] at h2
  field_simp at h1
  have h3 : (RatFunc.X : RatFunc ℚ) * (RatFunc.X ^ 4 + 1 - RatFunc.X ^ 3 - RatFunc.X) = 0 := by
    linear_combination h1
  exact h2 ((mul_eq_zero.1 h3).resolve_left hX)

/-- The polynomials over `ℚ(v)` whose coefficients in degrees `0` and `1` are Laurent polynomials
with integer coefficients, and whose coefficient in degree `2` becomes one after multiplication
by the Laurent polynomial `c`. -/
def truncRing (c : RatFunc ℚ) (hc : c ∈ laurentRing) : Subring (Polynomial (RatFunc ℚ)) where
  carrier := {p | p.coeff 0 ∈ laurentRing ∧ p.coeff 1 ∈ laurentRing ∧
    c * p.coeff 2 ∈ laurentRing}
  mul_mem' := by
    rintro p q ⟨hp0, hp1, hp2⟩ ⟨hq0, hq1, hq2⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [Polynomial.mul_coeff_zero] using mul_mem hp0 hq0
    · have h : (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
        simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]
      rw [h]
      exact add_mem (mul_mem hp0 hq1) (mul_mem hp1 hq0)
    · have h : c * (p * q).coeff 2 = p.coeff 0 * (c * q.coeff 2) + c * (p.coeff 1 * q.coeff 1) +
          c * p.coeff 2 * q.coeff 0 := by
        simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]
        ring
      rw [h]
      exact add_mem (add_mem (mul_mem hp0 hq2) (mul_mem hc (mul_mem hp1 hq1))) (mul_mem hp2 hq0)
  one_mem' := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [Polynomial.coeff_one]
  add_mem' := by
    rintro p q ⟨hp0, hp1, hp2⟩ ⟨hq0, hq1, hq2⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa using add_mem hp0 hq0
    · simpa using add_mem hp1 hq1
    · simpa [mul_add] using add_mem hp2 hq2
  zero_mem' := by
    refine ⟨?_, ?_, ?_⟩ <;> simp
  neg_mem' := by
    rintro p ⟨hp0, hp1, hp2⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa using neg_mem hp0
    · simpa using neg_mem hp1
    · simpa using neg_mem hp2

lemma X_pow_add_inv_pow_mem_laurentRing (e : ℕ) :
    (RatFunc.X ^ e + RatFunc.X⁻¹ ^ e : RatFunc ℚ) ∈ laurentRing := by
  have hX : (RatFunc.X : RatFunc ℚ) ∈ laurentRing := Subring.subset_closure (Or.inl rfl)
  have hX' : (RatFunc.X⁻¹ : RatFunc ℚ) ∈ laurentRing := Subring.subset_closure (Or.inr rfl)
  exact add_mem (pow_mem hX e) (pow_mem hX' e)

lemma X_pow_add_inv_pow_ne_zero (e : ℕ) : (RatFunc.X ^ e + RatFunc.X⁻¹ ^ e : RatFunc ℚ) ≠ 0 := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  rcases Nat.eq_zero_or_pos e with rfl | he
  · norm_num
  · intro h
    apply X_pow_add_one_ne_zero (n := 2 * e) (by omega)
    have h3 : (RatFunc.X : RatFunc ℚ) ^ e * RatFunc.X⁻¹ ^ e = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hX, one_pow]
    rw [two_mul, pow_add, ← h3, ← mul_add, h, mul_zero]

section SingleLift

variable {I : Type*} [DecidableEq I] (C : Matrix I I ℤ) (d : C.Symmetriser)

/-- For a matrix whose column `i₀` has no positive entry off the diagonal (as for a generalized
Cartan matrix), the algebra map `'U⁺_v(g) → ℚ(v)[t]` with `e_{i₀} ↦ t` and `e_j ↦ 0` for
`j ≠ i₀`. -/
def singleLift (i₀ : I) (hC : ∀ j, j ≠ i₀ → C j i₀ ≤ 0) :
    PositiveHalf ℚ C d →ₐ[RatFunc ℚ] Polynomial (RatFunc ℚ) :=
  positiveHalfLift C d (Pi.single i₀ Polynomial.X) (by
    intro i j hij
    by_cases hj : j = i₀
    · subst hj
      have hn : 1 ≤ (1 - C i j).toNat := by have := hC i hij; omega
      have hi : (Pi.single j Polynomial.X : I → Polynomial (RatFunc ℚ)) i = 0 :=
        Pi.single_eq_of_ne hij _
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha : a = 0
      · have h : (1 - C i j).toNat - a ≠ 0 := by omega
        simp [balancedDividedPower, hi, h]
      · simp [balancedDividedPower, hi, ha]
    · have hj' : (Pi.single i₀ Polynomial.X : I → Polynomial (RatFunc ℚ)) j = 0 :=
        Pi.single_eq_of_ne hj _
      simp [quantumSerre, hj'])

/-- The map `e_{i₀} ↦ t` sends the integral form into the polynomials with coefficients in
`ℤ[v, v⁻¹]` in degrees `0`, `1` and in `[2]_{i₀}⁻¹ ℤ[v, v⁻¹]` in degree `2`. -/
theorem singleLift_mem_truncRing (i₀ : I) (hC : ∀ j, j ≠ i₀ → C j i₀ ≤ 0)
    {u : PositiveHalf ℚ C d} (hu : u ∈ PositiveHalf.integralForm ℚ C d) :
    singleLift C d i₀ hC u ∈ truncRing (RatFunc.X ^ d i₀ + RatFunc.X⁻¹ ^ d i₀)
      (X_pow_add_inv_pow_mem_laurentRing _) := by
  have h : PositiveHalf.integralForm ℚ C d ≤ (truncRing (RatFunc.X ^ d i₀ + RatFunc.X⁻¹ ^ d i₀)
      (X_pow_add_inv_pow_mem_laurentRing _)).comap
        (singleLift C d i₀ hC : PositiveHalf ℚ C d →+* Polynomial (RatFunc ℚ)) := by
    refine Subring.closure_le.2 ?_
    have hX : (RatFunc.X : RatFunc ℚ) ∈ laurentRing := Subring.subset_closure (Or.inl rfl)
    have hX' : (RatFunc.X⁻¹ : RatFunc ℚ) ∈ laurentRing := Subring.subset_closure (Or.inr rfl)
    rintro _ ((rfl | rfl) | ⟨⟨i, a⟩, rfl⟩)
    · refine ⟨?_, ?_, ?_⟩ <;>
        simp [Polynomial.coeff_C, hX]
    · refine ⟨?_, ?_, ?_⟩ <;>
        simp [Polynomial.coeff_C, hX']
    · show singleLift C d i₀ hC (balancedDividedPower (ratParam ℚ) (d i) (ePos C d i) a) ∈
        truncRing (RatFunc.X ^ d i₀ + RatFunc.X⁻¹ ^ d i₀) (X_pow_add_inv_pow_mem_laurentRing _)
      simp only [balancedDividedPower, map_smul, map_pow, singleLift, positiveHalfLift_ePos]
      by_cases hi : i = i₀
      · subst hi
        rw [Pi.single_eq_same]
        obtain rfl | rfl | rfl | h3 : a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a := by omega
        · refine ⟨?_, ?_, ?_⟩ <;> simp [balancedFactorial, Polynomial.coeff_one]
        · refine ⟨?_, ?_, ?_⟩ <;>
            simp [balancedFactorial, balancedInt, Polynomial.coeff_X]
        · refine ⟨?_, ?_, ?_⟩
          · simp
          · simp
          · rw [balancedFactorial_two, balancedInt_two, Polynomial.coeff_smul,
              Polynomial.coeff_X_pow, if_pos rfl, smul_eq_mul, mul_one,
              mul_inv_cancel₀ (X_pow_add_inv_pow_ne_zero _)]
            exact laurentRing.one_mem
        · have h0 : ¬(0 = a) := by omega
          have h1 : ¬(1 = a) := by omega
          have h2 : ¬(2 = a) := by omega
          refine ⟨?_, ?_, ?_⟩ <;> simp [Polynomial.coeff_X_pow, h0, h1, h2]
      · rw [Pi.single_eq_of_ne hi]
        rcases a with _ | a
        · refine ⟨?_, ?_, ?_⟩ <;> simp [balancedFactorial, Polynomial.coeff_one]
        · refine ⟨?_, ?_, ?_⟩ <;> simp
  exact h hu

/-- `[2]⁻¹ e_i = (v + v⁻¹)⁻¹ e_i` is not in the integral form, although `e_i² / [2]_i` is:
only the divided powers are adjoined. -/
theorem inv_balancedInt_smul_ePos_not_mem_integralForm (i₀ : I)
    (hC : ∀ j, j ≠ i₀ → C j i₀ ≤ 0) :
    (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℚ)⁻¹ • ePos C d i₀ ∉ PositiveHalf.integralForm ℚ C d := by
  intro h
  have h1 := (singleLift_mem_truncRing C d i₀ hC h).2.1
  simp only [map_smul, singleLift, positiveHalfLift_ePos, Pi.single_eq_same,
    Polynomial.coeff_smul, Polynomial.coeff_X_one, smul_eq_mul, mul_one] at h1
  exact inv_balancedInt_two_not_mem_laurentRing h1

end SingleLift

/-- In type `B₂` with `d = (1, 2)`, the divided power `θ₁^{(2)} = θ₁² / (v² + v⁻²)` of the
generator with `d₁ = 2` lies in the integral form `U⁺_v`. -/
theorem thetaB2_sq_mem_integralForm :
    (RatFunc.X ^ 2 + RatFunc.X⁻¹ ^ 2 : RatFunc ℚ)⁻¹ • thetaB2 1 ^ 2 ∈
      PositiveHalf.integralForm ℚ cartanB2 dB2 := by
  refine Subring.subset_closure (Or.inr ⟨(1, 2), ?_⟩)
  have hd : dB2 1 = 2 := rfl
  simp only [balancedDividedPower, hd, balancedFactorial_two, balancedInt_two]
  rfl

/-- In type `B₂` with `d = (1, 2)`, the square `θ₁²` divided by `[2]_v = v + v⁻¹` (the quantum
integer at the parameter of the other index) is not in the integral form `U⁺_v`. -/
theorem thetaB2_sq_not_mem_integralForm :
    (RatFunc.X + RatFunc.X⁻¹ : RatFunc ℚ)⁻¹ • thetaB2 1 ^ 2 ∉
      PositiveHalf.integralForm ℚ cartanB2 dB2 := by
  intro h
  have hC : ∀ j : Fin 2, j ≠ 1 → cartanB2 j 1 ≤ 0 := by decide
  have h1 := (singleLift_mem_truncRing cartanB2 dB2 1 hC h).2.2
  have hd : dB2 1 = 2 := rfl
  have h2 : singleLift cartanB2 dB2 1 hC (thetaB2 1) = Polynomial.X := by
    simp [singleLift, thetaB2]
  simp only [map_smul, map_pow, h2, hd, Polynomial.coeff_smul, Polynomial.coeff_X_pow,
    smul_eq_mul, if_true, mul_one] at h1
  exact balancedInt_sq_div_not_mem_laurentRing h1

end QuantumGroup.Sanity

/-! ### The generators of the Kac–Moody algebra

Tests of `Matrix.RootDatum.KacMoodyGen` and `Matrix.RootDatum.KacMoodyAlgebra.gen`. -/

namespace QuantumGroup.Sanity

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Every generator symbol of the Kac–Moody algebra is an `h_y`, an `e_i` or an `f_i`. -/
theorem kacMoodyGen_cases {I Y : Type*} (x : Matrix.RootDatum.KacMoodyGen I Y) :
    (∃ y, x = .H y) ∨ (∃ i, x = .E i) ∨ ∃ i, x = .F i := by
  cases x <;> simp

/-- The symbols `e_i` and `f_i` are different generators. -/
theorem kacMoodyGen_E_ne_F {I Y : Type*} (i : I) :
    (Matrix.RootDatum.KacMoodyGen.E i : Matrix.RootDatum.KacMoodyGen I Y) ≠ .F i := by
  simp

/-- In the Kac–Moody algebra of the `SL₂` root datum the generators `e` and `f` are different and
not zero: the relations do not collapse the algebra. -/
theorem kacMoody_sl2_gen_E_ne :
    Matrix.RootDatum.KacMoodyAlgebra.gen sl2Datum ℚ (.E ()) ≠ 0 ∧
      Matrix.RootDatum.KacMoodyAlgebra.gen sl2Datum ℚ (.E ()) ≠
        Matrix.RootDatum.KacMoodyAlgebra.gen sl2Datum ℚ (.F ()) := by
  constructor
  · intro h
    have h1 := kacMoody_sl2_defining_rep ((LieSubmodule.Quotient.mk_eq_zero (N :=
      (LieSubmodule.lieSpan ℚ _ (sl2Datum.kacMoodyRelations ℚ) :
        LieIdeal ℚ (FreeLieAlgebra ℚ _)))).mp h)
    have h2 : eMat = 0 := by simpa [sl2Assign] using h1
    have h3 := congrFun (congrFun h2 0) 1
    simp [eMat] at h3
  · intro h
    have h1 := kacMoody_sl2_defining_rep (show FreeLieAlgebra.of ℚ (.E ()) -
        FreeLieAlgebra.of ℚ (.F ()) ∈ (LieSubmodule.lieSpan ℚ _
          (sl2Datum.kacMoodyRelations ℚ) : LieIdeal ℚ (FreeLieAlgebra ℚ _)) by
      refine (LieSubmodule.Quotient.mk_eq_zero (N := _)).mp ?_
      rw [map_sub, sub_eq_zero]
      exact h)
    have h2 : eMat - fMat = 0 := by simpa [sl2Assign] using h1
    have h3 := congrFun (congrFun h2 0) 1
    simp [eMat, fMat] at h3

/-- Relation (3) in the Kac–Moody algebra of the `SL₂` root datum: `[e, f] = h_{α^∨}`, where
`α^∨` is the identity functional. -/
theorem kacMoody_sl2_E_F :
    ⁅Matrix.RootDatum.KacMoodyAlgebra.gen sl2Datum ℚ (.E ()),
      Matrix.RootDatum.KacMoodyAlgebra.gen sl2Datum ℚ (.F ())⁆ =
        Matrix.RootDatum.KacMoodyAlgebra.gen sl2Datum ℚ (.H LinearMap.id) := by
  have h := (LieSubmodule.Quotient.mk_eq_zero (N := (LieSubmodule.lieSpan ℚ _
    (sl2Datum.kacMoodyRelations ℚ) : LieIdeal ℚ (FreeLieAlgebra ℚ _)))).mpr
    (LieSubmodule.subset_lieSpan (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(), (), rfl⟩))))))
  rw [if_pos rfl, map_sub, sub_eq_zero] at h
  exact h

end QuantumGroup.Sanity

/-! ### The relations of the Kac–Moody algebra, and rank two

Tests of `Matrix.RootDatum.KacMoodyAlgebra.gen` and `Matrix.RootDatum.KacMoodyGen`: the four
families of relations hold in every Kac–Moody algebra; for the `SL₂` root datum the classes
`h_{α^∨}`, `e`, `f` are a basis; for the simply connected data of types `A₂` and `B₂` the
representations on `ℚ³` and `ℚ⁴` show which brackets do not vanish, so that the exponents
`1 - a_ij` of the Serre relations are the right ones. -/

namespace QuantumGroup.Sanity

attribute [local instance 100] LieRing.ofAssociativeRing

section Relations

variable {I X Y : Type*} [DecidableEq I] {C : Matrix I I ℤ} [AddCommGroup X]
  [AddCommGroup Y] (D : C.RootDatum X Y) (R : Type*) [CommRing R]

/-- Two elements of the free Lie algebra that differ by a defining relation have the same class
in the Kac–Moody algebra. -/
lemma kacMoody_mk_eq {a b : FreeLieAlgebra R (Matrix.RootDatum.KacMoodyGen I Y)}
    (h : a - b ∈ D.kacMoodyRelations R) :
    (LieSubmodule.Quotient.mk a : D.KacMoodyAlgebra R) = LieSubmodule.Quotient.mk b := by
  have h' := (LieSubmodule.Quotient.mk_eq_zero (N := (LieSubmodule.lieSpan R _
    (D.kacMoodyRelations R) : LieIdeal R (FreeLieAlgebra R _)))).mpr
    (LieSubmodule.subset_lieSpan h)
  rw [map_sub, sub_eq_zero] at h'
  exact h'

/-- Relation (1) in every Kac–Moody algebra: the Cartan part is abelian, `[h_y, h_{y'}] = 0`. -/
theorem kacMoody_H_H (y y' : Y) :
    ⁅Matrix.RootDatum.KacMoodyAlgebra.gen D R (.H y),
      Matrix.RootDatum.KacMoodyAlgebra.gen D R (.H y')⁆ = 0 := by
  have h := kacMoody_mk_eq D R
    (a := ⁅FreeLieAlgebra.of R (Matrix.RootDatum.KacMoodyGen.H y),
      FreeLieAlgebra.of R (Matrix.RootDatum.KacMoodyGen.H y')⁆) (b := 0)
    (Or.inr (Or.inl ⟨y, y', by rw [sub_zero]⟩))
  exact h

/-- Relation (2) in every Kac–Moody algebra: `[h_y, e_i] = ⟨y, α_i⟩ e_i` and
`[h_y, f_i] = -⟨y, α_i⟩ f_i`. -/
theorem kacMoody_H_E (y : Y) (i : I) :
    ⁅Matrix.RootDatum.KacMoodyAlgebra.gen D R (.H y),
      Matrix.RootDatum.KacMoodyAlgebra.gen D R (.E i)⁆ =
        D.pairing y (D.simpleRoot i) • Matrix.RootDatum.KacMoodyAlgebra.gen D R (.E i) ∧
    ⁅Matrix.RootDatum.KacMoodyAlgebra.gen D R (.H y),
      Matrix.RootDatum.KacMoodyAlgebra.gen D R (.F i)⁆ =
        -(D.pairing y (D.simpleRoot i) • Matrix.RootDatum.KacMoodyAlgebra.gen D R (.F i)) := by
  constructor
  · exact (kacMoody_mk_eq D R (Or.inr (Or.inr (Or.inl ⟨y, i, rfl⟩)))).trans
      (map_zsmul (LieSubmodule.Quotient.mk' _) _ _)
  · have h := kacMoody_mk_eq D R
      (a := ⁅FreeLieAlgebra.of R (Matrix.RootDatum.KacMoodyGen.H y),
        FreeLieAlgebra.of R (Matrix.RootDatum.KacMoodyGen.F i)⁆)
      (b := -(D.pairing y (D.simpleRoot i) •
        FreeLieAlgebra.of R (Matrix.RootDatum.KacMoodyGen.F i)))
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨y, i, by rw [sub_neg_eq_add]⟩))))
    exact h.trans ((map_neg (LieSubmodule.Quotient.mk' _) _).trans
      (congrArg Neg.neg (map_zsmul (LieSubmodule.Quotient.mk' _) _ _)))

/-- Relation (3) in every Kac–Moody algebra: `[e_i, f_j] = δ_ij h_{α_i^∨}`. -/
theorem kacMoody_E_F (i j : I) :
    ⁅Matrix.RootDatum.KacMoodyAlgebra.gen D R (.E i),
      Matrix.RootDatum.KacMoodyAlgebra.gen D R (.F j)⁆ =
        if i = j then Matrix.RootDatum.KacMoodyAlgebra.gen D R (.H (D.simpleCoroot i)) else 0 := by
  refine (kacMoody_mk_eq D R (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl⟩)))))).trans ?_
  split_ifs
  · rfl
  · rfl

/-- The Serre relations hold in every Kac–Moody algebra: `ad(e_i)^{1 - a_ij} e_j = 0` and
`ad(f_i)^{1 - a_ij} f_j = 0` for `i ≠ j`. -/
theorem kacMoody_serre (i j : I) (hij : i ≠ j) :
    ((LieAlgebra.ad R (D.KacMoodyAlgebra R)
        (Matrix.RootDatum.KacMoodyAlgebra.gen D R (.E i))) ^ (1 - C i j).toNat)
      (Matrix.RootDatum.KacMoodyAlgebra.gen D R (.E j)) = 0 ∧
    ((LieAlgebra.ad R (D.KacMoodyAlgebra R)
        (Matrix.RootDatum.KacMoodyAlgebra.gen D R (.F i))) ^ (1 - C i j).toNat)
      (Matrix.RootDatum.KacMoodyAlgebra.gen D R (.F j)) = 0 := by
  have key : ∀ (a b : FreeLieAlgebra R (Matrix.RootDatum.KacMoodyGen I Y)) (n : ℕ),
      ((LieAlgebra.ad R (D.KacMoodyAlgebra R) (LieSubmodule.Quotient.mk a)) ^ n)
        (LieSubmodule.Quotient.mk b) =
      LieSubmodule.Quotient.mk (((LieAlgebra.ad R _ a) ^ n) b) := by
    intro a b n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply,
        LieAlgebra.ad_apply, LieAlgebra.ad_apply, LieSubmodule.Quotient.mk_bracket]
  unfold Matrix.RootDatum.KacMoodyAlgebra.gen
  rw [key, key, LieSubmodule.Quotient.mk_eq_zero', LieSubmodule.Quotient.mk_eq_zero']
  exact ⟨LieSubmodule.subset_lieSpan (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, j, hij, rfl⟩)))))),
    LieSubmodule.subset_lieSpan (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨i, j, hij, rfl⟩))))))⟩

end Relations

/-- A Lie subalgebra of a free Lie algebra that contains the generators is everything. -/
lemma lieSubalgebra_eq_top_of_forall_of_mem {R X : Type*} [CommRing R]
    (K : LieSubalgebra R (FreeLieAlgebra R X)) (h : ∀ x, FreeLieAlgebra.of R x ∈ K) : K = ⊤ := by
  have hid : K.incl.comp (FreeLieAlgebra.lift R fun x => (⟨FreeLieAlgebra.of R x, h x⟩ : K)) =
      LieHom.id := FreeLieAlgebra.hom_ext fun x => by simp
  refine eq_top_iff.mpr fun a _ => ?_
  have ha := congrArg (fun φ : FreeLieAlgebra R X →ₗ⁅R⁆ FreeLieAlgebra R X => φ a) hid
  simp only [LieHom.comp_apply, LieHom.id_apply] at ha
  rw [← ha]
  exact Subtype.property _

/-- In the Kac–Moody algebra of the `SL₂` root datum `h_y = y(1) h_{α^∨}`: the Cartan part is
one copy of the coweights. -/
theorem kacMoody_sl2_gen_H (y : Module.Dual ℤ ℤ) :
    Matrix.RootDatum.KacMoodyAlgebra.gen sl2Datum ℚ (.H y) =
      y 1 • Matrix.RootDatum.KacMoodyAlgebra.gen sl2Datum ℚ (.H LinearMap.id) := by
  have hy : y = y 1 • LinearMap.id := by
    ext
    simp
  have key := map_zsmul (AddMonoidHom.mk' (fun y : Module.Dual ℤ ℤ =>
    Matrix.RootDatum.KacMoodyAlgebra.gen sl2Datum ℚ (.H y)) kacMoody_H_add) (y 1) LinearMap.id
  simp only [AddMonoidHom.mk'_apply] at key
  rw [← key, ← hy]

/-- The Kac–Moody algebra of the `SL₂` root datum is spanned by `h_{α^∨}`, `e` and `f`: the
symbols `h_y`, `e_i`, `f_i` are all its generators. -/
theorem kacMoody_sl2_span_eq_top :
    Submodule.span ℚ {Matrix.RootDatum.KacMoodyAlgebra.gen sl2Datum ℚ (.H LinearMap.id),
      Matrix.RootDatum.KacMoodyAlgebra.gen sl2Datum ℚ (.E ()),
      Matrix.RootDatum.KacMoodyAlgebra.gen sl2Datum ℚ (.F ())} = ⊤ := by
  set h := Matrix.RootDatum.KacMoodyAlgebra.gen sl2Datum ℚ (.H LinearMap.id) with hh
  set e := Matrix.RootDatum.KacMoodyAlgebra.gen sl2Datum ℚ (.E ()) with he
  set f := Matrix.RootDatum.KacMoodyAlgebra.gen sl2Datum ℚ (.F ()) with hf
  set S := Submodule.span ℚ ({h, e, f} : Set (sl2Datum.KacMoodyAlgebra ℚ)) with hS
  have hhS : h ∈ S := Submodule.subset_span (by simp)
  have heS : e ∈ S := Submodule.subset_span (by simp)
  have hfS : f ∈ S := Submodule.subset_span (by simp)
  have hhe : ⁅h, e⁆ = (2 : ℤ) • e := (kacMoody_H_E sl2Datum ℚ LinearMap.id ()).1
  have hhf : ⁅h, f⁆ = -((2 : ℤ) • f) := (kacMoody_H_E sl2Datum ℚ LinearMap.id ()).2
  have hef : ⁅e, f⁆ = h := by
    have := kacMoody_E_F sl2Datum ℚ () ()
    rwa [if_pos rfl] at this
  -- the span is stable under the brackets with `h`, `e`, `f`
  have hstab : ∀ x ∈ ({h, e, f} : Set (sl2Datum.KacMoodyAlgebra ℚ)), ∀ s ∈ S, ⁅x, s⁆ ∈ S := by
    intro x hx s hs
    induction hs using Submodule.span_induction with
    | mem s hs =>
      rcases hx with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl
      · rw [lie_self]; exact S.zero_mem
      · rw [hhe]; exact S.smul_of_tower_mem _ heS
      · rw [hhf]; exact S.neg_mem (S.smul_of_tower_mem _ hfS)
      · rw [← lie_skew, hhe]; exact S.neg_mem (S.smul_of_tower_mem _ heS)
      · rw [lie_self]; exact S.zero_mem
      · rw [hef]; exact hhS
      · rw [← lie_skew, hhf, neg_neg]; exact S.smul_of_tower_mem _ hfS
      · rw [← lie_skew, hef]; exact S.neg_mem hhS
      · rw [lie_self]; exact S.zero_mem
    | zero => rw [lie_zero]; exact S.zero_mem
    | add s t _ _ hs ht => rw [lie_add]; exact S.add_mem hs ht
    | smul c s _ hs => rw [lie_smul]; exact S.smul_mem c hs
  have hlie : ∀ t ∈ S, ∀ s ∈ S, ⁅t, s⁆ ∈ S := by
    intro t ht s hs
    induction ht using Submodule.span_induction with
    | mem t ht => exact hstab t ht s hs
    | zero => rw [zero_lie]; exact S.zero_mem
    | add t u _ _ ht hu => rw [add_lie]; exact S.add_mem ht hu
    | smul c t _ ht => rw [smul_lie]; exact S.smul_mem c ht
  -- the classes in the span form a Lie subalgebra of the free Lie algebra with all generators
  let K : LieSubalgebra ℚ (FreeLieAlgebra ℚ (Matrix.RootDatum.KacMoodyGen Unit
      (Module.Dual ℤ ℤ))) :=
    { carrier := {a | (LieSubmodule.Quotient.mk a : sl2Datum.KacMoodyAlgebra ℚ) ∈ S}
      add_mem' := fun {a b} ha hb => S.add_mem ha hb
      zero_mem' := S.zero_mem
      smul_mem' := fun c a ha => S.smul_mem c ha
      lie_mem' := fun {a b} ha hb => hlie _ ha _ hb }
  have hK : K = ⊤ := lieSubalgebra_eq_top_of_forall_of_mem K fun x => by
    cases x with
    | H y =>
      show Matrix.RootDatum.KacMoodyAlgebra.gen sl2Datum ℚ (.H y) ∈ S
      rw [kacMoody_sl2_gen_H]
      exact S.smul_of_tower_mem _ hhS
    | E i => exact heS
    | F i => exact hfS
  refine eq_top_iff.mpr fun z _ => ?_
  obtain ⟨a, rfl⟩ := LieSubmodule.Quotient.surjective_mk' _ z
  have ha : a ∈ K := hK ▸ LieSubalgebra.mem_top a
  exact ha

/-- The classes `h_{α^∨}`, `e`, `f` are linearly independent in the Kac–Moody algebra of the
`SL₂` root datum. -/
lemma kacMoody_sl2_linearIndependent :
    LinearIndependent ℚ ![Matrix.RootDatum.KacMoodyAlgebra.gen sl2Datum ℚ (.H LinearMap.id),
      Matrix.RootDatum.KacMoodyAlgebra.gen sl2Datum ℚ (.E ()),
      Matrix.RootDatum.KacMoodyAlgebra.gen sl2Datum ℚ (.F ())] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  have hc' : LieSubmodule.Quotient.mk' (LieSubmodule.lieSpan ℚ _ (sl2Datum.kacMoodyRelations ℚ) :
        LieIdeal ℚ (FreeLieAlgebra ℚ _))
      (c 0 • FreeLieAlgebra.of ℚ (.H LinearMap.id) + c 1 • FreeLieAlgebra.of ℚ (.E ()) +
        c 2 • FreeLieAlgebra.of ℚ (.F ())) = 0 := by
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    exact hc
  have h1 := kacMoody_sl2_defining_rep ((LieSubmodule.Quotient.mk_eq_zero (N :=
    (LieSubmodule.lieSpan ℚ _ (sl2Datum.kacMoodyRelations ℚ) :
      LieIdeal ℚ (FreeLieAlgebra ℚ _)))).mp hc')
  have h2 : c 0 • hMat + c 1 • eMat + c 2 • fMat = 0 := by simpa [sl2Assign] using h1
  have h00 := congrFun (congrFun h2 0) 0
  have h01 := congrFun (congrFun h2 0) 1
  have h10 := congrFun (congrFun h2 1) 0
  simp [hMat, eMat, fMat] at h00 h01 h10
  intro i
  fin_cases i
  · exact h00
  · exact h01
  · exact h10

/-- The three classes `h_{α^∨}`, `e`, `f` are a basis of the Kac–Moody algebra of the `SL₂`
root datum: it has dimension `3`, as `sl₂` does. -/
theorem kacMoody_sl2_finrank : Module.finrank ℚ (sl2Datum.KacMoodyAlgebra ℚ) = 3 := by
  have hsp : ⊤ ≤ Submodule.span ℚ (Set.range ![Matrix.RootDatum.KacMoodyAlgebra.gen sl2Datum ℚ
      (.H LinearMap.id), Matrix.RootDatum.KacMoodyAlgebra.gen sl2Datum ℚ (.E ()),
      Matrix.RootDatum.KacMoodyAlgebra.gen sl2Datum ℚ (.F ())]) := by
    rw [← kacMoody_sl2_span_eq_top]
    refine Submodule.span_mono ?_
    rintro x (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have h := Module.finrank_eq_card_basis (Module.Basis.mk kacMoody_sl2_linearIndependent hsp)
  rw [h, Fintype.card_fin]

/-- The simply connected root datum of type `A₂`: the weights are `ℤ²`, the coweights are the
dual lattice, the simple roots are the columns of the Cartan matrix and the simple coroots are
the two coordinates. -/
def a2Datum : cartanSl3.RootDatum (Fin 2 → ℤ) (Module.Dual ℤ (Fin 2 → ℤ)) where
  isGeneralizedCartan := Matrix.isGeneralizedCartan_a2
  free_X := inferInstance
  finite_X := inferInstance
  free_Y := inferInstance
  finite_Y := inferInstance
  pairing := LinearMap.id
  isPerfPair := inferInstance
  simpleRoot j i := cartanSl3 i j
  simpleCoroot i := LinearMap.proj i
  injective_simpleRoot := Matrix.isGeneralizedCartan_a2.injective_col
  injective_simpleCoroot := LinearMap.injective_proj_int (Fin 2)
  pairing_simpleCoroot_simpleRoot _ _ := rfl

/-- A functional on `ℤ²` is determined by its values on the two coordinate vectors. -/
lemma dual_apply_fin_two (y : Module.Dual ℤ (Fin 2 → ℤ)) (x : Fin 2 → ℤ) :
    y x = x 0 * y (Pi.single 0 1) + x 1 * y (Pi.single 1 1) := by
  have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hx]
  simp only [map_add, map_smul, smul_eq_mul]

/-- The matrix unit `E₁₂` of `sl₃(ℚ)`. -/
def e1Mat : Matrix (Fin 3) (Fin 3) ℚ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
/-- The matrix unit `E₂₃`. -/
def e2Mat : Matrix (Fin 3) (Fin 3) ℚ := !![0, 0, 0; 0, 0, 1; 0, 0, 0]
/-- The matrix unit `E₂₁`. -/
def f1Mat : Matrix (Fin 3) (Fin 3) ℚ := !![0, 0, 0; 1, 0, 0; 0, 0, 0]
/-- The matrix unit `E₃₂`. -/
def f2Mat : Matrix (Fin 3) (Fin 3) ℚ := !![0, 0, 0; 0, 0, 0; 0, 1, 0]
/-- The diagonal matrix `(1, -1, 0)`. -/
def h1Mat : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 0; 0, -1, 0; 0, 0, 0]
/-- The diagonal matrix `(0, 1, -1)`. -/
def h2Mat : Matrix (Fin 3) (Fin 3) ℚ := !![0, 0, 0; 0, 1, 0; 0, 0, -1]

/-- The assignment `e₁ ↦ E₁₂`, `e₂ ↦ E₂₃`, `f₁ ↦ E₂₁`, `f₂ ↦ E₃₂` and
`h_y ↦ y(ε₁) diag(1, -1, 0) + y(ε₂) diag(0, 1, -1)` on the generators, for the coordinate
vectors `ε₁`, `ε₂` of the weights. -/
def sl3Assign :
    Matrix.RootDatum.KacMoodyGen (Fin 2) (Module.Dual ℤ (Fin 2 → ℤ)) → Matrix (Fin 3) (Fin 3) ℚ
  | .H y => ((y (Pi.single 0 1) : ℤ) : ℚ) • h1Mat + ((y (Pi.single 1 1) : ℤ) : ℚ) • h2Mat
  | .E i => ![e1Mat, e2Mat] i
  | .F i => ![f1Mat, f2Mat] i

lemma sl3Assign_H_E (y : Module.Dual ℤ (Fin 2 → ℤ)) (i : Fin 2) :
    ⁅sl3Assign (.H y), sl3Assign (.E i)⁆ =
      a2Datum.pairing y (a2Datum.simpleRoot i) • sl3Assign (.E i) := by
  have hy : a2Datum.pairing y (a2Datum.simpleRoot i) =
      cartanSl3 0 i * y (Pi.single 0 1) + cartanSl3 1 i * y (Pi.single 1 1) :=
    dual_apply_fin_two y _
  rw [hy]
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [sl3Assign, Ring.lie_def, e1Mat, e2Mat, h1Mat, h2Mat] <;> ring

lemma sl3Assign_H_F (y : Module.Dual ℤ (Fin 2 → ℤ)) (i : Fin 2) :
    ⁅sl3Assign (.H y), sl3Assign (.F i)⁆ =
      -(a2Datum.pairing y (a2Datum.simpleRoot i) • sl3Assign (.F i)) := by
  have hy : a2Datum.pairing y (a2Datum.simpleRoot i) =
      cartanSl3 0 i * y (Pi.single 0 1) + cartanSl3 1 i * y (Pi.single 1 1) :=
    dual_apply_fin_two y _
  rw [hy]
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [sl3Assign, Ring.lie_def, f1Mat, f2Mat, h1Mat, h2Mat] <;> ring

lemma sl3Assign_E_F (i j : Fin 2) :
    ⁅sl3Assign (.E i), sl3Assign (.F j)⁆ =
      if i = j then sl3Assign (.H (a2Datum.simpleCoroot i)) else 0 := by
  ext a b
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [sl3Assign, a2Datum, Ring.lie_def, e1Mat, e2Mat, f1Mat, f2Mat, h1Mat, h2Mat]

lemma sl3Assign_serre_E (i j : Fin 2) (hij : i ≠ j) :
    ⁅sl3Assign (.E i), ⁅sl3Assign (.E i), sl3Assign (.E j)⁆⁆ = 0 := by
  ext a b
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (fin_cases a <;> fin_cases b <;> simp [sl3Assign, Ring.lie_def, e1Mat, e2Mat])

lemma sl3Assign_serre_F (i j : Fin 2) (hij : i ≠ j) :
    ⁅sl3Assign (.F i), ⁅sl3Assign (.F i), sl3Assign (.F j)⁆⁆ = 0 := by
  ext a b
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (fin_cases a <;> fin_cases b <;> simp [sl3Assign, Ring.lie_def, f1Mat, f2Mat])

lemma cartanSl3_toNat (i j : Fin 2) (hij : i ≠ j) : (1 - cartanSl3 i j).toNat = 2 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl

/-- The defining representation of `sl₃` on `ℚ³` kills every relation of the Kac–Moody algebra
of the simply connected root datum of type `A₂`, the Serre relations among them. -/
theorem kacMoody_sl3_defining_rep :
    (LieSubmodule.lieSpan ℚ _ (a2Datum.kacMoodyRelations ℚ) :
        LieIdeal ℚ (FreeLieAlgebra ℚ _)) ≤ (FreeLieAlgebra.lift ℚ sl3Assign).ker := by
  rw [LieSubmodule.lieSpan_le]
  rintro r (⟨y, y', rfl⟩ | ⟨y, y', rfl⟩ | ⟨y, i, rfl⟩ | ⟨y, i, rfl⟩ | ⟨i, j, rfl⟩ |
    ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
  · simp only [SetLike.mem_coe, LieHom.mem_ker]
    simp [sl3Assign, add_smul]
    abel
  · simp only [SetLike.mem_coe, LieHom.mem_ker]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [sl3Assign, Ring.lie_def, h1Mat, h2Mat] <;> ring
  · simp only [SetLike.mem_coe, LieHom.mem_ker, map_sub, LieHom.map_lie, map_zsmul,
      FreeLieAlgebra.lift_of_apply, sl3Assign_H_E, sub_self]
  · simp only [SetLike.mem_coe, LieHom.mem_ker, map_add, LieHom.map_lie, map_zsmul,
      FreeLieAlgebra.lift_of_apply, sl3Assign_H_F, neg_add_cancel]
  · simp only [SetLike.mem_coe, LieHom.mem_ker, map_sub, LieHom.map_lie,
      FreeLieAlgebra.lift_of_apply, sl3Assign_E_F]
    split_ifs <;> simp
  · simp only [SetLike.mem_coe, LieHom.mem_ker, cartanSl3_toNat i j hij, pow_two,
      Module.End.mul_apply, LieAlgebra.ad_apply, LieHom.map_lie, FreeLieAlgebra.lift_of_apply]
    exact sl3Assign_serre_E i j hij
  · simp only [SetLike.mem_coe, LieHom.mem_ker, cartanSl3_toNat i j hij, pow_two,
      Module.End.mul_apply, LieAlgebra.ad_apply, LieHom.map_lie, FreeLieAlgebra.lift_of_apply]
    exact sl3Assign_serre_F i j hij

/-- An element of the free Lie algebra that vanishes in the Kac–Moody algebra of type `A₂`
is killed by the defining representation of `sl₃`. -/
lemma sl3_lift_eq_zero {a : FreeLieAlgebra ℚ (Matrix.RootDatum.KacMoodyGen (Fin 2)
      (Module.Dual ℤ (Fin 2 → ℤ)))}
    (h : (LieSubmodule.Quotient.mk a : a2Datum.KacMoodyAlgebra ℚ) = 0) :
    FreeLieAlgebra.lift ℚ sl3Assign a = 0 :=
  kacMoody_sl3_defining_rep ((LieSubmodule.Quotient.mk_eq_zero (N :=
    (LieSubmodule.lieSpan ℚ _ (a2Datum.kacMoodyRelations ℚ) :
      LieIdeal ℚ (FreeLieAlgebra ℚ _)))).mp h)

/-- In the Kac–Moody algebra of type `A₂` the generators `e₁` and `e₂` do not commute, and
neither do `f₁` and `f₂`: the Serre relations, `ad(e₁)² e₂ = 0` here, do not hold with the
exponent `1`. -/
theorem kacMoody_sl3_E_E_ne_zero :
    ⁅Matrix.RootDatum.KacMoodyAlgebra.gen a2Datum ℚ (.E 0),
      Matrix.RootDatum.KacMoodyAlgebra.gen a2Datum ℚ (.E 1)⁆ ≠ 0 ∧
    ⁅Matrix.RootDatum.KacMoodyAlgebra.gen a2Datum ℚ (.F 0),
      Matrix.RootDatum.KacMoodyAlgebra.gen a2Datum ℚ (.F 1)⁆ ≠ 0 := by
  constructor
  · intro h
    have h1 := sl3_lift_eq_zero h
    have h2 := congrFun (congrFun h1 0) 2
    simp [sl3Assign, Ring.lie_def, e1Mat, e2Mat] at h2
  · intro h
    have h1 := sl3_lift_eq_zero h
    have h2 := congrFun (congrFun h1 2) 0
    simp [sl3Assign, Ring.lie_def, f1Mat, f2Mat] at h2

/-- In the Kac–Moody algebra of type `A₂`: `[e₁, [e₁, e₂]] = 0` and `[e₂, [e₂, e₁]] = 0`. -/
theorem kacMoody_sl3_serre :
    ⁅Matrix.RootDatum.KacMoodyAlgebra.gen a2Datum ℚ (.E 0),
      ⁅Matrix.RootDatum.KacMoodyAlgebra.gen a2Datum ℚ (.E 0),
        Matrix.RootDatum.KacMoodyAlgebra.gen a2Datum ℚ (.E 1)⁆⁆ = 0 ∧
    ⁅Matrix.RootDatum.KacMoodyAlgebra.gen a2Datum ℚ (.E 1),
      ⁅Matrix.RootDatum.KacMoodyAlgebra.gen a2Datum ℚ (.E 1),
        Matrix.RootDatum.KacMoodyAlgebra.gen a2Datum ℚ (.E 0)⁆⁆ = 0 := by
  have h01 := (kacMoody_serre a2Datum ℚ (0 : Fin 2) 1 (by decide)).1
  have h10 := (kacMoody_serre a2Datum ℚ (1 : Fin 2) 0 (by decide)).1
  rw [cartanSl3_toNat _ _ (by decide), pow_two, Module.End.mul_apply, LieAlgebra.ad_apply,
    LieAlgebra.ad_apply] at h01 h10
  exact ⟨h01, h10⟩

/-- In the Kac–Moody algebra of type `A₂`: `[h_{α₁^∨}, e₂] = -e₂`, and `e₂` is not zero: the
coroot `α₁^∨` pairs with the root `α₂` to the entry `a₁₂ = -1` of the Cartan matrix. -/
theorem kacMoody_sl3_H_E :
    ⁅Matrix.RootDatum.KacMoodyAlgebra.gen a2Datum ℚ (.H (a2Datum.simpleCoroot 0)),
      Matrix.RootDatum.KacMoodyAlgebra.gen a2Datum ℚ (.E 1)⁆ =
        -Matrix.RootDatum.KacMoodyAlgebra.gen a2Datum ℚ (.E 1) ∧
    Matrix.RootDatum.KacMoodyAlgebra.gen a2Datum ℚ (.E 1) ≠ 0 := by
  constructor
  · rw [(kacMoody_H_E a2Datum ℚ _ _).1, a2Datum.pairing_simpleCoroot_simpleRoot]
    simp [cartanSl3]
  · intro h
    have h1 := sl3_lift_eq_zero h
    have h2 := congrFun (congrFun h1 1) 2
    simp [sl3Assign, e2Mat] at h2

/-- In the Kac–Moody algebra of type `A₂`: `[e₁, f₂] = 0`, while `[e₁, f₁] = h_{α₁^∨}` is not
zero and differs from `h_{α₂^∨}`. -/
theorem kacMoody_sl3_E_F :
    ⁅Matrix.RootDatum.KacMoodyAlgebra.gen a2Datum ℚ (.E 0),
      Matrix.RootDatum.KacMoodyAlgebra.gen a2Datum ℚ (.F 1)⁆ = 0 ∧
    ⁅Matrix.RootDatum.KacMoodyAlgebra.gen a2Datum ℚ (.E 0),
      Matrix.RootDatum.KacMoodyAlgebra.gen a2Datum ℚ (.F 0)⁆ =
        Matrix.RootDatum.KacMoodyAlgebra.gen a2Datum ℚ (.H (a2Datum.simpleCoroot 0)) ∧
    Matrix.RootDatum.KacMoodyAlgebra.gen a2Datum ℚ (.H (a2Datum.simpleCoroot 0)) ≠ 0 ∧
    Matrix.RootDatum.KacMoodyAlgebra.gen a2Datum ℚ (.H (a2Datum.simpleCoroot 0)) ≠
      Matrix.RootDatum.KacMoodyAlgebra.gen a2Datum ℚ (.H (a2Datum.simpleCoroot 1)) := by
  refine ⟨by rw [kacMoody_E_F]; rfl, by rw [kacMoody_E_F]; rfl, ?_, ?_⟩
  · intro h
    have h1 := sl3_lift_eq_zero h
    have h2 := congrFun (congrFun h1 0) 0
    simp [sl3Assign, a2Datum, h1Mat, h2Mat] at h2
  · intro h
    have h1 := sl3_lift_eq_zero (a := FreeLieAlgebra.of ℚ (.H (a2Datum.simpleCoroot 0)) -
      FreeLieAlgebra.of ℚ (.H (a2Datum.simpleCoroot 1))) (by
        have := sub_eq_zero.mpr h
        exact this)
    have h2 := congrFun (congrFun h1 0) 0
    simp [sl3Assign, a2Datum, h1Mat, h2Mat] at h2

/-- In the Kac–Moody algebra of type `A₂` the Cartan part is a faithful copy of the coweights:
`y ↦ h_y` is injective. -/
theorem kacMoody_sl3_gen_H_injective :
    Function.Injective fun y : Module.Dual ℤ (Fin 2 → ℤ) =>
      Matrix.RootDatum.KacMoodyAlgebra.gen a2Datum ℚ (.H y) := by
  intro y y' h
  have h1 := sl3_lift_eq_zero (a := FreeLieAlgebra.of ℚ (.H y) - FreeLieAlgebra.of ℚ (.H y'))
    (by
      have := sub_eq_zero.mpr h
      exact this)
  have h00 := congrFun (congrFun h1 0) 0
  have h22 := congrFun (congrFun h1 2) 2
  simp only [sl3Assign, map_sub, FreeLieAlgebra.lift_of_apply, h1Mat, h2Mat] at h00 h22
  simp at h00 h22
  have e0 : y (Pi.single 0 1) = y' (Pi.single 0 1) := by
    have : ((y (Pi.single 0 1) : ℤ) : ℚ) = (y' (Pi.single 0 1) : ℤ) := by linarith
    exact_mod_cast this
  have e1 : y (Pi.single 1 1) = y' (Pi.single 1 1) := by
    have : ((y (Pi.single 1 1) : ℤ) : ℚ) = (y' (Pi.single 1 1) : ℤ) := by linarith
    exact_mod_cast this
  refine LinearMap.ext fun x => ?_
  rw [dual_apply_fin_two y x, dual_apply_fin_two y' x, e0, e1]

/-- The simply connected root datum of type `B₂`, for the Cartan matrix with rows `(2, -2)`
and `(-1, 2)`. -/
def b2Datum : cartanB2.RootDatum (Fin 2 → ℤ) (Module.Dual ℤ (Fin 2 → ℤ)) where
  isGeneralizedCartan := Matrix.isGeneralizedCartan_b2
  free_X := inferInstance
  finite_X := inferInstance
  free_Y := inferInstance
  finite_Y := inferInstance
  pairing := LinearMap.id
  isPerfPair := inferInstance
  simpleRoot j i := cartanB2 i j
  simpleCoroot i := LinearMap.proj i
  injective_simpleRoot := Matrix.isGeneralizedCartan_b2.injective_col
  injective_simpleCoroot := LinearMap.injective_proj_int (Fin 2)
  pairing_simpleCoroot_simpleRoot _ _ := rfl

/-- `E₁₂ - E₃₄`, the generator of the short simple root in the Lie algebra of type `B₂`
acting on `ℚ⁴`. -/
def b2E0 : Matrix (Fin 4) (Fin 4) ℚ := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0]
/-- `E₂₃`, the generator of the long simple root. -/
def b2E1 : Matrix (Fin 4) (Fin 4) ℚ := !![0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0]
/-- `E₂₁ - E₄₃`. -/
def b2F0 : Matrix (Fin 4) (Fin 4) ℚ := !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, -1, 0]
/-- `E₃₂`. -/
def b2F1 : Matrix (Fin 4) (Fin 4) ℚ := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0]
/-- The diagonal matrix `(1, -1, 1, -1)`. -/
def b2H0 : Matrix (Fin 4) (Fin 4) ℚ := !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]
/-- The diagonal matrix `(0, 1, -1, 0)`. -/
def b2H1 : Matrix (Fin 4) (Fin 4) ℚ := !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 0]

/-- The assignment of the generators of the Kac–Moody algebra of type `B₂` to matrices of size
`4`: `e₁ ↦ E₁₂ - E₃₄`, `e₂ ↦ E₂₃`, `f₁ ↦ E₂₁ - E₄₃`, `f₂ ↦ E₃₂` and
`h_y ↦ y(ε₁) diag(1, -1, 1, -1) + y(ε₂) diag(0, 1, -1, 0)`. -/
def b2Assign :
    Matrix.RootDatum.KacMoodyGen (Fin 2) (Module.Dual ℤ (Fin 2 → ℤ)) → Matrix (Fin 4) (Fin 4) ℚ
  | .H y => ((y (Pi.single 0 1) : ℤ) : ℚ) • b2H0 + ((y (Pi.single 1 1) : ℤ) : ℚ) • b2H1
  | .E i => ![b2E0, b2E1] i
  | .F i => ![b2F0, b2F1] i

lemma b2Assign_H_E (y : Module.Dual ℤ (Fin 2 → ℤ)) (i : Fin 2) :
    ⁅b2Assign (.H y), b2Assign (.E i)⁆ =
      b2Datum.pairing y (b2Datum.simpleRoot i) • b2Assign (.E i) := by
  have hy : b2Datum.pairing y (b2Datum.simpleRoot i) =
      cartanB2 0 i * y (Pi.single 0 1) + cartanB2 1 i * y (Pi.single 1 1) :=
    dual_apply_fin_two y _
  rw [hy]
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [b2Assign, Ring.lie_def, b2E0, b2E1, b2H0, b2H1] <;> ring

lemma b2Assign_H_F (y : Module.Dual ℤ (Fin 2 → ℤ)) (i : Fin 2) :
    ⁅b2Assign (.H y), b2Assign (.F i)⁆ =
      -(b2Datum.pairing y (b2Datum.simpleRoot i) • b2Assign (.F i)) := by
  have hy : b2Datum.pairing y (b2Datum.simpleRoot i) =
      cartanB2 0 i * y (Pi.single 0 1) + cartanB2 1 i * y (Pi.single 1 1) :=
    dual_apply_fin_two y _
  rw [hy]
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [b2Assign, Ring.lie_def, b2F0, b2F1, b2H0, b2H1] <;> ring

lemma b2Assign_E_F (i j : Fin 2) :
    ⁅b2Assign (.E i), b2Assign (.F j)⁆ =
      if i = j then b2Assign (.H (b2Datum.simpleCoroot i)) else 0 := by
  ext a b
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [b2Assign, b2Datum, Ring.lie_def, b2E0, b2E1, b2F0, b2F1, b2H0, b2H1]

lemma b2Assign_serre_E :
    ⁅b2Assign (.E 0), ⁅b2Assign (.E 0), ⁅b2Assign (.E 0), b2Assign (.E 1)⁆⁆⁆ = 0 ∧
      ⁅b2Assign (.E 1), ⁅b2Assign (.E 1), b2Assign (.E 0)⁆⁆ = 0 := by
  constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [b2Assign, Ring.lie_def, b2E0, b2E1]

lemma b2Assign_serre_F :
    ⁅b2Assign (.F 0), ⁅b2Assign (.F 0), ⁅b2Assign (.F 0), b2Assign (.F 1)⁆⁆⁆ = 0 ∧
      ⁅b2Assign (.F 1), ⁅b2Assign (.F 1), b2Assign (.F 0)⁆⁆ = 0 := by
  constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [b2Assign, Ring.lie_def, b2F0, b2F1]

/-- These matrices of size `4` kill every relation of the Kac–Moody algebra of the simply
connected root datum of type `B₂`, the Serre relations with the exponents `3` and `2` among
them. -/
theorem kacMoody_b2_rep :
    (LieSubmodule.lieSpan ℚ _ (b2Datum.kacMoodyRelations ℚ) :
        LieIdeal ℚ (FreeLieAlgebra ℚ _)) ≤ (FreeLieAlgebra.lift ℚ b2Assign).ker := by
  rw [LieSubmodule.lieSpan_le]
  rintro r (⟨y, y', rfl⟩ | ⟨y, y', rfl⟩ | ⟨y, i, rfl⟩ | ⟨y, i, rfl⟩ | ⟨i, j, rfl⟩ |
    ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
  · simp only [SetLike.mem_coe, LieHom.mem_ker]
    simp [b2Assign, add_smul]
    abel
  · simp only [SetLike.mem_coe, LieHom.mem_ker]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [b2Assign, Ring.lie_def, b2H0, b2H1] <;> ring
  · simp only [SetLike.mem_coe, LieHom.mem_ker, map_sub, LieHom.map_lie, map_zsmul,
      FreeLieAlgebra.lift_of_apply, b2Assign_H_E, sub_self]
  · simp only [SetLike.mem_coe, LieHom.mem_ker, map_add, LieHom.map_lie, map_zsmul,
      FreeLieAlgebra.lift_of_apply, b2Assign_H_F, neg_add_cancel]
  · simp only [SetLike.mem_coe, LieHom.mem_ker, map_sub, LieHom.map_lie,
      FreeLieAlgebra.lift_of_apply, b2Assign_E_F]
    split_ifs <;> simp
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · have h3 : (1 - cartanB2 0 1).toNat = 3 := rfl
      simp only [SetLike.mem_coe, LieHom.mem_ker, Fin.zero_eta, Fin.mk_one, h3, pow_succ,
        pow_zero, one_mul, Module.End.mul_apply, LieAlgebra.ad_apply, LieHom.map_lie,
        FreeLieAlgebra.lift_of_apply]
      exact b2Assign_serre_E.1
    · have h2 : (1 - cartanB2 1 0).toNat = 2 := rfl
      simp only [SetLike.mem_coe, LieHom.mem_ker, Fin.zero_eta, Fin.mk_one, h2, pow_succ,
        pow_zero, one_mul, Module.End.mul_apply, LieAlgebra.ad_apply, LieHom.map_lie,
        FreeLieAlgebra.lift_of_apply]
      exact b2Assign_serre_E.2
    · exact absurd rfl hij
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · have h3 : (1 - cartanB2 0 1).toNat = 3 := rfl
      simp only [SetLike.mem_coe, LieHom.mem_ker, Fin.zero_eta, Fin.mk_one, h3, pow_succ,
        pow_zero, one_mul, Module.End.mul_apply, LieAlgebra.ad_apply, LieHom.map_lie,
        FreeLieAlgebra.lift_of_apply]
      exact b2Assign_serre_F.1
    · have h2 : (1 - cartanB2 1 0).toNat = 2 := rfl
      simp only [SetLike.mem_coe, LieHom.mem_ker, Fin.zero_eta, Fin.mk_one, h2, pow_succ,
        pow_zero, one_mul, Module.End.mul_apply, LieAlgebra.ad_apply, LieHom.map_lie,
        FreeLieAlgebra.lift_of_apply]
      exact b2Assign_serre_F.2
    · exact absurd rfl hij

/-- An element of the free Lie algebra that vanishes in the Kac–Moody algebra of type `B₂`
is killed by the representation on `ℚ⁴`. -/
lemma b2_lift_eq_zero {a : FreeLieAlgebra ℚ (Matrix.RootDatum.KacMoodyGen (Fin 2)
      (Module.Dual ℤ (Fin 2 → ℤ)))}
    (h : (LieSubmodule.Quotient.mk a : b2Datum.KacMoodyAlgebra ℚ) = 0) :
    FreeLieAlgebra.lift ℚ b2Assign a = 0 :=
  kacMoody_b2_rep ((LieSubmodule.Quotient.mk_eq_zero (N :=
    (LieSubmodule.lieSpan ℚ _ (b2Datum.kacMoodyRelations ℚ) :
      LieIdeal ℚ (FreeLieAlgebra ℚ _)))).mp h)

/-- The Serre relations of type `B₂`, for the Cartan matrix with `a₁₂ = -2` and `a₂₁ = -1`,
are sharp in the Kac–Moody algebra: `ad(e₁)³ e₂ = 0` while `ad(e₁)² e₂ ≠ 0`, and
`ad(e₂)² e₁ = 0` while `[e₂, e₁] ≠ 0`.  So the exponent of `ad(e_i)` on `e_j` is `1 - a_ij`,
with the index of the acting generator first. -/
theorem kacMoody_b2_serre_sharp :
    ⁅Matrix.RootDatum.KacMoodyAlgebra.gen b2Datum ℚ (.E 0),
      ⁅Matrix.RootDatum.KacMoodyAlgebra.gen b2Datum ℚ (.E 0),
        ⁅Matrix.RootDatum.KacMoodyAlgebra.gen b2Datum ℚ (.E 0),
          Matrix.RootDatum.KacMoodyAlgebra.gen b2Datum ℚ (.E 1)⁆⁆⁆ = 0 ∧
    ⁅Matrix.RootDatum.KacMoodyAlgebra.gen b2Datum ℚ (.E 0),
      ⁅Matrix.RootDatum.KacMoodyAlgebra.gen b2Datum ℚ (.E 0),
        Matrix.RootDatum.KacMoodyAlgebra.gen b2Datum ℚ (.E 1)⁆⁆ ≠ 0 ∧
    ⁅Matrix.RootDatum.KacMoodyAlgebra.gen b2Datum ℚ (.E 1),
      ⁅Matrix.RootDatum.KacMoodyAlgebra.gen b2Datum ℚ (.E 1),
        Matrix.RootDatum.KacMoodyAlgebra.gen b2Datum ℚ (.E 0)⁆⁆ = 0 ∧
    ⁅Matrix.RootDatum.KacMoodyAlgebra.gen b2Datum ℚ (.E 1),
      Matrix.RootDatum.KacMoodyAlgebra.gen b2Datum ℚ (.E 0)⁆ ≠ 0 := by
  have h01 := (kacMoody_serre b2Datum ℚ (0 : Fin 2) 1 (by decide)).1
  have h10 := (kacMoody_serre b2Datum ℚ (1 : Fin 2) 0 (by decide)).1
  have h3 : (1 - cartanB2 0 1).toNat = 3 := rfl
  have h2 : (1 - cartanB2 1 0).toNat = 2 := rfl
  rw [h3] at h01
  rw [h2] at h10
  simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, LieAlgebra.ad_apply] at h01 h10
  refine ⟨h01, ?_, h10, ?_⟩
  · intro h
    have h1 := b2_lift_eq_zero h
    have h2 := congrFun (congrFun h1 0) 3
    simp [b2Assign, Ring.lie_def, b2E0, b2E1] at h2
  · intro h
    have h1 := b2_lift_eq_zero h
    have h2 := congrFun (congrFun h1 0) 2
    simp [b2Assign, Ring.lie_def, b2E0, b2E1] at h2

end QuantumGroup.Sanity
