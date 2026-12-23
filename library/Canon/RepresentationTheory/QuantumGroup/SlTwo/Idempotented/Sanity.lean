import Canon.RepresentationTheory.QuantumGroup.SlTwo.Idempotented
import Canon.RepresentationTheory.QuantumGroup.SlTwo.SigmaAntiautomorphism
import Canon.RepresentationTheory.QuantumGroup.SlTwo.TauAntiautomorphism
import Canon.Lemmas.QuantumGroup.BarField
import Canon.Lemmas.QuantumGroup.RatFuncInv
import Canon.Lemmas.QuantumGroup.Uqsl2Relations
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# Tests for the datum of `sl₂` and for semilinear (anti)automorphisms

The datum has simple root `2` and pairing `⟨α^∨, n⟩ = n`, with symmetriser `1`, The maps `σ` and `τ` of
`U_q(sl₂)` and the identity are twisted (anti)automorphisms; the identity is none that reverses
products, and only the exponents `1` and `-1` occur.
-/

namespace QuantumGroup.IdempotentedSanity

noncomputable section

open Matrix.RootDatum

/-- The datum of `sl₂`: the simple root is `2` and the coroot pairs with `n` to `n`. -/
theorem sl2RootDatum_values :
    sl2WeightDatum.simpleRoot () = 2 ∧
      ∀ n : ℤ, sl2WeightDatum.pairing (sl2WeightDatum.simpleCoroot ()) n = n :=
  ⟨rfl, fun _ => rfl⟩

/-- The Cartan matrix of `sl₂` is symmetric already: its symmetriser is `1`, so the parameter
of the generator is `q` itself. -/
theorem sl2Symmetriser_value : sl2Symmetriser () = 1 := rfl

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra (RatFunc k) A] {ε : ℤ}

/-- A twisted antiautomorphism reverses products. -/
theorem mul_anti (φ : SemilinearBijection k A true ε) (x y : A) :
    φ.toFun (x * y) = φ.toFun y * φ.toFun x := by
  simpa using φ.map_mul' x y

/-- A twisted automorphism keeps products. -/
theorem mul_not_anti (φ : SemilinearBijection k A false ε) (x y : A) :
    φ.toFun (x * y) = φ.toFun x * φ.toFun y := by
  simpa using φ.map_mul' x y

/-- Multiplication by `q` becomes multiplication by `q^ε`. -/
theorem map_smul_X {anti : Bool} (φ : SemilinearBijection k A anti ε) (x : A) :
    φ.toFun ((RatFunc.X : RatFunc k) • x) = (RatFunc.X : RatFunc k) ^ ε • φ.toFun x := by
  rw [φ.map_smul', φ.scalarMap_X]

/-- A twisted map over `q ↦ q` has the identity of `k(q)` as its map of scalars: a ring map of
`k(q)` that fixes the constants and `q` is the identity. -/
theorem twistedEquiv_scalarMap_of_one {A : Type*} [Ring A] [Algebra (RatFunc k) A] {anti : Bool}
    (φ : SemilinearBijection k A anti 1) : φ.scalarMap = RingEquiv.refl (RatFunc k) := by
  have hP : (φ.scalarMap : RatFunc k →+* RatFunc k).comp
      (algebraMap (Polynomial k) (RatFunc k)) =
      (RingEquiv.refl (RatFunc k) : RatFunc k →+* RatFunc k).comp
        (algebraMap (Polynomial k) (RatFunc k)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simpa [RatFunc.algebraMap_C] using φ.scalarMap_C a
    · simpa [RatFunc.algebraMap_X] using φ.scalarMap_X
  have h := IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k)) hP
  exact RingEquiv.ext fun x => DFunLike.congr_fun h x

/-- At `ε = -1` the automorphism of `k(q)` is the bar involution: it fixes `k`, sends
`q ↦ q⁻¹`, and is its own inverse.
-/
theorem twistedEquiv_scalarMap_bar {A : Type*} [Ring A] [Algebra (RatFunc k) A] {anti : Bool}
    (φ : SemilinearBijection k A anti (-1)) :
    (∀ a : k, φ.scalarMap (RatFunc.C a) = RatFunc.C a) ∧
      φ.scalarMap RatFunc.X = RatFunc.X⁻¹ ∧ ∀ c, φ.scalarMap (φ.scalarMap c) = c := by
  have hX : φ.scalarMap RatFunc.X = RatFunc.X⁻¹ := by rw [φ.scalarMap_X, zpow_neg, zpow_one]
  refine ⟨φ.scalarMap_C, hX, fun c => ?_⟩
  have hP : ((φ.scalarMap.trans φ.scalarMap : RatFunc k ≃+* RatFunc k) :
      RatFunc k →+* RatFunc k).comp (algebraMap (Polynomial k) (RatFunc k)) =
      (RingEquiv.refl (RatFunc k) : RatFunc k →+* RatFunc k).comp
        (algebraMap (Polynomial k) (RatFunc k)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [RatFunc.algebraMap_C, φ.scalarMap_C]
    · simp [RatFunc.algebraMap_X, hX, map_inv₀]
  exact DFunLike.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k)) hP) c

/-- For `ε ∉ {1, -1}` the structure has no term: an automorphism `s` of `k(q)` with `q ↦ q^ε`
would give `y = s⁻¹(q)` with `y^ε = q`, while the degree of `q` is `1`, not a multiple of `ε`.
-/
theorem twistedEquiv_isEmpty {A : Type*} [Ring A] [Algebra (RatFunc k) A] {anti : Bool} {ε : ℤ}
    (h1 : ε ≠ 1) (h2 : ε ≠ -1) : IsEmpty (SemilinearBijection k A anti ε) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨y, hsy⟩ : ∃ y, φ.scalarMap y = RatFunc.X := ⟨_, φ.scalarMap.apply_symm_apply _⟩
  have hy0 : y ≠ 0 := fun h => RatFunc.X_ne_zero (K := k) (by rw [← hsy, h, map_zero])
  have hpow : y ^ ε = RatFunc.X := by
    apply φ.scalarMap.injective
    rw [map_zpow₀, hsy, φ.scalarMap_X]
  have hdeg : ∀ n : ℕ, RatFunc.intDegree (y ^ n) = n * RatFunc.intDegree y := by
    intro n
    induction n with
    | zero => rw [pow_zero, RatFunc.intDegree_one, Nat.cast_zero, zero_mul]
    | succ n ih =>
      rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hy0) hy0, ih]
      push_cast
      ring
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg ε
  · rw [zpow_natCast] at hpow
    have h := congrArg RatFunc.intDegree hpow
    rw [hdeg, RatFunc.intDegree_X] at h
    exact h1 (Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg n) h)
  · rw [zpow_neg, zpow_natCast] at hpow
    have h := congrArg RatFunc.intDegree hpow
    rw [RatFunc.intDegree_inv, hdeg, RatFunc.intDegree_X] at h
    have h' : (n : ℤ) * -RatFunc.intDegree y = 1 := by linarith
    exact h2 (by rw [Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg n) h'])

section Examples

/-- Example: the antiautomorphism `σ` of `U_q(sl₂)`. -/
def sigmaEquiv : SemilinearBijection ℚ (Uqsl2 Uqsl2.indeterminate) true 1 where
  toFun x := (Uqsl2.sigma Uqsl2.indeterminate x).unop
  invFun x := (Uqsl2.sigma Uqsl2.indeterminate x).unop
  left_inv := Uqsl2.sigmaHom_sigmaHom _
  right_inv := Uqsl2.sigmaHom_sigmaHom _
  map_add' x y := by rw [map_add, MulOpposite.unop_add]
  scalarMap := RingEquiv.refl _
  scalarMap_C _ := rfl
  scalarMap_X := (zpow_one _).symm
  map_smul' c x := by
    change (Uqsl2.sigma _ (c • x)).unop = c • (Uqsl2.sigma _ x).unop
    rw [map_smul, MulOpposite.unop_smul]
  map_mul' x y := by
    change (Uqsl2.sigma _ (x * y)).unop = if true then _ else _
    rw [map_mul, MulOpposite.unop_mul, if_pos rfl]

/-- Example: the identity is a linear automorphism. -/
theorem exists_twistedEquiv_id :
    ∃ φ : SemilinearBijection ℚ (Uqsl2 Uqsl2.indeterminate) false 1, φ.toFun = id :=
  ⟨{ AddEquiv.refl (Uqsl2 Uqsl2.indeterminate) with
     scalarMap := RingEquiv.refl _
     scalarMap_C := fun _ => rfl
     scalarMap_X := (zpow_one _).symm
     map_smul' := fun _ _ => rfl
     map_mul' := fun _ _ => rfl }, rfl⟩

/-- Example: the antilinear antiautomorphism `τ` has exponent `-1`. -/
theorem exists_twistedEquiv_tau :
    ∃ φ : SemilinearBijection ℚ (Uqsl2 Uqsl2.indeterminate) true (-1), φ.toFun = Uqsl2.tau :=
  have hτ := Uqsl2.existsUnique_isTauAntiautomorphism.choose_spec.1
  ⟨{ toFun := Uqsl2.tau
     invFun := (Equiv.ofBijective _ hτ.bijective).symm
     left_inv := (Equiv.ofBijective _ hτ.bijective).left_inv
     right_inv := (Equiv.ofBijective _ hτ.bijective).right_inv
     map_add' := hτ.map_add
     scalarMap := RingEquiv.ofRingHom ratFuncBar ratFuncBar
       (RingHom.ext ratFuncBar_ratFuncBar) (RingHom.ext ratFuncBar_ratFuncBar)
     scalarMap_C := ratFuncBar_C
     scalarMap_X := ratFuncBar_X.trans (zpow_neg_one _).symm
     map_smul' := hτ.map_smul
     map_mul' := fun x y => (hτ.map_mul x y).trans (if_pos rfl).symm }, rfl⟩

/-- What fails: the identity of `U_q(sl₂)` does not reverse products. -/
theorem not_exists_twistedEquiv_id_anti :
    ¬ ∃ φ : SemilinearBijection ℚ (Uqsl2 Uqsl2.indeterminate) true 1, φ.toFun = id := by
  rintro ⟨φ, hφ⟩
  have h := mul_anti φ (UqAt.gen _ 1 Uqsl2.indeterminate (.E ()))
    (UqAt.gen _ 1 Uqsl2.indeterminate (.F ()))
  rw [hφ] at h
  have hM := congrArg (fun M => M 0 0)
    (congrArg (Uqsl2.standardMatrixHom Uqsl2.indeterminate) h)
  simp [Uqsl2.standardMatrixHom_gen, Uqsl2.standardMatrix] at hM

/-- What fails: the identity of `U_q(sl₂)` is not antilinear, as `q ≠ q⁻¹`. -/
theorem not_exists_twistedEquiv_id_neg_one :
    ¬ ∃ φ : SemilinearBijection ℚ (Uqsl2 Uqsl2.indeterminate) false (-1), φ.toFun = id := by
  rintro ⟨φ, hφ⟩
  have h := map_smul_X φ 1
  rw [hφ, zpow_neg_one] at h
  have hM := congrArg (fun M => M 0 0)
    (congrArg (Uqsl2.standardMatrixHom Uqsl2.indeterminate) h)
  simp at hM
  refine ratFunc_X_pow_ne_one (n := 2) two_ne_zero ?_
  rw [sq]
  nth_rewrite 2 [hM]
  exact mul_inv_cancel₀ RatFunc.X_ne_zero

end Examples

end

end QuantumGroup.IdempotentedSanity
