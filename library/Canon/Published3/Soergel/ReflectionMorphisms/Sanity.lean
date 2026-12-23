import Canon.Lemmas.Soergel.PolynomialAction
import Canon.Published3.Soergel.ReflectionMorphisms

/-!
# Tests for the morphisms between `B_s ⊗ X` and `X`

* The values on pure tensors.
* For `X = R` they are the differentials of the Rouquier complexes of `s` and of its inverse.
* Both are homomorphisms of bimodules of degree one that commute with the differentials.
* The multiplication morphism is onto.
* The composite `X → B_s ⊗ X → X` is multiplication by `2 α_s`.
-/

namespace Published3

namespace Soergel

namespace ReflectionMorphismsTests

open MvPolynomial _root_.Soergel _root_.Soergel.BimoduleComplex

open scoped TensorProduct

variable {k : Type} [Field k] {n : ℕ} {B : Type*} {W : CoxeterMatrix B}
  (P : W.Realization k (Fin n → k)) (s : B) (X : BimoduleComplex k n)

/-- The multiplication morphism sends `p ⊗ q ⊗ x` to `p q x`. -/
theorem multiplicationMorphism_tmul (p q : MvPolynomial (Fin n) k) (x : X.carrier) :
    multiplicationMorphism k P s X (tmul (reflectionBimodule k P s) X
      (p ⊗ₜ[fixedPoly (rootReflection k P s)] q) x) = lact X (p * q) x :=
  rfl

/-- The multiplication morphism is onto. -/
theorem surjective_multiplicationMorphism :
    Function.Surjective (multiplicationMorphism k P s X) := fun x =>
  ⟨tmul (reflectionBimodule k P s) X
    ((1 : MvPolynomial (Fin n) k) ⊗ₜ[fixedPoly (rootReflection k P s)] 1) x, by
      rw [multiplicationMorphism_tmul, mul_one, map_one, Module.End.one_apply]⟩

/-- The multiplication morphism is a homomorphism of bimodules of degree one. -/
theorem isBimodHom_multiplicationMorphism :
    IsBimodHom ((reflectionBimodule k P s).tensor X) X 1 0 (multiplicationMorphism k P s X) := by
  have h : IsBimodHom (reflectionBimodule k P s) (regular k n) 1 0 (reflectionMul k P s) :=
    { xl := fun i => LinearMap.congr_fun ((reflectionMul_isHom k P s).1 i)
      xr := fun i => LinearMap.congr_fun ((reflectionMul_isHom k P s).2.1 i)
      mem := fun a b t ht => by
        have h := (reflectionMul_isHom k P s).2.2 a b t ht
        change _ ∈ (regular k n).piece (a - -1) (b + 1 - 1) at h
        rwa [sub_neg_eq_add, add_sub_cancel_right, ← add_zero b] at h }
  exact ((IsBimodHom.symm _ (leftUnitEquiv_isBimodHom X)).comp
    (h.tensorMap (IsBimodHom.id X))).congr_deg (by ring) (by ring)

/-- In `B_s ⊗ X` the differential is that of `X`, without a sign. -/
theorem tensor_d_reflectionBimodule (t : (reflectionBimodule k P s).carrier) (x : X.carrier) :
    ((reflectionBimodule k P s).tensor X).d (tmul (reflectionBimodule k P s) X t x) =
      tmul (reflectionBimodule k P s) X t (X.d x) := by
  have hs : (reflectionBimodule k P s).sign = LinearMap.id := by
    refine Internal.ext_of_isInternal (fun p : ℤ × ℤ => (reflectionBimodule k P s).piece p.1 p.2)
      (reflectionBimodule k P s).isInternal ?_
    rintro ⟨a, b⟩ m hm
    rw [(reflectionBimodule k P s).sign_of_mem hm, LinearMap.id_apply]
    by_cases hb : b = 0
    · rw [hb, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul]
    · have h : (reflectionBimodule k P s).piece a b = ⊥ := if_neg hb
      rw [h, Submodule.mem_bot] at hm
      rw [hm, smul_zero]
  have hd : (reflectionBimodule k P s).d t = 0 := rfl
  rw [tensor_d_tmul, hs, hd, zero_tmul, zero_add, LinearMap.id_apply]

/-- The multiplication morphism commutes with the differentials. -/
theorem multiplicationMorphism_d (t : ((reflectionBimodule k P s).tensor X).carrier) :
    multiplicationMorphism k P s X (((reflectionBimodule k P s).tensor X).d t) =
      X.d (multiplicationMorphism k P s X t) := by
  induction t using tensor_induction with
  | tmul b x =>
    rw [tensor_d_reflectionBimodule]
    exact (comp_lact X X X.d X.d_xl_apply _ x).symm
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The action of a polynomial on the unit of `R`. -/
theorem lact_ofPoly_one (p : MvPolynomial (Fin n) k) :
    lact (regular k n) p (ofPoly 1) = ofPoly p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [lact_C, ofPoly_C]
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, map_add]
  | mul_X p i hp => rw [mul_comm, lact_X_mul, hp, regular_xl_ofPoly]

/-- For `X = R` the multiplication morphism is the differential of the Rouquier complex of `s`. -/
theorem cartanPositive_d (t : (reflectionBimodule k P s).carrier) (f : (regular k n).carrier) :
    (cartanPositive k P s).d (t, f) = (0, multiplicationMorphism k P s (regular k n)
      (rightUnitEquiv (reflectionBimodule k P s) t)) :=
  Prod.ext rfl (((congrArg (reflectionMul k P s t + ·)
    (LinearMap.congr_fun (shift_d_eq_zero (regular k n) (-1) 1 rfl) f)).trans
      (add_zero _)).trans (lact_ofPoly_one (reflectionMul k P s t)).symm)

variable [CharZero k]

/-- For `X = R` the adjoint morphism is the differential of the Rouquier complex of the inverse of
`s`. -/
theorem cartanNegative_d (f : (regular k n).carrier) (t : (reflectionBimodule k P s).carrier) :
    rightUnitEquiv (reflectionBimodule k P s) ((cartanNegative k P s).d (f, t)).2 =
      adjointMorphism k P s (regular k n) f := by
  have h : ((cartanNegative k P s).d (f, t)).2 =
      ract (reflectionBimodule k P s) f (reflectionUnit k P s 1) :=
    ((add_zero _).trans (congrArg (reflectionUnit k P s) (lact_ofPoly_one f).symm)).trans
      (comp_ract (regular k n) (reflectionBimodule k P s) (reflectionUnit k P s)
        (fun i => LinearMap.congr_fun ((reflectionUnit_isHom k P s).2.1 i)) f (ofPoly 1))
  rw [h]
  exact (tmul_regular (reflectionBimodule k P s) (reflectionUnit k P s 1) f).symm

/-- The adjoint morphism sends `x` to `(α_s ⊗ 1 + 1 ⊗ α_s) ⊗ x`. -/
theorem adjointMorphism_apply (x : X.carrier) :
    adjointMorphism k P s X x = tmul (reflectionBimodule k P s) X
      (rootPoly k P s ⊗ₜ[fixedPoly (rootReflection k P s)] 1 + 1 ⊗ₜ rootPoly k P s) x :=
  congrArg (fun t => tmul (reflectionBimodule k P s) X t x) (one_mul (rootUnitElement k P s))

/-- The adjoint morphism is a homomorphism of bimodules of degree one. -/
theorem isBimodHom_adjointMorphism :
    IsBimodHom X ((reflectionBimodule k P s).tensor X) 1 0 (adjointMorphism k P s X) := by
  have h : IsBimodHom (regular k n) (reflectionBimodule k P s) 1 0 (reflectionUnit k P s) :=
    { xl := fun i => LinearMap.congr_fun ((reflectionUnit_isHom k P s).1 i)
      xr := fun i => LinearMap.congr_fun ((reflectionUnit_isHom k P s).2.1 i)
      mem := fun a b t ht => by
        have h := (reflectionUnit_isHom k P s).2.2 (a + 1) (b - 1) t
        change t ∈ (regular k n).piece (a + 1 - 1) (b - 1 - -1) → _ at h
        rw [add_sub_cancel_right, sub_neg_eq_add, sub_add_cancel] at h
        exact (add_zero b).symm ▸ h ht }
  exact ((h.tensorMap (IsBimodHom.id X)).comp (leftUnitEquiv_isBimodHom X)).congr_deg (by ring)
    (by ring)

/-- The adjoint morphism commutes with the differentials. -/
theorem adjointMorphism_d (x : X.carrier) :
    adjointMorphism k P s X (X.d x) =
      ((reflectionBimodule k P s).tensor X).d (adjointMorphism k P s X x) := by
  rw [adjointMorphism_apply, adjointMorphism_apply, tensor_d_reflectionBimodule]

/-- The composite of the two morphisms is multiplication by twice the root. -/
theorem multiplicationMorphism_adjointMorphism (x : X.carrier) :
    multiplicationMorphism k P s X (adjointMorphism k P s X x) = lact X (2 * rootPoly k P s) x := by
  have h : reflectionMul k P s (rootPoly k P s ⊗ₜ 1 + 1 ⊗ₜ rootPoly k P s) =
      2 * rootPoly k P s := by
    refine (map_add (reflectionMul k P s) _ _).trans ?_
    change rootPoly k P s * 1 + 1 * rootPoly k P s = _
    rw [mul_one, one_mul, two_mul]
  rw [adjointMorphism_apply]
  exact congrArg (fun p => lact X p x) h

end ReflectionMorphismsTests

end Soergel

end Published3
