/-
Tests for the Lie algebra of type `G₂`.
-/
import Canon.Lemmas.LieSuper.GThree
import Canon.Published2.Octonion.CrossProduct.Sanity
import Canon.Published2.Octonion.GTwo

/-!
# Tests for the Lie algebra of type `G₂`

The dimensions 14 and 7; the elements are the skew-symmetric derivations of the cross product, and
not every skew-symmetric matrix is one; the inner derivations by the product of the octonions, their
equivariance, and that they span `G₂`.
-/

namespace Published2.Octonion.GTwoSanity

open Matrix CrossProductSanity

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K]

/-- Property. The elements of `G₂` are the skew-symmetric matrices that are derivations of the cross
product. -/
theorem mem_gTwo_iff (X : Matrix (Fin 7) (Fin 7) K) : X ∈ gTwo K ↔
    Xᵀ = -X ∧ ∀ u v, X *ᵥ cross K u v = cross K (X *ᵥ u) v + cross K u (X *ᵥ v) :=
  Iff.rfl

/-- Value. The dimension of `G₂` is 14. -/
theorem finrank_gTwo [CharZero K] : Module.finrank K (gTwo K) = 14 :=
  LieSuperalgebraB.finrank_gTwoSubmodule K

/-- Non-example. The rotation of the plane of the first two imaginary units is skew-symmetric, but
it is no element of `G₂`. -/
theorem rotation_notMem_gTwo :
    (single 0 1 1 - single 1 0 1 : Matrix (Fin 7) (Fin 7) ℚ) ∉ gTwo ℚ := by
  intro h
  have h1 := congrFun (((mem_gTwo_iff _).1 h).2 (Pi.single 0 1) (Pi.single 3 1)) 5
  rw [cross_eq, cross_eq, cross_eq] at h1
  simp [sub_mulVec, single_mulVec] at h1

/-- Value. The representation maps a matrix to the linear map `v ↦ Xv`. -/
theorem gTwoRep_apply (X : gTwo K) (v : Fin 7 → K) :
    gTwoRep K X v = (X : Matrix (Fin 7) (Fin 7) K) *ᵥ v := rfl

/-- Property. The representation is faithful. -/
theorem gTwoRep_injective : Function.Injective (gTwoRep K) := by
  intro X Y h
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  have h1 := congrFun (LinearMap.congr_fun h (Pi.single b 1)) a
  rw [gTwoRep_apply, gTwoRep_apply] at h1
  simpa using h1

/-- Value. The inner derivation by the cross product:
`D(s, t)x = (s × t) × x + 3s × (t × x) + 3⟨s, t⟩x - 3⟨t, x⟩s`. -/
theorem innerDerivation_apply (s t x : Fin 7 → K) :
    gTwoRep K (innerDerivation K s t) x =
      cross K (cross K s t) x + (3 : K) • cross K s (cross K t x) + (3 * s ⬝ᵥ t) • x -
        (3 * t ⬝ᵥ x) • s := by
  let f : (Fin 7 → K) →ₗ[K] (Fin 7 → K) :=
    cross K (cross K s t) + (3 : K) • (cross K s ∘ₗ cross K t) + (3 * s ⬝ᵥ t) • LinearMap.id -
      (3 : K) • (dotProductBilin K K t).smulRight s
  have hf : gTwoRep K (innerDerivation K s t) = f := by
    refine LinearMap.pi_ext' fun b => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, LinearMap.single_apply]
    rw [gTwoRep_apply, mulVec_single_one]
    have h : (innerDerivation K s t : Matrix (Fin 7) (Fin 7) K).col b =
        cross K (cross K s t) (Pi.single b 1) + (3 : K) • cross K s (cross K t (Pi.single b 1)) +
          (3 * s ⬝ᵥ t) • Pi.single b 1 - (3 * t b) • s := rfl
    rw [h]
    simp [f, mul_smul]
  rw [hf]
  simp [f, mul_smul]

/-- Value. The inner derivation `D(e₁, e₂)` maps `e₁` to `4e₂`. -/
theorem innerDerivation_single :
    gTwoRep ℚ (innerDerivation ℚ (Pi.single 0 1) (Pi.single 1 1)) (Pi.single 0 1) =
      Pi.single 1 4 := by
  rw [innerDerivation_apply, cross_eq, cross_eq, cross_eq, cross_eq]
  ext a
  fin_cases a <;> simp
  norm_num

/-- Value. By the product of the octonions the inner derivation of two imaginary octonions is
`D(s, t)x = [[s, t], x] - 3((st)x - s(tx))`. -/
theorem innerDerivation_octMul (s t x : Quaternion K × Quaternion K) (hs : s.1.re = 0)
    (ht : t.1.re = 0) (hx : x.1.re = 0) :
    gTwoRep K (innerDerivation K (im s) (im t)) (im x) =
      im (octMul (octMul s t - octMul t s) x - octMul x (octMul s t - octMul t s)) -
        (3 : K) • (im (octMul (octMul s t) x) - im (octMul s (octMul t x))) := by
  have him : ∀ p q : Quaternion K × Quaternion K, im (p - q) = im p - im q := fun p q => by
    ext a
    fin_cases a <;> simp [im]
  have hanti : ∀ u v : Fin 7 → K, cross K v u = -cross K u v := fun u v => by
    have h := cross_self (u + v)
    simp only [map_add, LinearMap.add_apply, cross_self, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hre : (octMul s t - octMul t s).1.re = 0 := by
    simp [re_octMul, hs, ht, dotProduct_comm (im t)]
  rw [innerDerivation_apply]
  simp only [him, im_octMul, re_octMul, hre, hs, ht, hx, zero_smul, zero_mul, zero_add, zero_sub,
    map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, hanti (im s) (im t),
    hanti (cross K (im s) (im t)) (im x)]
  module
/-- Property. The inner derivation is alternating. -/
theorem innerDerivation_self (s : Fin 7 → K) : innerDerivation K s s = 0 := by
  refine gTwoRep_injective (LinearMap.ext fun x => ?_)
  rw [innerDerivation_apply, cross_self, cross_cross, map_zero]
  simp only [map_zero, LinearMap.zero_apply]
  module

/-- Property. The inner derivations are equivariant. -/
theorem lie_innerDerivation (X : gTwo K) (s t : Fin 7 → K) :
    ⁅X, innerDerivation K s t⁆ =
      innerDerivation K (gTwoRep K X s) t + innerDerivation K s (gTwoRep K X t) :=
  Subtype.ext (LieSuperalgebraB.mul_octDerivation_sub X.2 s t)

/-- Property. In characteristic zero the inner derivations span `G₂`. -/
theorem span_innerDerivation [CharZero K] :
    Submodule.span K (Set.range fun p : (Fin 7 → K) × (Fin 7 → K) =>
      innerDerivation K p.1 p.2) = ⊤ := by
  refine eq_top_iff.2 fun X _ => ?_
  have h : (12 : K) • X =
      ∑ p, innerDerivation K (Pi.single p 1) (gTwoRep K X (Pi.single p 1)) := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    exact (LieSuperalgebraB.sum_octDerivation_single X.2).symm
  have h2 : (12 : K) • X ∈ Submodule.span K (Set.range fun p : (Fin 7 → K) × (Fin 7 → K) =>
      innerDerivation K p.1 p.2) := by
    rw [h]
    exact sum_mem fun p _ => Submodule.subset_span ⟨(_, _), rfl⟩
  have h3 := Submodule.smul_mem _ (12 : K)⁻¹ h2
  rwa [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul] at h3

end Published2.Octonion.GTwoSanity
