import Canon.Lemmas.Links2.FrobeniusExtension.Duality
import Canon.Lemmas.Links2.FrobeniusExtension.Examples
import Canon.Published2.FrobeniusExtension.Coevaluation

/-!
# Tests for the coevaluation of a Frobenius extension
-/

namespace Published2.CoevaluationTests

open CategoryTheory TensorProduct ModuleCat.Algebra Subfactor FrobeniusSystem

universe w u

variable {k : Type w} [CommRing k] {S A : Type u} [Ring S] [Ring A] [Algebra k S] [Algebra k A]
  {f : S →ₐ[k] A} (F F' : FrobeniusSystem f)

/-- The value of the coevaluation at `1` is `∑ x i ⊗ y i`. -/
theorem coevaluation_one : F.coevaluation.hom (regularBimod.equiv k S 1) =
    ∑ i, bimodTensor.tmul (algBimod.equiv f f (F.x i)) (algBimod.equiv f f (F.y i)) := by
  simp [coevaluation_apply]

/-- The product of `A` sends the value of the coevaluation at `1` to the index `∑ x i y i`. -/
theorem mul_coevaluation_one :
    (extensionMul f).hom (F.coevaluation.hom (regularBimod.equiv k S 1)) =
      algBimod.equiv f f (∑ i, F.x i * F.y i) := by
  rw [coevaluation_one, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => extensionMul_tmul f _ _

/-- The map `E` on the first factor sends the value of the coevaluation at `1` to `1`. -/
theorem map_coevaluation_one :
    (bimodTensor.leftUnitorHom (algBimod f f)).hom ((bimodTensor.map F.hom (𝟙 _)).hom
      (F.coevaluation.hom (regularBimod.equiv k S 1))) = algBimod.equiv f f 1 := by
  rw [coevaluation_one, map_sum, map_sum, ← F.sum_map_mul 1, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bimodTensor.map_tmul, hom_equiv]
  refine (bimodTensor.leftUnitorHom_tmul _ _ _).trans ?_
  rw [AddEquiv.symm_apply_apply, one_mul]
  refine (algBimod.smul_equiv f f _ _ _).trans ?_
  simp

/-- The map `E` on the second factor sends the value of the coevaluation at `1` to `1`. -/
theorem map_right_coevaluation_one :
    (bimodTensor.rightUnitorHom (algBimod f f)).hom ((bimodTensor.map (𝟙 _) F.hom).hom
      (F.coevaluation.hom (regularBimod.equiv k S 1))) = algBimod.equiv f f 1 := by
  rw [coevaluation_one, map_sum, map_sum, ← F.sum_mul_map 1, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bimodTensor.map_tmul, hom_equiv]
  refine (bimodTensor.rightUnitorHom_tmul _ _ _).trans ?_
  rw [AddEquiv.symm_apply_apply, mul_one]
  refine (algBimod.smul_equiv f f _ _ _).trans ?_
  simp

/-- The coevaluation depends only on the map `E`, and not on the dual bases. -/
theorem coevaluation_eq_of_map_eq (h : F.E = F'.E) : F.coevaluation = F'.coevaluation := by
  ext s
  obtain ⟨s, rfl⟩ := (regularBimod.equiv k S).surjective s
  rw [coevaluation_apply, coevaluation_apply]
  have hl (i : Fin F.n) : bimodTensor.tmul (algBimod.equiv f f (f s * F.x i))
      (algBimod.equiv f f (F.y i)) = ∑ j, bimodTensor.tmul (algBimod.equiv f f (f s * F'.x j))
        (algBimod.equiv f f (f (F.E (F'.y j * F.x i)) * F.y i)) := by
    simp only [← tmul_mul_extension]
    simp only [h, ← bimodTensor.tmulₗ_apply]
    rw [← LinearMap.sum_apply, ← map_sum, ← map_sum]
    simp only [mul_assoc, ← Finset.mul_sum, F'.sum_mul_map]
  simp only [hl]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← bimodTensor.tmulₗ_apply]
  rw [← map_sum, ← map_sum, F.sum_map_mul]

/-- For the dual numbers over `k` the value of the coevaluation at `1` is `1 ⊗ ε + ε ⊗ 1`. -/
theorem coevaluation_dualNumber (k : Type u) [CommRing k] :
    (dualNumber k).coevaluation.hom (regularBimod.equiv k k 1) =
      bimodTensor.tmul (algBimod.equiv _ _ 1) (algBimod.equiv _ _ DualNumber.eps) +
        bimodTensor.tmul (algBimod.equiv _ _ DualNumber.eps) (algBimod.equiv _ _ 1) :=
  (coevaluation_one _).trans (Fin.sum_univ_two _)

end Published2.CoevaluationTests
