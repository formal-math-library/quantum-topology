import Canon.Lemmas.Links2.LieSuper.SplitCasimir
import Canon.Lie.Casimir.Sanity
import Canon.Published2.LieSuper.SpecialLinear
import Canon.Published2.LieSuper.SplitCasimir
import Canon.Published2.SuperLinear.Coordinates

/-!
# Tests of the split Casimir operator

* It has the same formula in every homogeneous basis, and it commutes with the action of the Lie
  superalgebra on the tensor product.
* For the general linear Lie superalgebra with its supertrace form and the defining representation
  it is the exchange of the two factors, with a sign when both vectors are odd.
* Its formula for the action of the same Lie superalgebra on the matrices of supertrace zero.
* For a Lie algebra it is the action of the Casimir tensor of the form.
-/

namespace Published2.LieSuper.SplitCasimirTest

open scoped TensorProduct
open Matrix _root_.LieSuper LieAlgebra LieSuperalgebraB SuperLinear

section General

variable {K L V W : Type*} [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {g : LieSuperalgebraB K L}
  {B : LinearMap.BilinForm K L} (hB : g.IsMetrized B) {part : ZMod 2 → Submodule K V}
  {part' : ZMod 2 → Submodule K W} {ρ : L →ₗ[K] Module.End K V} {σ : L →ₗ[K] Module.End K W}

/-- **Any homogeneous basis** gives the operator. -/
theorem splitCasimir_tmul_eq_sum {I : Type*} [Fintype I] [DecidableEq I]
    (h : IsCompl (part 0) (part 1)) (b : g.HomogeneousBasis I) {d : ZMod 2} {v : V}
    (hv : v ∈ part d) (w : W) : splitCasimir hB h ρ σ (v ⊗ₜ w) =
      ∑ i, (-1 : K) ^ ((b.degree i).val * d.val) •
        (ρ (b.basis i) v ⊗ₜ[K] σ (B.dualBasis hB.nondegenerate b.basis i) w) :=
  splitCasimir_tmul h ρ σ hB b hv w

/-- **Invariance**: the operator commutes with the action of the Lie superalgebra. -/
theorem commute_splitCasimir (hρ : g.IsModuleRepresentation part ρ)
    (hσ : g.IsModuleRepresentation part' σ) {d : ZMod 2} {X : L} (hX : X ∈ g.part d) :
    Commute (splitCasimir hB hρ.1 ρ σ) (TensorProduct.map (ρ X) 1 +
      TensorProduct.map (parityOperator part hρ.1 ^ d.val) (σ X)) :=
  splitCasimir_mul_tensorAction hB hρ hσ hX

/-- **Lie algebras.** If the Lie superalgebra has no odd elements, the operator is the action of the
Casimir tensor of the form. -/
theorem splitCasimir_of_even (hg : g.part 1 = ⊥) (h : IsCompl (part 0) (part 1)) :
    splitCasimir hB h ρ σ = TensorProduct.homTensorHomMap (RingHom.id K) V W V W
      (TensorProduct.map ρ σ (casimirTensor B)) := by
  let e := universalWeightSystem.homogeneousBasis g
  have he : ∀ i, e i ∈ g.part i.1 := fun i => DirectSum.IsInternal.collectedBasis_mem _ _ i
  have h0 : ∀ i : Σ i : ZMod 2, Module.Free.ChooseBasisIndex K (g.part i), i.1 = 0 := fun i => by
    refine (ZMod.two_eq_zero_or_one i.1).resolve_right fun h1 => e.ne_zero i ?_
    have := he i
    rwa [h1, hg, Submodule.mem_bot] at this
  have hs := casimir_symm hB e he
    ((TensorProduct.mapBilinear (RingHom.id K) V W V W).compl₁₂ ρ σ) 1
  rw [casimirTensor_eq_sum_dualBasis B hB.nondegenerate e, map_sum, map_sum]
  simpa [h0, sign_zero, splitCasimir] using hs

end General

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] (ε : ι → ZMod 2)

theorem toLin'_single (a b c : ι) : Matrix.toLin' (Matrix.single a b (1 : K)) (Pi.single c 1) =
    if b = c then Pi.single a 1 else 0 := by
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  ext i
  by_cases hb : b = c <;> simp [hb, Pi.single_apply, Matrix.single_apply, eq_comm]

/-- **The signed exchange.** On the tensor square of the defining representation of the general
linear Lie superalgebra the operator exchanges the factors, with a sign if both are odd. -/
theorem splitCasimir_defining (a b : ι) :
    splitCasimir (isMetrized_matrixForm (K := K) ε) (coordinateSpace K ε).isCompl
        (Matrix.toLin' (R := K)).toLinearMap (Matrix.toLin' (R := K)).toLinearMap
        (Pi.single a 1 ⊗ₜ Pi.single b 1) =
      (-1 : K) ^ ((ε a).val * (ε b).val) • (Pi.single b 1 ⊗ₜ[K] Pi.single a 1) := by
  have ha : (Pi.single a 1 : ι → K) ∈ (coordinateSpace K ε).part (ε a) := fun c hc =>
    Pi.single_eq_of_ne (fun h => hc (by rw [h])) _
  have h : ∀ i j : ZMod 2, (-1 : K) ^ ((i + j).val * j.val) * (-1) ^ j.val =
      (-1) ^ (j.val * i.val) := by
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    intro i j
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;> simp [ZMod.val_one, h11]
  rw [splitCasimir_tmul _ _ _ _ (matrixUnits K ε) ha, Finset.sum_eq_single (b, a)]
  · rw [dualBasis_matrixUnits, ← h (ε b) (ε a), mul_smul, map_smul, LinearMap.smul_apply,
      TensorProduct.tmul_smul]
    simp only [matrixUnits, Matrix.stdBasis_eq_single, LinearEquiv.coe_coe, toLin'_single, if_true]
  · rintro ⟨c, d⟩ - hcd
    rw [dualBasis_matrixUnits, map_smul, LinearMap.smul_apply, TensorProduct.tmul_smul]
    simp only [matrixUnits, Matrix.stdBasis_eq_single, LinearEquiv.coe_coe, toLin'_single]
    split_ifs with h1 h2 <;> simp_all
  · simp

/-- **The action on matrices of supertrace zero.** For the adjoint action of the general linear Lie
superalgebra on both factors, `Y ⊗ Z` with `Y` of degree `d` goes to the sum over `a` and `b` of
the tensors `(-1)^(|b| + (|a| + |b|) d) [E_ab, Y] ⊗ [E_ba, Z]`. -/
theorem splitCasimir_specialLinear {P : ZMod 2 → Submodule K (specialLinear K ε)}
    (hP : ∀ i, P i = (parityPart (R := K) ε i).comap (specialLinear K ε).subtype)
    (h : IsCompl (P 0) (P 1)) {d : ZMod 2} {Y : specialLinear K ε}
    (hY : (Y : Matrix ι ι K) ∈ parityPart ε d) (Z : specialLinear K ε) :
    splitCasimir (isMetrized_matrixForm ε) h (specialLinearAdjoint ε) (specialLinearAdjoint ε)
        (Y ⊗ₜ Z) =
      ∑ a, ∑ b, (-1 : K) ^ ((ε b).val + (ε a + ε b).val * d.val) •
        (specialLinearAdjoint ε (Matrix.single a b 1) Y ⊗ₜ[K]
          specialLinearAdjoint ε (Matrix.single b a 1) Z) := by
  rw [splitCasimir_tmul _ _ _ _ (matrixUnits K ε) (show Y ∈ P d from hP d ▸ hY),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [dualBasis_matrixUnits, map_smul, LinearMap.smul_apply, TensorProduct.tmul_smul, smul_smul,
    add_comm, pow_add]
  simp [matrixUnits, Matrix.stdBasis_eq_single]

end Published2.LieSuper.SplitCasimirTest
