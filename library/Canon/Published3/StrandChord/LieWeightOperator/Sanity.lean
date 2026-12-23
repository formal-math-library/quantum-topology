/-
Tests for the action of chord diagrams and permutations on a tensor power of a representation.
-/
import Canon.ChordDiagram.LieWeightSystem.Sanity
import Canon.Published3.StrandChord.LieWeightOperator

/-!
# Tests for `Canon.Published3.StrandChord.LieWeightOperator`

* `permutation`: a permutation of the strands permutes the factors.
* `chord`: to first order the exponential of half a chord acts by half the Casimir tensor on the
  two strands of the chord.
* `slTwo`: for the vector representation of `sl₂` this is the exchange of the factors divided by
  `8`, minus the number `1 / 16`.
-/

noncomputable section

namespace Published3.StrandLieWeightOperatorSanity

open StrandChord CompletedChordAlgebra SemidirectProduct
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {B : LinearMap.BilinForm K L} {hB : B.lieInvariant L}
  {b : Module.Basis κ K L} {hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0}
  {V : Type*} [AddCommGroup V] [Module K V] {ρ : L →ₗ⁅K⁆ Module.End K V}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A permutation `s` of the strands moves the factor at the strand `a` to the strand `s a`. -/
theorem permutation (s : Equiv.Perm ι) (v : ι → V) (d : ℕ) :
    PowerSeries.coeff d (strandLieWeightOperator B hB b hb ρ ι (inr s)) (⨂ₜ[K] a, v a) =
      if d = 0 then ⨂ₜ[K] a, v (s.symm a) else 0 := by
  have h : strandLieWeightOperator B hB b hb ρ ι (inr s) = PowerSeries.C (permEnd s) := by
    change PowerSeries.map _ (strandLieWeightSeries B hB b hb ι 1) * PowerSeries.C (permEnd s) = _
    rw [map_one, map_one, one_mul]
  rw [h, PowerSeries.coeff_C]
  split_ifs
  · exact PiTensorProduct.reindex_tprod s v
  · rfl

/-- To first order in `h`, the exponential of half the chord between two different strands acts by
half the Casimir tensor on these strands. -/
theorem chord [Algebra ℚ K] {i j : ι} (hij : i ≠ j) (v : ι → V) :
    PowerSeries.coeff 1 (strandLieWeightOperator B hB b hb ρ ι (inl (rMatrix K i j)))
        (⨂ₜ[K] a, v a) =
      algebraMap ℚ K 2⁻¹ • ∑ k, ⨂ₜ[K] a, if a = i ∨ a = j then ρ (b k) (v a) else v a := by
  have h : strandLieWeightOperator B hB b hb ρ ι (inl (rMatrix K i j)) =
      PowerSeries.map (tensorEnd (UniversalEnvelopingAlgebra.lift K ρ)).toRingHom
        (strandLieWeightSeries B hB b hb ι (rMatrix K i j).val) := by
    change _ * PowerSeries.C (permEnd 1) = _
    rw [map_one, map_one, mul_one]
    rfl
  rw [h, PowerSeries.coeff_map, coeff_strandLieWeightSeries, component_one_rMatrix, map_smul,
    strandLieWeight_chord]
  change tensorEnd _ _ _ = _
  rw [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod, tensorEnd_tprod]
  refine congrArg _ (funext fun a => ?_)
  rw [Pi.mul_apply, MonoidHom.mulSingle_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_apply,
    Pi.mulSingle_apply]
  by_cases h1 : a = i
  · simp [h1, hij]
  · by_cases h2 : a = j <;> simp [h1, h2, hij.symm]

section SlTwo

open Complex LieAlgebra.SpecialLinear ChordDiagram.LieWeightSystemSanity

/-- The tensor of two vectors, as a bilinear map. -/
def pair : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] ⨂[ℂ] _ : Fin 2, (Fin 2 → ℂ) :=
  have h0 (u v w : Fin 2 → ℂ) : ![u, w] = Function.update ![v, w] 0 u :=
    funext fun a => by fin_cases a <;> rfl
  have h1 (u v w : Fin 2 → ℂ) : ![v, u] = Function.update ![v, w] 1 u :=
    funext fun a => by fin_cases a <;> rfl
  let T := PiTensorProduct.tprod ℂ (s := fun _ : Fin 2 => Fin 2 → ℂ)
  LinearMap.mk₂ ℂ (fun v w => ⨂ₜ[ℂ] a, ![v, w] a)
    (fun v v' w => by
      have := T.map_update_add ![v, w] 0 v v'
      rwa [← h0, ← h0, ← h0] at this)
    (fun c v w => by
      have := T.map_update_smul ![v, w] 0 c v
      rwa [← h0, ← h0] at this)
    (fun v w w' => by
      have := T.map_update_add ![v, w] 1 w w'
      rwa [← h1, ← h1, ← h1] at this)
    (fun c v w => by
      have := T.map_update_smul ![v, w] 1 c w
      rwa [← h1, ← h1] at this)

/-- The members of the orthonormal basis of `sl₂` on the two basis vectors. -/
theorem slTwoVector_single (k : Fin 3) (i : Fin 2) :
    slTwoVector (slTwoBasis k) (Pi.single i 1) =
      rootEight⁻¹ • ![![Pi.single 0 1, Pi.single 1 1, I • Pi.single 1 1],
        ![-Pi.single 1 1, Pi.single 0 1, -(I • Pi.single 0 1)]] i k := by
  change Matrix.toLin' (slTwoBasis k).val _ = _
  rw [slTwoBasis_val, Matrix.toLin'_apply]
  ext a
  fin_cases i <;> fin_cases k <;> fin_cases a <;> simp [Matrix.mulVec, dotProduct]

/-- **The source's case:** for `sl₂` with its Killing form and the vector representation, to first
order in `h` the exponential of half the chord between two strands acts by `P / 8 - 1 / 16`, where
`P` exchanges the factors. -/
theorem slTwo (v w : Fin 2 → ℂ) :
    PowerSeries.coeff 1 (strandLieWeightOperator (killingForm ℂ (sl (Fin 2) ℂ))
        (LieModule.traceForm_lieInvariant ℂ _ _) slTwoBasis killingForm_slTwoBasis slTwoVector
        (Fin 2) (inl (rMatrix ℂ 0 1))) (⨂ₜ[ℂ] a, ![v, w] a) =
      (8 : ℂ)⁻¹ • (⨂ₜ[ℂ] a, ![w, v] a) - (16 : ℂ)⁻¹ • ⨂ₜ[ℂ] a, ![v, w] a := by
  have h : ∑ k, pair.compl₁₂ (slTwoVector (slTwoBasis k)) (slTwoVector (slTwoBasis k)) +
      (8 : ℂ)⁻¹ • pair = (4 : ℂ)⁻¹ • pair.flip := by
    refine LinearMap.ext_basis (Pi.basisFun ℂ (Fin 2)) (Pi.basisFun ℂ (Fin 2)) fun i j => ?_
    have h8 : rootEight⁻¹ * rootEight⁻¹ = 8⁻¹ := by rw [← mul_inv, rootEight_mul_self]
    simp only [Pi.basisFun_apply, LinearMap.compl₁₂_apply, slTwoVector_single,
      Fin.sum_univ_three, map_smul, LinearMap.smul_apply, smul_smul, h8, LinearMap.add_apply,
      LinearMap.flip_apply]
    fin_cases i <;> fin_cases j <;> simp [smul_smul] <;> module
  have e (k : Fin 3) : (⨂ₜ[ℂ] a : Fin 2, if a = 0 ∨ a = 1 then
      slTwoVector (slTwoBasis k) (![v, w] a) else ![v, w] a) =
        pair (slTwoVector (slTwoBasis k) v) (slTwoVector (slTwoBasis k) w) :=
    congrArg _ (funext fun a => by fin_cases a <;> rfl)
  have h' := LinearMap.congr_fun (LinearMap.congr_fun h v) w
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.compl₁₂_apply,
    LinearMap.smul_apply, LinearMap.flip_apply] at h'
  rw [chord (by decide), Finset.sum_congr rfl fun k _ => e k, eq_sub_of_add_eq h', smul_sub,
    smul_smul, smul_smul]
  norm_num
  rfl

end SlTwo

end Published3.StrandLieWeightOperatorSanity

end
