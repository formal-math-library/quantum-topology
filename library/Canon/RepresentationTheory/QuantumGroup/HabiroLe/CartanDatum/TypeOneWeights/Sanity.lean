import Canon.RepresentationTheory.QuantumGroup.HabiroLe.CartanDatum.TypeOneWeights
import Canon.Models.QuantumTypeOneModels
import Canon.Models.QuantumSlTwoQuasiR

noncomputable section

namespace TypeOneWeightsSanity

open QuantumGroup QuantumGroup.DrinfeldJimbo QuantumGroup.TypeOneWeights
open scoped Matrix

open TypeOneModel (sl3 gram_sl3 wt vecRep vecRep_K_single vecRep_E_apply eMat3 signRep
  signRep_K)
open SlTwoQuasiRModel (sl2 gram_sl2 sl2QuasiR)

/-- `e_j` is a weight vector of `ℚ(v)^3`, of weight `wt j`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem single_mem_weightVectors (j : Fin 3) :
    (Pi.single j 1 : Fin 3 → RatFunc ℚ) ∈ weightVectors (vecRep ℚ) :=
  ⟨wt j, fun β => vecRep_K_single ℚ β j⟩

/-- `e_0 + e_1` is not a weight vector (its two coordinates have the weights `(1, 0)` and
`(-1, 1)`): a reading in which every vector is a weight vector fails here.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem add_not_mem_weightVectors :
    (Pi.single 0 1 + Pi.single 1 1 : Fin 3 → RatFunc ℚ) ∉ weightVectors (vecRep ℚ) := by
  rintro ⟨w, hw⟩
  have h := hw (Pi.single 0 1)
  rw [map_add, vecRep_K_single, vecRep_K_single] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [wt, Pi.single_apply, dotProduct] at h0 h1
  have e : ((ratParam ℚ ^ (1 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      ((ratParam ℚ ^ (-1 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    simp only [zpow_one, zpow_neg]
    rw [Units.val_inv_eq_inv_val]
    exact h0.trans h1.symm
  have := WeightCartan.ratParam_zpow_inj e
  omega

/-- Each `e_j` of the standard basis is a weight vector of weight `wt j`, in the form that
`isWeightDecomposition_weightProj` asks.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem basisFun_weight (j : Fin 3) (β : Fin 2 → ℤ) :
    vecRep ℚ (K β) (Pi.basisFun (RatFunc ℚ) (Fin 3) j) =
      ((ratParam ℚ ^ (β ⬝ᵥ wt j) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        Pi.basisFun (RatFunc ℚ) (Fin 3) j := by
  rw [Pi.basisFun_apply]
  exact vecRep_K_single ℚ β j

/-- The weight decomposition of `ℚ(v)^3` from the standard basis: `isWeightDecomposition_weightProj`
applied at rank two (three weights, each with a line).
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem isWeightDecomposition_vec :
    WeightCartan.IsWeightDecomposition (vecRep ℚ) (Finset.univ.image wt)
      (weightProj (Pi.basisFun (RatFunc ℚ) (Fin 3)) wt) :=
  isWeightDecomposition_weightProj _ wt basisFun_weight

/-- The weights of `ℚ(v)^3` are distinct: only `e_1` has weight `wt 1`.

See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem filter_wt_one : Finset.univ.filter (fun j => wt j = wt 1) = {1} := by
  decide

/-- `weightProj` computed: the projection of `ℚ(v)^3` onto the weight `wt 1 = (-1, 1)` keeps the
coordinate `x_1` and kills the others. A reading that projects onto a coordinate not grouped by
weight, or that forgets the basis coordinates, fails here.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem weightProj_vec_one (x : Fin 3 → RatFunc ℚ) :
    weightProj (Pi.basisFun (RatFunc ℚ) (Fin 3)) wt (wt 1) x = Pi.single 1 (x 1) := by
  rw [weightProj_apply, filter_wt_one, Finset.sum_singleton, Pi.basisFun_repr,
    Pi.basisFun_apply]
  funext l
  by_cases h : l = 1
  · subst h
    simp
  · simp [h]

/-- `ℚ(v)^3` is of type 1: `isTypeOne_of_isWeightDecomposition` applied at rank two.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem isTypeOne_vec : IsTypeOne (vecRep ℚ) :=
  isTypeOne_of_isWeightDecomposition isWeightDecomposition_vec

/-- The existence theorem applied at rank two: `ℚ(v)^3` has a weight decomposition, from type 1
alone.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem exists_vec :
    ∃ (S : Finset (Fin 2 → ℤ)) (π : (Fin 2 → ℤ) → Module.End (RatFunc ℚ) (Fin 3 → RatFunc ℚ)),
      WeightCartan.IsWeightDecomposition (vecRep ℚ) S π :=
  exists_isWeightDecomposition isTypeOne_vec

/-- The equivalence, at rank two. See more: Murakami, An introduction to the volume conjecture,
§2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem isTypeOne_iff_vec :
    IsTypeOne (vecRep ℚ) ↔
      ∃ (S : Finset (Fin 2 → ℤ)) (π : (Fin 2 → ℤ) → Module.End (RatFunc ℚ) (Fin 3 → RatFunc ℚ)),
        WeightCartan.IsWeightDecomposition (vecRep ℚ) S π :=
  isTypeOne_iff_exists_isWeightDecomposition

/-- Off the diagonal: `E_1` does not carry the weight `wt 1` to `wt 2` (`wt 2 ≠ wt 1 + α_1`),
`WeightCartan.IsWeightDecomposition.proj_E_proj` applied at rank two over the decomposition above.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem proj_E_proj_vec :
    weightProj (Pi.basisFun (RatFunc ℚ) (Fin 3)) wt (wt 2) * vecRep ℚ (E 0) *
      weightProj (Pi.basisFun (RatFunc ℚ) (Fin 3)) wt (wt 1) = 0 := by
  refine isWeightDecomposition_vec.proj_E_proj (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (Finset.mem_image_of_mem _ (Finset.mem_univ _)) 0 ?_
  rw [gram_sl3]
  decide

/-- And `E_1` does carry `wt 1` to `wt 0`: `π_{wt 0} ρ(E_1) π_{wt 1} e_1 = e_0 ≠ 0`, so the
vanishing above is not vacuous.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem proj_E_proj_vec_ne :
    weightProj (Pi.basisFun (RatFunc ℚ) (Fin 3)) wt (wt 0) * vecRep ℚ (E 0) *
      weightProj (Pi.basisFun (RatFunc ℚ) (Fin 3)) wt (wt 1) ≠ 0 := by
  intro h
  have h1 := congrFun (LinearMap.congr_fun h (Pi.single 1 1)) 0
  rw [Module.End.mul_apply, Module.End.mul_apply, weightProj_vec_one, vecRep_E_apply] at h1
  have hf : Finset.univ.filter (fun j => wt j = wt 0) = {0} := by decide
  rw [weightProj_apply, hf, Finset.sum_singleton, Pi.basisFun_repr, Pi.basisFun_apply] at h1
  simp [eMat3, Matrix.mulVec, dotProduct, Matrix.single] at h1

/-- `det [[2, -1], [-1, 2]] = 3`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem det_sl3 : (Matrix.of sl3.pairing).det = 3 := by
  rw [gram_sl3, Matrix.det_fin_two]
  rfl

/-- The Cartan part of the braiding, built from the weights of `ℚ(v)^3`, meets `IsCartanPart`:
`WeightCartan.isCartanPart_cartanPart` applied at rank two.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem isCartanPart_vec :
    QuasiRAction.IsCartanPart (vecRep ℚ)
      (WeightCartan.cartanPart (Matrix.of sl3.pairing) (Finset.univ.image wt)
        (weightProj (Pi.basisFun (RatFunc ℚ) (Fin 3)) wt)) :=
  WeightCartan.isCartanPart_cartanPart isWeightDecomposition_vec (by rw [det_sl3]; norm_num)

/-- The form on weights at `(ε₁, ε₁)` and `(ε₁, ε₂)`: the values `2/3` and `-1/3` are not integers
and the integer quotient floors them to `0` and `-1`; their difference, `1`, is exact. (So on
`ℚ(v)^3 ⊗ ℚ(v)^3` the Cartan part built is `v^{2/3}` times `v^{-(λ, λ')}`.)
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem cartanExponent_vec :
    WeightCartan.cartanExponent (Matrix.of sl3.pairing) (wt 0) (wt 0) = 0 ∧
      WeightCartan.cartanExponent (Matrix.of sl3.pairing) (wt 0) (wt 1) = -1 := by
  rw [gram_sl3]
  constructor <;> decide

/-- `v_i = v` for `sl₂`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem param_sl2 : (SlTwoModule.param sl2 : (RatFunc ℚ)ˣ) = ratParam ℚ := by
  rw [SlTwoModule.param, Matrix.of_apply, gram_sl2]
  norm_num

/-- The weight of `e_j` in `V_3`, on the one vertex.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
def wt3 (j : Fin 3) : Unit → ℤ := fun _ => SlTwoModule.weight 3 j

/-- `K_β e_j = v^{β · wt3 j} e_j` in `V_3`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem basisFun_weight_three (j : Fin 3) (β : Unit → ℤ) :
    SlTwoModule.rep ℚ sl2 3 (K β) (Pi.basisFun (RatFunc ℚ) (Fin 3) j) =
      ((ratParam ℚ ^ (β ⬝ᵥ wt3 j) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        Pi.basisFun (RatFunc ℚ) (Fin 3) j := by
  rw [Pi.basisFun_apply]
  funext l
  simp only [SlTwoModule.rep, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
    SlTwoModule.matRep_K, SlTwoModule.kMat, Matrix.toLinAlgEquiv'_apply,
    Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases h : l = j
  · subst h
    rw [param_sl2]
    simp [wt3, dotProduct]
  · simp [h]

/-- `V_3` is of type 1. See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem isTypeOne_three : IsTypeOne (SlTwoModule.rep ℚ sl2 3) :=
  isTypeOne_of_isWeightDecomposition
    (isWeightDecomposition_weightProj (Pi.basisFun (RatFunc ℚ) (Fin 3)) wt3 basisFun_weight_three)

/-- `-1` is not a power of `v` in `ℚ(v)`.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem neg_one_ne_ratParam_zpow (n : ℤ) :
    (-1 : RatFunc ℚ) ≠ ((ratParam ℚ ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
  intro h
  have h2 : ((ratParam ℚ ^ (n + n) : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      ((ratParam ℚ ^ (0 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    rw [zpow_add, Units.val_mul, ← h]
    simp
  have hn : n = 0 := by
    have := WeightCartan.ratParam_zpow_inj h2
    omega
  rw [hn, zpow_zero, Units.val_one] at h
  have h3 : (algebraMap ℚ (RatFunc ℚ)) (-1) = (algebraMap ℚ (RatFunc ℚ)) 1 := by
    simpa using h
  have := (algebraMap ℚ (RatFunc ℚ)).injective h3
  norm_num at this

/-- The sign line of `U_q(sl₂)` (`K` acts by `-1`, `E`, `F` by `0`) is not of type 1: its only
weight vector is `0`. A reading of type 1 that lets `K` act by any scalar fails here.
See more: Murakami, An introduction to the volume conjecture, §2.4, pdf p. 8.
Catalogue: qt-con-quantum-group-invariant. -/
theorem not_isTypeOne_sign : ¬ IsTypeOne (signRep ℚ sl2) := by
  intro h
  have hsub : weightVectors (signRep ℚ sl2) ⊆ {0} := by
    rintro x ⟨w, hw⟩
    have hx := hw (fun _ => 1)
    rw [signRep_K] at hx
    simp only [Finset.univ_unique, Finset.sum_singleton, zpow_one, Units.val_neg,
      Units.val_one, neg_smul, one_smul] at hx
    by_contra hne
    have hne' : x ≠ 0 := hne
    have e : (-1 : RatFunc ℚ) * x = ((ratParam ℚ ^ ((fun _ => (1 : ℤ)) ⬝ᵥ w) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) * x := by
      rw [neg_one_mul]
      simpa [smul_eq_mul] using hx
    exact neg_one_ne_ratParam_zpow _ (mul_right_cancel₀ hne' e)
  have hbot : Submodule.span (RatFunc ℚ) (weightVectors (signRep ℚ sl2)) = ⊥ := by
    rw [Submodule.span_eq_bot]
    exact fun x hx => hsub hx
  rw [IsTypeOne, hbot] at h
  exact bot_ne_top h

end TypeOneWeightsSanity
