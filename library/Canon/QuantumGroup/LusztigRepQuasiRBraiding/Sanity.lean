/-
Tests for the braiding of two objects of `Rep_q(G)` made from the quasi-R-matrix.
-/
import Canon.QuantumGroup.LusztigRepQuasiRBraiding
import Canon.QuantumGroup.LusztigRepBraiding.Sanity
import Canon.QuantumGroup.LusztigRepQuasiR.Sanity
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiRRankOne
import Canon.Lemmas.QuantumGroup.LusztigRep.BraidedSl2
import Canon.Lemmas.QuantumGroup.LusztigRep.VectorBraidHom

namespace QuantumGroup

namespace LusztigRep

universe u

open CategoryTheory MonoidalCategory TensorProduct ReductiveDatum RestrictedUq

section General

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  (D : RibbonDatum G k q) (V W : LusztigRep G k q)

/-- The formula of the source for `R_(V,W)`: for `v` of weight `μ` and `w` of weight `ν`,
`R_(V,W) (v ⊗ w) = q^(-(μ, ν)) Θ (v ⊗ w)`. -/
theorem quasiRMatrix_tmul (l : List I) {μ ν : Λ} {v : V.V} {w : W.V} (hv : v ∈ V.weight μ)
    (hw : w ∈ W.weight ν) :
    quasiRMatrix D V W l (v ⊗ₜ[k] w) =
      (((D.bicharacter μ ν)⁻¹ : kˣ) : k) • quasiR V W l (v ⊗ₜ[k] w) := by
  rw [quasiRMatrix, LinearMap.comp_apply, bidegreeScale_tmul _ hv hw, map_smul]

/-- The braiding on the tensors of weight vectors: for `v` in `V` of weight `μ` and `w` in `W`
of weight `ν`, `c (w ⊗ v) = q^(-(μ, ν)) Θ (v ⊗ w)`. -/
theorem quasiRBraiding_tmul (l : List I) {μ ν : Λ} {v : V.V} {w : W.V} (hv : v ∈ V.weight μ)
    (hw : w ∈ W.weight ν) :
    quasiRBraiding D V W l (w ⊗ₜ[k] v) =
      (((D.bicharacter μ ν)⁻¹ : kˣ) : k) • quasiR V W l (v ⊗ₜ[k] w) := by
  rw [quasiRBraiding, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    quasiRMatrix_tmul D V W l hv hw]

/-- The braiding composed with the exchange `τ : V ⊗ W → W ⊗ V` of the factors is `R_(V,W)`. -/
theorem quasiRBraiding_comp_comm (l : List I) :
    quasiRBraiding D V W l ∘ₗ (TensorProduct.comm k V.V W.V).toLinearMap =
      quasiRMatrix D V W l := by
  refine TensorProduct.ext' fun v w => ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul, quasiRBraiding,
    LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul]

/-- The braiding is determined by `c ∘ τ = R_(V,W)`: a linear map `c : W ⊗ V → V ⊗ W` with this
property is the braiding. -/
theorem eq_quasiRBraiding_of_comp_comm (l : List I) (c : W.V ⊗[k] V.V →ₗ[k] V.V ⊗[k] W.V)
    (h : c ∘ₗ (TensorProduct.comm k V.V W.V).toLinearMap = quasiRMatrix D V W l) :
    c = quasiRBraiding D V W l := by
  refine TensorProduct.ext' fun w v => ?_
  have h1 := LinearMap.congr_fun h (v ⊗ₜ[k] w)
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul] at h1
  rw [h1, quasiRBraiding, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul]

/-- For a list that is not a reduced word of the longest element of the Weyl group the value is
the zero map. -/
theorem quasiRBraiding_of_not_isLongestWord {l : List I} (hl : ¬ G.cartan.IsLongestWord l) :
    quasiRBraiding D V W l = 0 := by
  rw [quasiRBraiding, quasiRMatrix, quasiR_eq_zero_of_not_isLongestWord V W hl,
    LinearMap.zero_comp, LinearMap.zero_comp]

end General

section Torus

variable {I : Type*} [Fintype I] [IsEmpty I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  (D : RibbonDatum G k q) (V W : LusztigRep G k q)

/-- For a torus the braiding exchanges the factors and multiplies by the inverse of the value of
the form: `c (w ⊗ v) = q^(-(μ, ν)) v ⊗ w`. -/
theorem quasiRBraiding_nil_tmul {μ ν : Λ} {v : V.V} {w : W.V} (hv : v ∈ V.weight μ)
    (hw : w ∈ W.weight ν) :
    quasiRBraiding D V W [] (w ⊗ₜ[k] v) = (((D.bicharacter μ ν)⁻¹ : kˣ) : k) • v ⊗ₜ[k] w := by
  rw [quasiRBraiding_tmul D V W [] hv hw, quasiR_nil_of_isEmpty, Module.End.one_apply]

/-- For a torus the double braiding multiplies `v ⊗ w` by `q^(-2 (μ, ν))`. -/
theorem quasiRBraiding_nil_quasiRBraiding_nil_tmul {μ ν : Λ} {v : V.V} {w : W.V}
    (hv : v ∈ V.weight μ) (hw : w ∈ W.weight ν) :
    quasiRBraiding D V W [] (quasiRBraiding D W V [] (v ⊗ₜ[k] w)) =
      ((((D.bicharacter μ ν)⁻¹ ^ 2 : kˣ) : k)) • v ⊗ₜ[k] w := by
  rw [quasiRBraiding_nil_tmul D W V hw hv, map_smul, quasiRBraiding_nil_tmul D V W hv hw,
    smul_smul, D.bicharacter_symm ν μ, sq, Units.val_mul]

/-- For a torus the braiding is an isomorphism of modules. -/
theorem quasiRBraiding_nil_bijective : Function.Bijective (quasiRBraiding D V W []) := by
  have h1 : quasiRBraiding D V W [] ∘ₗ
      ((TensorProduct.comm k V.V W.V).toLinearMap ∘ₗ
        bidegreeScale V W fun μ ν => ((D.bicharacter μ ν : kˣ) : k)) = LinearMap.id := by
    refine tensor_linearMap_ext fun μ ν v hv w hw => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, bidegreeScale_tmul _ hv hw, map_smul,
      LinearEquiv.coe_coe, TensorProduct.comm_tmul, map_smul,
      quasiRBraiding_nil_tmul D V W hv hw, smul_smul, Units.mul_inv, one_smul,
      LinearMap.id_apply]
  have h2 : ((TensorProduct.comm k V.V W.V).toLinearMap ∘ₗ
      bidegreeScale V W fun μ ν => ((D.bicharacter μ ν : kˣ) : k)) ∘ₗ
        quasiRBraiding D V W [] = LinearMap.id := by
    refine tensor_linearMap_ext fun ν μ w hw v hv => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, quasiRBraiding_nil_tmul D V W hv hw,
      map_smul, bidegreeScale_tmul _ hv hw, smul_smul, Units.inv_mul, one_smul,
      LinearEquiv.coe_coe, TensorProduct.comm_tmul, LinearMap.id_apply]
  exact ⟨fun a b hab => by
      have ha := LinearMap.congr_fun h2 a
      have hb := LinearMap.congr_fun h2 b
      rw [LinearMap.comp_apply, LinearMap.id_apply] at ha hb
      rw [← ha, ← hb, hab],
    fun t => ⟨_, LinearMap.congr_fun h1 t⟩⟩

end Torus

section RankOne

variable {I : Type*} [Fintype I] [Subsingleton I] {Λ : Type*} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k]
  {q : kˣ} (D : RibbonDatum G k q) (V : LusztigRep G k q) (i : I)

/-- In rank one the braiding of an object `V` with the trivial object is the exchange of the
factors `k ⊗ V → V ⊗ k`. -/
theorem quasiRBraiding_trivial_right :
    quasiRBraiding D V (trivial G k q) [i] =
      (TensorProduct.comm k (trivial G k q).V V.V).toLinearMap := by
  refine tensor_linearMap_ext (V := trivial G k q) (W := V) fun x y a ha v hv => ?_
  rw [LinearEquiv.coe_coe, TensorProduct.comm_tmul, quasiRBraiding_tmul D V (trivial G k q) [i]
    hv ha, quasiR_rankOne_of_E_eq_zero V (trivial G k q) i fun n hn => by
      change RestrictedUq.trivialRep G.latticeDatum k q (E G.latticeDatum k q i n) = 0
      rw [RestrictedUq.trivialRep_E, if_neg hn], Module.End.one_apply]
  by_cases hx : x = 0
  · rw [hx, RibbonDatum.bicharacter, map_zero, zpow_zero, inv_one, Units.val_one, one_smul]
  · have ha0 : a = 0 := eq_zero_of_mem_singleDegree k k hx ha
    rw [ha0, tmul_zero, smul_zero]

/-- In rank one the braiding of the trivial object with an object `V` is the exchange of the
factors `V ⊗ k → k ⊗ V`. -/
theorem quasiRBraiding_trivial_left :
    quasiRBraiding D (trivial G k q) V [i] =
      (TensorProduct.comm k V.V (trivial G k q).V).toLinearMap := by
  refine tensor_linearMap_ext (V := V) (W := trivial G k q) fun y x v hv a ha => ?_
  rw [LinearEquiv.coe_coe, TensorProduct.comm_tmul, quasiRBraiding_tmul D (trivial G k q) V [i]
    ha hv, quasiR_rankOne_of_F_eq_zero (trivial G k q) V i fun n hn => by
      change RestrictedUq.trivialRep G.latticeDatum k q (F G.latticeDatum k q i n) = 0
      rw [RestrictedUq.trivialRep_F, if_neg hn], Module.End.one_apply]
  by_cases hx : x = 0
  · rw [hx, RibbonDatum.bicharacter, map_zero, AddMonoidHom.zero_apply, zpow_zero, inv_one,
      Units.val_one, one_smul]
  · have ha0 : a = 0 := eq_zero_of_mem_singleDegree k k hx ha
    rw [ha0, zero_tmul, smul_zero]

end RankOne

section Sl2

variable {k : Type u} [CommRing k] {q : kˣ} (D : RibbonDatum sl2 k q)

/-- The braiding of a finitely generated object `V` of `Rep_q(SL₂)` with the vector
representation: for `v` in `V` of weight `μ` and `w` in `V(1)` of weight `ν`,
`c (w ⊗ v) = σ^(-μ ν) (v ⊗ w - (q - q⁻¹) F v ⊗ E w)`, where `σ = q^((1, 1))` is the square root
of `q` of the data. -/
theorem quasiRBraiding_sl2Vector_right_tmul (V : LusztigRep sl2 k q) [Module.Finite k V.V]
    {μ ν : ℤ} {v : V.V} {w : Fin 2 → k} (hv : v ∈ V.weight μ)
    (hw : w ∈ (sl2Vector k q).weight ν) :
    quasiRBraiding D V (sl2Vector k q) [0] (w ⊗ₜ[k] v) =
      ((D.bicharacter 1 1 ^ (-(μ * ν)) : kˣ) : k) •
        (v ⊗ₜ[k] w - ((q : k) - ((q⁻¹ : kˣ) : k)) •
          (V.ρ (F sl2.latticeDatum k q 0 1) v ⊗ₜ[k]
            (sl2Vector k q).ρ (E sl2.latticeDatum k q 0 1) w)) := by
  rw [quasiRBraiding_tmul D V (sl2Vector k q) [0] hv hw, quasiR_sl2Vector_right_apply_tmul,
    D.bicharacter_sl2 μ ν, zpow_neg]

/-- On the tensor square of the vector representation of `SL₂`, `c (e_0 ⊗ e_0) = σ⁻¹ e_0 ⊗ e_0`:
the highest weight vector of the square is multiplied by `q^(-1/2)`. -/
theorem quasiRBraiding_sl2Vector_zero_zero :
    quasiRBraiding D (sl2Vector k q) (sl2Vector k q) [0]
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      (((D.bicharacter 1 1)⁻¹ : kˣ) : k) •
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) := by
  rw [quasiRBraiding_sl2Vector_right_tmul D (sl2Vector k q) (sl2Vector_single_zero_mem k q 1)
    (sl2Vector_single_zero_mem k q 1), sl2Vector_E_single_zero k q 0 one_ne_zero, tmul_zero,
    smul_zero, sub_zero, mul_one, zpow_neg, zpow_one]

/-- On the tensor square of the vector representation of `SL₂`,
`c (e_1 ⊗ e_0) = σ (e_0 ⊗ e_1 - (q - q⁻¹) e_1 ⊗ e_0)`. -/
theorem quasiRBraiding_sl2Vector_one_zero :
    quasiRBraiding D (sl2Vector k q) (sl2Vector k q) [0]
        ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      ((D.bicharacter 1 1 : kˣ) : k) •
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k) -
          ((q : k) - ((q⁻¹ : kˣ) : k)) •
            (Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) := by
  rw [quasiRBraiding_sl2Vector_right_tmul D (sl2Vector k q) (sl2Vector_single_zero_mem k q 1)
    (sl2Vector_single_one_mem k q 1), sl2Vector_E_single_one, sl2Vector_F_single_zero, mul_neg,
    mul_one, neg_neg, zpow_one]

/-- On the tensor square of the vector representation of `SL₂`, `c (e_0 ⊗ e_1) = σ e_1 ⊗ e_0`. -/
theorem quasiRBraiding_sl2Vector_zero_one :
    quasiRBraiding D (sl2Vector k q) (sl2Vector k q) [0]
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      ((D.bicharacter 1 1 : kˣ) : k) •
        ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) := by
  rw [quasiRBraiding_sl2Vector_right_tmul D (sl2Vector k q) (sl2Vector_single_one_mem k q 1)
    (sl2Vector_single_zero_mem k q 1), sl2Vector_E_single_zero k q 0 one_ne_zero, tmul_zero,
    smul_zero, sub_zero, neg_mul, one_mul, neg_neg, zpow_one]

/-- On the tensor square of the vector representation of `SL₂`,
`c (e_1 ⊗ e_1) = σ⁻¹ e_1 ⊗ e_1`. -/
theorem quasiRBraiding_sl2Vector_one_one :
    quasiRBraiding D (sl2Vector k q) (sl2Vector k q) [0]
        ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      (((D.bicharacter 1 1)⁻¹ : kˣ) : k) •
        ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) := by
  rw [quasiRBraiding_sl2Vector_right_tmul D (sl2Vector k q) (sl2Vector_single_one_mem k q 1)
    (sl2Vector_single_one_mem k q 1), sl2Vector_F_single_one, zero_tmul, smul_zero, sub_zero,
    neg_mul_neg, mul_one, zpow_neg, zpow_one]

/-- The braiding of the Weyl module `V(2)` of `SL₂` with the vector representation, on the
tensor of the lowest weight vector `e_1` of `V(1)` with the highest weight vector `e_0` of
`V(2)`: `c (e_1 ⊗ e_0) = q (e_0 ⊗ e_1 - (q - q⁻¹) e_1 ⊗ e_0)`; the factor `q = σ²` is
`q^(-(2, -1))`, the one of the weights of the argument. -/
theorem quasiRBraiding_sl2WeylTwo_sl2Vector :
    quasiRBraiding D (sl2WeylTwo k q) (sl2Vector k q) [0]
        ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 3 → k)) =
      ((D.bicharacter 1 1 ^ 2 : kˣ) : k) •
        ((Pi.single 0 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k) -
          ((q : k) - ((q⁻¹ : kˣ) : k)) •
            (Pi.single 1 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) := by
  rw [quasiRBraiding_sl2Vector_right_tmul D (sl2WeylTwo k q) (sl2WeylTwo_single_zero_mem k q 1)
    (sl2Vector_single_one_mem k q 1), sl2Vector_E_single_one, sl2WeylTwo_F_single_zero]
  rfl

/-- The basis vector `e_2` of `V(2)` has degree `-2`. -/
theorem sl2WeylTwo_single_two_mem (c : k) :
    (Pi.single 2 c : Fin 3 → k) ∈ (sl2WeylTwo k q).weight (-2) :=
  sl2.single_mem_weylDegree k 2 2 2 c

/-- **A value with the term `n = 2` of the quasi-R-matrix.**  On the tensor square of the Weyl
module `V(2)` of `SL₂`, with the basis `e_0`, `e_1`, `e_2` of weights `2`, `0`, `-2`, where
`E` and `F` do not square to zero: for the lowest weight vector `e_2` and the highest weight
vector `e_0`,

`c (e_2 ⊗ e_0) = q² (e_0 ⊗ e_2 - (q - q⁻¹) e_1 ⊗ e_1 + q⁻¹ (q - q⁻¹) (q² - q⁻²) e_2 ⊗ e_0)`.

The factor `q² = σ⁴` is `q^(-(2, -2))`, and the three terms are those of `n = 0, 1, 2` in
`Θ = ∑_n (-1)^n q^(-n(n-1)/2) {n} F^(n) ⊗ E^(n)`, with `F^(2) e_0 = e_2`, `E^(2) e_2 = e_0`
and `{2} = (q - q⁻¹) (q² - q⁻²)`. -/
theorem quasiRBraiding_sl2WeylTwo_sl2WeylTwo :
    quasiRBraiding D (sl2WeylTwo k q) (sl2WeylTwo k q) [0]
        ((Pi.single 2 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 3 → k)) =
      ((D.bicharacter 1 1 ^ 4 : kˣ) : k) •
        ((Pi.single 0 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single 2 1 : Fin 3 → k) -
          ((q : k) - ((q⁻¹ : kˣ) : k)) •
            (Pi.single 1 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 3 → k) +
          (((q⁻¹ : kˣ) : k) * (((q : k) - ((q⁻¹ : kˣ) : k)) *
              (((q ^ 2 : kˣ) : k) - (((q ^ 2)⁻¹ : kˣ) : k)))) •
            (Pi.single 2 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 3 → k)) := by
  rw [quasiRBraiding_tmul D (sl2WeylTwo k q) (sl2WeylTwo k q) [0]
    (sl2WeylTwo_single_zero_mem k q 1) (sl2WeylTwo_single_two_mem 1), D.bicharacter_sl2 2 (-2)]
  have h := quasiR_weyl_two_single_zero_tmul_single_two sl2 k q (2 : ℤ) rfl
  have hd : q ^ sl2.cartan.d default = q := pow_one q
  rw [hd] at h
  have h4 : ((D.bicharacter 1 1 ^ ((2 : ℤ) * (-2)))⁻¹ : kˣ) = D.bicharacter 1 1 ^ 4 := by
    rw [← zpow_neg]
    norm_num
  rw [h4]
  exact congrArg _ h

/-- The same value in numbers: for `SL₂` over `ℚ` with `q = 4` and the square root `2`, the
coefficients of `c (e_2 ⊗ e_0)` on `e_0 ⊗ e_2`, `e_1 ⊗ e_1` and `e_2 ⊗ e_0` are `16`, `-60` and
`3825 / 16`; the last one, `16 · (1/4) · (15/4) · (255/16)`, is the term `n = 2` of the
quasi-R-matrix, and the coefficient on `e_0 ⊗ e_0` is zero. -/
theorem quasiRBraiding_sl2WeylTwo_sl2WeylTwo_coord :
    tmulCoord (k := ℚ) (0 : Fin 3) (2 : Fin 3)
        (quasiRBraiding (sl2RibbonDatum ℚ (Units.mk0 2 two_ne_zero))
          (sl2WeylTwo ℚ (Units.mk0 2 two_ne_zero ^ 2)) (sl2WeylTwo ℚ (Units.mk0 2 two_ne_zero ^ 2))
          [0] ((Pi.single 2 1 : Fin 3 → ℚ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 3 → ℚ))) = 16 ∧
      tmulCoord (k := ℚ) (1 : Fin 3) (1 : Fin 3)
        (quasiRBraiding (sl2RibbonDatum ℚ (Units.mk0 2 two_ne_zero))
          (sl2WeylTwo ℚ (Units.mk0 2 two_ne_zero ^ 2)) (sl2WeylTwo ℚ (Units.mk0 2 two_ne_zero ^ 2))
          [0] ((Pi.single 2 1 : Fin 3 → ℚ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 3 → ℚ))) = -60 ∧
      tmulCoord (k := ℚ) (2 : Fin 3) (0 : Fin 3)
        (quasiRBraiding (sl2RibbonDatum ℚ (Units.mk0 2 two_ne_zero))
          (sl2WeylTwo ℚ (Units.mk0 2 two_ne_zero ^ 2)) (sl2WeylTwo ℚ (Units.mk0 2 two_ne_zero ^ 2))
          [0] ((Pi.single 2 1 : Fin 3 → ℚ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 3 → ℚ))) = 3825 / 16 ∧
      tmulCoord (k := ℚ) (0 : Fin 3) (0 : Fin 3)
        (quasiRBraiding (sl2RibbonDatum ℚ (Units.mk0 2 two_ne_zero))
          (sl2WeylTwo ℚ (Units.mk0 2 two_ne_zero ^ 2)) (sl2WeylTwo ℚ (Units.mk0 2 two_ne_zero ^ 2))
          [0] ((Pi.single 2 1 : Fin 3 → ℚ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 3 → ℚ))) = 0 := by
  rw [quasiRBraiding_sl2WeylTwo_sl2WeylTwo, sl2RibbonDatum_bicharacter]
  simp only [map_smul, map_add, map_sub, tmulCoord_tmul, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Units.val_inv_eq_inv_val] <;> norm_num

/-- The map `τ ∘ c ∘ τ` on the tensor square of the vector representation of `SL₂`, on the four
basis tensors: it is the braiding read as a map `V ⊗ W → W ⊗ V`. -/
theorem comm_quasiRBraiding_comm_sl2Vector :
    ((TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap ∘ₗ
        quasiRBraiding D (sl2Vector k q) (sl2Vector k q) [0] ∘ₗ
          (TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap)
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      (((D.bicharacter 1 1)⁻¹ : kˣ) : k) •
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) ∧
    ((TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap ∘ₗ
        quasiRBraiding D (sl2Vector k q) (sl2Vector k q) [0] ∘ₗ
          (TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap)
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      ((D.bicharacter 1 1 : kˣ) : k) •
        ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k) -
          ((q : k) - ((q⁻¹ : kˣ) : k)) •
            (Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) ∧
    ((TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap ∘ₗ
        quasiRBraiding D (sl2Vector k q) (sl2Vector k q) [0] ∘ₗ
          (TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap)
        ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      ((D.bicharacter 1 1 : kˣ) : k) •
        ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) ∧
    ((TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap ∘ₗ
        quasiRBraiding D (sl2Vector k q) (sl2Vector k q) [0] ∘ₗ
          (TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap)
        ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      (((D.bicharacter 1 1)⁻¹ : kˣ) : k) •
        ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul, quasiRBraiding_sl2Vector_zero_zero, map_smul,
      TensorProduct.comm_tmul]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul, quasiRBraiding_sl2Vector_one_zero, map_smul, map_sub, map_smul,
      TensorProduct.comm_tmul, TensorProduct.comm_tmul]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul, quasiRBraiding_sl2Vector_zero_one, map_smul,
      TensorProduct.comm_tmul]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul, quasiRBraiding_sl2Vector_one_one, map_smul,
      TensorProduct.comm_tmul]

/-- A linear map on the tensor square of `k²` with the four values of `τ ∘ c ∘ τ` is a two-sided
inverse of the R-matrix braiding `vectorBraid k σ`, when `σ² = q`. -/
theorem vectorBraid_comp_eq_id_of_values {σ : kˣ} (hσ : σ ^ 2 = q)
    (f : (Fin 2 → k) ⊗[k] (Fin 2 → k) →ₗ[k] (Fin 2 → k) ⊗[k] (Fin 2 → k))
    (h00 : f ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      ((σ⁻¹ : kˣ) : k) • ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)))
    (h01 : f ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      (σ : k) • ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k) -
        ((q : k) - ((q⁻¹ : kˣ) : k)) •
          (Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)))
    (h10 : f ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 0 1 : Fin 2 → k)) =
      (σ : k) • ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)))
    (h11 : f ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k)) =
      ((σ⁻¹ : kˣ) : k) • ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] (Pi.single 1 1 : Fin 2 → k))) :
    vectorBraid k σ ∘ₗ f = LinearMap.id ∧ f ∘ₗ vectorBraid k σ = LinearMap.id := by
  have hq : ((σ ^ 2 : kˣ) : k) = (q : k) := by rw [hσ]
  have hq' : (((σ ^ 2)⁻¹ : kˣ) : k) = ((q⁻¹ : kˣ) : k) := by rw [hσ]
  constructor
  · refine ((Pi.basisFun k (Fin 2)).tensorProduct (Pi.basisFun k (Fin 2))).ext fun p => ?_
    obtain ⟨a, b⟩ := p
    rw [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply,
      LinearMap.comp_apply, LinearMap.id_apply]
    fin_cases a <;> fin_cases b
    · change vectorBraid k σ (f ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] Pi.single 0 1)) = _
      rw [h00, map_smul, vectorBraid_zero_zero, smul_smul, Units.inv_mul, one_smul]
      rfl
    · change vectorBraid k σ (f ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] Pi.single 1 1)) = _
      rw [h01, map_smul, map_sub, map_smul, vectorBraid_one_zero, vectorBraid_zero_one, hq, hq',
        smul_add, smul_smul, smul_smul, mul_comm ((q : k) - ((q⁻¹ : kˣ) : k)),
        add_sub_cancel_right, smul_smul, Units.mul_inv, one_smul]
      rfl
    · change vectorBraid k σ (f ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] Pi.single 0 1)) = _
      rw [h10, map_smul, vectorBraid_zero_one, smul_smul, Units.mul_inv, one_smul]
      rfl
    · change vectorBraid k σ (f ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] Pi.single 1 1)) = _
      rw [h11, map_smul, vectorBraid_one_one, smul_smul, Units.inv_mul, one_smul]
      rfl
  · refine ((Pi.basisFun k (Fin 2)).tensorProduct (Pi.basisFun k (Fin 2))).ext fun p => ?_
    obtain ⟨a, b⟩ := p
    rw [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply,
      LinearMap.comp_apply, LinearMap.id_apply]
    fin_cases a <;> fin_cases b
    · change f (vectorBraid k σ ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] Pi.single 0 1)) = _
      rw [vectorBraid_zero_zero, map_smul, h00, smul_smul, Units.mul_inv, one_smul]
      rfl
    · change f (vectorBraid k σ ((Pi.single 0 1 : Fin 2 → k) ⊗ₜ[k] Pi.single 1 1)) = _
      rw [vectorBraid_zero_one, map_smul, h10, smul_smul, Units.inv_mul, one_smul]
      rfl
    · change f (vectorBraid k σ ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] Pi.single 0 1)) = _
      rw [vectorBraid_one_zero, map_smul, map_add, map_smul, h01, h10, hq, hq', smul_sub,
        smul_smul, smul_smul, mul_comm ((q : k) - ((q⁻¹ : kˣ) : k)), sub_add_cancel, smul_smul,
        Units.inv_mul, one_smul]
      rfl
    · change f (vectorBraid k σ ((Pi.single 1 1 : Fin 2 → k) ⊗ₜ[k] Pi.single 1 1)) = _
      rw [vectorBraid_one_one, map_smul, h11, smul_smul, Units.mul_inv, one_smul]
      rfl

/-- The braiding of the tensor square of the vector representation of `SL₂`, read as a map
`V ⊗ W → W ⊗ V` through the exchange of the factors, is a right inverse of the R-matrix
braiding `vectorBraid` of the square root `σ = q^((1, 1))`. -/
theorem vectorBraid_comp_comm_quasiRBraiding_comm :
    vectorBraid k (D.bicharacter 1 1) ∘ₗ
        ((TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap ∘ₗ
          quasiRBraiding D (sl2Vector k q) (sl2Vector k q) [0] ∘ₗ
            (TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap) = LinearMap.id := by
  obtain ⟨h00, h01, h10, h11⟩ := comm_quasiRBraiding_comm_sl2Vector D
  exact (vectorBraid_comp_eq_id_of_values D.bicharacter_one_one_sq _ h00 h01 h10 h11).1

/-- The braiding of the tensor square of the vector representation of `SL₂`, read as a map
`V ⊗ W → W ⊗ V`, is a left inverse of the R-matrix braiding `vectorBraid`: with the theorem
before, the two are inverse isomorphisms. -/
theorem comm_quasiRBraiding_comm_comp_vectorBraid :
    ((TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap ∘ₗ
        quasiRBraiding D (sl2Vector k q) (sl2Vector k q) [0] ∘ₗ
          (TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap) ∘ₗ
      vectorBraid k (D.bicharacter 1 1) = LinearMap.id := by
  obtain ⟨h00, h01, h10, h11⟩ := comm_quasiRBraiding_comm_sl2Vector D
  exact (vectorBraid_comp_eq_id_of_values D.bicharacter_one_one_sq _ h00 h01 h10 h11).2

/-- **The braiding by the quasi-R-matrix commutes with the quantum group, with no hypothesis.**
On the tensor square of the vector representation of `SL₂` the map `τ ∘ c ∘ τ` commutes with the
action of every element `a` of the integral form of the quantum group, the action on the tensor
square being the one through the coproduct `Δ E = E ⊗ K + 1 ⊗ E`.  This holds over every
commutative ring `k`, for every unit `q` and every data `D`: no braiding of the category is
assumed.  The proof checks the divided powers `E^(r)` and `F^(r)`, for every `r`, on the four
basis tensors, from the four values of `τ ∘ c ∘ τ`, and that the degrees are preserved. -/
theorem comm_quasiRBraiding_comm_comp_rho_sl2Vector (a : RestrictedUq sl2.latticeDatum k q) :
    ((TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap ∘ₗ
        quasiRBraiding D (sl2Vector k q) (sl2Vector k q) [0] ∘ₗ
          (TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap) ∘ₗ
      (tensorObj (sl2Vector k q) (sl2Vector k q)).ρ a =
    (tensorObj (sl2Vector k q) (sl2Vector k q)).ρ a ∘ₗ
      ((TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap ∘ₗ
        quasiRBraiding D (sl2Vector k q) (sl2Vector k q) [0] ∘ₗ
          (TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap) := by
  obtain ⟨h00, h01, h10, h11⟩ := comm_quasiRBraiding_comm_sl2Vector D
  exact RestrictedUq.comp_tensorRep_sl2Vect_of_values D.bicharacter_one_one_sq _ h00 h01 h10 h11 a

/-- **The braiding by the quasi-R-matrix is a morphism of `Rep_q(SL₂)`.**  There is a morphism of
the object `V(1) ⊗ V(1)` of `Rep_q(SL₂)` to itself whose linear map is `τ ∘ c ∘ τ`, for the
braiding `c` of the vector representation with itself: the map commutes with the action of the
quantum group and preserves the degrees, over every commutative ring and with no hypothesis on
the category. -/
theorem exists_hom_eq_comm_quasiRBraiding_comm :
    ∃ f : sl2Vector k q ⊗ sl2Vector k q ⟶ sl2Vector k q ⊗ sl2Vector k q,
      f.1 = (TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap ∘ₗ
        quasiRBraiding D (sl2Vector k q) (sl2Vector k q) [0] ∘ₗ
          (TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap := by
  obtain ⟨h00, h01, h10, h11⟩ := comm_quasiRBraiding_comm_sl2Vector D
  exact ⟨⟨_, comm_quasiRBraiding_comm_comp_rho_sl2Vector D,
    RestrictedUq.mem_tensorGrading_sl2Vect_of_values _ h00 h01 h10 h11⟩, rfl⟩

/-- The braiding is not the exchange of the factors: for `SL₂` over `ℚ` with `q = 4` and the
square root `2`, the braiding of the tensor square of the vector representation multiplies
`e_0 ⊗ e_0` by `1/2`. -/
theorem quasiRBraiding_ne_comm :
    quasiRBraiding (sl2RibbonDatum ℚ (Units.mk0 2 two_ne_zero))
        (sl2Vector ℚ (Units.mk0 2 two_ne_zero ^ 2)) (sl2Vector ℚ (Units.mk0 2 two_ne_zero ^ 2))
        [0] ≠ (TensorProduct.comm ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)).toLinearMap := by
  intro h
  have h1 := LinearMap.congr_fun h
    ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ))
  rw [quasiRBraiding_sl2Vector_zero_zero, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    sl2RibbonDatum_bicharacter] at h1
  have h2 := congrArg (tmulCoord (k := ℚ) (0 : Fin 2) (0 : Fin 2)) h1
  rw [map_smul, tmulCoord_tmul, Pi.single_eq_same, mul_one, smul_eq_mul, mul_one, mul_one,
    zpow_one, Units.val_inv_eq_inv_val, Units.val_mk0] at h2
  norm_num at h2

/-- The braiding `c` itself does not commute with the action of the quantum group on
`tensorObj`, which is the one through the coproduct `Δ E = E ⊗ K + 1 ⊗ E`, opposite to
Lusztig's: for `SL₂` over `ℚ` with `q = 4` and the square root `2`, on the tensor square of the
vector representation `c (E (e_1 ⊗ e_0)) = 2 e_0 ⊗ e_0` and `E (c (e_1 ⊗ e_0)) = -28 e_0 ⊗ e_0`.
The map that commutes is `τ ∘ c ∘ τ` (`comm_quasiRBraiding_comm_comp_rho_sl2Vector`). -/
theorem quasiRBraiding_comp_rho_ne :
    quasiRBraiding (sl2RibbonDatum ℚ (Units.mk0 2 two_ne_zero))
        (sl2Vector ℚ (Units.mk0 2 two_ne_zero ^ 2)) (sl2Vector ℚ (Units.mk0 2 two_ne_zero ^ 2))
        [0] ∘ₗ
      (tensorObj (sl2Vector ℚ (Units.mk0 2 two_ne_zero ^ 2))
        (sl2Vector ℚ (Units.mk0 2 two_ne_zero ^ 2))).ρ
          (E sl2.latticeDatum ℚ (Units.mk0 2 two_ne_zero ^ 2) 0 1) ≠
    (tensorObj (sl2Vector ℚ (Units.mk0 2 two_ne_zero ^ 2))
        (sl2Vector ℚ (Units.mk0 2 two_ne_zero ^ 2))).ρ
          (E sl2.latticeDatum ℚ (Units.mk0 2 two_ne_zero ^ 2) 0 1) ∘ₗ
      quasiRBraiding (sl2RibbonDatum ℚ (Units.mk0 2 two_ne_zero))
        (sl2Vector ℚ (Units.mk0 2 two_ne_zero ^ 2)) (sl2Vector ℚ (Units.mk0 2 two_ne_zero ^ 2))
        [0] := by
  intro h
  let T : Module.End ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ)) :=
    (tensorObj (sl2Vector ℚ (Units.mk0 2 two_ne_zero ^ 2))
      (sl2Vector ℚ (Units.mk0 2 two_ne_zero ^ 2))).ρ
        (E sl2.latticeDatum ℚ (Units.mk0 2 two_ne_zero ^ 2) 0 1)
  have hE10 : T ((Pi.single 1 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ)) =
      (((Units.mk0 2 two_ne_zero ^ 2 : ℚˣ) : ℚ)) •
        ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ)) :=
    tensorRep_sl2Vect_E_down_up ℚ _
  have hE01 : T ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)) =
      ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ)) :=
    tensorRep_sl2Vect_E_up_down ℚ _
  have h1 : quasiRBraiding (sl2RibbonDatum ℚ (Units.mk0 2 two_ne_zero))
        (sl2Vector ℚ (Units.mk0 2 two_ne_zero ^ 2)) (sl2Vector ℚ (Units.mk0 2 two_ne_zero ^ 2))
        [0] (T ((Pi.single 1 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ))) =
      T (quasiRBraiding (sl2RibbonDatum ℚ (Units.mk0 2 two_ne_zero))
        (sl2Vector ℚ (Units.mk0 2 two_ne_zero ^ 2)) (sl2Vector ℚ (Units.mk0 2 two_ne_zero ^ 2))
        [0] ((Pi.single 1 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ))) :=
    LinearMap.congr_fun h _
  rw [hE10, map_smul, quasiRBraiding_sl2Vector_zero_zero, quasiRBraiding_sl2Vector_one_zero,
    map_smul, map_sub, map_smul, hE01, hE10, sl2RibbonDatum_bicharacter] at h1
  have h2 := congrArg (tmulCoord (k := ℚ) (0 : Fin 2) (0 : Fin 2)) h1
  simp only [map_smul, map_sub, tmulCoord_tmul, Pi.single_eq_same, smul_eq_mul, mul_one,
    Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_inv_eq_inv_val, zpow_one] at h2
  norm_num at h2

end Sl2

section Sl3

variable {k : Type u} [CommRing k] {q : kˣ} (D : RibbonDatum sl3 k q)

/-- Rank two: on the tensor square of the vector representation of `SL₃`, along either reduced
word `0, 1, 0` or `1, 0, 1` of the longest element of the Weyl group, for basis vectors `e_a`,
`e_b` of weights `ε_a`, `ε_b`: `c (e_b ⊗ e_a) = q^(-(ε_a, ε_b)) (e_a ⊗ e_b - (q - q⁻¹) e_b ⊗ e_a)`
when `a < b`, and `c (e_b ⊗ e_a) = q^(-(ε_a, ε_b)) e_a ⊗ e_b` otherwise. -/
theorem quasiRBraiding_sl3Vector {w : List (Fin 2)} (hw : sl3.cartan.IsLongestWord w)
    (a b : Fin 3) :
    quasiRBraiding D (sl3Vector k q) (sl3Vector k q) w
        ((Pi.single b 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single a 1 : Fin 3 → k)) =
      (((D.bicharacter (Sl3Vector.weightCoord a) (Sl3Vector.weightCoord b))⁻¹ : kˣ) : k) •
        ((Pi.single a 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single b 1 : Fin 3 → k) -
          (if a < b then (q : k) - ((q⁻¹ : kˣ) : k) else 0) •
            ((Pi.single b 1 : Fin 3 → k) ⊗ₜ[k] (Pi.single a 1 : Fin 3 → k))) := by
  rw [quasiRBraiding_tmul D (sl3Vector k q) (sl3Vector k q) w (sl3Vector_single_mem k q a 1)
    (sl3Vector_single_mem k q b 1), quasiR_sl3Vector k q hw]

end Sl3

section Braided

variable {k : Type u} [CommRing k] {q : kˣ} (D : RibbonDatum sl2 k q)
  [BraidedCategory (FreeLusztigRep sl2 k q)]

/-- The braiding by the quasi-R-matrix and the braidings of `Rep_q^fd(SL₂)` with the values of
the R-matrix of the data `D` on highest weight vectors (`FreeLusztigRep.IsRMatrixBraiding`): on
the tensor square of the vector representation the map `τ ∘ c ∘ τ` is the inverse of such a
braiding.  The two are the two braidings of `Rep_q(SL₂)`, inverse to each other, for the
tensor product of the coproduct `Δ E = E ⊗ K + 1 ⊗ E`. -/
theorem braiding_inv_sl2Vect (h : FreeLusztigRep.IsRMatrixBraiding D) :
    (β_ (FreeLusztigRep.sl2Vect k q) (FreeLusztigRep.sl2Vect k q)).inv.hom.1 =
      (TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap ∘ₗ
        quasiRBraiding D (sl2Vector k q) (sl2Vector k q) [0] ∘ₗ
          (TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap := by
  have hb := FreeLusztigRep.IsRMatrixBraiding.braiding_sl2Vector D h
  have hinv : (β_ (FreeLusztigRep.sl2Vect k q) (FreeLusztigRep.sl2Vect k q)).inv.hom.1 ∘ₗ
      (β_ (FreeLusztigRep.sl2Vect k q) (FreeLusztigRep.sl2Vect k q)).hom.hom.1 = LinearMap.id :=
    congrArg (fun f => f.hom.1)
      (β_ (FreeLusztigRep.sl2Vect k q) (FreeLusztigRep.sl2Vect k q)).hom_inv_id
  refine LinearMap.ext fun t => ?_
  have e1 := LinearMap.congr_fun (vectorBraid_comp_comm_quasiRBraiding_comm D) t
  have e2 := LinearMap.congr_fun hinv
    (((TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap ∘ₗ
      quasiRBraiding D (sl2Vector k q) (sl2Vector k q) [0] ∘ₗ
        (TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap) t)
  have e3 := LinearMap.congr_fun hb
    (((TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap ∘ₗ
      quasiRBraiding D (sl2Vector k q) (sl2Vector k q) [0] ∘ₗ
        (TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)).toLinearMap) t)
  exact (congrArg (β_ (FreeLusztigRep.sl2Vect k q) (FreeLusztigRep.sl2Vect k q)).inv.hom.1
    (e3.trans e1)).symm.trans e2

end Braided

end LusztigRep

end QuantumGroup
