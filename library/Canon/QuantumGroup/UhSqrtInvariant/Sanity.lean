/-
Tests of the universal invariant of bottom tangles for the quantum group over power series in
`√h`.
-/
import Canon.QuantumGroup.UhSqrtInvariant
import Canon.Hadic.UniversalInvariant.Sanity
import Canon.Lemmas.Hadic.BottomTangleInvariant
import Canon.Lemmas.Hadic.RibbonLaws
import Canon.Lemmas.QuantumGroup.UhSqrtInvariant
import Canon.Lemmas.QuantumGroup.UhVectorClasp
import Canon.Lemmas.QuantumGroup.UhVectorInvariant
import Canon.Lemmas.QuantumInvariant.Modules
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.RootSystem.RankOne
import Canon.Lemmas.QuantumGroup.HadicPBW.SqrtBaseChange
import Canon.QuantumGroup.UhCartan.Sanity
import Canon.QuantumGroup.UhInvariant.Sanity

/-!
# Tests for the universal invariant of `U_√h`

* The trivial bottom tangles and the arc with a zigzag have the invariant `1`; the clasp has the
  clasp element, and the arc with a curl through a minimum the ribbon element `∑ S(α) K_{-2ρ} β`.
* The invariant does not depend on the longest reduced word.  For every bottom tangle it is the
  invariant for `U_h(𝔤)` with its scalars extended along `h ↦ X²`.
* `K_{-2ρ}` is a balanced element: `S²(x) = K_{-2ρ} x K_{2ρ}`.  In every type the ribbon element is
  central and invertible, and the clasp element `c` has `(id ⊗̂ S²)(c) = c₂₁`.
* In the vector representation for `𝔰𝔩₂` the two curls act by `v^{3/2}` and `v^{-3/2}`, where
  `v = e^{h/2}` and `h = X²`: these are the values of the invariant of `U_h(𝔰𝔩₂)` at `v = e^{h/2}`
  with `h` replaced by `X²`.
-/

namespace QuantumGroup.UhSqrtInvariantSanity

open PowerSeries TensorProduct Diagram.Sliced BottomWord UhB

section General

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I)

/-- The trivial bottom tangles with one and with two components have the invariant `1`. -/
theorem universalInvariant_trivial (hC : C.IsFiniteType)
    (w : {w : List I // C.IsLongestWord w}) :
    UhSqrt.universalInvariant k C hC w (trivial 1) 1 = 1 ∧
      UhSqrt.universalInvariant k C hC w (trivial 2) 2 = 1 :=
  ⟨Hadic.UniversalInvariantSanity.universalInvariant_trivial_one k _ _ _,
    Hadic.UniversalInvariantSanity.universalInvariant_trivial_two k _ _ _⟩

/-- **Independence of the word.**  The invariant is the same along every reduced word of the longest
element of the Weyl group. -/
theorem universalInvariant_eq_of_isLongestWord (hC : C.IsFiniteType)
    (w w' : {w : List I // C.IsLongestWord w}) (T : List (List Diagram.Elementary)) (n : ℕ) :
    UhSqrt.universalInvariant k C hC w T n = UhSqrt.universalInvariant k C hC w' T n := by
  unfold UhSqrt.universalInvariant
  rw [UhSqrt.rMatrixOp_eq_of_isLongestWord k C hC w.2 w'.2]

/-- **Extension of scalars.**  The invariant of every bottom tangle is its invariant for `U_h(𝔤)`,
carried to `U_√h` by the map of the tensor powers that keeps the generators and sends `h` to
`X²`. -/
theorem exists_map_universalInvariant (hC : C.IsFiniteType)
    (w : {w : List I // C.IsLongestWord w}) (n : ℕ) :
    ∃ (Θ : UhB k C (halfParameter k) →+* UhSqrt k C)
      (Θn : Hadic.completedPower k (UhB k C (halfParameter k)) n →+*
        Hadic.completedPower k (UhSqrt k C) n),
      (∀ r u, Θ (r • u) = sqrtHom (RingHom.id k) r • Θ u) ∧
      ((∀ i, Θ (E k C _ i) = E k C (UhSqrt.parameter k) i) ∧
        (∀ i, Θ (F k C _ i) = F k C (UhSqrt.parameter k) i) ∧
        ∀ i, Θ (H k C _ i) = H k C (UhSqrt.parameter k) i) ∧
      (∀ a : Fin n → UhB k C (halfParameter k),
        Θn (Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ a)) =
          Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => Θ (a i))) ∧
        ∀ T, Θn (universalInvariant k C hC w T n) = UhSqrt.universalInvariant k C hC w T n :=
  let ⟨Θ, Θn, h, hg, _, ht, hT⟩ :=
    UhSqrt.exists_map_universalInvariant k C (RingHom.id k) hC w n
  ⟨Θ, Θn, h, hg, ht, hT⟩

/-- The arc with a zigzag is another diagram of the trivial bottom tangle. -/
theorem universalInvariant_zigzag (hC : C.IsFiniteType) (w : {w : List I // C.IsLongestWord w}) :
    UhSqrt.universalInvariant k C hC w zigzag 1 = 1 :=
  Hadic.UniversalInvariantSanity.universalInvariant_zigzag_of_isUnit k _ _ (Units.isUnit _)

/-- The arc with a curl through a minimum has the ribbon element. -/
theorem universalInvariant_curl (hC : C.IsFiniteType) (w : {w : List I // C.IsLongestWord w}) :
    UhSqrt.universalInvariant k C hC w curl 1 =
      Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 =>
        Hadic.ribbonFormula k (antipode k C (UhSqrt.parameter k))
          (rMatrixOp k C (UhSqrt.parameter k) hC w)
          (rootK k C (UhSqrt.parameter k) (-C.twoRho) : UhB k C (UhSqrt.parameter k))) :=
  Hadic.universalInvariant_curl_eq k _ _ _

/-- The clasp has the clasp element. -/
theorem universalInvariant_clasp (hC : C.IsFiniteType) (w : {w : List I // C.IsLongestWord w}) :
    UhSqrt.universalInvariant k C hC w clasp 2 =
      Hadic.UniversalInvariantSanity.pairPower k
        (Hadic.claspElement k (A := UhB k C (UhSqrt.parameter k))
          (antipode k C (UhSqrt.parameter k)) (rMatrixOp k C (UhSqrt.parameter k) hC w)) :=
  Hadic.UniversalInvariantSanity.universalInvariant_clasp k _ (antipode_mul k C _) _ _

/-- The element put at the minima is balanced. -/
theorem antipode_antipode (hC : C.IsFiniteType) (x : UhB k C (UhSqrt.parameter k)) :
    antipode k C (UhSqrt.parameter k) (antipode k C (UhSqrt.parameter k) x) =
      (rootK k C (UhSqrt.parameter k) (-C.twoRho) : UhB k C (UhSqrt.parameter k)) * x *
        (rootK k C (UhSqrt.parameter k) C.twoRho : UhB k C (UhSqrt.parameter k)) := by
  have hsum : ∀ j, (C.twoRho.sum fun i n => n * C.pairing i j) = (C.d j : ℤ) * 2 := by
    intro j
    rw [Finsupp.sum_fintype _ _ (by simp), mul_comm]
    exact hC.form_twoRho_simpleRoot j
  rw [UhCartanSanity.rootK_neg]
  refine antipode_antipode_eq_conj k C _ (rootK k C (UhSqrt.parameter k) C.twoRho)
    (fun i => ?_) (fun i => ?_) (fun i => ?_) x
  · rw [UhCartanSanity.rootK_mul_E, hsum, zpow_mul, zpow_natCast]
  · rw [UhCartanSanity.rootK_mul_F, hsum, ← zpow_natCast, ← zpow_mul, mul_neg]
  · rw [UhCartanSanity.rootK_val]
    exact (cartanEval_commute (UhCartanSanity.rootH_commute_H k C _ C.twoRho i) _).eq

/-- **The ribbon element.**  In every type the value on the arc with a curl is central and
invertible. -/
theorem exists_universalInvariant_curl_central (hC : C.IsFiniteType)
    (w : {w : List I // C.IsLongestWord w}) :
    ∃ r : (UhSqrt k C)ˣ, (∀ x : UhSqrt k C, r * x = x * r) ∧
      UhSqrt.universalInvariant k C hC w curl 1 =
        Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => (r : UhSqrt k C)) := by
  have h := UhSqrt.isAntipode k C
  have hR := UhSqrt.isUniversalRMatrix_rMatrixOp k C hC w.2
  have hg : ∀ x : UhB k C (UhSqrt.parameter k),
      (rootK k C (UhSqrt.parameter k) (-C.twoRho) : UhB k C (UhSqrt.parameter k)) * x =
        antipode k C (UhSqrt.parameter k) (antipode k C (UhSqrt.parameter k) x) *
          (rootK k C (UhSqrt.parameter k) (-C.twoRho) : UhB k C (UhSqrt.parameter k)) := by
    intro x
    rw [antipode_antipode k C hC, UhCartanSanity.rootK_neg, mul_assoc, Units.mul_inv, mul_one]
  obtain ⟨r, hr⟩ := (hR.isUnit_antipode_drinfeldElement k h).mul
    (rootK k C (UhSqrt.parameter k) (-C.twoRho)).isUnit
  refine ⟨r, fun x => ?_, ?_⟩
  · rw [hr]
    exact hR.antipode_drinfeldElement_mul_central k h hg x
  · rw [universalInvariant_curl, hr, Hadic.ribbonFormula,
      h.completionLinearLift_antipode_mul_mul k hg]
    rfl

/-- **The clasp element.**  In every type the value `c` on the clasp has `(id ⊗̂ S²)(c) = c₂₁`. -/
theorem exists_universalInvariant_clasp_symmetric (hC : C.IsFiniteType)
    (w : {w : List I // C.IsLongestWord w}) :
    ∃ c : Hadic.completedTensor k (UhB k C (UhSqrt.parameter k)) (UhB k C (UhSqrt.parameter k)),
      UhSqrt.universalInvariant k C hC w clasp 2 = Hadic.UniversalInvariantSanity.pairPower k c ∧
        Hadic.completionLinearMap k (TensorProduct.map LinearMap.id
          (antipode k C (UhSqrt.parameter k) ∘ₗ antipode k C (UhSqrt.parameter k))) c =
            Hadic.completedTensorComm k _ _ c :=
  ⟨_, universalInvariant_clasp k C hC w, UhSqrt.completionLinearMap_claspElement k C hC w.2⟩

end General

section SlTwo

variable (k : Type*) [CommRing k] [Algebra ℚ k]

/-- The unit `v^{1/2}` of the vector representation has cube `e^{3h/4}`, `h = X²`. -/
theorem q_quarter_pow_three :
    ((q k (UhSqrt.parameter k * PowerSeries.C (algebraMap ℚ k
        (((CartanDatum.typeA 1).d 0 : ℚ) / 2))) : k⟦X⟧ˣ) : k⟦X⟧) ^ 3 =
      ((q k (PowerSeries.C (algebraMap ℚ k (3 / 4)) * X) : k⟦X⟧ˣ) : k⟦X⟧) := by
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [← Units.val_pow_eq_pow_val, ← q_nsmul_eq, hd, UhSqrt.parameter, Algebra.smul_def,
    IsScalarTower.algebraMap_apply ℚ k k⟦X⟧, nsmul_eq_mul, Nat.cast_ofNat,
    ← map_ofNat (PowerSeries.C : k →+* k⟦X⟧) 3]
  rw [show (algebraMap k k⟦X⟧) (algebraMap ℚ k 2⁻¹) = PowerSeries.C (algebraMap ℚ k 2⁻¹) from rfl,
    mul_comm (PowerSeries.C (algebraMap ℚ k 2⁻¹)) X, mul_assoc X, ← mul_left_comm X, ← map_mul,
    ← map_mul, mul_comm X, ← map_ofNat (algebraMap ℚ k) 3, ← map_mul, ← map_mul]
  norm_num

/-- The matrix `diag (x x², x y² + y (x² - y²) x²)` is the scalar `x³` when `x y = 1`. -/
theorem kink_matrix_apply {R : Type*} [CommRing R] {x y : R} (h : x * y = 1) (a b : Fin 2) :
    (!![x * x ^ 2, 0; 0, x * y ^ 2 + y * (x ^ 2 - y ^ 2) * x ^ 2] :
      Matrix (Fin 2) (Fin 2) R) a b = if a = b then x ^ 3 else 0 := by
  fin_cases a <;> fin_cases b <;> simp
  · ring
  · linear_combination (x ^ 3 - x * y ^ 2) * h

/-- The matrix `diag (y y², y x² - y (x² - y²) x² y²)` is the scalar `y³` when `x y = 1`. -/
theorem curl_matrix_apply {R : Type*} [CommRing R] {x y : R} (h : x * y = 1) (a b : Fin 2) :
    (!![y * y ^ 2, 0; 0, y * x ^ 2 - y * (x ^ 2 - y ^ 2) * x ^ 2 * y ^ 2] :
      Matrix (Fin 2) (Fin 2) R) a b = if a = b then y ^ 3 else 0 := by
  fin_cases a <;> fin_cases b <;> simp
  · ring
  · linear_combination (x * y + 1) * (y ^ 3 - x ^ 2 * y) * h

/-- In the vector representation the arc with a positive curl acts by `e^{3h/4}`, `h = X²`. -/
theorem vectorRep_universalInvariant_kink (hC : (CartanDatum.typeA 1).IsFiniteType)
    (a b : Fin 2) :
    Hadic.completedPowerForm k
        (fun _ : Fin 1 => Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ a b ∘ₗ
          (rankOneRep k (CartanDatum.typeA 1) (UhSqrt.parameter k)).toLinearMap)
        (UhSqrt.universalInvariant k (CartanDatum.typeA 1) hC
          ⟨[0], CartanDatum.isLongestWord_typeA_one⟩ kink 1) =
      if a = b then ((q k (PowerSeries.C (algebraMap ℚ k (3 / 4)) * X) : k⟦X⟧ˣ) : k⟦X⟧)
      else 0 := by
  rw [← q_quarter_pow_three]
  exact (completedPowerForm_universalInvariant_kink (0 : Fin 1) _
    (rMatrixOp k (CartanDatum.typeA 1) (UhSqrt.parameter k) hC [0])
    (tensorRep_rMatrixOp_singleton k _ _ hC 0)
    (rankOneRep_ringInverse_rootK_of_apply_eq_one k _ _ 0
      QuantumInvariant.twoRho_typeA_one).1 a b).trans (kink_matrix_apply (Units.mul_inv _) a b)

/-- In the vector representation the ribbon element acts by `e^{-3h/4}`, `h = X²`. -/
theorem vectorRep_universalInvariant_curl (hC : (CartanDatum.typeA 1).IsFiniteType)
    (a b : Fin 2) :
    Hadic.completedPowerForm k
        (fun _ : Fin 1 => Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ a b ∘ₗ
          (rankOneRep k (CartanDatum.typeA 1) (UhSqrt.parameter k)).toLinearMap)
        (UhSqrt.universalInvariant k (CartanDatum.typeA 1) hC
          ⟨[0], CartanDatum.isLongestWord_typeA_one⟩ curl 1) =
      if a = b then (((q k (PowerSeries.C (algebraMap ℚ k (3 / 4)) * X))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)
      else 0 := by
  have h3 : (((q k (PowerSeries.C (algebraMap ℚ k (3 / 4)) * X))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) =
      (((q k (UhSqrt.parameter k * PowerSeries.C (algebraMap ℚ k
        (((CartanDatum.typeA 1).d 0 : ℚ) / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ 3 := by
    rw [← Units.val_pow_eq_pow_val, inv_pow]
    congr 2
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, q_quarter_pow_three])
  rw [h3]
  exact (completedPowerForm_universalInvariant_curl (0 : Fin 1) _
    (rMatrixOp k (CartanDatum.typeA 1) (UhSqrt.parameter k) hC [0])
    (tensorRep_rMatrixOp_singleton k _ _ hC 0)
    (rankOneRep_rootK_of_apply_eq_one k _ _ 0 QuantumInvariant.twoRho_typeA_one).2 a b).trans
      (curl_matrix_apply (Units.mul_inv _) a b)

/-- The hypotheses of the two tests hold for `𝔰𝔩₂`. -/
theorem exists_finiteType_longestWord :
    (CartanDatum.typeA 1).IsFiniteType ∧ (CartanDatum.typeA 1).IsLongestWord [0] :=
  ⟨CartanDatum.isFiniteType_fin_one _, CartanDatum.isLongestWord_typeA_one⟩

/-- The invariant at `√h` is that of `U_h(𝔰𝔩₂)` with `h = X²`: the matrix coefficients of the
vector representation take on the two curls the images of their values for `U_h`. -/
theorem vectorRep_universalInvariant_eq_sqrtHom (hC : (CartanDatum.typeA 1).IsFiniteType)
    (a b : Fin 2) :
    Hadic.completedPowerForm k
          (fun _ : Fin 1 => Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ a b ∘ₗ
            (rankOneRep k (CartanDatum.typeA 1) (UhSqrt.parameter k)).toLinearMap)
          (UhSqrt.universalInvariant k (CartanDatum.typeA 1) hC
            ⟨[0], CartanDatum.isLongestWord_typeA_one⟩ kink 1) =
        sqrtHom (RingHom.id k) (Hadic.completedPowerForm k
          (fun _ : Fin 1 => Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ a b ∘ₗ
            (rankOneRep k (CartanDatum.typeA 1) (halfParameter k)).toLinearMap)
          (universalInvariant k (CartanDatum.typeA 1) hC
            ⟨[0], CartanDatum.isLongestWord_typeA_one⟩ kink 1)) ∧
      Hadic.completedPowerForm k
          (fun _ : Fin 1 => Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ a b ∘ₗ
            (rankOneRep k (CartanDatum.typeA 1) (UhSqrt.parameter k)).toLinearMap)
          (UhSqrt.universalInvariant k (CartanDatum.typeA 1) hC
            ⟨[0], CartanDatum.isLongestWord_typeA_one⟩ curl 1) =
        sqrtHom (RingHom.id k) (Hadic.completedPowerForm k
          (fun _ : Fin 1 => Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ a b ∘ₗ
            (rankOneRep k (CartanDatum.typeA 1) (halfParameter k)).toLinearMap)
          (universalInvariant k (CartanDatum.typeA 1) hC
            ⟨[0], CartanDatum.isLongestWord_typeA_one⟩ curl 1)) := by
  have hq : sqrtHom (RingHom.id k) (q k (PowerSeries.C (algebraMap ℚ k (3 / 4))) : k⟦X⟧) =
      (q k (PowerSeries.C (algebraMap ℚ k (3 / 4)) * X) : k⟦X⟧) := by
    rw [sqrtHom_q, sqrtHom_C, RingHom.id_apply, mul_comm]
  have hu : Units.map (sqrtHom (RingHom.id k) : k⟦X⟧ →* k⟦X⟧)
      (q k (PowerSeries.C (algebraMap ℚ k (3 / 4)))) =
        q k (PowerSeries.C (algebraMap ℚ k (3 / 4)) * X) := Units.ext hq
  have hqi : sqrtHom (RingHom.id k)
      (((q k (PowerSeries.C (algebraMap ℚ k (3 / 4))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) =
        (((q k (PowerSeries.C (algebraMap ℚ k (3 / 4)) * X))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) := by
    rw [← hu, ← map_inv]
    rfl
  rw [vectorRep_universalInvariant_kink k hC a b, vectorRep_universalInvariant_curl k hC a b,
    UhInvariantSanity.vectorRep_universalInvariant_kink k hC a b,
    UhInvariantSanity.vectorRep_universalInvariant_curl k hC a b]
  constructor
  · rw [apply_ite (sqrtHom (RingHom.id k)), map_zero, hq]
  · rw [apply_ite (sqrtHom (RingHom.id k)), map_zero, hqi]

end SlTwo

end QuantumGroup.UhSqrtInvariantSanity
