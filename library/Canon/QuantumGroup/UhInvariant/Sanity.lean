/-
Tests of the universal quantum invariant of bottom tangles for the h-adic quantum group.
-/
import Canon.QuantumGroup.UhInvariant
import Canon.Hadic.UniversalInvariant.Sanity
import Canon.Lemmas.Hadic.BottomTangleInvariant
import Canon.QuantumGroup.UhCartan.Sanity
import Canon.Lemmas.QuantumGroup.RMatrix.WordIndependence
import Canon.Lemmas.QuantumGroup.UhVectorClasp
import Canon.Lemmas.QuantumGroup.UhVectorInvariant
import Canon.Lemmas.QuantumInvariant.Modules
import Canon.Lemmas.RootSystem.RankOne
import Canon.Lemmas.RootSystem.LongestWords

/-!
# Tests for `Canon.QuantumGroup.UhInvariant`

* The universal invariant of the trivial bottom tangles is `1`, and so is that of the arc with
  a zigzag, another diagram of the trivial bottom tangle.
* The universal invariant is the same along every reduced word of the longest element of the
  Weyl group.
* The arc with a curl through a minimum has the ribbon element `r = ∑ S(α) K_{-2ρ} β`, and the
  arc with a positive curl the element `∑ S(α) K_{2ρ} S(β)`; the clasp has the clasp element
  `(S ⊗̂ id)(R₂₁ R)`.
* The element `K_{-2ρ}` put at the minima is the balanced element: `S²(x) = K_{-2ρ} x K_{2ρ}`.
* For `U_h(𝔰𝔩₂)` the matrix coefficients of the vector representation take on these two arcs the
  values of the scalar matrices `e^{-3h/4}` and `e^{3h/4}`: the ribbon element acts on the
  vector representation by `v^{-3/2}`, `v = e^{h/2}`.  So the arc with a curl does not have the
  universal invariant of the trivial arc.  The hypotheses of these tests hold: the datum of type
  `A₁` is of finite type and `[0]` is a reduced word of the longest element.
* For `U_h(𝔰𝔩₂)` the tensor products of two matrix coefficients of the vector representation take
  on the universal invariant of the clasp, which has two components, the entries `-(v - v⁻¹)`
  and `-v⁻² (v - v⁻¹)` of the clasp element at the places of `F ⊗ E` and of `E ⊗ F`: the two
  components are not exchanged.
-/

namespace QuantumGroup

namespace UhInvariantSanity

open PowerSeries TensorProduct Diagram.Sliced BottomWord UhB

section General

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I)

/-- The universal invariant of the trivial bottom tangle with one component is `1`. -/
theorem universalInvariant_trivial_one (hC : C.IsFiniteType)
    (w : {w : List I // C.IsLongestWord w}) :
    universalInvariant k C hC w (trivial 1) 1 = 1 :=
  Hadic.UniversalInvariantSanity.universalInvariant_trivial_one k _ _ _

/-- The universal invariant of the trivial bottom tangle with two components is `1`. -/
theorem universalInvariant_trivial_two (hC : C.IsFiniteType)
    (w : {w : List I // C.IsLongestWord w}) :
    universalInvariant k C hC w (trivial 2) 2 = 1 :=
  Hadic.UniversalInvariantSanity.universalInvariant_trivial_two k _ _ _

/-- **Independence of the word.**  The universal invariant is the same along every reduced word
of the longest element of the Weyl group, for every sliced word `T` and every `n`: over every
commutative `ℚ`-algebra the choice of `w` does not matter. -/
theorem universalInvariant_eq_of_isLongestWord (hC : C.IsFiniteType)
    (w w' : {w : List I // C.IsLongestWord w}) (T : List (List Diagram.Elementary)) (n : ℕ) :
    universalInvariant k C hC w T n = universalInvariant k C hC w' T n := by
  unfold universalInvariant
  rw [show universalRMatrix k C hC w = universalRMatrix k C hC w' from
    rMatrixOp_C_eq_of_isLongestWord k C hC
      ((IsUnit.mk0 (1 / 2 : ℚ) (by norm_num)).map (algebraMap ℚ k)) w.2 w'.2]

/-- The arc with a zigzag is another diagram of the trivial bottom tangle with one component:
its universal invariant is `g g⁻¹ = 1`, with the balanced element at the minimum and its
inverse at the second maximum. -/
theorem universalInvariant_zigzag (hC : C.IsFiniteType) (w : {w : List I // C.IsLongestWord w}) :
    universalInvariant k C hC w zigzag 1 = 1 :=
  Hadic.UniversalInvariantSanity.universalInvariant_zigzag_of_isUnit k _ _ (Units.isUnit _)

/-- **The ribbon element.**  The universal invariant of the arc with a curl through a minimum
is the image of `∑ S(α) K_{-2ρ} β`, the formula of Habiro and Lê for the ribbon element of
`U_h(𝔤)`, for the universal R-matrix `R = ∑ α ⊗ β`. -/
theorem universalInvariant_curl (hC : C.IsFiniteType) (w : {w : List I // C.IsLongestWord w}) :
    universalInvariant k C hC w curl 1 =
      Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 =>
        Hadic.ribbonFormula k (antipode k C (halfParameter k)) (universalRMatrix k C hC w)
          (rootK k C (halfParameter k) (-C.twoRho) : UhB k C (halfParameter k))) :=
  Hadic.universalInvariant_curl_eq k _ _ _

/-- The universal invariant of the arc with a positive curl is the image of
`∑ S(α) K_{2ρ} S(β)`, for the universal R-matrix `R = ∑ α ⊗ β`: the inverse `K_{2ρ}` of the
balanced element sits at the maximum. -/
theorem universalInvariant_kink (hC : C.IsFiniteType) (w : {w : List I // C.IsLongestWord w}) :
    universalInvariant k C hC w kink 1 =
      Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 =>
        Hadic.completionLinearLift k (TensorProduct.lift
          ((LinearMap.mul k⟦X⟧ (UhB k C (halfParameter k))).compl₁₂
            (LinearMap.mulRight k⟦X⟧
                (rootK k C (halfParameter k) C.twoRho : UhB k C (halfParameter k)) ∘ₗ
              antipode k C (halfParameter k))
            (antipode k C (halfParameter k)))) (universalRMatrix k C hC w)) := by
  rw [universalInvariant, Hadic.bottomTangleInvariant_eq_beadProduct k _ _ _ (by decide),
    Hadic.universalInvariant_kink_eq, UhCartanSanity.rootK_neg,
    Ring.inverse_unit, inv_inv]

/-- **The clasp element.**  The universal invariant of the clasp is the clasp element
`(S ⊗̂ id)(R₂₁ R)` of the universal R-matrix. -/
theorem universalInvariant_clasp (hC : C.IsFiniteType) (w : {w : List I // C.IsLongestWord w}) :
    universalInvariant k C hC w clasp 2 =
      Hadic.UniversalInvariantSanity.pairPower k
        (Hadic.claspElement k (antipode k C (halfParameter k)) (universalRMatrix k C hC w)) :=
  Hadic.UniversalInvariantSanity.universalInvariant_clasp k _ (antipode_mul k C _) _ _

end General

section Balanced

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I)

/-- **The balanced element.**  In finite type the square of the antipode is the conjugation by
`K_{-2ρ}`: `S²(x) = K_{-2ρ} x K_{2ρ}`, the property of the balanced element put at the minima
and maxima. -/
theorem antipode_antipode (hC : C.IsFiniteType) (x : UhB k C (halfParameter k)) :
    antipode k C (halfParameter k) (antipode k C (halfParameter k) x) =
      (rootK k C (halfParameter k) (-C.twoRho) : UhB k C (halfParameter k)) * x *
        (rootK k C (halfParameter k) C.twoRho : UhB k C (halfParameter k)) := by
  have hsum : ∀ j, (C.twoRho.sum fun i n => n * C.pairing i j) = (C.d j : ℤ) * 2 := by
    intro j
    rw [Finsupp.sum_fintype _ _ (by simp), mul_comm]
    exact hC.form_twoRho_simpleRoot j
  rw [UhCartanSanity.rootK_neg]
  refine antipode_antipode_eq_conj k C _ (rootK k C (halfParameter k) C.twoRho)
    (fun i => ?_) (fun i => ?_) (fun i => ?_) x
  · rw [UhCartanSanity.rootK_mul_E, hsum, zpow_mul, zpow_natCast]
  · rw [UhCartanSanity.rootK_mul_F, hsum, ← zpow_natCast, ← zpow_mul, mul_neg]
  · rw [UhCartanSanity.rootK_val]
    exact (cartanEval_commute (UhCartanSanity.rootH_commute_H k C _ C.twoRho i) _).eq

end Balanced

section SlTwo

variable (k : Type*) [CommRing k] [Algebra ℚ k]

/-- The unit `e^{h/4}` of the vector representation of `U_h(𝔰𝔩₂)`, with cube `e^{3h/4}`. -/
theorem q_quarter_pow_three :
    ((q k (halfParameter k * PowerSeries.C (algebraMap ℚ k
        (((CartanDatum.typeA 1).d 0 : ℚ) / 2))) : k⟦X⟧ˣ) : k⟦X⟧) ^ 3 =
      ((q k (PowerSeries.C (algebraMap ℚ k (3 / 4))) : k⟦X⟧ˣ) : k⟦X⟧) := by
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [← Units.val_pow_eq_pow_val, ← q_nsmul_eq, hd, halfParameter, ← map_mul, ← map_mul,
    nsmul_eq_mul, Nat.cast_ofNat, ← map_ofNat (PowerSeries.C : k →+* k⟦X⟧) 3,
    ← map_ofNat (algebraMap ℚ k) 3, ← map_mul, ← map_mul]
  norm_num

/-- The matrix `diag (x x², x y² + y (x² - y²) x²)` is the scalar matrix `x³` when `x y = 1`. -/
theorem kink_matrix_apply {R : Type*} [CommRing R] {x y : R} (h : x * y = 1) (a b : Fin 2) :
    (!![x * x ^ 2, 0; 0, x * y ^ 2 + y * (x ^ 2 - y ^ 2) * x ^ 2] :
      Matrix (Fin 2) (Fin 2) R) a b = if a = b then x ^ 3 else 0 := by
  fin_cases a <;> fin_cases b <;> simp
  · ring
  · linear_combination (x ^ 3 - x * y ^ 2) * h

/-- The matrix `diag (y y², y x² - y (x² - y²) x² y²)` is the scalar matrix `y³` when
`x y = 1`. -/
theorem curl_matrix_apply {R : Type*} [CommRing R] {x y : R} (h : x * y = 1) (a b : Fin 2) :
    (!![y * y ^ 2, 0; 0, y * x ^ 2 - y * (x ^ 2 - y ^ 2) * x ^ 2 * y ^ 2] :
      Matrix (Fin 2) (Fin 2) R) a b = if a = b then y ^ 3 else 0 := by
  fin_cases a <;> fin_cases b <;> simp
  · ring
  · linear_combination (x * y + 1) * (y ^ 3 - x ^ 2 * y) * h

/-- **The positive curl in the vector representation of `U_h(𝔰𝔩₂)`.**  The matrix coefficients
of the vector representation, as linear forms, take on the universal invariant of the arc with
a positive curl the entries of the scalar matrix `e^{3h/4}`: this arc carries the inverse of the
ribbon element, which acts on the vector representation by `v^{3/2}`, `v = e^{h/2}`. -/
theorem vectorRep_universalInvariant_kink (hC : (CartanDatum.typeA 1).IsFiniteType)
    (a b : Fin 2) :
    Hadic.completedPowerForm k
        (fun _ : Fin 1 => Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ a b ∘ₗ
          (rankOneRep k (CartanDatum.typeA 1) (halfParameter k)).toLinearMap)
        (universalInvariant k (CartanDatum.typeA 1) hC
          ⟨[0], CartanDatum.isLongestWord_typeA_one⟩ kink 1) =
      if a = b then ((q k (PowerSeries.C (algebraMap ℚ k (3 / 4))) : k⟦X⟧ˣ) : k⟦X⟧) else 0 := by
  rw [← q_quarter_pow_three]
  exact (completedPowerForm_universalInvariant_kink (0 : Fin 1) _
    (universalRMatrix k (CartanDatum.typeA 1) hC
      ⟨[0], CartanDatum.isLongestWord_typeA_one⟩) (tensorRep_rMatrixOp_singleton k _ _ hC 0)
    (rankOneRep_ringInverse_rootK_of_apply_eq_one k _ _ 0
      QuantumInvariant.twoRho_typeA_one).1 a b).trans (kink_matrix_apply (Units.mul_inv _) a b)

/-- **The ribbon element in the vector representation of `U_h(𝔰𝔩₂)`.**  The matrix coefficients
of the vector representation take on the universal invariant of the arc with a curl through a
minimum the entries of the scalar matrix `e^{-3h/4}`: the ribbon element acts on the vector
representation by `v^{-3/2}`, `v = e^{h/2}`. -/
theorem vectorRep_universalInvariant_curl (hC : (CartanDatum.typeA 1).IsFiniteType)
    (a b : Fin 2) :
    Hadic.completedPowerForm k
        (fun _ : Fin 1 => Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ a b ∘ₗ
          (rankOneRep k (CartanDatum.typeA 1) (halfParameter k)).toLinearMap)
        (universalInvariant k (CartanDatum.typeA 1) hC
          ⟨[0], CartanDatum.isLongestWord_typeA_one⟩ curl 1) =
      if a = b then (((q k (PowerSeries.C (algebraMap ℚ k (3 / 4))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)
      else 0 := by
  have h3 : (((q k (PowerSeries.C (algebraMap ℚ k (3 / 4))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) =
      (((q k (halfParameter k * PowerSeries.C (algebraMap ℚ k
        (((CartanDatum.typeA 1).d 0 : ℚ) / 2))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ 3 := by
    rw [← Units.val_pow_eq_pow_val, inv_pow]
    congr 2
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, q_quarter_pow_three])
  rw [h3]
  exact (completedPowerForm_universalInvariant_curl (0 : Fin 1) _
    (universalRMatrix k (CartanDatum.typeA 1) hC
      ⟨[0], CartanDatum.isLongestWord_typeA_one⟩) (tensorRep_rMatrixOp_singleton k _ _ hC 0)
    (rankOneRep_rootK_of_apply_eq_one k _ _ 0 QuantumInvariant.twoRho_typeA_one).2 a b).trans
      (curl_matrix_apply (Units.mul_inv _) a b)

/-- **No hypothesis is left open.**  The Cartan datum of type `A₁` is of finite type and `[0]`
is a reduced word of the longest element of its Weyl group: with this proof and this word the
matrix coefficients of the vector representation take on the universal invariant of the arc with
a curl through a minimum the entries of the scalar matrix `e^{-3h/4}`. -/
theorem exists_vectorRep_universalInvariant_curl :
    ∃ (hC : (CartanDatum.typeA 1).IsFiniteType)
      (w : {w : List (Fin 1) // (CartanDatum.typeA 1).IsLongestWord w}),
      ∀ a b : Fin 2,
        Hadic.completedPowerForm k
            (fun _ : Fin 1 => Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ a b ∘ₗ
              (rankOneRep k (CartanDatum.typeA 1) (halfParameter k)).toLinearMap)
            (universalInvariant k (CartanDatum.typeA 1) hC w curl 1) =
          if a = b then (((q k (PowerSeries.C (algebraMap ℚ k (3 / 4))))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)
          else 0 :=
  ⟨CartanDatum.isFiniteType_fin_one _, ⟨[0], CartanDatum.isLongestWord_typeA_one⟩,
    vectorRep_universalInvariant_curl k _⟩

omit [Algebra ℚ k] in
/-- On the image of a two-tensor `z` in the completed tensor power of order `2`, the form
`f ⊗̂ g` of the power takes the value of the form `f ⊗̂ g` of the completed tensor square at
`z`. -/
theorem completedPowerForm_pairPower {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
    (f g : A →ₗ[k⟦X⟧] k⟦X⟧) (z : Hadic.completedTensor k A A) :
    Hadic.completedPowerForm k ![f, g] (Hadic.UniversalInvariantSanity.pairPower k z) =
      Hadic.completedTensorForm k f g z := by
  have h : Hadic.completedPowerForm k ![f, g] ∘ₗ Hadic.UniversalInvariantSanity.pairPower k =
      Hadic.completedTensorForm k f g :=
    Hadic.completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, Hadic.UniversalInvariantSanity.pairPower_tmul,
        Hadic.CoreSanity.completedPowerForm_two, Hadic.completedTensorForm_tmul]
  exact LinearMap.congr_fun h z

/-- **The clasp in the vector representation of `U_h(𝔰𝔩₂)`.**  Let `f₀₁` and `f₁₀` be the matrix
coefficients of the vector representation at the places of `E` and of `F`, as linear forms, and
`v = e^{h/2}`.  On the universal invariant of the clasp, a bottom tangle with two components,
the form `f₁₀ ⊗̂ f₀₁` takes the value `-(v - v⁻¹)` and the form `f₀₁ ⊗̂ f₁₀` the value
`-v⁻² (v - v⁻¹)`: the entries of the clasp element `(S ⊗̂ id)(R₂₁ R)` at the places of `F ⊗ E` and
of `E ⊗ F`.  The two values differ, so that the two components are not exchanged. -/
theorem vectorRep_universalInvariant_clasp (hC : (CartanDatum.typeA 1).IsFiniteType) :
    Hadic.completedPowerForm k
          ![Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ 1 0 ∘ₗ
              (rankOneRep k (CartanDatum.typeA 1) (halfParameter k)).toLinearMap,
            Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ 0 1 ∘ₗ
              (rankOneRep k (CartanDatum.typeA 1) (halfParameter k)).toLinearMap]
          (universalInvariant k (CartanDatum.typeA 1) hC
            ⟨[0], CartanDatum.isLongestWord_typeA_one⟩ clasp 2) =
        -(((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) -
          (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ∧
      Hadic.completedPowerForm k
          ![Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ 0 1 ∘ₗ
              (rankOneRep k (CartanDatum.typeA 1) (halfParameter k)).toLinearMap,
            Matrix.entryLinearMap k⟦X⟧ k⟦X⟧ 1 0 ∘ₗ
              (rankOneRep k (CartanDatum.typeA 1) (halfParameter k)).toLinearMap]
          (universalInvariant k (CartanDatum.typeA 1) hC
            ⟨[0], CartanDatum.isLongestWord_typeA_one⟩ clasp 2) =
        -((((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ 2 *
          (((q k (halfParameter k) : k⟦X⟧ˣ) : k⟦X⟧) -
            (((q k (halfParameter k))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧))) := by
  have h := tensorRep_claspElement_rMatrixOp_singleton k (CartanDatum.typeA 1) (halfParameter k)
    hC 0
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  rw [hd, pow_one] at h
  rw [universalInvariant_clasp, completedPowerForm_pairPower, completedPowerForm_pairPower,
    Hadic.completedTensorForm_entry_tensorRep, Hadic.completedTensorForm_entry_tensorRep]
  exact ⟨(congrFun (congrFun h (1, 0)) (0, 1)).trans (Hadic.clasp_matrix_apply _ _ _ _ _ _).2,
    (congrFun (congrFun h (0, 1)) (1, 0)).trans (Hadic.clasp_matrix_apply_swap _ _ _ _ _ _)⟩

/-- **The curl is seen.**  For `U_h(𝔰𝔩₂)` over `ℚ` the arc with a positive curl does not have
the universal invariant of the trivial arc: the two bottom tangles differ by their framing, and
the first matrix coefficient of the vector representation takes the values `e^{3h/4}` and `1`
on them. -/
theorem universalInvariant_kink_ne_trivial (hC : (CartanDatum.typeA 1).IsFiniteType) :
    universalInvariant ℚ (CartanDatum.typeA 1) hC
      ⟨[0], CartanDatum.isLongestWord_typeA_one⟩ kink 1 ≠
      universalInvariant ℚ (CartanDatum.typeA 1) hC
        ⟨[0], CartanDatum.isLongestWord_typeA_one⟩ (trivial 1) 1 := by
  intro h
  have h1 := vectorRep_universalInvariant_kink ℚ hC 0 0
  rw [h, universalInvariant_trivial_one, if_pos rfl,
    ← map_one (Hadic.toCompletion ℚ (⨂[ℚ⟦X⟧] _ : Fin 1, UhB ℚ (CartanDatum.typeA 1)
      (halfParameter ℚ))), PiTensorProduct.one_def] at h1
  have h2 := (Hadic.completedPowerForm_tprod_fin_one ℚ
    (Matrix.entryLinearMap ℚ⟦X⟧ ℚ⟦X⟧ (0 : Fin 2) (0 : Fin 2) ∘ₗ
      (rankOneRep ℚ (CartanDatum.typeA 1) (halfParameter ℚ)).toLinearMap) 1).symm.trans h1
  have h3 := congrArg (coeff 1) h2
  rw [q_coeff_one] at h3
  simp at h3
  norm_num at h3

end SlTwo

end UhInvariantSanity

end QuantumGroup
