/-
Tests for the chart of the punctured disc and the images of the generators of the quantum group.
-/
import Canon.Cluster.CoordinateSequence
import Canon.QuantumGroup.ClusterRealisation
import Canon.Skein.QuantumTorus.FractionField
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
# Tests: the quivers `D_1`, `D_2` and the values of the images

The figures of the two smallest quivers are checked arrow by arrow, the labels of the paths
against the two examples, and the images against the written out products for `n = 1, 2`, where
the path sums are also the cluster variables of the mutated seed named by the source.
-/

namespace QuantumGroup.ClusterRealisation.Sanity

open Cluster Skein

/-- The vertices of the `D_1`-quiver by the numbers `1, …, 4` of its figure, counted from `0`:
left, bottom, right, top. -/
def oneVertex : Fin 4 → DiscVertex 1 :=
  ![⟨false, .of 0 1 1 (by decide), by decide⟩, ⟨false, .of 1 1 0 (by decide), by decide⟩,
    ⟨true, .of 0 1 1 (by decide), by decide⟩, ⟨true, .of 1 1 0 (by decide), by decide⟩]

/-- The vertices of the `D_2`-quiver by the numbers `1, …, 10` of its figure, counted from `0`. -/
def twoVertex : Fin 10 → DiscVertex 2 :=
  ![⟨false, .of 0 2 1 (by decide), by decide⟩, ⟨false, .of 1 2 0 (by decide), by decide⟩,
    ⟨true, .of 0 1 2 (by decide), by decide⟩, ⟨false, .of 0 1 2 (by decide), by decide⟩,
    ⟨false, .of 1 1 1 (by decide), by decide⟩, ⟨false, .of 2 1 0 (by decide), by decide⟩,
    ⟨true, .of 1 1 1 (by decide), by decide⟩, ⟨true, .of 0 2 1 (by decide), by decide⟩,
    ⟨true, .of 1 2 0 (by decide), by decide⟩, ⟨true, .of 2 1 0 (by decide), by decide⟩]

/-- The numbering of the figure of `D_2` runs over all its vertices, each once. -/
theorem twoVertex_bijective : Function.Bijective twoVertex :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨by decide +kernel, by decide +kernel⟩

/-- A point on the side `AC` of the left triangle is no vertex of its own: it is glued to the
side `AB` of the right triangle at the same distance from the puncture. -/
theorem discLabel_glued :
    discLabel 2 false (.of 1 0 2 (by decide)) = twoVertex 8 ∧
      discLabel 2 true (.of 2 0 1 (by decide)) = twoVertex 5 ∧
      ∀ a : DiscVertex 2, a.point.y ≠ 0 :=
  ⟨by decide +kernel, by decide +kernel, fun a => (Nat.ne_of_lt a.pos).symm⟩

/-- The exchange matrix of a quantum torus on the variables of the `D_n`-quiver, read off the
type of its elements. -/
def torusMatrix {k : Type*} [CommRing k] {q : kˣ} {n : ℕ}
    {M : Matrix (DiscVertex n) (DiscVertex n) ℤ} (_ : Option (QuantumTorus k q (quiverForm M))) :
    Matrix (DiscVertex n) (DiscVertex n) ℤ := M

/-- In the torus `D_1` the variables follow the four-cycle of the figure, `X 1 X 2` being
`q ^ (-2) X 2 X 1`, with `v = 1` as any unit. -/
theorem discTorus_one :
    torusMatrix (none : Option (DiscTorus ℚ 1 1)) (oneVertex 0) (oneVertex 1) = -2 ∧
      torusMatrix (none : Option (DiscTorus ℚ 1 1)) (oneVertex 0) (oneVertex 3) = 2 := by
  decide +kernel

/-- The rotation of the figure by a half turn. -/
def rotate (a : DiscVertex 2) : DiscVertex 2 := ⟨!a.side, a.point, a.pos⟩

/-- The quiver is invariant under the half turn, which exchanges the two triangles. -/
theorem discMatrix_rotate (i j : Fin 10) :
    discMatrix 2 (rotate (twoVertex i)) (rotate (twoVertex j)) =
      discMatrix 2 (twoVertex i) (twoVertex j) := by
  revert i j; decide +kernel

/-- Consecutive vertices of a path are joined by an arrow of weight one in its direction. -/
theorem pathVertex_arrows (s : Bool) (i : Fin 3) (l : Fin (2 * (i : ℕ) + 2)) :
    discMatrix 3 (pathVertex s i l.castSucc) (pathVertex s i l.succ) = -2 := by
  revert s i l; decide +kernel

/-- The relation `V_(i, r) = Λ_(θ r, -θ i)` between the two labellings, for `1 ≤ r ≤ i`; here
`i` is counted from `0` and `r = t + 1`. -/
theorem pathVertex_theta {n : ℕ} (i : Fin n) (t : ℕ) (ht : t ≤ i) :
    pathVertex false i ⟨i + t + 2, by omega⟩ =
      pathVertex true (⟨t, lt_of_le_of_lt ht i.isLt⟩ : Fin n).rev
        ⟨i - t, by simp [Fin.val_rev]; omega⟩ := by
  have := i.isLt
  simp only [pathVertex, Fin.val_rev]
  rw [dif_neg (by omega), dif_pos (by omega)]
  ext <;> simp <;> omega

/-- The relation `V_(i, -r) = Λ_(θ r, θ i)` between the two labellings, for `1 ≤ r ≤ i`; here
`i` is counted from `0` and `r = t + 1`. -/
theorem pathVertex_theta_neg {n : ℕ} (i : Fin n) (t : ℕ) (ht : t ≤ i) :
    pathVertex false i ⟨i - t, by omega⟩ =
      pathVertex true (⟨t, lt_of_le_of_lt ht i.isLt⟩ : Fin n).rev
        ⟨2 * n - t - i, by have := i.isLt; simp [Fin.val_rev]; omega⟩ := by
  have := i.isLt
  simp only [pathVertex, Fin.val_rev]
  rw [dif_pos (by omega), dif_neg (by omega)]
  ext <;> simp <;> omega

/-- For `n = 3` the monomial of `K i` commutes with the terms of `E j` up to `q ^ a i j` and with
those of `F j` up to `q ^ (- a i j)`, that of `K' i` inversely. -/
theorem exponents_weights (i j : Fin 3) (l : Fin (2 * (j : ℕ) + 2)) :
    quiverForm (discMatrix 3) (exponentK i) (pathExponent false j (l + 1)) =
        CartanMatrix.A 3 i j ∧
      quiverForm (discMatrix 3) (exponentK i) (pathExponent true j (l + 1)) =
        -CartanMatrix.A 3 i j.rev ∧
      quiverForm (discMatrix 3) (exponentK' i) (pathExponent false j (l + 1)) =
        -CartanMatrix.A 3 i j := by
  revert i j l; decide +kernel

/-- For `n = 3` the monomial of `K i K' i` is central. -/
theorem exponents_central (i : Fin 3) (s : Bool) (j : Fin 3) (l : Fin (2 * (j : ℕ) + 3)) :
    quiverForm (discMatrix 3) (exponentK i + exponentK' i) (Pi.single (pathVertex s j l) 1) = 0 :=
  by
  revert i s j l; decide +kernel

section Values

variable {k : Type*} [Field k] (v : kˣ)

/-- The variable of a vertex. -/
noncomputable def var {n : ℕ} (a : DiscVertex n) : DiscTorus k v n :=
  DiscTorus.monomial v (Pi.single a 1)

/-- `q = v ^ 2` in `k`. -/
def qv : k := ((v ^ 2 : kˣ) : k)

/-- The product of two Weyl ordered monomials. -/
theorem monomial_mul {n : ℕ} (a b : DiscVertex n → ℤ) :
    DiscTorus.monomial v a * DiscTorus.monomial v b =
      ((v ^ quiverForm (discMatrix n) a b : kˣ) : k) • DiscTorus.monomial v (a + b) :=
  QuantumTorus.e_mul_e a b

/-- Monomials of different exponents are different. -/
theorem monomial_injective {n : ℕ} :
    Function.Injective (DiscTorus.monomial v : (DiscVertex n → ℤ) → DiscTorus k v n) :=
  (QuantumTorus.linearIndependent_e (q := v) (ω := quiverForm (discMatrix n))).injective

/-- The commutation rule of two variables is the matrix of the quiver. -/
theorem var_mul_var {n : ℕ} (a b : DiscVertex n) :
    var v a * var v b = ((v ^ (2 * discMatrix n a b) : kˣ) : k) • (var v b * var v a) := by
  have skew : discMatrix n b a = -discMatrix n a b := by
    simp only [discMatrix, amalgamate, Matrix.of_apply, Matrix.blockDiagonal_apply,
      ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [triangleMatrix_apply]
    by_cases h : x.2 = y.2 <;> simp [h, eq_comm]
  simp only [var, monomial_mul, quiverForm, TorusModel.form_single, smul_smul, ← Units.val_mul,
    ← zpow_add, skew]
  rw [add_comm (Pi.single (M := fun _ => ℤ) b 1)]
  congr 3
  omega

/-- For `n = 1` the image of `E` is `√(-1) X_1 (1 + q X_2)`. -/
theorem imageE_one (I : {I : k // I * I = -1}) :
    imageE v I (0 : Fin 1) =
      (I : k) • (var v (oneVertex 0) * (1 + qv v • var v (oneVertex 1))) := by
  have h : quiverForm (discMatrix 1) (Pi.single (oneVertex 0) 1)
      (Pi.single (oneVertex 1) 1) = -2 := by decide +kernel
  have e1 : pathExponent false (0 : Fin 1) 1 = Pi.single (oneVertex 0) 1 := by decide +kernel
  have e2 : pathExponent false (0 : Fin 1) 2 =
      Pi.single (oneVertex 0) 1 + Pi.single (oneVertex 1) 1 := by decide +kernel
  have hI : Finset.Icc 1 (2 * ((0 : Fin 1) : ℕ) + 2) = {1, 2} := by decide
  rw [imageE]
  congr 1
  rw [pathImage, hI, Finset.sum_pair (by decide), e1, e2, mul_add, mul_one, mul_smul_comm,
    var, var, monomial_mul, h, smul_smul]
  simp [qv, DiscTorus.monomial]

/-- For `n = 1` the image of `F` is `√(-1) X_3 (1 + q X_4)`. -/
theorem imageF_one (I : {I : k // I * I = -1}) :
    imageF v I (0 : Fin 1) =
      (I : k) • (var v (oneVertex 2) * (1 + qv v • var v (oneVertex 3))) := by
  have h : quiverForm (discMatrix 1) (Pi.single (oneVertex 2) 1)
      (Pi.single (oneVertex 3) 1) = -2 := by decide +kernel
  have e1 : pathExponent true (0 : Fin 1).rev 1 = Pi.single (oneVertex 2) 1 := by decide +kernel
  have e2 : pathExponent true (0 : Fin 1).rev 2 =
      Pi.single (oneVertex 2) 1 + Pi.single (oneVertex 3) 1 := by decide +kernel
  have hI : Finset.Icc 1 (2 * ((0 : Fin 1).rev : ℕ) + 2) = {1, 2} := by decide
  rw [imageF]
  congr 1
  rw [pathImage, hI, Finset.sum_pair (by decide), e1, e2, mul_add, mul_one, mul_smul_comm,
    var, var, monomial_mul, h, smul_smul]
  simp [qv, DiscTorus.monomial]

/-- For `n = 1` the image of `K` is `q² X_1 X_2 X_3`, that of `K'` is `q² X_3 X_4 X_1`. -/
theorem imageK_one :
    imageK v (0 : Fin 1) =
        qv v ^ 2 • (var v (oneVertex 0) * var v (oneVertex 1) * var v (oneVertex 2)) ∧
      imageK' v (0 : Fin 1) =
        qv v ^ 2 • (var v (oneVertex 2) * var v (oneVertex 3) * var v (oneVertex 0)) := by
  constructor
  · have h : quiverForm (discMatrix 1) (Pi.single (oneVertex 0) 1)
        (Pi.single (oneVertex 1) 1) = -2 := by decide +kernel
    have h' : quiverForm (discMatrix 1) (Pi.single (oneVertex 0) 1 + Pi.single (oneVertex 1) 1)
        (Pi.single (oneVertex 2) 1) = -2 := by decide +kernel
    have e : exponentK (0 : Fin 1) = Pi.single (oneVertex 0) 1 + Pi.single (oneVertex 1) 1 +
        Pi.single (oneVertex 2) 1 := by decide +kernel
    rw [imageK, e, var, var, var, monomial_mul, h, smul_mul_assoc, monomial_mul, h', smul_smul,
      smul_smul]
    simp [qv, DiscTorus.monomial]
    field_simp
    simp
  · have h : quiverForm (discMatrix 1) (Pi.single (oneVertex 2) 1)
        (Pi.single (oneVertex 3) 1) = -2 := by decide +kernel
    have h' : quiverForm (discMatrix 1) (Pi.single (oneVertex 2) 1 + Pi.single (oneVertex 3) 1)
        (Pi.single (oneVertex 0) 1) = -2 := by decide +kernel
    have e : exponentK' (0 : Fin 1) = Pi.single (oneVertex 2) 1 + Pi.single (oneVertex 3) 1 +
        Pi.single (oneVertex 0) 1 := by decide +kernel
    rw [imageK', e, var, var, var, monomial_mul, h, smul_mul_assoc, monomial_mul, h', smul_smul,
      smul_smul]
    simp [qv, DiscTorus.monomial]
    field_simp
    simp

/-- The exponents of the images of the four `K` and `K'` for `n = 2`: `V`-paths for `K`, and
`Λ`-paths of the opposite index for `K'`. -/
theorem exponents_two :
    (∀ i, exponentK (1 : Fin 2) (twoVertex i) = if i.val ∈ [3, 4, 5, 6, 7] then 1 else 0) ∧
      (∀ i, exponentK (0 : Fin 2) (twoVertex i) = if i.val ∈ [0, 1, 2] then 1 else 0) ∧
      (∀ i, exponentK' (1 : Fin 2) (twoVertex i) = if i.val ∈ [7, 8, 3] then 1 else 0) ∧
      (∀ i, exponentK' (0 : Fin 2) (twoVertex i) =
        if i.val ∈ [2, 6, 9, 4, 0] then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- A variable multiplied on the right onto a monomial, at form value `-2`. -/
theorem qv_smul_monomial_mul_var {n : ℕ} (a : DiscVertex n → ℤ) (b : DiscVertex n)
    (h : quiverForm (discMatrix n) a (Pi.single b 1) = -2) :
    qv v • (DiscTorus.monomial v a * var v b) = DiscTorus.monomial v (a + Pi.single b 1) := by
  simp [var, monomial_mul, h, smul_smul, qv]

/-- For `n = 2` the images of `K_1`, `K_2` are `q² X_1 X_2 X_3`, `q⁴ X_4 X_5 X_6 X_7 X_8`, those of
`K'_2`, `K'_1` are `q² X_8 X_9 X_4`, `q⁴ X_3 X_7 X_10 X_5 X_1`. -/
theorem imageK_two :
    imageK v (0 : Fin 2) =
        qv v • (qv v • (var v (twoVertex 0) * var v (twoVertex 1)) * var v (twoVertex 2)) ∧
      imageK v (1 : Fin 2) =
        qv v • (qv v • (qv v • (qv v • (var v (twoVertex 3) * var v (twoVertex 4)) *
          var v (twoVertex 5)) * var v (twoVertex 6)) * var v (twoVertex 7)) ∧
      imageK' v (1 : Fin 2) =
        qv v • (qv v • (var v (twoVertex 7) * var v (twoVertex 8)) * var v (twoVertex 3)) ∧
      imageK' v (0 : Fin 2) =
        qv v • (qv v • (qv v • (qv v • (var v (twoVertex 2) * var v (twoVertex 6)) *
          var v (twoVertex 9)) * var v (twoVertex 4)) * var v (twoVertex 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [var, qv_smul_monomial_mul_var, qv_smul_monomial_mul_var]
    · exact congrArg (DiscTorus.monomial v) (by decide +kernel)
    all_goals decide +kernel
  · rw [var, qv_smul_monomial_mul_var, qv_smul_monomial_mul_var, qv_smul_monomial_mul_var,
      qv_smul_monomial_mul_var]
    · exact congrArg (DiscTorus.monomial v) (by decide +kernel)
    all_goals decide +kernel
  · rw [var, qv_smul_monomial_mul_var, qv_smul_monomial_mul_var]
    · exact congrArg (DiscTorus.monomial v) (by decide +kernel)
    all_goals decide +kernel
  · rw [var, qv_smul_monomial_mul_var, qv_smul_monomial_mul_var, qv_smul_monomial_mul_var,
      qv_smul_monomial_mul_var]
    · exact congrArg (DiscTorus.monomial v) (by decide +kernel)
    all_goals decide +kernel

/-- The image of `F_1` for `n = 2` has four terms, the products along the longer `Λ`-path. -/
theorem imageF_two (I : {I : k // I * I = -1}) :
    imageF v I (0 : Fin 2) = (I : k) • (
      (DiscTorus.monomial v (Pi.single (twoVertex 2) 1) +
        DiscTorus.monomial v (Pi.single (twoVertex 2) 1 + Pi.single (twoVertex 6) 1) +
        DiscTorus.monomial v (Pi.single (twoVertex 2) 1 + Pi.single (twoVertex 6) 1 +
          Pi.single (twoVertex 9) 1) +
        DiscTorus.monomial v (Pi.single (twoVertex 2) 1 + Pi.single (twoVertex 6) 1 +
          Pi.single (twoVertex 9) 1 + Pi.single (twoVertex 4) 1))) := by
  have e1 : pathExponent true (0 : Fin 2).rev 1 = Pi.single (twoVertex 2) 1 := by decide +kernel
  have e2 : pathExponent true (0 : Fin 2).rev 2 =
      Pi.single (twoVertex 2) 1 + Pi.single (twoVertex 6) 1 := by decide +kernel
  have e3 : pathExponent true (0 : Fin 2).rev 3 = Pi.single (twoVertex 2) 1 +
      Pi.single (twoVertex 6) 1 + Pi.single (twoVertex 9) 1 := by decide +kernel
  have e4 : pathExponent true (0 : Fin 2).rev 4 = Pi.single (twoVertex 2) 1 +
      Pi.single (twoVertex 6) 1 + Pi.single (twoVertex 9) 1 + Pi.single (twoVertex 4) 1 := by
    decide +kernel
  have hI : Finset.Icc 1 (2 * ((0 : Fin 2).rev : ℕ) + 2) = {1, 2, 3, 4} := by decide
  rw [imageF]
  congr 1
  rw [pathImage, hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), e1, e2, e3, e4]
  simp [DiscTorus.monomial, add_assoc]

/-- The image of `E_2` for `n = 2` has four terms, the products along the longer `V`-path, and
that of `E_1` two. -/
theorem imageE_two (I : {I : k // I * I = -1}) :
    imageE v I (1 : Fin 2) =
        (I : k) • (DiscTorus.monomial v (Pi.single (twoVertex 3) 1) +
          DiscTorus.monomial v (Pi.single (twoVertex 3) 1 + Pi.single (twoVertex 4) 1) +
          DiscTorus.monomial v (Pi.single (twoVertex 3) 1 + Pi.single (twoVertex 4) 1 +
            Pi.single (twoVertex 5) 1) +
          DiscTorus.monomial v (Pi.single (twoVertex 3) 1 + Pi.single (twoVertex 4) 1 +
            Pi.single (twoVertex 5) 1 + Pi.single (twoVertex 6) 1)) ∧
      imageE v I (0 : Fin 2) =
        (I : k) • (DiscTorus.monomial v (Pi.single (twoVertex 0) 1) +
          DiscTorus.monomial v (Pi.single (twoVertex 0) 1 + Pi.single (twoVertex 1) 1)) := by
  constructor
  · have e1 : pathExponent false (1 : Fin 2) 1 = Pi.single (twoVertex 3) 1 := by decide +kernel
    have e2 : pathExponent false (1 : Fin 2) 2 =
        Pi.single (twoVertex 3) 1 + Pi.single (twoVertex 4) 1 := by decide +kernel
    have e3 : pathExponent false (1 : Fin 2) 3 = Pi.single (twoVertex 3) 1 +
        Pi.single (twoVertex 4) 1 + Pi.single (twoVertex 5) 1 := by decide +kernel
    have e4 : pathExponent false (1 : Fin 2) 4 = Pi.single (twoVertex 3) 1 +
        Pi.single (twoVertex 4) 1 + Pi.single (twoVertex 5) 1 + Pi.single (twoVertex 6) 1 := by
      decide +kernel
    rw [imageE]
    congr 1
    rw [pathImage, show Finset.Icc 1 (2 * ((1 : Fin 2) : ℕ) + 2) = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), e1, e2, e3, e4]
    simp [DiscTorus.monomial, add_assoc]
  · rw [imageE]
    congr 1
    rw [pathImage, show Finset.Icc 1 (2 * ((0 : Fin 2) : ℕ) + 2) = {1, 2} by decide,
      Finset.sum_pair (by decide),
      show pathExponent false (0 : Fin 2) 1 = Pi.single (twoVertex 0) 1 by decide +kernel,
      show pathExponent false (0 : Fin 2) 2 =
        Pi.single (twoVertex 0) 1 + Pi.single (twoVertex 1) 1 by decide +kernel]
    simp [DiscTorus.monomial]

/-- For `n = 1` the images satisfy `K E = q² E K` and `E F - F E = (q - q⁻¹) (K - K')`. -/
theorem relations_one (I : {I : k // I * I = -1}) :
    imageK v (0 : Fin 1) * imageE v I 0 = qv v ^ 2 • (imageE v I 0 * imageK v 0) ∧
      imageE v I (0 : Fin 1) * imageF v I 0 - imageF v I 0 * imageE v I 0 =
        (qv v - (qv v)⁻¹) • (imageK v 0 - imageK' v 0) := by
  set a := Pi.single (M := fun _ => ℤ) (oneVertex 0) 1
  set b := Pi.single (M := fun _ => ℤ) (oneVertex 1) 1
  set c := Pi.single (M := fun _ => ℤ) (oneVertex 2) 1
  set d := Pi.single (M := fun _ => ℤ) (oneVertex 3) 1
  have hI : Finset.Icc 1 (2 * ((0 : Fin 1) : ℕ) + 2) = {1, 2} := by decide
  have hI' : Finset.Icc 1 (2 * ((0 : Fin 1).rev : ℕ) + 2) = {1, 2} := by decide
  have hE : pathImage v false (0 : Fin 1) =
      (DiscTorus.monomial v a + DiscTorus.monomial v (a + b)) := by
    rw [pathImage, hI, Finset.sum_pair (by decide),
      show pathExponent false (0 : Fin 1) 1 = a by decide +kernel,
      show pathExponent false (0 : Fin 1) 2 = a + b by decide +kernel]
    simp [DiscTorus.monomial]
  have hF : pathImage v true (0 : Fin 1).rev =
      DiscTorus.monomial v c + DiscTorus.monomial v (c + d) := by
    rw [pathImage, hI', Finset.sum_pair (by decide),
      show pathExponent true (0 : Fin 1).rev 1 = c by decide +kernel,
      show pathExponent true (0 : Fin 1).rev 2 = c + d by decide +kernel]
    simp [DiscTorus.monomial]
  have hK : imageK v (0 : Fin 1) = DiscTorus.monomial v (a + b + c) := by
    rw [imageK, show exponentK (0 : Fin 1) = a + b + c by decide +kernel, DiscTorus.monomial]
  have hK' : imageK' v (0 : Fin 1) = DiscTorus.monomial v (a + c + d) := by
    rw [imageK', show exponentK' (0 : Fin 1) = a + c + d by decide +kernel, DiscTorus.monomial]
  rw [imageE, imageF, hE, hF, hK, hK', smul_mul_smul_comm, smul_mul_smul_comm, I.2,
    mul_smul_comm, smul_mul_assoc, smul_comm]
  constructor
  · congr 1
    simp only [mul_add, add_mul, monomial_mul,
      show quiverForm (discMatrix 1) (a + b + c) a = 2 by decide +kernel,
      show quiverForm (discMatrix 1) (a + b + c) (a + b) = 2 by decide +kernel,
      show quiverForm (discMatrix 1) a (a + b + c) = -2 by decide +kernel,
      show quiverForm (discMatrix 1) (a + b) (a + b + c) = -2 by decide +kernel, smul_add,
      smul_smul, qv]
    rw [show a + (a + b + c) = a + b + c + a by abel,
      show a + b + (a + b + c) = a + b + c + (a + b) by abel]
    match_scalars <;> simp <;> field_simp
  · simp only [neg_one_smul, mul_add, add_mul, monomial_mul,
      show quiverForm (discMatrix 1) a c = 0 by decide +kernel,
      show quiverForm (discMatrix 1) a (c + d) = 2 by decide +kernel,
      show quiverForm (discMatrix 1) (a + b) c = -2 by decide +kernel,
      show quiverForm (discMatrix 1) (a + b) (c + d) = 0 by decide +kernel,
      show quiverForm (discMatrix 1) c a = 0 by decide +kernel,
      show quiverForm (discMatrix 1) (c + d) a = -2 by decide +kernel,
      show quiverForm (discMatrix 1) c (a + b) = 2 by decide +kernel,
      show quiverForm (discMatrix 1) (c + d) (a + b) = 0 by decide +kernel]
    rw [show c + a = a + c by abel, show c + d + a = a + c + d by abel,
      show c + (a + b) = a + b + c by abel, show c + d + (a + b) = a + b + (c + d) by abel,
      show a + (c + d) = a + c + d by abel]
    match_scalars <;> simp [qv] <;> ring

/-- For `n = 1` the sums along the two paths are `X_1 (1 + q X_2)` and
`X_3 (1 + q X_4)`. -/
theorem pathImage_one :
    pathImage v false (0 : Fin 1) = var v (oneVertex 0) * (1 + qv v • var v (oneVertex 1)) ∧
      pathImage v true (0 : Fin 1) = var v (oneVertex 2) * (1 + qv v • var v (oneVertex 3)) := by
  have hI : Finset.Icc 1 (2 * ((0 : Fin 1) : ℕ) + 2) = {1, 2} := by decide
  constructor
  · rw [pathImage, hI, Finset.sum_pair (by decide),
      show pathExponent false (0 : Fin 1) 1 = Pi.single (oneVertex 0) 1 by decide +kernel,
      show pathExponent false (0 : Fin 1) 2 =
        Pi.single (oneVertex 0) 1 + Pi.single (oneVertex 1) 1 by decide +kernel,
      mul_add, mul_one, mul_smul_comm, var, var, monomial_mul,
      show quiverForm (discMatrix 1) (Pi.single (oneVertex 0) 1) (Pi.single (oneVertex 1) 1) = -2
        by decide +kernel, smul_smul]
    simp [qv, DiscTorus.monomial]
  · rw [pathImage, hI, Finset.sum_pair (by decide),
      show pathExponent true (0 : Fin 1) 1 = Pi.single (oneVertex 2) 1 by decide +kernel,
      show pathExponent true (0 : Fin 1) 2 =
        Pi.single (oneVertex 2) 1 + Pi.single (oneVertex 3) 1 by decide +kernel,
      mul_add, mul_one, mul_smul_comm, var, var, monomial_mul,
      show quiverForm (discMatrix 1) (Pi.single (oneVertex 2) 1) (Pi.single (oneVertex 3) 1) = -2
        by decide +kernel, smul_smul]
    simp [qv, DiscTorus.monomial]

/-- For `n = 1` and scalars with product `-1` the two sums satisfy the relation of the source's
generators, `[E, F] = (q - q⁻¹) (K - K')`. -/
theorem pathImage_relation_one (c d : k) (h : c * d = -1) :
    (c • pathImage v false (0 : Fin 1)) * (d • pathImage v true (0 : Fin 1)) -
        (d • pathImage v true (0 : Fin 1)) * (c • pathImage v false (0 : Fin 1)) =
      (qv v - (qv v)⁻¹) • (imageK v (0 : Fin 1) - imageK' v 0) := by
  set a := Pi.single (M := fun _ => ℤ) (oneVertex 0) 1
  set b := Pi.single (M := fun _ => ℤ) (oneVertex 1) 1
  set e := Pi.single (M := fun _ => ℤ) (oneVertex 2) 1
  set f := Pi.single (M := fun _ => ℤ) (oneVertex 3) 1
  have hI : Finset.Icc 1 (2 * ((0 : Fin 1) : ℕ) + 2) = {1, 2} := by decide
  have hE : pathImage v false (0 : Fin 1) =
      DiscTorus.monomial v a + DiscTorus.monomial v (a + b) := by
    rw [pathImage, hI, Finset.sum_pair (by decide),
      show pathExponent false (0 : Fin 1) 1 = a by decide +kernel,
      show pathExponent false (0 : Fin 1) 2 = a + b by decide +kernel]
    rfl
  have hF : pathImage v true (0 : Fin 1) =
      DiscTorus.monomial v e + DiscTorus.monomial v (e + f) := by
    rw [pathImage, hI, Finset.sum_pair (by decide),
      show pathExponent true (0 : Fin 1) 1 = e by decide +kernel,
      show pathExponent true (0 : Fin 1) 2 = e + f by decide +kernel]
    rfl
  have hK : imageK v (0 : Fin 1) = DiscTorus.monomial v (a + b + e) := by
    rw [imageK, show exponentK (0 : Fin 1) = a + b + e by decide +kernel, DiscTorus.monomial]
  have hK' : imageK' v (0 : Fin 1) = DiscTorus.monomial v (a + e + f) := by
    rw [imageK', show exponentK' (0 : Fin 1) = a + e + f by decide +kernel, DiscTorus.monomial]
  rw [hE, hF, hK, hK']
  simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, monomial_mul,
    show quiverForm (discMatrix 1) a e = 0 by decide +kernel,
    show quiverForm (discMatrix 1) a (e + f) = 2 by decide +kernel,
    show quiverForm (discMatrix 1) (a + b) e = -2 by decide +kernel,
    show quiverForm (discMatrix 1) (a + b) (e + f) = 0 by decide +kernel,
    show quiverForm (discMatrix 1) e a = 0 by decide +kernel,
    show quiverForm (discMatrix 1) (e + f) a = -2 by decide +kernel,
    show quiverForm (discMatrix 1) e (a + b) = 2 by decide +kernel,
    show quiverForm (discMatrix 1) (e + f) (a + b) = 0 by decide +kernel]
  rw [show e + a = a + e by abel, show e + f + a = a + e + f by abel,
    show e + (a + b) = a + b + e by abel, show e + f + (a + b) = a + b + (e + f) by abel,
    show a + (e + f) = a + e + f by abel]
  match_scalars <;> simp [qv] <;>
    first
      | ring1
      | linear_combination (((v : k)⁻¹) ^ 2 - (v : k) ^ 2) * h
      | linear_combination ((v : k) ^ 2 - ((v : k)⁻¹) ^ 2) * h

/-- The source's scalars, both a square root of `-1`, are a case: over `ℂ`. -/
theorem pathImage_relation_sqrt (w : ℂˣ) :
    (Complex.I • pathImage w false (0 : Fin 1)) * (Complex.I • pathImage w true 0) -
        (Complex.I • pathImage w true 0) * (Complex.I • pathImage w false 0) =
      (qv w - (qv w)⁻¹) • (imageK w (0 : Fin 1) - imageK' w 0) :=
  pathImage_relation_one w _ _ Complex.I_mul_I

/-- For `n = 2` the sum for `E_2` of the example, `X_4 (1 + q X_5 (1 + q X_6 (1 + q X_7)))`, is
written by its four monomials. -/
theorem pathImage_two :
    pathImage v false (1 : Fin 2) =
      (DiscTorus.monomial v (Pi.single (twoVertex 3) 1) +
        DiscTorus.monomial v (Pi.single (twoVertex 3) 1 + Pi.single (twoVertex 4) 1) +
        DiscTorus.monomial v (Pi.single (twoVertex 3) 1 + Pi.single (twoVertex 4) 1 +
          Pi.single (twoVertex 5) 1) +
        DiscTorus.monomial v (Pi.single (twoVertex 3) 1 + Pi.single (twoVertex 4) 1 +
          Pi.single (twoVertex 5) 1 + Pi.single (twoVertex 6) 1)) := by
  have e1 : pathExponent false (1 : Fin 2) 1 = Pi.single (twoVertex 3) 1 := by decide +kernel
  have e2 : pathExponent false (1 : Fin 2) 2 =
      Pi.single (twoVertex 3) 1 + Pi.single (twoVertex 4) 1 := by decide +kernel
  have e3 : pathExponent false (1 : Fin 2) 3 = Pi.single (twoVertex 3) 1 +
      Pi.single (twoVertex 4) 1 + Pi.single (twoVertex 5) 1 := by decide +kernel
  have e4 : pathExponent false (1 : Fin 2) 4 = Pi.single (twoVertex 3) 1 +
      Pi.single (twoVertex 4) 1 + Pi.single (twoVertex 5) 1 + Pi.single (twoVertex 6) 1 := by
    decide +kernel
  rw [pathImage, show Finset.Icc 1 (2 * ((1 : Fin 2) : ℕ) + 2) = {1, 2, 3, 4} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    e1, e2, e3, e4]
  simp [DiscTorus.monomial, add_assoc]

/-- The summand of p.13 written out: `q ^ J` times the product, in the order of the path, of
its vertices up to number `J`, where `J = i' + r`. -/
noncomputable def orderedTerm {n : ℕ} (s : Bool) (i : Fin n) (J : ℕ) : DiscTorus k v n :=
  qv v ^ J • (((List.finRange (2 * (i : ℕ) + 3)).take (J + 1)).map
    fun l => var v (pathVertex s i l)).prod

/-- If each vertex of a path has form `-2` against the piece before it, the Weyl ordered monomials
of the pieces are the summands of p.13. -/
theorem monomial_pathExponent {n : ℕ} (s : Bool) (i : Fin n)
    (h : ∀ l : Fin (2 * (i : ℕ) + 2), quiverForm (discMatrix n) (pathExponent s i (l + 1))
      (Pi.single (pathVertex s i l.succ) 1) = -2)
    (h₁ : pathExponent s i 1 = Pi.single (pathVertex s i 0) 1)
    (hs : ∀ l : Fin (2 * (i : ℕ) + 2), pathExponent s i (l + 2) =
      pathExponent s i (l + 1) + Pi.single (pathVertex s i l.succ) 1)
    (J : ℕ) (hJ : J < 2 * (i : ℕ) + 3) :
    DiscTorus.monomial v (pathExponent s i (J + 1)) = orderedTerm v s i J := by
  induction J with
  | zero =>
    rw [orderedTerm, pow_zero, one_smul, h₁, List.take_add_one, List.take_zero]
    simp [var]
  | succ J ih =>
    have hl : J + 1 < (List.finRange (2 * (i : ℕ) + 3)).length := by simp; omega
    rw [orderedTerm, List.take_succ_eq_append_getElem hl, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, List.getElem_finRange, pow_succ', mul_smul,
      ← smul_mul_assoc (qv v ^ J), ← orderedTerm, ← ih (by omega)]
    refine ((congrArg _ (hs ⟨J, by omega⟩)).trans ?_).trans
      (congrArg (qv v • (_ * var v ·)) (congrArg (pathVertex s i) (Fin.ext rfl)))
    exact (qv_smul_monomial_mul_var v _ _ (h ⟨J, by omega⟩)).symm

/-- For `n = 3` the sum along a path is `∑ q ^ (i' + r) V_(i', -i') ⋯ V_(i', r)`, the products
taken in the order of the path: the form of p.13, for both families. -/
theorem pathImage_ordered_three (s : Bool) (i : Fin 3) :
    pathImage v s i = ∑ J ∈ Finset.range (2 * (i : ℕ) + 2), orderedTerm v s i J := by
  rw [pathImage, Finset.range_eq_Ico, ← Finset.Ico_add_one_right_eq_Icc]
  rw [show (1 : ℕ) = 0 + 1 from rfl, ← Finset.sum_Ico_add']
  refine Finset.sum_congr rfl fun J hJ => ?_
  refine monomial_pathExponent v s i ?_ ?_ ?_ J (by simp at hJ; omega) <;>
    (clear hJ; revert s i; decide +kernel)

/-- For `n = 2` the images follow the source over `ℂ`, with its factor `√(-1)`:
`E_2 ↦ √(-1) (X_4 + q X_4 X_5 + q² X_4 X_5 X_6 + q³ X_4 X_5 X_6 X_7)`. -/
theorem pathImage_two_sqrt (w : ℂˣ) :
    Complex.I • pathImage w false (1 : Fin 2) =
      Complex.I • (var w (twoVertex 3) + qv w • (var w (twoVertex 3) * var w (twoVertex 4)) +
        qv w • (qv w • (var w (twoVertex 3) * var w (twoVertex 4)) * var w (twoVertex 5)) +
        qv w • (qv w • (qv w • (var w (twoVertex 3) * var w (twoVertex 4)) *
          var w (twoVertex 5)) * var w (twoVertex 6))) := by
  rw [pathImage_two, var, qv_smul_monomial_mul_var, qv_smul_monomial_mul_var,
    qv_smul_monomial_mul_var]
  all_goals decide +kernel

/-- Two monomials with skew form value `d` have the commutator `(v ^ d - v ^ (-d))` times that of
the sum of their exponents. -/
theorem monomial_commutator {n : ℕ} (a b : DiscVertex n → ℤ) (d : ℤ)
    (h : quiverForm (discMatrix n) a b = d) (h' : quiverForm (discMatrix n) b a = -d) :
    DiscTorus.monomial v a * DiscTorus.monomial v b -
        DiscTorus.monomial v b * DiscTorus.monomial v a =
      (((v ^ d : kˣ) : k) - ((v ^ (-d) : kˣ) : k)) • DiscTorus.monomial v (a + b) := by
  rw [monomial_mul, monomial_mul, h, h', add_comm b a, sub_smul]

/-- For `n = 2` the images of `E_1` and `F_2` commute, and those of `E_2` and `F_2` have the
commutator `(q - q⁻¹) (K_2 - K'_2)`. -/
theorem relations_two (I : {I : k // I * I = -1}) :
    imageE v I (0 : Fin 2) * imageF v I 1 - imageF v I 1 * imageE v I 0 = 0 ∧
      imageE v I (1 : Fin 2) * imageF v I 1 - imageF v I 1 * imageE v I 1 =
        (qv v - (qv v)⁻¹) • (imageK v (1 : Fin 2) - imageK' v 1) := by
  set a := Pi.single (M := fun _ => ℤ) (twoVertex 3) 1
  set b := Pi.single (M := fun _ => ℤ) (twoVertex 4) 1
  set c := Pi.single (M := fun _ => ℤ) (twoVertex 5) 1
  set d := Pi.single (M := fun _ => ℤ) (twoVertex 6) 1
  set e := Pi.single (M := fun _ => ℤ) (twoVertex 7) 1
  set f := Pi.single (M := fun _ => ℤ) (twoVertex 8) 1
  set g := Pi.single (M := fun _ => ℤ) (twoVertex 0) 1
  set h := Pi.single (M := fun _ => ℤ) (twoVertex 1) 1
  have hF : imageF v I (1 : Fin 2) =
      (I : k) • (DiscTorus.monomial v e + DiscTorus.monomial v (e + f)) := by
    rw [imageF, pathImage,
      show Finset.Icc 1 (2 * ((1 : Fin 2).rev : ℕ) + 2) = {1, 2} by decide,
      Finset.sum_pair (by decide),
      show pathExponent true (1 : Fin 2).rev 1 = e by decide +kernel,
      show pathExponent true (1 : Fin 2).rev 2 = e + f by decide +kernel]
    rfl
  have hK : imageK v (1 : Fin 2) = DiscTorus.monomial v (a + b + c + d + e) := by
    rw [imageK, show exponentK (1 : Fin 2) = a + b + c + d + e by decide +kernel,
      DiscTorus.monomial]
  have hK' : imageK' v (1 : Fin 2) = DiscTorus.monomial v (a + (e + f)) := by
    rw [imageK', show exponentK' (1 : Fin 2) = a + (e + f) by decide +kernel, DiscTorus.monomial]
  have split : ∀ x y : DiscTorus k v 2, ((I : k) • x) * ((I : k) • y) -
      ((I : k) • y) * ((I : k) • x) = -(x * y - y * x) := fun x y => by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, I.2, ← smul_sub, neg_one_smul]
  have left_add : ∀ x y z : DiscTorus k v 2,
      (x + y) * z - z * (x + y) = (x * z - z * x) + (y * z - z * y) := fun x y z => by
    rw [add_mul, mul_add]; abel
  have right_add : ∀ x y z : DiscTorus k v 2,
      x * (y + z) - (y + z) * x = (x * y - y * x) + (x * z - z * x) := fun x y z => by
    rw [add_mul, mul_add]; abel
  obtain ⟨hE₂, hE₁⟩ := imageE_two v I
  constructor
  · rw [hE₁, hF, split, left_add, right_add, right_add,
      monomial_commutator v g e 0 (by decide +kernel) (by decide +kernel),
      monomial_commutator v g (e + f) 0 (by decide +kernel) (by decide +kernel),
      monomial_commutator v (g + h) e 0 (by decide +kernel) (by decide +kernel),
      monomial_commutator v (g + h) (e + f) 0 (by decide +kernel) (by decide +kernel)]
    simp
  · rw [hE₂, hF, hK, hK', split, left_add, left_add, left_add, right_add, right_add, right_add,
      right_add,
      monomial_commutator v a e 0 (by decide +kernel) (by decide +kernel),
      monomial_commutator v a (e + f) 2 (by decide +kernel) (by decide +kernel),
      monomial_commutator v (a + b) e 0 (by decide +kernel) (by decide +kernel),
      monomial_commutator v (a + b) (e + f) 0 (by decide +kernel) (by decide +kernel),
      monomial_commutator v (a + b + c) e 0 (by decide +kernel) (by decide +kernel),
      monomial_commutator v (a + b + c) (e + f) 0 (by decide +kernel) (by decide +kernel),
      monomial_commutator v (a + b + c + d) e (-2) (by decide +kernel) (by decide +kernel),
      monomial_commutator v (a + b + c + d) (e + f) 0 (by decide +kernel) (by decide +kernel)]
    simp only [zpow_zero, neg_zero, Units.val_one, sub_self, zero_smul, zero_add, add_zero]
    simp [qv, zpow_neg]
    module

/-- For `n = 3` the relation `K_i E_j = q ^ a i j E_j K_i` holds in the torus. -/
theorem imageK_mul_pathImage_three (i j : Fin 3) :
    imageK v i * pathImage v false j =
      qv v ^ CartanMatrix.A 3 i j • (pathImage v false j * imageK v i) := by
  simp only [imageK, pathImage, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
    QuantumTorus.e_mul_e, smul_smul]
  refine Finset.sum_congr rfl fun J hJ => ?_
  obtain ⟨l, rfl⟩ : ∃ l : Fin (2 * (j : ℕ) + 2), J = l + 1 :=
    ⟨⟨J - 1, by simp at hJ; omega⟩, by simp at hJ ⊢; omega⟩
  have hl : quiverForm (discMatrix 3) (exponentK i) (pathExponent false j (l + 1)) =
      CartanMatrix.A 3 i j ∧ quiverForm (discMatrix 3) (pathExponent false j (l + 1))
        (exponentK i) = -CartanMatrix.A 3 i j := by
    revert i j l; decide +kernel
  rw [hl.1, hl.2, add_comm (exponentK i)]
  congr 1
  rw [show qv v ^ CartanMatrix.A 3 i j = ((v ^ (2 * CartanMatrix.A 3 i j) : kˣ) : k) by
    rw [qv, zpow_mul, Units.val_zpow_eq_zpow_val]; rfl]
  rw [← Units.val_mul, ← zpow_add]
  congr 2
  ring

/-- A vertex variable in the skew field of fractions of `D_n`. -/
noncomputable def fieldVar {n : ℕ} (a : DiscVertex n) :
    QuantumTorus.FractionField k v (quiverForm (discMatrix n)) :=
  QuantumTorus.toFractionField v _ (var v a)

/-- The cluster coordinates after the mutations `ks` of the seed of the `D_n`-quiver. -/
noncomputable def mutatedVar {n : ℕ} (ks : List (DiscVertex n)) (a : DiscVertex n) :
    QuantumTorus.FractionField k v (quiverForm (discMatrix n)) :=
  coordinatesAlong (algebraMap k _ (qv v)) (fun x y => (discMatrix n y x : ℚ) / 2) (fieldVar v)
    ks a

/-- For `n = 1` the two path sums are the cluster variables of the remark of p.13: that at
`V_(1,-1)` after the mutation at `V_(1,0)`, and the same with `Λ`. -/
theorem pathImage_clusterVariable_one :
    QuantumTorus.toFractionField v _ (pathImage v false (0 : Fin 1)) =
        mutatedVar v [oneVertex 1] (oneVertex 0) ∧
      QuantumTorus.toFractionField v _ (pathImage v true (0 : Fin 1)) =
        mutatedVar v [oneVertex 3] (oneVertex 2) := by
  have h : ((discMatrix 1 (oneVertex 0) (oneVertex 1) : ℚ) / 2 = -1) ∧
      (discMatrix 1 (oneVertex 2) (oneVertex 3) : ℚ) / 2 = -1 := by decide +kernel
  have hne : oneVertex 0 ≠ oneVertex 1 ∧ oneVertex 2 ≠ oneVertex 3 := by decide +kernel
  have hf : ⌊(-1 : ℚ)⌋ = -1 := by norm_num
  rw [(pathImage_one v).1, (pathImage_one v).2]
  simp [mutatedVar, coordinatesAlong, IsQuantumXVariety.mutationFactor, hf, h.1, h.2, hne.1, hne.2,
    fieldVar, Algebra.smul_def]

/-- For `n = 2` the sum along the longer `V`-path is the cluster variable at `X_4` after the
mutations at `X_7`, `X_6`, `X_5`, in this order. -/
theorem pathImage_clusterVariable_two :
    QuantumTorus.toFractionField v _ (pathImage v false (1 : Fin 2)) =
      mutatedVar v [twoVertex 6, twoVertex 5, twoVertex 4] (twoVertex 3) := by
  let ε : DiscVertex 2 → DiscVertex 2 → ℚ := fun x y => (discMatrix 2 y x : ℚ) / 2
  let ε₁ := CoordinateSeed.mutateExchange ε (twoVertex 6)
  let ε₂ := CoordinateSeed.mutateExchange ε₁ (twoVertex 5)
  have h : ε (twoVertex 6) (twoVertex 5) = -1 ∧ ε (twoVertex 6) (twoVertex 4) = 0 ∧
      ε (twoVertex 6) (twoVertex 3) = 0 ∧ ε₁ (twoVertex 5) (twoVertex 4) = -1 ∧
      ε₁ (twoVertex 5) (twoVertex 3) = 0 ∧ ε₂ (twoVertex 4) (twoVertex 3) = -1 := by
    decide +kernel
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  have hne : twoVertex 3 ≠ twoVertex 6 ∧ twoVertex 3 ≠ twoVertex 5 ∧
      twoVertex 3 ≠ twoVertex 4 ∧ twoVertex 4 ≠ twoVertex 6 ∧ twoVertex 4 ≠ twoVertex 5 ∧
      twoVertex 5 ≠ twoVertex 6 := by decide +kernel
  have hsum : pathImage v false (1 : Fin 2) = var v (twoVertex 3) * (1 + qv v •
      (var v (twoVertex 4) * (1 + qv v • (var v (twoVertex 5) * (1 + qv v •
        var v (twoVertex 6)))))) := by
    rw [pathImage_two,
      ← qv_smul_monomial_mul_var v (Pi.single (twoVertex 3) 1 + Pi.single (twoVertex 4) 1 +
        Pi.single (twoVertex 5) 1) (twoVertex 6) (by decide +kernel),
      ← qv_smul_monomial_mul_var v (Pi.single (twoVertex 3) 1 + Pi.single (twoVertex 4) 1)
        (twoVertex 5) (by decide +kernel),
      ← qv_smul_monomial_mul_var v (Pi.single (twoVertex 3) 1) (twoVertex 4) (by decide +kernel),
      show DiscTorus.monomial v (Pi.single (twoVertex 3) 1) = var v (twoVertex 3) from rfl]
    simp only [mul_add, mul_one, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul, mul_assoc]
    abel
  have hf : ⌊(-1 : ℚ)⌋ = -1 := by norm_num
  rw [hsum]
  simp only [ε, ε₁, ε₂] at h₁ h₂ h₃ h₄ h₅ h₆
  simp [mutatedVar, coordinatesAlong, IsQuantumXVariety.mutationFactor, hf, h₁, h₂, h₃, h₄, h₅, h₆,
    hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2, fieldVar,
    Algebra.smul_def]

end Values

/-- The unit `2` of the rational numbers, so that `q = 4`. -/
def two : ℚˣ := Units.mk0 2 (by norm_num)

/-- For `n = 1` and `q = 4` the sum along the `V`-path has both coefficients `1`. -/
theorem pathImage_four :
    pathImage two false (0 : Fin 1) = DiscTorus.monomial two (Pi.single (oneVertex 0) 1) +
      DiscTorus.monomial two
        (Pi.single (oneVertex 0) 1 + Pi.single (oneVertex 1) 1) := by
  rw [pathImage, show Finset.Icc 1 (2 * ((0 : Fin 1) : ℕ) + 2) = {1, 2} by decide,
    Finset.sum_pair (by decide),
    show pathExponent false (0 : Fin 1) 1 = Pi.single (oneVertex 0) 1 by decide +kernel,
    show pathExponent false (0 : Fin 1) 2 =
      Pi.single (oneVertex 0) 1 + Pi.single (oneVertex 1) 1 by decide +kernel]
  norm_num [two, DiscTorus.monomial, smul_add]

/-- For `n = 1` and `q = 4` the sum along the `Λ`-path of `θ 1` has both coefficients `1`. -/
theorem pathImage_rev_four :
    pathImage two true (0 : Fin 1).rev =
      DiscTorus.monomial two (Pi.single (oneVertex 2) 1) +
      DiscTorus.monomial two
        (Pi.single (oneVertex 2) 1 + Pi.single (oneVertex 3) 1) := by
  rw [pathImage, show Finset.Icc 1 (2 * ((0 : Fin 1).rev : ℕ) + 2) = {1, 2} by decide,
    Finset.sum_pair (by decide),
    show pathExponent true (0 : Fin 1).rev 1 = Pi.single (oneVertex 2) 1 by decide +kernel,
    show pathExponent true (0 : Fin 1).rev 2 =
      Pi.single (oneVertex 2) 1 + Pi.single (oneVertex 3) 1 by decide +kernel]
  norm_num [two, DiscTorus.monomial, smul_add]

end QuantumGroup.ClusterRealisation.Sanity
