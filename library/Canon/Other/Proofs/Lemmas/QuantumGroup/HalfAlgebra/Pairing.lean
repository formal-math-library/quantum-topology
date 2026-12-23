import Canon.Other.Proofs.Lemmas.QuantumGroup.HalfAlgebra.Nondegenerate
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# The pairing on the half of a quantum group and its canonical elements

The symmetric form with `(θ_i x, y) = (x, ∂_i y)` for the left skew derivation `∂_i`. In the
degrees where it is nondegenerate the sums `∑ y_b ⊗ x_b` over dual bases of one degree are exchanged
by multiplication with a generator and the skew derivations.
-/

noncomputable section

open Finsupp MulOpposite

namespace Canon.RootDatum.TriangularModel.Pos

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

open scoped Classical in
variable (D q) in
/-- The skew derivation representation of the free algebra. -/
def freeSkewHom (m : I) : FreeAlgebra k I →ₐ[k] Matrix (Fin 2) (Fin 2) (FreeAlgebra k I) :=
  FreeAlgebra.lift k fun l =>
    skewMatrix ((q ^ D.dot m l : kˣ) : k) (if l = m then 1 else 0) (FreeAlgebra.ι k l)

lemma freeSkewHom_lower (m : I) (a : FreeAlgebra k I) :
    freeSkewHom D q m a 1 0 = 0 ∧ freeSkewHom D q m a 1 1 = a := by
  induction a using FreeAlgebra.induction with
  | grade0 r => simp [Matrix.algebraMap_matrix_apply]
  | grade1 i => simp [freeSkewHom, skewMatrix]
  | mul a b ha hb => simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  | add a b ha hb => simp [ha, hb]

variable (D q) in
/-- The free algebra acts on the half on the right by the left skew derivations. -/
def freePeel : FreeAlgebra k I →ₐ[k] (Module.End k (Pos D q))ᵐᵒᵖ :=
  FreeAlgebra.lift k fun i => op (leftDeriv D q i)

lemma freePeel_theta_mul (a : FreeAlgebra k I) (m : I) (z : Pos D q) :
    (freePeel D q a).unop (theta D q m * z) =
      theta D q m * (freePeel D q (freeSkewHom D q m a 0 0)).unop z +
        (freePeel D q (freeSkewHom D q m a 0 1)).unop z := by
  induction a using FreeAlgebra.induction generalizing z with
  | grade0 r => simp [Matrix.algebraMap_matrix_apply]
  | grade1 l =>
    classical
    by_cases h : l = m
    · subst h
      simp [freePeel, freeSkewHom, skewMatrix, leftDeriv_mul, leftDeriv_theta, add_comm]
    · simp [freePeel, freeSkewHom, skewMatrix, leftDeriv_mul, leftDeriv_theta, h, Ne.symm h,
        D.dot_comm m l]
  | mul a b ha hb =>
    rw [map_mul (freePeel D q) a b, unop_mul, Module.End.mul_apply, ha, map_add, hb,
      map_mul (freeSkewHom D q m) a b]
    simp [Matrix.mul_apply, Fin.sum_univ_two, (freeSkewHom_lower m b).1, (freeSkewHom_lower m b).2]
    abel
  | add a b ha hb =>
    simp only [map_add, unop_add, LinearMap.add_apply, ha, hb, Matrix.add_apply, mul_add]
    abel

lemma freePeel_one (a : FreeAlgebra k I) :
    (freePeel D q a).unop 1 = FreeAlgebra.algebraMapInv a • (1 : Pos D q) := by
  induction a using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 i => simp [freePeel, FreeAlgebra.algebraMapInv]
  | mul a b ha hb =>
    rw [map_mul, unop_mul, Module.End.mul_apply, ha, map_smul, hb, map_mul, smul_smul]
  | add a b ha hb => simp [ha, hb, add_smul]

lemma quantumSerre_leftDeriv {i j : I} (h : i ≠ j) :
    D.quantumSerre q (fun l => op (leftDeriv D q l)) i j = 0 := by
  classical
  have e0 : freePeel D q (D.quantumSerre q (FreeAlgebra.ι k) i j) = 0 := by
    set S := D.quantumSerre q (FreeAlgebra.ι k) i j with hS
    have hskew (m : I) : ∃ c : k,
        freeSkewHom D q m S 0 0 = c • S ∧ freeSkewHom D q m S 0 1 = 0 := by
      have e := D.quantumSerre_skewMatrix q⁻¹ m (FreeAlgebra.ι k) h
      rw [D.quantumSerre_inv_param, D.quantumSerre_inv_param, ← hS] at e
      simp only [inv_zpow, zpow_neg, inv_inv] at e
      rw [hS, CartanDatum.map_quantumSerre]
      simp only [freeSkewHom, FreeAlgebra.lift_ι_apply]
      rw [e]
      exact ⟨_, rfl, rfl⟩
    have hzero : FreeAlgebra.algebraMapInv (R := k) S = 0 := by
      rw [hS, CartanDatum.map_quantumSerre]
      simp [FreeAlgebra.algebraMapInv, CartanDatum.quantumSerre]
    suffices key : ∀ y z : Pos D q, (freePeel D q S).unop z = 0 →
        (freePeel D q S).unop (y * z) = 0 by
      apply unop_injective
      ext x
      simpa using key x 1 (by rw [freePeel_one, hzero, zero_smul])
    intro y
    induction y using induction with
    | algebraMap r => intro z hz; simp [← Algebra.smul_def, hz]
    | theta m =>
      intro z hz
      obtain ⟨c, h1, h2⟩ := hskew m
      simp [freePeel_theta_mul, h1, h2, hz]
    | mul a b ha hb => intro z hz; rw [mul_assoc]; exact ha _ (hb _ hz)
    | add a b ha hb => intro z hz; simp [add_mul, ha _ hz, hb _ hz]
  rw [CartanDatum.map_quantumSerre] at e0
  simpa only [freePeel, FreeAlgebra.lift_ι_apply] using e0

variable (D q) in
/-- The right action of the half on itself by the left skew derivations. -/
def peel : Pos D q →ₐ[k] (Module.End k (Pos D q))ᵐᵒᵖ :=
  lift (fun l => op (leftDeriv D q l)) fun _ _ h => quantumSerre_leftDeriv h

lemma peel_theta (i : I) : peel D q (theta D q i) = op (leftDeriv D q i) := lift_theta _ _ i

lemma peel_one_right (x : Pos D q) : (peel D q x).unop 1 = counit D q x • 1 := by
  induction x using induction with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | theta i => simp [peel_theta]
  | mul a b ha hb =>
    rw [map_mul, map_mul, unop_mul, Module.End.mul_apply, ha, map_smul, hb, smul_smul]
  | add a b ha hb => simp [ha, hb, add_smul]

lemma peel_rightDeriv (x z : Pos D q) (i : I) :
    (peel D q x).unop (rightDeriv D q i z) = rightDeriv D q i ((peel D q x).unop z) := by
  induction x using induction generalizing z with
  | algebraMap r => simp
  | theta l => simp [peel_theta, leftDeriv_rightDeriv]
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

variable (D q) in
/-- The form with `(1, 1) = 1` and `(θ_i x, y) = (x, ∂_i y)`. -/
def pairing : LinearMap.BilinForm k (Pos D q) :=
  LinearMap.mk₂ k (fun x y => counit D q ((peel D q x).unop y))
    (fun x x' y => by simp) (fun c x y => by simp) (fun x y y' => by simp)
    (fun c x y => by simp)

lemma pairing_apply (x y : Pos D q) :
    pairing D q x y = counit D q ((peel D q x).unop y) := rfl

lemma pairing_one_left (y : Pos D q) : pairing D q 1 y = counit D q y := by simp [pairing_apply]

lemma pairing_one_right (x : Pos D q) : pairing D q x 1 = counit D q x := by
  simp [pairing_apply, peel_one_right]

lemma pairing_theta_mul (i : I) (x y : Pos D q) :
    pairing D q (theta D q i * x) y = pairing D q x (leftDeriv D q i y) := by
  simp [pairing_apply, peel_theta]

lemma pairing_mul_theta (i : I) (x y : Pos D q) :
    pairing D q (x * theta D q i) y = pairing D q x (rightDeriv D q i y) := by
  simp [pairing_apply, peel_theta, peel_rightDeriv, counit_rightDeriv]

lemma pairing_theta_mul_right (x z : Pos D q) (m : I) :
    pairing D q x (theta D q m * z) = pairing D q (leftDeriv D q m x) z := by
  classical
  suffices key : ∀ y w : Pos D q,
      (∀ m z, pairing D q w (theta D q m * z) = pairing D q (leftDeriv D q m w) z) →
      ∀ m z, pairing D q (y * w) (theta D q m * z) = pairing D q (leftDeriv D q m (y * w)) z by
    simpa using key x 1 (fun m z => by simp [pairing_one_left]) m z
  intro y
  induction y using induction with
  | algebraMap r => intro w hw m z; simp [← Algebra.smul_def, hw]
  | theta n =>
    intro w hw m z
    rw [pairing_theta_mul, leftDeriv_mul, leftDeriv_mul, map_add, map_add,
      LinearMap.add_apply, twist_theta, twist_theta, smul_mul_assoc, smul_mul_assoc, map_smul,
      map_smul, LinearMap.smul_apply, hw, pairing_theta_mul, D.form_comm (single m 1),
      leftDeriv_theta, leftDeriv_theta]
    rcases eq_or_ne m n with rfl | h
    · simp
    · simp [h, Ne.symm h]
  | mul a b ha hb => intro w hw; rw [mul_assoc]; exact ha _ (hb _ hw)
  | add a b ha hb =>
    intro w hw m z
    simp [add_mul, ha _ hw, hb _ hw]

/-- The form is symmetric. -/
lemma pairing_comm (x y : Pos D q) : pairing D q x y = pairing D q y x := by
  suffices key : ∀ a w : Pos D q, (∀ y, pairing D q w y = pairing D q y w) →
      ∀ y, pairing D q (a * w) y = pairing D q y (a * w) by
    simpa using key x 1 (fun y => by rw [pairing_one_left, pairing_one_right]) y
  intro a
  induction a using induction with
  | algebraMap r => intro w hw y; simp [← Algebra.smul_def, hw]
  | theta i =>
    intro w hw y
    rw [pairing_theta_mul, pairing_theta_mul_right, hw]
  | mul a b ha hb => intro w hw; rw [mul_assoc]; exact ha _ (hb _ hw)
  | add a b ha hb => intro w hw y; simp [add_mul, ha _ hw, hb _ hw]

lemma pairing_mul_theta_right (x z : Pos D q) (m : I) :
    pairing D q x (z * theta D q m) = pairing D q (rightDeriv D q m x) z := by
  rw [pairing_comm, pairing_mul_theta, pairing_comm]

variable (D q) in
/-- The form is nondegenerate on the part of degree `ν`. -/
def IsNondegenerateAt (ν : I →₀ ℤ) : Prop :=
  ∀ x ∈ degreePart D q ν, (∀ y ∈ degreePart D q ν, pairing D q y x = 0) → x = 0

lemma isNondegenerateAt_of_not_nonneg {ν : I →₀ ℤ} (h : ¬0 ≤ ν) : IsNondegenerateAt D q ν :=
  fun x hx _ => by rwa [degreePart_eq_bot h, Submodule.mem_bot] at hx

lemma isNondegenerateAt_zero : IsNondegenerateAt D q 0 := fun x hx h => by
  rw [degreePart_zero, Submodule.mem_span_singleton] at hx
  obtain ⟨c, rfl⟩ := hx
  have := h 1 one_mem_degreePart
  simp [pairing_one_left] at this
  simp [this]

/-- Below a degree where the form is nondegenerate, the skew derivations kill the radical. -/
lemma deriv_eq_zero_of_pairing_eq_zero {ν : I →₀ ℤ} {i : I}
    (hN : IsNondegenerateAt D q (ν - single i 1)) {x : Pos D q} (hx : x ∈ degreePart D q ν)
    (h : ∀ y ∈ degreePart D q ν, pairing D q y x = 0) :
    leftDeriv D q i x = 0 ∧ rightDeriv D q i x = 0 := by
  constructor
  · refine hN _ (leftDeriv_mem hx i) fun y hy => ?_
    rw [← pairing_theta_mul]
    exact h _ (by simpa using mul_mem_degreePart (theta_mem_degreePart i) hy)
  · refine hN _ (rightDeriv_mem hx i) fun y hy => ?_
    rw [← pairing_mul_theta]
    exact h _ (by simpa using mul_mem_degreePart hy (theta_mem_degreePart i))

/-- Multiplication by a generator on the right is injective on a degree of nondegenerate form. -/
lemma eq_zero_of_mul_theta_eq_zero (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) {ν : I →₀ ℤ}
    (hN : IsNondegenerateAt D q ν) {x : Pos D q} (hx : x ∈ degreePart D q ν) {i : I}
    (h : x * theta D q i = 0) : x = 0 := by
  refine hN x hx fun y _ => ?_
  obtain ⟨z, rfl⟩ := exists_rightDeriv_eq hq i y
  rw [pairing_comm, ← pairing_mul_theta, h, map_zero, LinearMap.zero_apply]

variable (D q) in
/-- The form of degree `ν`, as a map to the dual space. -/
def toDualPart (ν : I →₀ ℤ) : degreePart D q ν →ₗ[k] Module.Dual k (degreePart D q ν) :=
  LinearMap.mk₂ k (fun (x y : degreePart D q ν) => pairing D q (y : Pos D q) (x : Pos D q))
    (fun x x' y => by simp) (fun c x y => by simp) (fun x y y' => by simp)
    (fun c x y => by simp)

variable (D q) in
/-- A basis of the part of degree `ν`. -/
def partBasis (ν : I →₀ ℤ) :
    Module.Basis (Fin (Module.finrank k (degreePart D q ν))) k (degreePart D q ν) :=
  Module.finBasis k (degreePart D q ν)

lemma bijective_toDualPart {ν : I →₀ ℤ} (hN : IsNondegenerateAt D q ν) :
    Function.Bijective (toDualPart D q ν) := by
  have hi : Function.Injective (toDualPart D q ν) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_
    exact hN _ x.2 fun y hy => LinearMap.congr_fun hx ⟨y, hy⟩
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hi⟩

variable (D q) in
/-- The member of the basis dual to `partBasis` with index `b`, where the form is nondegenerate. -/
def dualVec (ν : I →₀ ℤ) (b : Fin (Module.finrank k (degreePart D q ν))) : degreePart D q ν :=
  Function.invFun (toDualPart D q ν) ((partBasis D q ν).coord b)

lemma pairing_dualVec {ν : I →₀ ℤ} (hN : IsNondegenerateAt D q ν) (y : degreePart D q ν)
    (b : Fin (Module.finrank k (degreePart D q ν))) :
    pairing D q (y : Pos D q) (dualVec D q ν b : Pos D q) = (partBasis D q ν).repr y b :=
  LinearMap.congr_fun (Function.invFun_eq ((bijective_toDualPart hN).2 _)) y

lemma sum_pairing_smul_basis {ν : I →₀ ℤ} (hN : IsNondegenerateAt D q ν) {y : Pos D q}
    (hy : y ∈ degreePart D q ν) :
    ∑ b, pairing D q y (dualVec D q ν b : Pos D q) • (partBasis D q ν b : Pos D q) = y := by
  have h := congrArg Subtype.val ((partBasis D q ν).sum_repr ⟨y, hy⟩)
  simpa [← pairing_dualVec hN] using h

lemma sum_pairing_smul_dualVec {ν : I →₀ ℤ} (hN : IsNondegenerateAt D q ν) {x : Pos D q}
    (hx : x ∈ degreePart D q ν) :
    ∑ b, pairing D q (partBasis D q ν b : Pos D q) x • (dualVec D q ν b : Pos D q) = x := by
  refine sub_eq_zero.1 (hN _
    (sub_mem (sum_mem fun b _ => Submodule.smul_mem _ _ (dualVec D q ν b).2) hx) fun y hy => ?_)
  rw [map_sub, map_sum, sub_eq_zero]
  conv_rhs => rw [← sum_pairing_smul_basis hN hy]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

variable {N : Type*} [AddCommGroup N] [Module k N]

variable (D q) in
/-- The value of a bilinear map on the canonical element of degree `ν`. -/
def canonicalSum (ν : I →₀ ℤ) (B : Pos D q →ₗ[k] Pos D q →ₗ[k] N) : N :=
  ∑ b, B (partBasis D q ν b : Pos D q) (dualVec D q ν b : Pos D q)

lemma canonicalSum_zero_degree (B : Pos D q →ₗ[k] Pos D q →ₗ[k] N) :
    canonicalSum D q 0 B = B 1 1 := by
  have h1 : ∀ x ∈ degreePart D q 0, x = counit D q x • (1 : Pos D q) := fun x hx => by
    rw [degreePart_zero, Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    simp
  have e := congrArg (counit D q) (sum_pairing_smul_basis isNondegenerateAt_zero
      (one_mem_degreePart (D := D) (q := q)))
  simp only [pairing_one_left, map_sum, map_smul, map_one, smul_eq_mul] at e
  calc canonicalSum D q 0 B = ∑ b, (counit D q (dualVec D q 0 b : Pos D q) *
        counit D q (partBasis D q 0 b : Pos D q)) • B 1 1 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        conv_lhs => rw [h1 _ (partBasis D q 0 b).2, h1 _ (dualVec D q 0 b).2]
        simp [smul_smul]
    _ = B 1 1 := by rw [← Finset.sum_smul, e, one_smul]

/-- An operator on the second factor of a canonical element moves to its adjoint on the first. -/
lemma canonicalSum_map_right {ν η : I →₀ ℤ} {L M : Module.End k (Pos D q)}
    (hL : ∀ x ∈ degreePart D q ν, L x ∈ degreePart D q η)
    (hM : ∀ x ∈ degreePart D q η, M x ∈ degreePart D q ν)
    (hν : IsNondegenerateAt D q ν) (hη : IsNondegenerateAt D q η)
    (h : ∀ x y, pairing D q y (L x) = pairing D q (M y) x)
    (B : Pos D q →ₗ[k] Pos D q →ₗ[k] N) :
    canonicalSum D q ν (B.compl₂ L) = canonicalSum D q η (B ∘ₗ M) := by
  simp only [canonicalSum, LinearMap.compl₂_apply, LinearMap.comp_apply]
  conv_lhs =>
    arg 2; ext b
    rw [← sum_pairing_smul_dualVec hη (hL _ (dualVec D q ν b).2), map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  conv_rhs => rw [← sum_pairing_smul_basis hν (hM _ (partBasis D q η c).2)]
  simp [h]

/-- An operator on the first factor of a canonical element moves to its adjoint on the second. -/
lemma canonicalSum_map_left {ν η : I →₀ ℤ} {L M : Module.End k (Pos D q)}
    (hL : ∀ x ∈ degreePart D q ν, L x ∈ degreePart D q η)
    (hM : ∀ x ∈ degreePart D q η, M x ∈ degreePart D q ν)
    (hν : IsNondegenerateAt D q ν) (hη : IsNondegenerateAt D q η)
    (h : ∀ x y, pairing D q (L x) y = pairing D q x (M y))
    (B : Pos D q →ₗ[k] Pos D q →ₗ[k] N) :
    canonicalSum D q ν (B ∘ₗ L) = canonicalSum D q η (B.compl₂ M) := by
  simp only [canonicalSum, LinearMap.compl₂_apply, LinearMap.comp_apply]
  conv_lhs =>
    arg 2; ext b
    rw [← sum_pairing_smul_basis hη (hL _ (partBasis D q ν b).2), map_sum,
      LinearMap.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  conv_rhs => rw [← sum_pairing_smul_dualVec hν (hM _ (dualVec D q η c).2)]
  simp [h]

end Canon.RootDatum.TriangularModel.Pos

end
