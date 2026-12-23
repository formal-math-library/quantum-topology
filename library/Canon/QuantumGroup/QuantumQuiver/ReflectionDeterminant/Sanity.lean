/-
Tests for the quantum determinant of a reflection matrix.
-/
import Canon.QuantumGroup.QuantumQuiver.ReflectionDeterminant
import Canon.Lemmas.ChainFactorization.ReflectionQDet.Units
import Canon.Lemmas.QuantumMatrix.Sorting
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Tests for the quantum determinant

In rank one it is the entry; in rank two, for a reflection matrix, it is
`a₀₀ a₁₁ - q² a₀₁ a₁₀`, so `-q²` for the flip; in rank three it is `-q⁴` for the flip of the first
and the last coordinate; the identity has determinant one and at `q = 1` it is the ordinary
determinant.  For a reflection matrix it is the eigenvalue of the braided copies on the
`q`-antisymmetric line, and the matrix is invertible exactly when it is a unit.
-/

noncomputable section

open Matrix

namespace QuantumGroup.ReflectionDeterminantSanity

open BraidedCopies QuiverFrobenius

variable {k : Type*} [CommRing k] (q : kˣ) {B : Type*} [Ring B] [Algebra k B]

/-- In rank one the determinant is the entry. -/
theorem one (A : Matrix (Fin 1) (Fin 1) B) : reflectionQDet q A = A 0 0 := by
  have h0 : inversions (id : Fin 1 → Fin 1) = 0 := by decide
  simp [reflectionQDet, braidedProduct, braidedCopy, onLeg, List.finRange_succ, h0]

/-- The value on any `2 × 2` matrix. -/
theorem two_value (A : Matrix (Fin 2) (Fin 2) B) :
    reflectionQDet q A = A 0 0 * A 1 1 - ((q : k) ^ 2 - 1) • (A 0 1 * A 1 0) - A 1 0 * A 0 1 -
      (1 - (↑q⁻¹ : k) ^ 2) • (A 1 1 * A 1 1 - A 1 1 * A 0 0) := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have h0 : inversions (id : Fin 2 → Fin 2) = 0 := by decide
  have h1 : inversions (⇑(Equiv.swap (0 : Fin 2) 1)) = 1 := by decide
  have hs : ∀ F : (Fin 2 → Fin 2) → B, ∑ r, F r = ∑ i, ∑ j, F ![i, j] := fun F => by
    rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
    rfl
  simp [reflectionQDet, braidedProduct, braidedCopy, braiding, onLeg, onLegPair, glRMatrix,
    List.finRange_succ, hu, Matrix.mul_apply, hs, Fin.sum_univ_two,
    Fin.forall_fin_two, Algebra.algebraMap_eq_smul_one, funext_iff, Matrix.one_apply]
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [Finset.sum_pair hne]
  simp only [Equiv.Perm.coe_one, id_eq, h0, h1, Equiv.swap_apply_left, Equiv.swap_apply_right]
  simp [smul_sub, smul_add, mul_add, mul_sub, mul_neg, smul_smul]
  have hq := q.inv_mul
  match_scalars <;> grind

/-- For a reflection matrix of rank two the determinant is `a₀₀ a₁₁ - q² a₀₁ a₁₀`. -/
theorem two (A : Matrix (Fin 2) (Fin 2) B) (h : IsReflection q A) :
    reflectionQDet q A = A 0 0 * A 1 1 - (q : k) ^ 2 • (A 0 1 * A 1 0) := by
  have f := fun i j => congrFun (congrFun h i) j
  have e := congrArg (fun x : B => (↑q⁻¹ : k) • x) (f (0, 1) (1, 0))
  simp [rMat, rMat21, legOne, legTwo, glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one, smul_smul] at e
  have e' : A 1 0 * A 0 1 = A 0 1 * A 1 0 +
      (1 - (↑q⁻¹ : k) ^ 2) • (A 1 1 * A 0 0 - A 1 1 * A 1 1) := by
    rw [← sub_eq_iff_eq_add.2 e]
    have hq := q.inv_mul
    match_scalars <;> grind
  rw [two_value, e']
  match_scalars <;> ring

/-- The value on a complex `2 × 2` matrix. -/
theorem two_value_complex : ∀ (q : ℂˣ) (A : Matrix (Fin 2) (Fin 2) ℂ),
    reflectionQDet q A = A 0 0 * A 1 1 - ((q : ℂ) ^ 2 - 1) • (A 0 1 * A 1 0) - A 1 0 * A 0 1 -
      (1 - (↑q⁻¹ : ℂ) ^ 2) • (A 1 1 * A 1 1 - A 1 1 * A 0 0) :=
  fun q A => two_value q A

/-- Matrices with a zero in the last corner solve the reflection equation over any commutative ring,
and their determinant is `-q² b c`. -/
theorem corner (a b c : k) :
    IsReflection q !![a, b; c, 0] ∧
      reflectionQDet q !![a, b; c, 0] = -((q : k) ^ 2 * (b * c)) := by
  have hq : (q : k) * ↑q⁻¹ = 1 := q.mul_inv
  have h : IsReflection q !![a, b; c, 0] := by
    ext x y
    obtain ⟨i, j⟩ := x
    obtain ⟨u, v⟩ := y
    fin_cases i <;> fin_cases j <;> fin_cases u <;> fin_cases v <;>
      simp [rMat, rMat21, legOne, legTwo, glRMatrix, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two] <;> grind
  refine ⟨h, ?_⟩
  rw [two q _ h]
  simp

/-- A reflection matrix that is no scalar: the flip of the two coordinates, of determinant `-q²`. -/
theorem flip : IsReflection q !![(0 : k), 1; 1, 0] ∧
    reflectionQDet q !![(0 : k), 1; 1, 0] = -(q : k) ^ 2 := by
  simpa using corner q (0 : k) 1 1

/-- In rank three the determinant of the flip of the first and the last coordinate is `-q⁴`. -/
theorem flip_three :
    reflectionQDet q !![(0 : k), 0, 1; 0, 1, 0; 1, 0, 0] = -(q : k) ^ 4 := by
  have h01 (M : Matrix (Fin 3 → Fin 3) (Fin 3 → Fin 3) k) (a b c s) :
      ((braiding q 0 1 : Matrix (Fin 3 → Fin 3) _ k) * M) ![a, b, c] s =
        (if a = b then (q : k) else 1) * M ![b, a, c] s +
          (if b < a then (q : k) - ↑q⁻¹ else 0) * M ![a, b, c] s := by
    have e : (![a, b, c] : Fin 3 → Fin 3) ∘ Equiv.swap 0 1 = ![b, a, c] := by
      funext i; fin_cases i <;> rfl
    rw [braiding_mul_apply q (by decide), e]
    rfl
  have h12 (M : Matrix (Fin 3 → Fin 3) (Fin 3 → Fin 3) k) (a b c s) :
      ((braiding q 1 2 : Matrix (Fin 3 → Fin 3) _ k) * M) ![a, b, c] s =
        (if b = c then (q : k) else 1) * M ![a, c, b] s +
          (if c < b then (q : k) - ↑q⁻¹ else 0) * M ![a, b, c] s := by
    have e : (![a, b, c] : Fin 3 → Fin 3) ∘ Equiv.swap 1 2 = ![a, c, b] := by
      funext i; fin_cases i <;> rfl
    rw [braiding_mul_apply q (by decide), e]
    rfl
  have hA (M : Matrix (Fin 3 → Fin 3) (Fin 3 → Fin 3) k) (a b c s) :
      ((onLeg 0 !![(0 : k), 0, 1; 0, 1, 0; 1, 0, 0] : Matrix (Fin 3 → Fin 3) _ k) * M)
        ![a, b, c] s = M ![Fin.rev a, b, c] s := by
    have e (x) : Function.update (![a, b, c] : Fin 3 → Fin 3) 0 x = ![x, b, c] := by
      funext i; fin_cases i <;> rfl
    rw [onLeg_mul_apply, Fin.sum_univ_three]
    simp only [e]
    fin_cases a <;> simp
  have h1 (a b c) : (braiding q 1 2 : Matrix (Fin 3 → Fin 3) _ k) ![a, b, c] ![0, 1, 2] =
      (if b = c then (q : k) else 1) * (if a = 0 ∧ c = 1 ∧ b = 2 then 1 else 0) +
        (if c < b then (q : k) - ↑q⁻¹ else 0) * (if a = 0 ∧ b = 1 ∧ c = 2 then 1 else 0) := by
    have h := h12 1 a b c ![0, 1, 2]
    rw [mul_one, one_apply, one_apply] at h
    simpa [funext_iff, Fin.forall_fin_succ] using h
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2, Equiv.swap 0 1 * Equiv.swap 1 2,
        Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
  have hs (F : (Fin 3 → Fin 3) → k) : ∑ σ : Equiv.Perm (Fin 3), (-(↑q⁻¹ : k)) ^ inversions σ • F σ =
      F ![0, 1, 2] - ↑q⁻¹ * F ![1, 0, 2] - ↑q⁻¹ * F ![0, 2, 1] + ↑q⁻¹ ^ 2 * F ![1, 2, 0] +
        ↑q⁻¹ ^ 2 * F ![2, 0, 1] - ↑q⁻¹ ^ 3 * F ![2, 1, 0] := by
    have s0 : ⇑(1 : Equiv.Perm (Fin 3)) = ![0, 1, 2] := by decide
    have s1 : ⇑(Equiv.swap (0 : Fin 3) 1) = ![1, 0, 2] := by decide
    have s2 : ⇑(Equiv.swap (1 : Fin 3) 2) = ![0, 2, 1] := by decide
    have s3 : ⇑(Equiv.swap (0 : Fin 3) 2) = ![2, 1, 0] := by decide
    have s4 : ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) = ![1, 2, 0] := by decide
    have s5 : ⇑(Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) = ![2, 0, 1] := by decide
    have i0 : inversions (![0, 1, 2] : Fin 3 → Fin 3) = 0 := by decide
    have i1 : inversions (![1, 0, 2] : Fin 3 → Fin 3) = 1 := by decide
    have i2 : inversions (![0, 2, 1] : Fin 3 → Fin 3) = 1 := by decide
    have i3 : inversions (![1, 2, 0] : Fin 3 → Fin 3) = 2 := by decide
    have i4 : inversions (![2, 0, 1] : Fin 3 → Fin 3) = 2 := by decide
    have i5 : inversions (![2, 1, 0] : Fin 3 → Fin 3) = 3 := by decide
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, s0, s1, s2, s3, s4, s5, i0, i1, i2, i3, i4, i5]
    simp only [smul_eq_mul]
    ring
  have hi : (id : Fin 3 → Fin 3) = ![0, 1, 2] := by
    funext i; fin_cases i <;> rfl
  have hq := q.inv_mul
  rw [reflectionQDet, hs (fun σ => braidedProduct q _ σ id), hi, ← mul_one (braidedProduct _ _)]
  simp [braidedProduct, braidedCopy, List.finRange_succ, mul_assoc, sub_mul, h01, h12, hA, h1]
  grind

/-- In rank three this value over the complex numbers. -/
theorem flip_three_complex : ∀ q : ℂˣ,
    reflectionQDet q !![(0 : ℂ), 0, 1; 0, 1, 0; 1, 0, 0] = -(q : ℂ) ^ 4 :=
  fun q => flip_three q

/-- The identity matrix has determinant one. -/
theorem identity {N : ℕ} : reflectionQDet q (1 : Matrix (Fin N) (Fin N) B) = 1 := by
  have hc : ∀ p (hp : p < N),
      braidedCopy (m := N) q (1 : Matrix (Fin N) (Fin N) B) p hp = 1 := by
    intro p
    induction p with
    | zero => exact fun hp => onLeg_one _
    | succ p ih =>
      intro hp
      rw [braidedCopy, ih (by omega), mul_one, braiding_mul_inv q (by simp [Fin.ext_iff])]
  have hY : braidedProduct q (1 : Matrix (Fin N) (Fin N) B) = 1 := by
    simp [braidedProduct, hc]
  rw [reflectionQDet, hY, Finset.sum_eq_single (1 : Equiv.Perm (Fin N))]
  · rw [inversions, Finset.filter_eq_empty_iff.2 fun z _ hz => lt_asymm hz.1 hz.2]
    simp [Equiv.Perm.coe_one, Matrix.one_apply]
  · intro σ _ hσ
    rw [Matrix.one_apply_ne fun h => hσ (Equiv.coe_fn_injective (h.trans Equiv.Perm.coe_one.symm)),
      smul_zero]
  · simp

/-- A nilpotent reflection matrix of rank two has determinant zero, which is no unit. -/
theorem nilpotent (q : ℂˣ) : IsReflection q !![(0 : ℂ), 1; 0, 0] ∧
    ¬ IsUnit (reflectionQDet q !![(0 : ℂ), 1; 0, 0]) :=
  ⟨(corner q 0 1 0).1, by simp [two_value]⟩

/-- A reflection matrix is invertible exactly when its determinant is. -/
theorem invertible_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) B) (h : IsReflection q A) :
    IsUnit A ↔ IsUnit (reflectionQDet q A) :=
  isUnit_iff_isUnit_reflectionQDet h

/-- For a reflection matrix the product of the braided copies acts on the `q`-antisymmetric
tensor by the determinant: `ε Y = det_q A • ε`, in every coordinate. -/
theorem eigenvalue {N : ℕ} (A : Matrix (Fin N) (Fin N) B) (h : IsReflection q A)
    (x : Fin N → Fin N) :
    ∑ σ : Equiv.Perm (Fin N), (-(↑q⁻¹ : k)) ^ inversions σ • braidedProduct q A σ x =
      if Function.Injective x then (-(↑q⁻¹ : k)) ^ inversions x • reflectionQDet q A else 0 := by
  have e := signRow_mul_braidedProduct h x
  simp only [Matrix.mul_apply, signRow, Matrix.of_apply, ← Algebra.smul_def] at e
  rw [← sum_qSign_smul (q := q) (fun y => braidedProduct q A y x), e, qSign]
  split_ifs <;> simp

/-- At `q = 1` and for commuting entries it is the ordinary determinant. -/
theorem classical {N : ℕ} (A : Matrix (Fin N) (Fin N) k) :
    reflectionQDet (1 : kˣ) A = A.det := by
  have hc : ∀ p (hp : p < N), braidedCopy (m := N) (1 : kˣ) A p hp = onLeg ⟨p, hp⟩ A := by
    intro p
    induction p with
    | zero => exact fun _ => rfl
    | succ p ih =>
      intro hp
      have hne : (⟨p, by omega⟩ : Fin N) ≠ ⟨p + 1, hp⟩ := by simp [Fin.ext_iff]
      rw [braidedCopy, ih (by omega)]
      ext r s
      simp only [inv_one, Units.val_one, sub_self, zero_smul, sub_zero, mul_braiding_apply 1 hne,
        braiding_mul_apply 1 hne, ite_self, one_smul, add_zero]
      set τ := Equiv.swap (⟨p, by omega⟩ : Fin N) ⟨p + 1, hp⟩
      have e : (∀ l, l ≠ (⟨p, by omega⟩ : Fin N) → (r ∘ τ) l = (s ∘ τ) l) ↔
          ∀ l, l ≠ (⟨p + 1, hp⟩ : Fin N) → r l = s l := by
        rw [τ.forall_congr_left]
        refine forall_congr' fun l => ?_
        simp [τ, Equiv.symm_swap, Equiv.swap_apply_eq_iff]
      simp only [onLeg, Matrix.of_apply, e]
      simp [τ]
  have hp : ∀ L : List (Fin N), L.Nodup → ∀ r s : Fin N → Fin N,
      (L.map fun p => onLeg p A).prod r s =
        if ∀ l, l ∉ L → r l = s l then (L.map fun p => A (r p) (s p)).prod else 0 := by
    intro L hL
    induction L with
    | nil => intro r s; simp [Matrix.one_apply, funext_iff]
    | cons a L ih =>
      intro r s
      obtain ⟨ha, hL⟩ := List.nodup_cons.1 hL
      rw [List.map_cons, List.prod_cons, onLeg_mul_apply, Finset.sum_eq_single (s a)]
      · have hm : (L.map fun p => A (Function.update r a (s a) p) (s p)) =
            L.map fun p => A (r p) (s p) := List.map_congr_left fun p hp => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hp ha)]
        have e : (∀ l, l ∉ L → Function.update r a (s a) l = s l) ↔
            ∀ l, l ∉ a :: L → r l = s l := by
          refine forall_congr' fun l => ?_
          rcases eq_or_ne l a with rfl | hl <;> simp [*]
        rw [ih hL, hm]
        simp [e]
      · intro b _ hb
        rw [ih hL, if_neg fun h => hb (by simpa using h a ha), mul_zero]
      · simp
  have hY : ∀ σ : Equiv.Perm (Fin N),
      braidedProduct (1 : kˣ) A σ id = ∏ i, A (σ i) i := fun σ => by
    rw [braidedProduct, List.map_congr_left (g := fun p => onLeg p A) fun p _ => hc _ p.isLt,
      hp _ (List.nodup_finRange N), if_pos fun l hl => absurd (List.mem_finRange l) hl,
      ← Fin.prod_univ_def]
    rfl
  rw [reflectionQDet, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hY, sign_eq_neg_one_pow_card]
  simp [inversions, Units.smul_def]

/-- For complex matrices at `q = 1` it is the determinant. -/
theorem classical_complex : ∀ {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ),
    reflectionQDet (1 : ℂˣ) A = A.det :=
  fun A => classical A

end QuantumGroup.ReflectionDeterminantSanity

end
