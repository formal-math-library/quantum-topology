import Canon.Published2.HeckeSeminormal.ContentVector
import Canon.Published2.HeckeSeminormal.Representation.Sanity

/-!
# Tests for content vectors

The contents of the entries of a standard tableau are a content vector of the seminormal
representation of its shape.  A content vector starts with `0`, and its second entry is `1` or `-1`.
-/

namespace Published2.HeckeSeminormal.ContentVectorSanity

open HeckeAlgebraB HeckeAlgebraB.ContentRep Published3 Published3.HeckeJucysMurphySanity

section Ring

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {n : ℕ} {q : Rˣ}

/-- If all generators multiply a vector by `x`, the Jucys–Murphy element of the strand `i`
multiplies it by `x ^ (2 * i)`. -/
theorem map_jucysMurphy_apply (ρ : HeckeAlgebraB R ((q : R) - ↑q⁻¹) 1 (n + 1) →ₐ[R] Module.End R V)
    {v : V} {x : R} (h : ∀ i, ρ (T _ _ i) v = x • v) (i : Fin (n + 1)) :
    ρ (heckeJucysMurphy _ _ i) v = x ^ (2 * (i : ℕ)) • v := by
  induction i using Fin.induction with
  | zero => rw [heckeJucysMurphy_fin_zero, map_one, Fin.val_zero, mul_zero, pow_zero,
      one_smul, Module.End.one_apply]
  | succ i ih =>
    rw [heckeJucysMurphy_fin_succ, map_mul, map_mul, Module.End.mul_apply,
      Module.End.mul_apply, h i, map_smul, ih, map_smul, map_smul, h i, smul_smul, smul_smul]
    congr 1
    rw [Fin.val_castSucc, Fin.val_succ]
    ring

/-- If all generators multiply a vector by `q`, the numbers `0, 1, 2, …` are a content vector. -/
theorem isContentVector_of_smul
    (ρ : HeckeAlgebraB R ((q : R) - ↑q⁻¹) 1 (n + 1) →ₐ[R] Module.End R V) {v : V} (hv : v ≠ 0)
    (h : ∀ i, ρ (T _ _ i) v = (q : R) • v) : IsContentVector q ρ fun i => (i : ℤ) := by
  refine ⟨v, hv, fun i => ?_⟩
  rw [map_jucysMurphy_apply ρ h, Units.smul_def]
  norm_cast

/-- If all generators multiply a vector by `-q⁻¹`, the numbers `0, -1, -2, …` are a content
vector. -/
theorem isContentVector_of_neg_smul
    (ρ : HeckeAlgebraB R ((q : R) - ↑q⁻¹) 1 (n + 1) →ₐ[R] Module.End R V) {v : V} (hv : v ≠ 0)
    (h : ∀ i, ρ (T _ _ i) v = (-↑q⁻¹ : R) • v) : IsContentVector q ρ fun i => -(i : ℤ) := by
  refine ⟨v, hv, fun i => ?_⟩
  rw [map_jucysMurphy_apply ρ h, Units.smul_def, (even_two_mul _).neg_pow, mul_neg, zpow_neg,
    ← inv_zpow, ← Units.val_pow_eq_pow_val]
  norm_cast

/-- The contents of the entries of a standard tableau are a content vector of the seminormal
representation, in which the generators are divided by `q`. -/
theorem exists_isContentVector_content (ht : Admissible (q ^ 2)) (μ : YoungDiagram) :
    ∃ ρ : HeckeAlgebraB R ((q : R) - ↑q⁻¹) 1 (n + 1) →ₐ[R]
        Module.End R (StandardTableau (n + 1) μ → R),
      (∀ i, ρ (T _ _ i) = (↑q⁻¹ : R) • (representation ht (n + 1) μ (T _ _ i)).toLin') ∧
        ∀ V : StandardTableau (n + 1) μ, Nontrivial R → IsContentVector q ρ V.1.content := by
  have hq : (↑q⁻¹ : R) * q = 1 := q.inv_mul
  have hq2 : ((q ^ 2 : Rˣ) : R) = q ^ 2 := Units.val_pow_eq_pow_val _ _
  let A := Matrix.toLinAlgEquiv'.toAlgHom.comp (representation ht (n + 1) μ)
  have hf : HeckeTower.IsHeckeFamily ((q : R) - ↑q⁻¹) 1 (n + 1)
      fun i => (↑q⁻¹ : R) • A (T _ _ i) := by
    refine ⟨fun i => ?_, fun i j h => ?_, fun i j h => ?_⟩
    · rw [smul_mul_smul_comm, ← map_mul, T_mul_self, map_add, map_smul, AlgHom.commutes, smul_add,
        smul_smul, smul_smul, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        smul_smul]
      congr 2
      · linear_combination (↑q⁻¹ * ↑q⁻¹ : R) * hq2 + (↑q⁻¹ * q : R) * hq
      · linear_combination (↑q⁻¹ * ↑q⁻¹ : R) * hq2 + (↑q⁻¹ * (q : R) + 1) * hq
    · simp only [smul_mul_smul_comm, ← map_mul, T_braid _ _ i j h]
    · simp only [smul_mul_smul_comm, ← map_mul, T_comm _ _ i j h]
  have hT (i) : HeckeTower.lift hf (T _ _ i) = (↑q⁻¹ : R) • A (T _ _ i) := by
    rw [HeckeTower.lift, HeckeAlgebraB.lift_T]
  have hL (i : Fin (n + 1)) : HeckeTower.lift hf (heckeJucysMurphy _ _ i) =
      (↑q⁻¹ : R) ^ (2 * (i : ℕ)) • A (heckeJucysMurphy _ _ i) := by
    induction i using Fin.induction with
    | zero => rw [heckeJucysMurphy_fin_zero, heckeJucysMurphy_fin_zero, map_one,
        map_one, Fin.val_zero, mul_zero, pow_zero, one_smul]
    | succ i ih =>
      rw [heckeJucysMurphy_fin_succ, heckeJucysMurphy_fin_succ, map_mul, map_mul,
        ih, hT, map_mul, map_mul, smul_mul_smul_comm, smul_mul_smul_comm]
      congr 1
      rw [Fin.val_castSucc, Fin.val_succ]
      ring
  refine ⟨HeckeTower.lift hf, hT, fun V _ => ⟨Pi.single V 1, ?_, fun i => ?_⟩⟩
  · exact Function.ne_iff.2 ⟨V, by simp⟩
  · rw [hL]
    show (↑q⁻¹ : R) ^ (2 * (i : ℕ)) •
      (representation ht (n + 1) μ (heckeJucysMurphy _ _ i)).mulVec (Pi.single V 1) = _
    rw [RepresentationSanity.representation_jucysMurphy, Matrix.mulVec_single_one]
    ext U
    rw [Pi.smul_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul, smul_eq_mul, Matrix.col_apply,
      Matrix.diagonal_apply, Pi.single_apply]
    split_ifs with h
    · rw [h, mul_one, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, ← zpow_natCast,
        ← zpow_neg, ← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 2
      push_cast
      ring
    · rw [mul_zero, mul_zero]

end Ring

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} {q : Kˣ}

/-- A content vector starts with `0`, up to the order of `q ^ 2`. -/
theorem zpow_content_zero {ρ : HeckeAlgebraB K ((q : K) - ↑q⁻¹) 1 (n + 1) →ₐ[K] Module.End K V}
    {c : Fin (n + 1) → ℤ} (h : IsContentVector q ρ c) : q ^ (2 * c 0) = 1 := by
  obtain ⟨v, hv, h⟩ := h
  have h0 := h 0
  rw [heckeJucysMurphy_fin_zero, map_one, Module.End.one_apply] at h0
  refine Units.ext (smul_left_injective K hv ?_)
  show ((q ^ (2 * c 0) : Kˣ) : K) • v = ((1 : Kˣ) : K) • v
  rw [← Units.smul_def, ← h0, Units.val_one, one_smul]

/-- The second entry of a content vector is `1` or `-1`, up to the order of `q ^ 2`. -/
theorem zpow_content_one {ρ : HeckeAlgebraB K ((q : K) - ↑q⁻¹) 1 (n + 2) →ₐ[K] Module.End K V}
    {c : Fin (n + 2) → ℤ} (h : IsContentVector q ρ c) :
    q ^ (2 * c 1) = q ^ 2 ∨ q ^ (2 * c 1) = (q ^ 2)⁻¹ := by
  obtain ⟨v, hv, h⟩ := h
  have hq : (q : K) * ↑q⁻¹ = 1 := q.mul_inv
  have h1 := h 1
  have h2 : heckeJucysMurphy ((q : K) - ↑q⁻¹) 1 (1 : Fin (n + 2)) =
      ((q : K) - ↑q⁻¹) • T _ _ (n := n + 2) (0 : Fin (n + 1)) + 1 := by
    have h := heckeJucysMurphy_fin_succ (n := n + 1) ((q : K) - ↑q⁻¹) 1 0
    rw [Fin.castSucc_zero, heckeJucysMurphy_fin_zero, mul_one] at h
    exact h.trans ((T_mul_self _ _ _).trans (congrArg _ (map_one _)))
  have h3 := T_mul_self ((q : K) - ↑q⁻¹) 1 (n := n + 2) (0 : Fin (n + 1))
  rw [h2, map_add, map_smul, map_one, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, Units.smul_def] at h1
  rw [map_one, ← h2] at h3
  replace h3 := congrArg (fun x => ρ x v) h3
  simp only [map_mul, Module.End.mul_apply, h 1, Units.smul_def] at h3
  have h4 := congrArg (ρ (T _ _ (n := n + 2) (0 : Fin (n + 1)))) h1
  rw [map_add, map_smul, map_smul, h3] at h4
  have h5 : (((q ^ (2 * c 1) : Kˣ) : K) - q ^ 2) * (((q ^ (2 * c 1) : Kˣ) : K) - ↑q⁻¹ ^ 2) = 0 := by
    refine smul_left_injective K hv ?_
    generalize ((q ^ (2 * c 1) : Kˣ) : K) = x at h1 h4 ⊢
    have h6 : (x - q ^ 2) * (x - ↑q⁻¹ ^ 2) = (x - 1) ^ 2 - ((q : K) - ↑q⁻¹) ^ 2 * x := by
      linear_combination (q * ↑q⁻¹ + 1 - 2 * x) * hq
    show ((x - q ^ 2) * (x - ↑q⁻¹ ^ 2)) • v = (0 : K) • v
    rw [h6]
    linear_combination (norm := module) -(x - 1) • h1 - ((q : K) - ↑q⁻¹) • h4
  rcases mul_eq_zero.1 h5 with h6 | h6
  · exact Or.inl (Units.ext (sub_eq_zero.1 h6))
  · exact Or.inr (Units.ext (sub_eq_zero.1 h6))

end Field

end Published2.HeckeSeminormal.ContentVectorSanity
