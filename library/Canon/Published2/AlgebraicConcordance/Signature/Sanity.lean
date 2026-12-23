import Canon.Published2.AlgebraicConcordance.HermitianLine.Sanity
import Canon.Published2.AlgebraicConcordance.Signature

/-!
# Tests for Milnor signatures

* The isometric structure of the trefoil is an operator with `s² - s + 1 = 0`.
* The signatures of the trefoil and of the figure eight knot.
* The signatures are additive and vanish on metabolic forms, so they are invariants of concordance.
-/

namespace Published2.AlgebraicConcordance.SignatureSanity

open Module Matrix

/-! ### The isometric structure -/

/-- **The equation** of the isometric structure, for forms over any ring. -/
theorem sub_flip_isometricStructure {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (B : LinearMap.BilinForm R M) (hB : (B - B.flip).IsPerfPair) (u v : M) :
    B (isometricStructure B hB u) v - B v (isometricStructure B hB u) = B u v :=
  apply_isometricStructure hB u v

/-- **The trefoil.** -/
theorem isometricStructure_trefoil (hB) (u : Fin 2 → ℚ) :
    isometricStructure (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℚ).toBilin' hB u =
      ![u 0 - u 1, u 0] := by
  have h (v : Fin 2 → ℚ) := sub_flip_isometricStructure _ hB u v
  have h0 := h ![1, 0]
  have h1 := h ![0, 1]
  simp [toBilin'_apply, Fin.sum_univ_two] at h0 h1
  ext i
  fin_cases i
  · simp; linarith
  · simp; linarith

/-! ### Signatures of knots -/

/-- **The trefoil** has the signature `-2` at the two points `z` with `z² = -3`. -/
theorem milnorSignature_trefoil
    (hB : IsAdmissible (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℚ).toBilin') (z : ℂ) :
    milnorSignature _ hB z = if z ^ 2 = -3 then -2 else 0 := by
  obtain ⟨e, he⟩ := HermitianLineSanity.exists_trefoil
  rw [← milnorSignature_congr hB (HermitianLine.isAdmissible_seifertForm _) e he,
    HermitianLine.milnorSignature_seifertForm, HermitianLineSanity.signature_trefoil]
  split_ifs <;> rfl

/-- **The figure eight knot** has no signatures. -/
theorem milnorSignature_figureEight
    (hB : IsAdmissible (!![-1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).toBilin') (z : ℂ) :
    milnorSignature _ hB z = 0 := by
  obtain ⟨e, he⟩ := HermitianLineSanity.exists_figureEight
  rw [← milnorSignature_congr hB (HermitianLine.isAdmissible_seifertForm _) e he,
    HermitianLine.milnorSignature_seifertForm, HermitianLineSanity.signature_figureEight, mul_zero]

/-! ### Concordance -/

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- **Additivity.** -/
theorem milnorSignature_orthogonalSum (B : LinearMap.BilinForm ℚ V) (B' : LinearMap.BilinForm ℚ W)
    (hB : IsAdmissible B) (hB' : IsAdmissible B') (h : IsAdmissible (B.orthogonalSum B')) (z : ℂ) :
    milnorSignature (B.orthogonalSum B') h z = milnorSignature B hB z + milnorSignature B' hB' z :=
  AlgebraicConcordance.milnorSignature_orthogonalSum hB hB' h z

/-- **Concordance.** Two forms have the same signatures if the sum of one with the negative of the
other vanishes on a subspace of half the dimension. -/
theorem milnorSignature_eq_of_isotropic (B : LinearMap.BilinForm ℚ V) (B' : LinearMap.BilinForm ℚ W)
    (hB : IsAdmissible B) (hB' : IsAdmissible B') (P : Submodule ℚ (V × W))
    (h0 : ∀ u ∈ P, ∀ v ∈ P, B u.1 v.1 - B' u.2 v.2 = 0)
    (hd : 2 * finrank ℚ P = finrank ℚ (V × W)) (z : ℂ) :
    milnorSignature B hB z = milnorSignature B' hB' z := by
  have h := milnorSignature_eq_zero_of_isotropic (hB.orthogonalSum hB'.neg) (P := P)
    (fun u hu v hv => (sub_eq_add_neg _ _).symm.trans (h0 u hu v hv)) hd z
  rw [milnorSignature_orthogonalSum _ _ hB hB'.neg, milnorSignature_neg hB' hB'.neg] at h
  linarith

/-- **Off the imaginary axis** there are no signatures. -/
theorem milnorSignature_of_re_ne_zero (B : LinearMap.BilinForm ℚ V) (hB : IsAdmissible B) {z : ℂ}
    (hz : z.re ≠ 0) : milnorSignature B hB z = 0 := by
  rw [milnorSignature_eq]
  exact componentSignature_eq_zero_of_re_ne_zero (baseChange_skew hB) hz

end Published2.AlgebraicConcordance.SignatureSanity
