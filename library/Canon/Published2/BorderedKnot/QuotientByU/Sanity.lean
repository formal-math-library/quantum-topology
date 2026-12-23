import Canon.Published2.BorderedKnot.QuotientByU

/-!
# Tests of the one-variable quotient

* Extension of scalars from `F[V]` to `F[U, V] / (U V)` is undone by the quotient.
* The quotient of a bigraded complex is a bigraded complex.
* A coefficient `c + U f(U) + V g(V)` becomes `c + V g(V)`.
* Setting `V` to zero as well gives the complex over the field.
* The staircase `x ↦ U a + V b`, which is the complex of a trefoil: the arrow to `a` disappears.
-/

namespace Published2.BorderedKnot.QuotientByUSanity

open _root_.BorderedKnot Polynomial

set_option maxSynthPendingDepth 3

/-- Setting `U` to zero. -/
noncomputable def atZero : UVRing →ₐ[ZMod 2] (ZMod 2)[X] :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (R := ZMod 2) ![0, X]) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha; simp

theorem atZero_U : atZero UVRing.U = 0 := by
  change MvPolynomial.aeval (R := ZMod 2) ![0, X] (MvPolynomial.X 0) = (0 : (ZMod 2)[X])
  simp

theorem atZero_V : atZero UVRing.V = X := by
  change MvPolynomial.aeval (R := ZMod 2) ![0, X] (MvPolynomial.X 1) = (X : (ZMod 2)[X])
  simp

theorem atZero_ofV (p : (ZMod 2)[X]) : atZero (UVRing.ofV p) = p := by
  change atZero (aeval UVRing.V p) = p
  rw [← aeval_algHom_apply, atZero_V, aeval_X_left_apply]

theorem coefficient_eq (C : BigradedUVComplex) (g h : C.Gen) :
    (quotientByU C).coefficient g h = atZero (C.differential (Finsupp.single g 1) h) :=
  rfl

/-- A coefficient `c + U f(U) + V g(V)` of the differential becomes `c + V g(V)`. -/
theorem coefficient_of_normalForm (C : BigradedUVComplex) (g h : C.Gen) (c : ZMod 2)
    (p q : (ZMod 2)[X])
    (hC : C.differential (Finsupp.single g 1) h = algebraMap (ZMod 2) UVRing c +
      UVRing.U * aeval UVRing.U p + UVRing.V * aeval UVRing.V q) :
    (quotientByU C).coefficient g h = Polynomial.C c + X * q := by
  rw [coefficient_eq, hC, map_add, map_add, map_mul, map_mul, atZero_U, atZero_V, zero_mul,
    add_zero, AlgHom.commutes, ← aeval_algHom_apply, atZero_V, aeval_X_left_apply]
  rfl

/-- The complex over `F[V]` comes back from its extension of scalars. -/
theorem quotientByU_extendScalars (K : BigradedVComplex 1) :
    quotientByU K.extendScalars = K := by
  refine congrArg (BigradedVComplex.mk K.Gen K.fintype K.maslov K.alexander) ?_
  funext g h
  change atZero (K.extendScalars.differential (Finsupp.single g 1) h) = _
  classical
  simp [Finsupp.linearCombination_single, Finsupp.finsetSum_apply, Finsupp.single_apply,
    atZero_ofV]

theorem differential_apply (C : BigradedUVComplex) (v : C.Gen →₀ UVRing) (k : C.Gen) :
    C.differential v k = ∑ h, v h * C.differential (Finsupp.single h 1) k := by
  conv_lhs => rw [← Finsupp.univ_sum_single v]
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  have h1 : Finsupp.single h (v h) = v h • Finsupp.single h (1 : UVRing) := by simp
  rw [h1, map_smul]
  rfl

theorem grading_of_mem {G : Type} {M : G → ℤ} {A : G → ℚ} {d : ℤ} {s : ℚ} {v : G →₀ UVRing}
    (hv : v ∈ uvPiece M A d s) (h : G) (n : ℕ) (hn : (atZero (v h)).coeff n ≠ 0) :
    M h = d ∧ A h + n = s := by
  classical
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨g, a, b, ha, hb, rfl⟩ := hv
    rw [Finsupp.single_apply] at hn
    split_ifs at hn with hgh
    · subst hgh
      rw [map_mul, map_pow, map_pow, atZero_U, atZero_V] at hn
      obtain rfl : a = 0 := by
        by_contra ha0
        simp [ha0] at hn
      obtain rfl : n = b := by
        by_contra hnb
        simp [coeff_X_pow, hnb] at hn
      exact ⟨by simpa using ha, by simpa using hb⟩
    · simp at hn
  | zero => simp at hn
  | add v w _ _ hv hw =>
    by_cases h0 : (atZero (v h)).coeff n = 0
    · exact hw fun h1 => hn (by rw [Finsupp.add_apply, map_add, coeff_add, h0, h1, add_zero])
    · exact hv h0
  | smul c v _ hv =>
    refine hv fun h0 => hn ?_
    rw [Finsupp.smul_apply, map_smul, coeff_smul, h0, smul_zero]

/-- The quotient of a bigraded complex is a bigraded complex. -/
theorem isComplex_quotientByU {C : BigradedUVComplex} (hC : C.IsComplex) :
    (quotientByU C).IsComplex := by
  refine ⟨fun g k => ?_, fun g h n hn => ?_⟩
  · have h0 : C.differential (C.differential (Finsupp.single g 1)) k = 0 :=
      DFunLike.congr_fun (LinearMap.congr_fun hC.1 (Finsupp.single g 1)) k
    have h1 := congrArg atZero ((differential_apply C _ k).symm.trans h0)
    rwa [map_sum, map_zero, Finset.sum_congr rfl fun _ _ => map_mul atZero _ _] at h1
  · have h1 := hC.2 (C.maslov g) (C.alexander g) (Finsupp.single g 1)
      (Submodule.subset_span ⟨g, 0, 0, by simp, by simp, by simp⟩)
    obtain ⟨h2, h3⟩ := grading_of_mem h1 h n hn
    exact ⟨h2, (congrArg (C.alexander h + ·) (mul_one _)).trans h3⟩

/-- The constant terms of the coefficients are the differential of `C / (U, V)`. -/
theorem coeff_zero_coefficient (C : BigradedUVComplex) (g h : C.Gen) :
    ((quotientByU C).coefficient g h).coeff 0 = C.hatDifferential (Finsupp.single g 1) h := by
  have key : constantCoeff.comp atZero.toRingHom = UVRing.augmentation := by
    refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_)
    · change (atZero (algebraMap (ZMod 2) UVRing a)).coeff 0 = _
      rw [AlgHom.commutes]
      simp [UVRing.augmentation]
    · fin_cases i
      · change (atZero UVRing.U).coeff 0 = UVRing.augmentation UVRing.U
        rw [atZero_U]
        simp [UVRing.augmentation, UVRing.U]
      · change (atZero UVRing.V).coeff 0 = UVRing.augmentation UVRing.V
        rw [atZero_V]
        simp [UVRing.augmentation, UVRing.V]
  rw [BigradedUVComplex.hatDifferential, Finsupp.linearCombination_single, one_smul]
  exact RingHom.congr_fun key _

/-- The staircase with the arrows `b ↦ U a` and `b ↦ V c`: the first arrow disappears. -/
theorem coefficient_staircase (M : Fin 3 → ℤ) (A : Fin 3 → ℚ) :
    let C : BigradedUVComplex := ⟨Fin 3, inferInstance, M, A, Finsupp.linearCombination UVRing
      ![0, Finsupp.single 0 UVRing.U + Finsupp.single 2 UVRing.V, 0]⟩
    (quotientByU C).coefficient (1 : Fin 3) (0 : Fin 3) = 0 ∧
      (quotientByU C).coefficient (1 : Fin 3) (2 : Fin 3) = X := by
  refine ⟨(coefficient_eq _ _ _).trans ?_, (coefficient_eq _ _ _).trans ?_⟩
  · simp [Finsupp.linearCombination_single, atZero_U]
  · simp [Finsupp.linearCombination_single, atZero_V]

end Published2.BorderedKnot.QuotientByUSanity
