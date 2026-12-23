import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Product
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.TrivialCircle
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.FlatLiftMultiple

/-!
# The flat lift of a curve that bounds a disc

Up to its framing the flat lift of such a curve is `-A² - A⁻²` times the empty link. The flip of
the heights turns the parameter into its inverse and keeps the flat lift, so when the empty link
is free over the Laurent polynomials, the framing is trivial.
-/

noncomputable section

open Module
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- A framing multiple of the flat lift over the Laurent polynomials gives one with the same power
at every parameter and at its inverse. -/
lemma mk_flatLift_zpow (hE : finrank ℝ E = 2) (o : ManifoldOrientation I F)
    (γ : SimpleClosedCurve I F) {k : ℤ}
    (hk : SkeinModule.mk (thickeningOrientation o) ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit
        γ.flatLift =
      (↑((-((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ 3)) ^ k) : ℤ[T;T⁻¹]) •
        (-(((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) ^ 2 +
          (↑(LaurentPolynomial.isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]) ^ 2)) •
          SkeinModule.mk (thickeningOrientation o) ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit
            (FramedLink.emptyLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)))
    (S : Type*) [CommRing S] (B : Sˣ) :
    SkeinModule.mk (thickeningOrientation o) S B γ.flatLift = (↑((-(B ^ 3)) ^ k) : S) •
        (-((B : S) ^ 2 + (↑B⁻¹ : S) ^ 2)) • SkeinModule.mk (thickeningOrientation o) S B
          (FramedLink.emptyLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) ∧
      SkeinModule.mk (thickeningOrientation o) S B γ.flatLift = (↑((-(B⁻¹ ^ 3)) ^ k) : S) •
        (-((B : S) ^ 2 + (↑B⁻¹ : S) ^ 2)) • SkeinModule.mk (thickeningOrientation o) S B
          (FramedLink.emptyLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) := by
  set oT := thickeningOrientation o
  set T₀ : ℤ[T;T⁻¹]ˣ := (LaurentPolynomial.isUnit_T 1).unit
  set O := FramedLink.emptyLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)
  have hflip : (O.map contMDiff_flipMap flipMap_injective
      (isOrientationReversing_flipMap o).injective_mfderiv).IsIsotopic O :=
    FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun j : Fin 0 => j.elim0
  have hT : ∀ C : Sˣ, LaurentPolynomial.eval₂ (Int.castRingHom S) C T₀ = C := fun C => by
    simp [T₀]
  have hval : ∀ (C : Sˣ) (φ : ℤ[T;T⁻¹] →+* S), φ T₀ = C →
      φ ↑((-(T₀ ^ 3)) ^ k) = ↑((-(C ^ 3)) ^ k) ∧
        φ (-((T₀ : ℤ[T;T⁻¹]) ^ 2 + (↑T₀⁻¹ : ℤ[T;T⁻¹]) ^ 2)) =
          -((C : S) ^ 2 + (↑C⁻¹ : S) ^ 2) := fun C φ hC => by
    rw [← show Units.map (φ : ℤ[T;T⁻¹] →* S) T₀ = C from Units.ext hC]
    refine ⟨?_, by simp [← map_inv]⟩
    show ((Units.map (φ : ℤ[T;T⁻¹] →* S) ((-(T₀ ^ 3)) ^ k) : Sˣ) : S) = _
    rw [map_zpow]
    congr 2
    refine Units.ext ?_
    simp
  refine ⟨?_, ?_⟩
  · let φ := LaurentPolynomial.eval₂ (Int.castRingHom S) B
    let _ : Algebra ℤ[T;T⁻¹] S := φ.toAlgebra
    obtain ⟨e, he⟩ := SkeinModule.exists_baseChange_equiv oT (R := ℤ[T;T⁻¹]) (R' := S) (A := T₀)
      (A' := B) (hT B)
    rw [← he, ← he, hk, TensorProduct.tmul_smul, TensorProduct.tmul_smul, ← algebraMap_smul S,
      ← algebraMap_smul S (-((T₀ : ℤ[T;T⁻¹]) ^ 2 + (↑T₀⁻¹ : ℤ[T;T⁻¹]) ^ 2)), map_smul, map_smul,
      ← (hval B φ (hT B)).1, ← (hval B φ (hT B)).2]
    rfl
  · let φ := LaurentPolynomial.eval₂ (Int.castRingHom S) B⁻¹
    let _ : Algebra ℤ[T;T⁻¹] S := φ.toAlgebra
    obtain ⟨g, hg⟩ := SkeinModule.exists_reversingMap (R := ℤ[T;T⁻¹]) (R' := S) (A := T₀)
      (A' := B) (hT B⁻¹) contMDiff_flipMap flipMap_injective (isOrientationReversing_flipMap o)
    have := congrArg g hk
    rw [map_smul, map_smul, hg, hg, mk_map_flipMap_flatLift hE o S B γ,
      SkeinModule.mk_eq_mk_of_isIsotopic hflip] at this
    rw [this, ← algebraMap_smul S, ← algebraMap_smul S (-((T₀ : ℤ[T;T⁻¹]) ^ 2 + _)),
      ← (hval B⁻¹ φ (hT B⁻¹)).1, show -((B : S) ^ 2 + (↑B⁻¹ : S) ^ 2) =
        -(((B⁻¹ : Sˣ) : S) ^ 2 + (↑B⁻¹⁻¹ : S) ^ 2) by rw [inv_inv]; ring,
      ← (hval B⁻¹ φ (hT B⁻¹)).2]
    rfl

/-- The flat lift of a curve bounding a disc is `-A² - A⁻²` at every parameter, when the empty
link is free over the Laurent polynomials. -/
theorem mk_flatLift_of_boundsDisc (hE : finrank ℝ E = 2) (o : ManifoldOrientation I F)
    (hone : ∀ r : ℤ[T;T⁻¹],
      r • (1 : SkeinAlgebra o ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit) = 0 → r = 0)
    (R : Type*) [CommRing R] (A : Rˣ) (γ : SimpleClosedCurve I F) (hγ : γ.BoundsDisc) :
    SkeinAlgebra.mk o R A γ.flatLift = -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • 1 := by
  set oT := thickeningOrientation o
  set T₀ : ℤ[T;T⁻¹]ˣ := (LaurentPolynomial.isUnit_T 1).unit
  set O := FramedLink.emptyLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)
  obtain ⟨k, hk⟩ := mk_boundsDisc_isFramingMultiple (o := oT) (A := T₀) (L := γ.flatLift)
    (i := (0 : Fin 1)) (isIntervalBundleWithZeroSection_prod I F) hE (by simp [finrank_prod, hE])
    (fun j hj => absurd (Subsingleton.elim (α := Fin 1) j 0) hj) γ hγ fun _ => rfl
  have hempty : (γ.flatLift.omitComponent (0 : Fin 1)).IsIsotopic O := by
    have hcard : (γ.flatLift.omitComponent (0 : Fin 1)).numComponents = 0 :=
      show Fintype.card {j : Fin 1 // j ≠ 0} = 0 from
        Fintype.card_eq_zero_iff.2 ⟨fun j => j.2 (Subsingleton.elim _ _)⟩
    exact FramedLink.isIsotopic_of_band_eq (finCongr hcard) fun j => (Fin.cast hcard j).elim0
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hempty] at hk
  -- the framing is trivial
  obtain ⟨h₁, h₂⟩ := mk_flatLift_zpow hE o γ hk ℤ[T;T⁻¹] T₀
  have hzero : ((↑((-(T₀ ^ 3)) ^ k) : ℤ[T;T⁻¹]) - ↑((-(T₀⁻¹ ^ 3)) ^ k)) *
      -((T₀ : ℤ[T;T⁻¹]) ^ 2 + (↑T₀⁻¹ : ℤ[T;T⁻¹]) ^ 2) = 0 := by
    refine hone _ (show ((↑((-(T₀ ^ 3)) ^ k) - ↑((-(T₀⁻¹ ^ 3)) ^ k)) *
        -((T₀ : ℤ[T;T⁻¹]) ^ 2 + (↑T₀⁻¹ : ℤ[T;T⁻¹]) ^ 2) : ℤ[T;T⁻¹]) •
          SkeinModule.mk oT ℤ[T;T⁻¹] T₀ O = (0 : SkeinModule oT ℤ[T;T⁻¹] T₀) from ?_)
    rw [mul_smul, sub_smul, ← h₁, ← h₂, sub_self]
  have hev := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero))
    hzero
  have hval : ∀ u : ℤ[T;T⁻¹]ˣ, ∀ n : ℤ,
      LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero) ↑(u ^ n) =
        LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero) u ^ n :=
    fun u n => by
      show ((Units.map (LaurentPolynomial.eval₂ (Int.castRingHom ℚ)
        (Units.mk0 (2 : ℚ) two_ne_zero)).toMonoidHom (u ^ n) : ℚˣ) : ℚ) = _
      rw [map_zpow, Units.val_zpow_eq_zpow_val]
      rfl
  simp only [map_mul, map_sub, map_zero, hval, Units.val_neg, map_neg, map_add, map_pow,
    Units.val_pow_eq_pow_val] at hev
  have h2 : LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero) T₀ = 2 := by
    simp [T₀]
  have hinv : LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)
      (↑T₀⁻¹ : ℤ[T;T⁻¹]) = 2⁻¹ := by
    have h := (map_mul (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero))
      (↑T₀⁻¹ : ℤ[T;T⁻¹]) ↑T₀).symm
    rw [Units.inv_mul, map_one, h2] at h
    exact eq_inv_of_mul_eq_one_left h
  rw [h2, hinv] at hev
  have hk0 : k = 0 := by
    have he : (-(2 : ℚ) ^ 3) ^ k = (-(2⁻¹ : ℚ) ^ 3) ^ k := by
      rcases mul_eq_zero.1 hev with h | h
      · exact sub_eq_zero.1 h
      · norm_num at h
    rw [show (-(2⁻¹ : ℚ) ^ 3) = (-(2 : ℚ) ^ 3)⁻¹ by norm_num, inv_zpow,
      ← mul_eq_one_iff_eq_inv₀ (zpow_ne_zero _ (by norm_num)), ← mul_zpow] at he
    exact (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).1 he
  have := (mk_flatLift_zpow hE o γ hk R A).1
  rw [hk0, zpow_zero, Units.val_one, one_smul] at this
  exact this

end Canon.Skein

end
