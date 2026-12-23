/-
Tests for the Hodge star of a Hermitian metric.
-/
import Canon.Published3.Complex.HermitianHodgeStar
import Canon.Manifold.ComplexOrientation.Sanity
import Canon.Manifold.HodgeStar.Sanity
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Tests for `Published3.IsHermitianHodgeStar`

The star of a fundamental form is unique.  It exists for the form `Im ⟪u, v⟫` of a Hermitian vector
space, and only for forms with `ω (u, i u) > 0`.  On a point `⋆1 = 1`, and on a complex line
`⋆α = -α ∘ i` for one-forms, so that `⋆dz = -i dz` and `⋆dz̄ = i dz̄`.
-/

namespace Published3.HermitianHodgeStarSanity

open Module Manifold.ComplexOrientationSanity

/-- A complex linear isometry of `ℂ^m` commutes with the Hodge star. -/
theorem hodgeStar_comp {m k l : ℕ}
    (U : EuclideanSpace ℂ (Fin m) ≃L[ℂ] EuclideanSpace ℂ (Fin m))
    (hU : ∀ u v, inner ℂ (U u) (U v) = inner ℂ u v) (α : EuclideanSpace ℂ (Fin m) [⋀^Fin k]→L[ℝ] ℂ)
    (w : Fin l → EuclideanSpace ℂ (Fin m)) :
    haveI : Fact (finrank ℝ (EuclideanSpace ℂ (Fin m)) = _) := ⟨rfl⟩
    (Manifold.complexRealBasis m).orientation.hodgeStar l
        (α.compContinuousLinearMap (U.toContinuousLinearMap.restrictScalars ℝ)) w =
      (Manifold.complexRealBasis m).orientation.hodgeStar l α (U ∘ w) := by
  have : Fact (finrank ℝ (EuclideanSpace ℂ (Fin m)) = _) := ⟨rfl⟩
  let U' : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin m) :=
    ⟨(U.restrictScalars ℝ).toLinearEquiv, (U.toLinearEquiv.isometryOfInner hU).norm_map⟩
  refine (congrArg (fun β => β w) (_root_.Orientation.hodgeStar_compContinuousLinearMap
    (l := l) (Manifold.complexRealBasis m).orientation U' ?_ α)).symm
  change 0 < LinearMap.det (U.toLinearEquiv.toLinearMap.restrictScalars ℝ)
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, Complex.normSq_pos]
  exact U.toLinearEquiv.isUnit_det'.ne_zero

/-- The real basis `1, i` of `ℂ^1` is orthonormal. -/
theorem orthonormal_complexRealBasis_one : Orthonormal ℝ (Manifold.complexRealBasis 1) := by
  have e : finrank ℝ (EuclideanSpace ℂ (Fin 1)) = 2 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  rw [orthonormal_iff_ite]
  rintro ⟨i, hi⟩ ⟨j, hj⟩
  have : i < 2 := e ▸ hi
  have : j < 2 := e ▸ hj
  rw [complexRealBasis_one, complexRealBasis_one]
  interval_cases i <;> interval_cases j <;> simp [PiLp.inner_apply, Complex.inner]

/-- The Hodge star of the constants on `ℂ^0`. -/
theorem hodgeStar_point {m : ℕ} (hm : m = 0) (α : EuclideanSpace ℂ (Fin m) [⋀^Fin 0]→L[ℝ] ℂ)
    (w : Fin 0 → EuclideanSpace ℂ (Fin m)) :
    haveI : Fact (finrank ℝ (EuclideanSpace ℂ (Fin m)) = _) := ⟨rfl⟩
    (Manifold.complexRealBasis m).orientation.hodgeStar 0 α w = α w := by
  subst hm
  have : Fact (finrank ℝ (EuclideanSpace ℂ (Fin 0)) = _) := ⟨rfl⟩
  have e : 0 + 0 = finrank ℝ (EuclideanSpace ℂ (Fin 0)) := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  let b := (Manifold.complexRealBasis 0).toOrthonormalBasis
    ⟨fun i => (Fin.cast e.symm i).elim0, fun i => (Fin.cast e.symm i).elim0⟩
  have hb := Orientation.volumeForm_robust (Manifold.complexRealBasis 0).orientation b
    (congrArg Basis.orientation (Basis.toBasis_toOrthonormalBasis _ _))
  have h1 := Orientation.hodgeStar_apply_basis (Manifold.complexRealBasis 0).orientation b
    (by rw [hb, ← b.coe_toBasis, Basis.det_self]) e α
  convert h1 using 2

/-- The Hodge star of the one-forms of `ℂ^1`. -/
theorem hodgeStar_line {m : ℕ} (hm : m = 1) (α : EuclideanSpace ℂ (Fin m) [⋀^Fin 1]→L[ℝ] ℂ)
    (v : EuclideanSpace ℂ (Fin m)) :
    haveI : Fact (finrank ℝ (EuclideanSpace ℂ (Fin m)) = _) := ⟨rfl⟩
    (Manifold.complexRealBasis m).orientation.hodgeStar 1 α ![v] = -α ![Complex.I • v] := by
  subst hm
  have : Fact (finrank ℝ (EuclideanSpace ℂ (Fin 1)) = _) := ⟨rfl⟩
  have e : 1 + 1 = finrank ℝ (EuclideanSpace ℂ (Fin 1)) := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  let b := (Manifold.complexRealBasis 1).toOrthonormalBasis orthonormal_complexRealBasis_one
  have hb := Orientation.volumeForm_robust (Manifold.complexRealBasis 1).orientation b (by simp [b])
  have h0 : b (Fin.cast e 0) = EuclideanSpace.single 0 1 := by
    simp [b, complexRealBasis_one]
  have h1 : b (Fin.cast e 1) = Complex.I • b (Fin.cast e 0) := by
    rw [h0]
    ext i
    simp [b, complexRealBasis_one]
  have h2 (β : EuclideanSpace ℂ (Fin 1) [⋀^Fin 1]→L[ℝ] ℂ) :
      (Manifold.complexRealBasis 1).orientation.hodgeStar 1 β ![b (Fin.cast e 1)] =
        β ![b (Fin.cast e 0)] := by
    have h3 := Orientation.hodgeStar_apply_basis (Manifold.complexRealBasis 1).orientation b
      (by rw [hb, ← b.coe_toBasis, Basis.det_self]) e β
    convert h3 using 2 <;> ext i <;> fin_cases i <;> rfl
  let J := ContinuousLinearEquiv.smulLeft (R₁ := ℂ) (M₁ := EuclideanSpace ℂ (Fin 1))
    (Units.mk0 Complex.I Complex.I_ne_zero)
  suffices (Manifold.complexRealBasis 1).orientation.hodgeStar 1 α =
      -α.compContinuousLinearMap (J.toContinuousLinearMap.restrictScalars ℝ) by
    rw [this]
    refine congrArg (fun w => -α w) (funext fun i => ?_)
    fin_cases i
    rfl
  refine ContinuousAlternatingMap.ext_one_form (b.toBasis.reindex (finCongr e.symm)) fun i => ?_
  have hJ (w : EuclideanSpace ℂ (Fin 1)) :
      (α.compContinuousLinearMap (J.toContinuousLinearMap.restrictScalars ℝ)) ![w] =
        α ![Complex.I • w] :=
    congrArg α (funext fun i => by fin_cases i; rfl)
  have hneg (β : EuclideanSpace ℂ (Fin 1) [⋀^Fin 1]→L[ℝ] ℂ) (w : EuclideanSpace ℂ (Fin 1)) :
      β ![-w] = -β ![w] :=
    congrArg (fun γ => γ ![]) (map_neg β.curryLeft w)
  have h3 := hodgeStar_comp J (fun u v => by
    simp [J, inner_smul_left, inner_smul_right, ← mul_assoc]) α ![b (Fin.cast e 1)]
  have h4 : J ∘ ![b (Fin.cast e 1)] = ![-b (Fin.cast e 0)] := by
    ext1 i
    fin_cases i
    change Complex.I • b (Fin.cast e 1) = -b (Fin.cast e 0)
    rw [h1, smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [h2, hJ, ← h1, h4, hneg] at h3
  rw [ContinuousAlternatingMap.neg_apply, hJ, Basis.reindex_apply, b.coe_toBasis]
  fin_cases i
  · change (Manifold.complexRealBasis 1).orientation.hodgeStar 1 α ![b (Fin.cast e 0)] =
      -α ![Complex.I • b (Fin.cast e 0)]
    rw [← h1, h3, neg_neg]
  · change (Manifold.complexRealBasis 1).orientation.hodgeStar 1 α ![b (Fin.cast e 1)] =
      -α ![Complex.I • b (Fin.cast e 1)]
    rw [h2, h1, smul_smul, Complex.I_mul_I, neg_one_smul, hneg, neg_neg]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {k l : ℕ}
  {ω : V [⋀^Fin 2]→L[ℝ] ℝ}

/-- The Hodge star of a fundamental form is unique: the isomorphism with `ℂ^m` does not matter. -/
theorem isHermitianHodgeStar_unique {S S' : (V [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] (V [⋀^Fin l]→L[ℝ] ℂ)}
    (h : IsHermitianHodgeStar ω S) (h' : IsHermitianHodgeStar ω S') : S = S' := by
  obtain ⟨φ, hφ, hS⟩ := h
  obtain ⟨φ', hφ', hS'⟩ := h'
  have hU (u v : EuclideanSpace ℂ (Fin (finrank ℂ V))) :
      inner ℂ (φ.symm.trans φ' u) (φ.symm.trans φ' v) = inner ℂ u v := by
    have him (u v : EuclideanSpace ℂ (Fin (finrank ℂ V))) :
        (inner ℂ (φ' (φ.symm u)) (φ' (φ.symm v))).im = (inner ℂ u v).im := by
      rw [← hφ', hφ, φ.apply_symm_apply, φ.apply_symm_apply]
    refine Complex.ext ?_ (him u v)
    simpa [inner_smul_right] using him u (Complex.I • v)
  refine LinearMap.ext fun α => ContinuousAlternatingMap.ext fun v => ?_
  rw [hS, hS']
  have h1 := hodgeStar_comp (φ.symm.trans φ') hU
    (α.compContinuousLinearMap (φ'.symm.toContinuousLinearMap.restrictScalars ℝ)) (φ ∘ v)
  have h2 : (α.compContinuousLinearMap
      (φ'.symm.toContinuousLinearMap.restrictScalars ℝ)).compContinuousLinearMap
        ((φ.symm.trans φ').toContinuousLinearMap.restrictScalars ℝ) =
      α.compContinuousLinearMap (φ.symm.toContinuousLinearMap.restrictScalars ℝ) := by
    ext w
    exact congrArg α (funext fun i => φ'.symm_apply_apply (φ.symm (w i)))
  have h3 : φ.symm.trans φ' ∘ φ ∘ v = φ' ∘ v :=
    funext fun i => congrArg φ' (φ.symm_apply_apply (v i))
  rwa [h2, h3] at h1

/-- Only a positive form has a Hodge star. -/
theorem pos_of_isHermitianHodgeStar {S : (V [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] (V [⋀^Fin l]→L[ℝ] ℂ)}
    (h : IsHermitianHodgeStar ω S) {u : V} (hu : u ≠ 0) : 0 < ω ![u, Complex.I • u] := by
  obtain ⟨φ, hφ, -⟩ := h
  have h1 : 0 < ‖φ u‖ ^ 2 := pow_pos (norm_pos_iff.2 fun h0 => hu (φ.map_eq_zero_iff.1 h0)) 2
  rw [hφ, map_smul, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simpa [← Complex.ofReal_pow] using h1

/-- Example. On a Hermitian vector space the form `Im ⟪u, v⟫` has a Hodge star in all degrees. -/
theorem exists_isHermitianHodgeStar {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (k l : ℕ) {ω : W [⋀^Fin 2]→L[ℝ] ℝ}
    (hω : ∀ u v : W, ω ![u, v] = (inner ℂ u v).im) :
    ∃ S : (W [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℂ] (W [⋀^Fin l]→L[ℝ] ℂ), IsHermitianHodgeStar ω S := by
  have : Fact (finrank ℝ (EuclideanSpace ℂ (Fin (finrank ℂ W))) = _) := ⟨rfl⟩
  let φ := (stdOrthonormalBasis ℂ W).repr
  let o := (Manifold.complexRealBasis (finrank ℂ W)).orientation
  let φ' := φ.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let ψ := φ.toContinuousLinearEquiv.symm.toContinuousLinearMap.restrictScalars ℝ
  refine ⟨{ toFun α := (o.hodgeStar l (α.compContinuousLinearMap ψ)).compContinuousLinearMap φ'
            map_add' α β := ?_
            map_smul' c α := ?_ }, φ.toContinuousLinearEquiv, fun u v => ?_, fun α v => rfl⟩
  · ext v
    exact congrArg (fun β => β (φ' ∘ v)) ((o.hodgeStar l).map_add (α.compContinuousLinearMap ψ)
      (β.compContinuousLinearMap ψ))
  · ext v
    exact congrArg (fun β => β (φ' ∘ v))
      (o.hodgeStar_complex_smul (l := l) c (α.compContinuousLinearMap ψ))
  · rw [hω]
    exact congrArg Complex.im (φ.inner_map_map u v).symm

/-- On a point the star of a constant is that constant. -/
theorem apply_of_finrank_eq_zero (h0 : finrank ℂ V = 0)
    {S : (V [⋀^Fin 0]→L[ℝ] ℂ) →ₗ[ℂ] (V [⋀^Fin 0]→L[ℝ] ℂ)} (h : IsHermitianHodgeStar ω S)
    (α : V [⋀^Fin 0]→L[ℝ] ℂ) : S α = α := by
  obtain ⟨φ, -, hS⟩ := h
  ext v
  rw [hS, hodgeStar_point h0]
  exact congrArg α (Subsingleton.elim _ _)

/-- On a complex line the star of a one-form `α` is `-α ∘ i`: for a complex coordinate `z` this says
`⋆dz = -i dz` and `⋆dz̄ = i dz̄`. -/
theorem apply_of_finrank_eq_one (h1 : finrank ℂ V = 1)
    {S : (V [⋀^Fin 1]→L[ℝ] ℂ) →ₗ[ℂ] (V [⋀^Fin 1]→L[ℝ] ℂ)} (h : IsHermitianHodgeStar ω S)
    (α : V [⋀^Fin 1]→L[ℝ] ℂ) (v : V) : S α ![v] = -α ![Complex.I • v] := by
  obtain ⟨φ, -, hS⟩ := h
  have h2 : φ ∘ ![v] = ![φ v] := funext fun i => by fin_cases i; rfl
  rw [hS, h2, hodgeStar_line h1]
  refine congrArg (fun w => -α w) (funext fun i => ?_)
  fin_cases i
  exact (map_smul φ.symm _ _).trans (congrArg _ (φ.symm_apply_apply v))

end Published3.HermitianHodgeStarSanity
