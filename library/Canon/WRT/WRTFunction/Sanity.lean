/-
Tests for the WRT function of an integral homology sphere.
-/
import Canon.WRT.WRTFunction
import Canon.WRT.HomologySphereValue.Sanity

/-!
# Tests for `WRT.IsWRTFunction`

* the constant map `1` is a WRT function of the 3-sphere, and `1` is a value of the invariant of
  every level `r ≥ 2` formed with every primitive `4r`-th root of unity;
* every result of surgery on the left-handed trefoil with framing `-1` (classically the Poincaré
  homology sphere) has a WRT function, with the values `1 + ζ (1 + ζ) (1 - ζ³)` at the roots of
  unity of order at most `5`, so `-1` at `ζ = i`;
* on that example the fourth root does not matter: the value of that WRT function at `ζ = A⁴` is
  a value of the invariant of level `r` of closed 3-manifolds formed with `A`, for every primitive
  `4r`-th root of unity `A`, `2 ≤ r ≤ 5`;
* a WRT function takes the value `1` at `ζ = 1` and at `ζ = -1`, its value at `exp(2πi/r)` is a
  value of the invariant of level `r` of closed 3-manifolds, and on a manifold with a unified
  invariant in the Habiro ring the evaluations of that element form a WRT function;
* WRT functions pass along orientation-preserving diffeomorphisms;
* no WRT function: the constant maps `0` and `-1` on the 3-sphere, and every map on Euclidean
  space, on real projective space and on `S¹ × S²`.
-/

namespace WRT.WRTFunctionSanity

open scoped Manifold ContDiff
open Metric

/-! ### Examples -/

/-- Example. The constant map `1` is a WRT function of the 3-sphere with its standard
orientation: `τ_ζ(S³) = 1` at every root of unity.  The fourth root does not matter there at any
level: `1` is a value of the invariant of level `r` of closed 3-manifolds formed with `A`, for
every `r ≥ 2` and every primitive `4r`-th root of unity `A`. -/
theorem isWRTFunction_sphere :
    WRT.IsWRTFunction (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
        (fun _ => 1) ∧
      ∀ (r : ℕ) (A : ℂˣ), 2 ≤ r → IsPrimitiveRoot (A : ℂ) (4 * r) →
        WRT.IsValue r A (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (Manifold.sphereOrientation 3) 1 :=
  ⟨fun ζ => WRT.isHomologySphereValue_sphere ζ.2,
    fun r A hr _ => WRT.isValue_sphere_one r A (by omega)⟩

/-- Example. Every result of surgery on the left-handed trefoil with framing `-1`, classically a
surgery presentation of the Poincaré homology sphere, has a WRT function `τ` with
`τ ζ = 1 + ζ (1 + ζ) (1 - ζ³)` at the roots of unity `ζ` of order at most `5`: the values at
these roots of the series that the source gives for the Poincaré homology sphere.  So `τ 1 = 1`
and `τ i = -1`. -/
theorem exists_isWRTFunction_of_isSurgery_leftTrefoil :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M),
      Kirby.IsSurgery
          (⟨Knot.leftTrefoil.toSphere, fun _ => -1⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o →
        ∃ τ : {ζ : ℂ // IsOfFinOrder ζ} → ℂ, WRT.IsWRTFunction M o τ ∧
          (∀ ζ : {ζ : ℂ // IsOfFinOrder ζ}, orderOf (ζ : ℂ) ≤ 5 →
            τ ζ = 1 + (ζ : ℂ) * (1 + (ζ : ℂ)) * (1 - (ζ : ℂ) ^ 3)) ∧
          τ ⟨1, IsOfFinOrder.one⟩ = 1 ∧
          τ ⟨Complex.I, Complex.isPrimitiveRoot_I.isOfFinOrder (by norm_num)⟩ = -1 := by
  intro M _ _ _ o hM
  obtain ⟨hZ, hval⟩ :=
    HomologySphereValueSanity.isHomologySphereValue_of_isSurgery_leftTrefoil M o hM
  have hD := TrefoilSurgeryWitness.isSurgeryDiagram_trefoilLeft hM
  -- a value at every root of unity
  have hex : ∀ ζ : {ζ : ℂ // IsOfFinOrder ζ}, ∃ t : ℂ, WRT.IsHomologySphereValue (ζ : ℂ) M o t := by
    intro ζ
    have hpos : 0 < orderOf (ζ : ℂ) := orderOf_pos_iff.mpr ζ.2
    rcases Nat.lt_or_ge (orderOf (ζ : ℂ)) 6 with h | h
    · exact ⟨_, hval ζ hpos (by omega)⟩
    · obtain ⟨A, hA4, hA⟩ := WRT.exists_isPrimitiveRoot_pow_four_eq ζ.2
      exact ⟨_, hZ, Or.inr ⟨orderOf (ζ : ℂ), A, by omega, hA, hA4,
        (WRT.isValue_iff_isSurgeryDiagram (by omega)).2 ⟨_, _, _, hD, rfl⟩⟩⟩
  classical
  refine ⟨fun ζ => if orderOf (ζ : ℂ) ≤ 5 then 1 + (ζ : ℂ) * (1 + (ζ : ℂ)) * (1 - (ζ : ℂ) ^ 3)
    else (hex ζ).choose, fun ζ => ?_, fun ζ h5 => if_pos h5, ?_, ?_⟩
  · by_cases h5 : orderOf (ζ : ℂ) ≤ 5
    · simp only [if_pos h5]
      exact hval ζ (orderOf_pos_iff.mpr ζ.2) h5
    · simp only [if_neg h5]
      exact (hex ζ).choose_spec
  · have h1 : orderOf ((⟨1, IsOfFinOrder.one⟩ : {ζ : ℂ // IsOfFinOrder ζ}) : ℂ) ≤ 5 := by
      rw [orderOf_one]; norm_num
    simp only [if_pos h1]
    norm_num
  · have h4 : orderOf Complex.I = 4 := Complex.isPrimitiveRoot_I.eq_orderOf.symm
    have h1 : orderOf ((⟨Complex.I, Complex.isPrimitiveRoot_I.isOfFinOrder (by norm_num)⟩ :
        {ζ : ℂ // IsOfFinOrder ζ}) : ℂ) ≤ 5 := by
      rw [h4]; norm_num
    simp only [if_pos h1]
    have hI := Complex.I_sq
    linear_combination (-(Complex.I ^ 3 + Complex.I ^ 2 - Complex.I - 2)) * hI

/-- Example. On the same example the fourth root does not matter.  Every result `(M, o)` of
surgery on the left-handed trefoil with framing `-1` has a WRT function `τ` whose value at
`ζ = A⁴` is a value of the invariant of level `r` of closed 3-manifolds formed with `A`, for every
primitive `4r`-th root of unity `A` with `2 ≤ r ≤ 5`: all the fourth roots of `ζ` that are
primitive `4r`-th roots of unity give the number `τ ζ` on this surgery presentation. -/
theorem exists_isWRTFunction_isValue_of_isSurgery_leftTrefoil :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M),
      Kirby.IsSurgery
          (⟨Knot.leftTrefoil.toSphere, fun _ => -1⟩ :
            Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o →
        ∃ τ : {ζ : ℂ // IsOfFinOrder ζ} → ℂ, WRT.IsWRTFunction M o τ ∧
          ∀ (r : ℕ) (A : ℂˣ), 2 ≤ r → r ≤ 5 → IsPrimitiveRoot (A : ℂ) (4 * r) →
            ∀ hζ : IsOfFinOrder ((A : ℂ) ^ 4), WRT.IsValue r A M o (τ ⟨(A : ℂ) ^ 4, hζ⟩) := by
  intro M _ _ _ o hM
  obtain ⟨τ, hτ, hval, -, -⟩ := exists_isWRTFunction_of_isSurgery_leftTrefoil M o hM
  refine ⟨τ, hτ, fun r A hr hr5 hA hζ => ?_⟩
  have hord : orderOf ((A : ℂ) ^ 4) = r :=
    (WRT.isPrimitiveRoot_pow_four (by omega) hA).eq_orderOf.symm
  rw [hval ⟨(A : ℂ) ^ 4, hζ⟩ (by simp only; omega)]
  exact (HomologySphereValueSanity.isValue_of_isSurgery_leftTrefoil M o hM r A hr hr5 hA).1

/-! ### Properties -/

/-- Property. A WRT function takes the value `1` at `ζ = 1`: `τ_1(M) = 1` by convention. -/
theorem apply_one_of_isWRTFunction :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
      (τ : {ζ : ℂ // IsOfFinOrder ζ} → ℂ),
      WRT.IsWRTFunction M o τ → τ ⟨1, IsOfFinOrder.one⟩ = 1 :=
  fun _ _ _ _ _ _ h => (WRT.isHomologySphereValue_one_iff.1 (h ⟨1, IsOfFinOrder.one⟩)).2

/-- Property. A WRT function takes the value `1` at `ζ = -1` as well. -/
theorem apply_neg_one_of_isWRTFunction :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
      (τ : {ζ : ℂ // IsOfFinOrder ζ} → ℂ),
      WRT.IsWRTFunction M o τ →
        τ ⟨-1, (IsPrimitiveRoot.neg_one 0 (by norm_num)).isOfFinOrder (by norm_num)⟩ = 1 :=
  fun _ _ _ _ _ _ h => (WRT.isHomologySphereValue_neg_one_iff.1 (h ⟨-1, _⟩)).2.1

/-- Property. Only integral homology spheres have WRT functions. -/
theorem isIntegralHomologySphere_of_isWRTFunction :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
      (τ : {ζ : ℂ // IsOfFinOrder ζ} → ℂ),
      WRT.IsWRTFunction M o τ → Manifold3.IsIntegralHomologySphere (𝓡 3) M :=
  fun _ _ _ _ _ _ h => (h ⟨1, IsOfFinOrder.one⟩).isIntegralHomologySphere

/-- Property. The invariant `τ_r(M)` of the sources is the value of the WRT function at
`ζ_r = exp(2πi/r)`: for `r ≥ 2` it is a value of the invariant of level `r` of closed oriented
3-manifolds, formed with a fourth root of `ζ_r` that is a primitive `4r`-th root of unity. -/
theorem isValue_apply_exp_of_isWRTFunction :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
      (τ : {ζ : ℂ // IsOfFinOrder ζ} → ℂ) (r : ℕ) (hr : 2 ≤ r),
      WRT.IsWRTFunction M o τ →
        ∃ A : ℂˣ, IsPrimitiveRoot (A : ℂ) (4 * r) ∧
          (A : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / r) ∧
          WRT.IsValue r A M o (τ ⟨Complex.exp (2 * Real.pi * Complex.I / r),
            (Complex.isPrimitiveRoot_exp r (by omega)).isOfFinOrder (by omega)⟩) := by
  intro M _ _ _ o τ r hr h
  have hζ := Complex.isPrimitiveRoot_exp r (by omega)
  exact ((WRT.isHomologySphereValue_iff_of_isPrimitiveRoot hζ hr).1 (h ⟨_, _⟩)).2

/-- Property. If an element `J` of the Habiro ring is a unified invariant of `(M, o)`, the map
that sends a root of unity `ζ` to the evaluation of `J` at `ζ` is a WRT function of `(M, o)`. -/
theorem isWRTFunction_eval_of_isUnifiedInvariant :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (J : HabiroRingB),
      WRT.IsUnifiedInvariant M o J →
        WRT.IsWRTFunction M o (fun ζ => HabiroRingB.eval (ζ : ℂ) ζ.2 J) :=
  fun M _ _ _ o J hJ ζ =>
    (HomologySphereValueSanity.isHomologySphereValue_eval_of_isUnifiedInvariant M o J hJ
      ζ ζ.2).1

/-- Property. WRT functions pass along orientation-preserving diffeomorphisms. -/
theorem isWRTFunction_of_diffeomorphic :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
      (M' : Type) [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
      [IsManifold (𝓡 3) ∞ M'] (o' : Manifold.Orientation (𝓡 3) M')
      (τ : {ζ : ℂ // IsOfFinOrder ζ} → ℂ),
      o.Diffeomorphic o' → WRT.IsWRTFunction M o τ → WRT.IsWRTFunction M' o' τ :=
  fun M _ _ _ o M' _ _ _ o' τ hd h ζ =>
    HomologySphereValueSanity.isHomologySphereValue_of_diffeomorphic M o M' o' ζ (τ ζ) hd (h ζ)

/-! ### Non-examples -/

/-- Non-example. The constant maps `0` and `-1` are no WRT functions of the 3-sphere: the value
at `ζ = 1` has to be `1`. -/
theorem not_isWRTFunction_sphere_const :
    ¬ WRT.IsWRTFunction (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
        (fun _ => 0) ∧
      ¬ WRT.IsWRTFunction (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) (fun _ => -1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := (WRT.isHomologySphereValue_one_iff.1 (h ⟨1, IsOfFinOrder.one⟩)).2
    norm_num at h1
  · have h1 := (WRT.isHomologySphereValue_one_iff.1 (h ⟨1, IsOfFinOrder.one⟩)).2
    norm_num at h1

/-- Non-example. Euclidean space, real projective 3-space and `S¹ × S²` are no integral homology
spheres and have no WRT function. -/
theorem not_isWRTFunction_of_not_homologySphere :
    (∀ τ : {ζ : ℂ // IsOfFinOrder ζ} → ℂ,
      ¬ WRT.IsWRTFunction (EuclideanSpace ℝ (Fin 3)) (Manifold.Orientation.euclidean 3) τ) ∧
    (∀ (o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup))
      (τ : {ζ : ℂ // IsOfFinOrder ζ} → ℂ),
      ¬ WRT.IsWRTFunction (Manifold3.SphereQuotient Quaternion.signSubgroup) o τ) ∧
    ∀ (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
        (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (τ : {ζ : ℂ // IsOfFinOrder ζ} → ℂ),
      ¬ WRT.IsWRTFunction (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o τ := by
  refine ⟨fun τ h => ?_, fun o τ h => ?_, fun o τ h => ?_⟩
  · exact HomologySphereValueSanity.not_isHomologySphereValue_euclidean _ _
      (h ⟨1, IsOfFinOrder.one⟩)
  · exact HomologySphereValueSanity.not_isHomologySphereValue_projectiveSpace o _ _
      (h ⟨1, IsOfFinOrder.one⟩)
  · exact (HomologySphereValueSanity.not_isHomologySphereValue_circle_prod_sphere o).1 _ _
      (h ⟨1, IsOfFinOrder.one⟩)

end WRT.WRTFunctionSanity
