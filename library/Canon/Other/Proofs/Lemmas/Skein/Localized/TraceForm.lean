import Canon.Other.Proofs.Lemmas.Skein.MeridianExtension
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.Degree
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Traces on the localised skein module

At `t = -1` the ring `D̄` maps to `ℂ(M)`. For a representation of the group of a knot over a
`ℂ(M)`-algebra in which every meridian has trace `M + M⁻¹`, the product of negated traces is
defined on the localised skein module.
-/

noncomputable section

open Set
open scoped Manifold ContDiff MatrixGroups TensorProduct
open LaurentPolynomial

set_option maxSynthPendingDepth 3

namespace Canon

/-- Laurent polynomials in `M` inside the rational functions. -/
def laurentToRatFuncComplex : ℂ[T;T⁻¹] →+* RatFunc ℂ :=
  LaurentPolynomial.eval₂ RatFunc.C
    (Units.mk0 RatFunc.X (RatFunc.X_ne_zero (K := ℂ)))

/-- Laurent polynomials embed in rational functions. -/
theorem laurentToRatFuncComplex_injective : Function.Injective laurentToRatFuncComplex := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  obtain ⟨n, q, hq⟩ := LaurentPolynomial.exists_T_pow p
  have h : laurentToRatFuncComplex (Polynomial.toLaurent q) = algebraMap (Polynomial ℂ) (RatFunc ℂ) q := by
    suffices h : laurentToRatFuncComplex.comp Polynomial.toLaurent =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) from RingHom.congr_fun h q
    apply Polynomial.ringHom_ext
    · intro r
      simp [laurentToRatFuncComplex]
    · simp [laurentToRatFuncComplex]
  rw [hq, map_mul, hp, zero_mul, eq_comm, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℂ)] at h
  rw [h, map_zero] at hq
  exact (mul_eq_zero.1 hq.symm).resolve_right (isUnit_T (n : ℤ)).ne_zero

namespace LocalizedMeridianRing

/-- The map of `D̄` to `ℂ(M)` that puts `t = -1`. -/
def residue : LocalizedMeridianRing →+* RatFunc ℂ :=
  IsLocalization.lift (M := onePlusTIdeal.primeCompl)
    (g := laurentToRatFuncComplex.comp specializeAtNegOne) fun d =>
    isUnit_iff_ne_zero.2 fun h => d.2 ((injective_iff_map_eq_zero _).1
      laurentToRatFuncComplex_injective _ h)

/-- The residue of a Laurent polynomial in `t` and `M`. -/
theorem residue_algebraMap (d : (ℂ[T;T⁻¹])[T;T⁻¹]) :
    residue (algebraMap _ LocalizedMeridianRing d) =
      laurentToRatFuncComplex (specializeAtNegOne d) :=
  IsLocalization.lift_eq _ d

/-- The residue of the value of a meridian is `-(M + M⁻¹)`. -/
theorem residue_meridianValue :
    residue meridianValue = -(RatFunc.X + RatFunc.X⁻¹) := by
  rw [meridianValue, residue_algebraMap]
  have h : ∀ k : ℤ, specializeAtNegOne (T k) = T k := fun k =>
    (AddMonoidAlgebra.mapRingHom_single _ _ _).trans (by rw [map_one]; rfl)
  simp [h, laurentToRatFuncComplex]

/-- The residue of `t` is `-1`. -/
theorem residue_C_T :
    residue (algebraMap (ℂ[T;T⁻¹])[T;T⁻¹] LocalizedMeridianRing
      (LaurentPolynomial.C (T 1))) = -1 := by
  rw [residue_algebraMap, show specializeAtNegOne (LaurentPolynomial.C (T 1)) =
    LaurentPolynomial.C (-1 : ℂ) from (AddMonoidAlgebra.mapRingHom_single _ _ _).trans (by simp)]
  simp [laurentToRatFuncComplex]

end LocalizedMeridianRing

open LocalizedMeridianRing

namespace Knot

/-- Where `t` acts as `-1` the product of negated traces is linear on the skein module over
`ℂ[t^±1]`. -/
theorem exists_traceFormAtNegOne {K : Knot} [PathConnectedSpace K.sphereComplement]
    {x₀ : K.sphereComplement} {R : Type} [CommRing R] [Algebra ℂ[T;T⁻¹] R]
    (ht : algebraMap ℂ[T;T⁻¹] R (T 1) = -1)
    (ρ : FundamentalGroup K.sphereComplement x₀ →* SL(2, R)) :
    ∃ φ : SkeinModule K.complementOrientation ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit
        →ₗ[ℂ[T;T⁻¹]] R,
      ∀ L, φ (SkeinModule.mk K.complementOrientation ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit L) =
        Skein.linkTrace ρ L := by
  have hA : ((isUnit_T (R := ℂ) 1).unit : ℂ[T;T⁻¹]) = T 1 := rfl
  have hA' : algebraMap ℂ[T;T⁻¹] R (↑(isUnit_T (R := ℂ) 1).unit⁻¹ : ℂ[T;T⁻¹]) = -1 := by
    have h := congrArg (algebraMap ℂ[T;T⁻¹] R) (isUnit_T (R := ℂ) 1).unit.mul_inv
    rw [map_mul, map_one, hA, ht, neg_one_mul, neg_eq_iff_eq_neg] at h
    exact h
  refine ⟨SkeinModule.lift (Skein.linkTrace ρ) (fun _ _ h => Skein.linkTrace_of_isotopyStep ρ h)
    (fun L LA LB h => ?_) (fun L L' h => ?_), fun L => SkeinModule.lift_mk _ _ _ _ L⟩
  · rw [Algebra.smul_def, Algebra.smul_def, hA, ht, hA', neg_one_mul, neg_one_mul]
    linear_combination Skein.linkTrace_kauffmanTriple ρ h
  · rw [Skein.linkTrace_trivialCircle ρ h, Algebra.smul_def, map_neg, map_add, map_pow,
      map_pow, hA, ht, hA']
    ring

/-- The trace of the framed meridian is minus that of the meridian curve. -/
theorem linkTrace_meridian {K : Knot} [PathConnectedSpace K.sphereComplement]
    {x₀ : K.sphereComplement} {R : Type} [CommRing R]
    (ρ : FundamentalGroup K.sphereComplement x₀ →* SL(2, R)) {f : Circle × ℂ → SphereThree}
    (hf : K.IsSmoothTube f) {μ : FramedLink (𝓡 3) K.sphereComplement}
    (hμ : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' μ.support =
      (fun w : ℂ => tangentMap 𝓘(ℝ, ℂ) (𝓡 3) (fun v => f (1, v)) ⟨w, w⟩) ''
        Metric.sphere 0 (1 / 2)) :
    Skein.linkTrace ρ μ = -Skein.loopTrace ρ hf.meridianCurve := by
  rw [Skein.linkTrace_of_isotopyStep ρ
    (FramedLink.isIsotopic_iff_isotopyStep.1 (hf.isIsotopic_meridianLink hμ))]
  have : Subsingleton (Fin hf.meridianLink.numComponents) :=
    inferInstanceAs (Subsingleton (Fin 1))
  exact (Fintype.prod_subsingleton _ (⟨0, Nat.one_pos⟩ :
    Fin hf.meridianLink.numComponents)).trans (congrArg (fun c => -Skein.loopTrace ρ c)
      (ContinuousMap.ext fun t => hf.curve_meridianLink (0 : Fin 1) t))

/-- A representation that gives every meridian the trace `M + M⁻¹` defines a trace on the
localised skein module, semilinear over the residue map. -/
theorem exists_localizedTraceForm {K : Knot} [PathConnectedSpace K.sphereComplement]
    {x₀ : K.sphereComplement} {R : Type} [CommRing R] [Algebra (RatFunc ℂ) R]
    (ρ : FundamentalGroup K.sphereComplement x₀ →* SL(2, R))
    (hρ : ∀ (f : Circle × ℂ → SphereThree) (hf : K.IsSmoothTube f),
      Skein.loopTrace ρ hf.meridianCurve = algebraMap (RatFunc ℂ) R (RatFunc.X + RatFunc.X⁻¹)) :
    ∃ ψ : K.LocalizedSkeinModule →+ R,
      (∀ a x, ψ (a • x) = algebraMap (RatFunc ℂ) R (residue a) * ψ x) ∧
        ∀ L, ψ (K.localizedClass L) = Skein.linkTrace ρ L := by
  let _ : Algebra LocalizedMeridianRing R :=
    ((algebraMap (RatFunc ℂ) R).comp residue).toAlgebra
  let _ : Algebra ℂ[T;T⁻¹] R :=
    ((algebraMap LocalizedMeridianRing R).comp (algebraMap ℂ[T;T⁻¹] _)).toAlgebra
  have : IsScalarTower ℂ[T;T⁻¹] LocalizedMeridianRing R :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have htD : algebraMap LocalizedMeridianRing R
      (algebraMap _ LocalizedMeridianRing (LaurentPolynomial.C (T 1) : (ℂ[T;T⁻¹])[T;T⁻¹])) =
        -1 := by
    show algebraMap (RatFunc ℂ) R (residue _) = -1
    rw [residue_C_T, map_neg, map_one]
  obtain ⟨φ, hφ⟩ := exists_traceFormAtNegOne (K := K) (R := R) htD ρ
  let Ψ := φ.liftBaseChange LocalizedMeridianRing
  have hmem : K.meridianRelations ≤ LinearMap.ker Ψ := by
    rw [meridianRelations, Submodule.span_le]
    rintro _ ⟨L, U, ⟨f, hf, -, μ, hU, hμ⟩, rfl⟩
    have hμt : Skein.linkTrace ρ μ = -(algebraMap (RatFunc ℂ) R (RatFunc.X + RatFunc.X⁻¹)) :=
      (linkTrace_meridian ρ hf hμ).trans (congrArg Neg.neg (hρ f hf))
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Ψ, map_sub, map_smul,
      LinearMap.liftBaseChange_tmul, hφ,
      Skein.linkTrace_of_isDisjointUnion ρ hU, Algebra.smul_def, hμt]
    show _ - algebraMap (RatFunc ℂ) R (residue meridianValue) * _ = 0
    rw [residue_meridianValue, map_neg]
    ring
  let Φ : K.LocalizedSkeinModule →ₗ[LocalizedMeridianRing] R :=
    Submodule.liftQ K.meridianRelations Ψ hmem
  have hΦ : ∀ L, Φ (K.localizedClass L) = Skein.linkTrace ρ L := fun L => by
    refine (Submodule.liftQ_apply K.meridianRelations Ψ _).trans ?_
    exact ((LinearMap.liftBaseChange_tmul _ φ _ _).trans (one_smul _ _)).trans (hφ L)
  exact ⟨Φ.toAddMonoidHom, fun a x => Φ.map_smul a x, hΦ⟩

end Knot

end Canon

end
