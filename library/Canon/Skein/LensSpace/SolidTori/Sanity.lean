/-
Tests for the tensor product formula for the skein module of a lens space.
-/
import Canon.Lemmas.FurtherNotions.LensSkein.Relations
import Canon.Lemmas.FurtherNotions.LensSkein.Values
import Canon.Lemmas.Skein.LensSpace.IntegralBasis
import Canon.Skein.LensSpace.Gluing
import Canon.Skein.LensSpace.SolidTori

/-!
# Tests for the elements `1 ⊗ αᵏ` of the skein module of a lens space

* The tensor product formula: it sends `[L₁] ⊗ [L₂]` to the class of the union of the two links,
  and it is the only linear isomorphism with its values on links in the second solid torus.
* The element `1 ⊗ αᵏ` is the class of `k` parallel copies of the core of the second solid torus;
  for `k = 0` it is the class of the empty link.
* In the sphere, `p = 1`, the core has a value that distinguishes the two solid tori.
* The elements `1 ⊗ αᵏ`, `k ≤ ⌊p/2⌋`, span the module; over `ℤ[A, A⁻¹]` they are a basis.
-/

open Set Function Skein Skein.Lens Skein.QuantumTorus TensorProduct FurtherNotions.LensSkeinModule
open scoped Manifold ContDiff

namespace FurtherNotions.SolidToriSanity

variable {a b p q : ℤ} (R : Type*) [CommRing R] (A : Rˣ)

/-- **The tensor product formula.**  A linear isomorphism of the tensor product of the skein modules
of the two solid tori with the skein module of the lens space sends `[L₁] ⊗ [L₂]` to the class of
the union of `L₁` in the first solid torus and `L₂` in the second, for framed links near the
boundaries of the solid tori of radius `1`, and sends the tensor `1 ⊗ αᵏ` to `1 ⊗ αᵏ`. -/
theorem exists_tensorEquiv (h : a * q - b * p = -1) :
    ∃ e : LensTensor R A a b p q ≃ₗ[R] SkeinModule (GluedLensSpace.orientation h) R A,
      (∀ (L₁ L₂ : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ))
        (L : FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (GluedLensSpace h)),
        (∀ w ∈ (L₁ : Set ((Circle × Circle) × ℝ)) ∪ L₂, w.2 < 0) →
        (L : Set (GluedLensSpace h)) =
          (GluedLensSpace.first h ∘ shell) '' L₁ ∪ (GluedLensSpace.second h ∘ shell) '' L₂ →
        e (LensTensor.mk R A a b p q
          (SolidTorusSkein.mk R A (torusIdentification R A (SkeinModule.mk _ R A L₁)) ⊗ₜ[R]
            SolidTorusSkein.mk R A (torusIdentification R A (SkeinModule.mk _ R A L₂)))) =
              SkeinModule.mk (GluedLensSpace.orientation h) R A L) ∧
      ∀ k, e (LensTensor.mk R A a b p q (SolidTorusSkein.mk R A 1 ⊗ₜ[R]
        SolidTorusSkein.mk R A (threaded A detForm (1, 0) ^ k))) =
          LensSkeinModule.corePow R A h k :=
  ⟨LensSkeinModule.tensorEquiv R A h, fun _ _ _ h₁ hL =>
    (GluedLensSpace.isTorusGluing h).tensorEquiv_union R A
      (LensSkeinModule.tensorEquiv_one_tmul R A h) (fun w hw => h₁ w (Or.inl hw))
      (fun w hw => h₁ w (Or.inr hw)) hL, fun _ => rfl⟩

/-- The element `1 ⊗ αᵏ` is the value at the tensor `1 ⊗ αᵏ` of every linear isomorphism that sends
`1 ⊗ y` to the class of `y` in the second solid torus. -/
theorem corePow_eq_tensorEquiv (h : a * q - b * p = -1)
    (e : LensTensor R A a b p q ≃ₗ[R] SkeinModule (GluedLensSpace.orientation h) R A)
    (he : ∀ γ : SkeinAlgebra Surface.torusOrientation R A, e (LensTensor.mk R A a b p q
      (SolidTorusSkein.mk R A 1 ⊗ₜ[R] SolidTorusSkein.mk R A (torusIdentification R A γ))) =
        SkeinModule.map (thickenedOrientation Surface.torusOrientation)
          (GluedLensSpace.orientation h) R A (GluedLensSpace.second h ∘ shell) γ) (k : ℕ) :
    LensSkeinModule.corePow R A h k = e (LensTensor.mk R A a b p q (SolidTorusSkein.mk R A 1 ⊗ₜ[R]
      SolidTorusSkein.mk R A (threaded A detForm (1, 0) ^ k))) := by
  rw [((GluedLensSpace.isTorusGluing h).existsUnique_tensorEquiv R A (by simp)).unique he
    (LensSkeinModule.tensorEquiv_one_tmul R A h)]
  rfl

/-- The element `1 ⊗ αᵏ` is the class of `k` parallel copies of the core of the second solid
torus. -/
theorem corePow_eq_mk (h : a * q - b * p = -1) (k : ℕ) :
    ∃ L : FramedLink (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (GluedLensSpace h),
      (L : Set (GluedLensSpace h)) =
        GluedLensSpace.second h '' ((range fun z : Circle => (z, (0 : ℝ))) ×ˢ parallelStrip k) ∧
      LensSkeinModule.corePow R A h k = SkeinModule.mk (GluedLensSpace.orientation h) R A L := by
  have hT := GluedLensSpace.isTorusGluing h
  obtain ⟨L, hL⟩ := exists_framedLink_prod_parallelStrip contMDiff_annulusCoreParam
    periodic_annulusCoreParam mfderiv_annulusCoreParam_ne_zero (fun _ _ => annulusCoreParam_eq)
    (fun _ => BoundarylessManifold.isInteriorPoint) k
  refine ⟨L.map (GluedLensSpace.second h), ?_, ?_⟩
  · rw [FramedLink.coe_map hT.contMDiff₂ hT.injective₂ hT.preserves₂, hL, range_annulusCoreParam]
  · exact (LensSkeinModule.corePow_eq_map R A h k).trans
      ((congrArg _ (curveClass_annulus_core_pow R A k hL)).trans
        (SkeinModule.map_mk hT.contMDiff₂ hT.injective₂ hT.preserves₂ L))

/-- The element `1 ⊗ α⁰` is the class of the empty link. -/
theorem corePow_zero (h : a * q - b * p = -1) :
    LensSkeinModule.corePow R A h 0 = SkeinModule.mk (GluedLensSpace.orientation h) R A ∅ := by
  have hT := GluedLensSpace.isTorusGluing h
  refine (LensSkeinModule.corePow_eq_map R A h 0).trans ((congrArg _ (pow_zero _)).trans ?_)
  exact (SkeinModule.map_mk hT.contMDiff₂ hT.injective₂ hT.preserves₂ ∅).trans
    (congrArg _ (FramedLink.map_empty _))

/-- For `p = q = 1` the lens space is the sphere, in which the core of the second solid torus is an
unknot with framing `±1`, of value `A³ (A² + A⁻²)`. -/
theorem corePow_one_sphere (h : a * 1 - b * 1 = -1) :
    LensSkeinModule.corePow R A h 1 =
      (A ^ 3 * (A ^ 2 + A⁻¹ ^ 2) : R) • SkeinModule.mk (GluedLensSpace.orientation h) R A ∅ := by
  have hT := GluedLensSpace.isTorusGluing h
  have h1 := hT.map_meridian R A
  rw [solidTorusPush_twist, solidTorusPush_longitude, map_neg, map_smul, neg_inj] at h1
  have h2 := congrArg ((A : R) ^ 3 • ·) h1
  have e : (A : R) ^ 3 * ((A⁻¹ : Rˣ) : R) ^ 3 = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
  simp only [smul_smul, e, one_smul] at h2
  exact (LensSkeinModule.corePow_eq_map R A h 1).trans ((congrArg _ (pow_one _)).trans h2)

/-- The theorem of Hoste and Przytycki: the elements `1 ⊗ αᵏ`, `k ≤ ⌊p/2⌋`, span the skein module
of `L(p, q)`. -/
theorem span_corePow {p : ℕ} (hp : 0 < p) (h : a * q - b * p = -1) :
    Submodule.span R (range fun k : Fin (p / 2 + 1) => LensSkeinModule.corePow R A h k) = ⊤ :=
  LensSkeinModule.span_corePow R A hp h

/-- The elements `1 ⊗ αᵏ`, `k ≤ ⌊p/2⌋`, are a basis of the skein module of `L(p, q)` over
`ℤ[A, A⁻¹]`. -/
theorem exists_basis_corePow (A : (LaurentPolynomial ℤ)ˣ)
    (hA : (A : LaurentPolynomial ℤ) = LaurentPolynomial.T 1) {p : ℕ} (hp : 0 < p)
    (h : a * q - b * p = -1) :
    ∃ B : Module.Basis (Fin (p / 2 + 1)) (LaurentPolynomial ℤ)
        (SkeinModule (GluedLensSpace.orientation h) (LaurentPolynomial ℤ) A),
      ∀ k, B k = LensSkeinModule.corePow (LaurentPolynomial ℤ) A h k := by
  obtain ⟨B, hB⟩ := exists_basis_lens_corePow_laurent A hA a b q p hp h
  obtain ⟨e, he⟩ := LensSkeinModule.exists_lensSkein_equiv _ A h
  exact ⟨B.map e, fun k => (congrArg e (hB k)).trans (he _)⟩

/-- The elements `1 ⊗ αᵏ` are those of the presentation `Skein.LensSkein` by the relations of the
curves `(m, n)_T`. -/
theorem exists_lensSkein_equiv (h : a * q - b * p = -1) :
    ∃ e : LensSkein R A a b p q ≃ₗ[R] SkeinModule (GluedLensSpace.orientation h) R A,
      ∀ k, e (LensSkein.corePow R A a b p q k) = LensSkeinModule.corePow R A h k :=
  (LensSkeinModule.exists_lensSkein_equiv R A h).imp fun _ he _ => he _

end FurtherNotions.SolidToriSanity
