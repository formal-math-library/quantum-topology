import Canon.Other.Proofs.Lemmas.Skein.MarkedTrace.Assembly
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Colour
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The reduced skein algebra from normal classes

The colourings of a triangulation become classes of normal links: one class for each colouring,
given that normal links of one colouring agree in the reduced algebra. With the parameter a
square in an algebraically closed field this reduces the theorem to the trace and spanning facts.

## Main results

* `Canon.MarkedSurface.exists_sq_eq_inv`: a square root of the parameter.
* `Canon.MarkedSurface.finiteType_and_ore_reduced_of_normal`
-/

noncomputable section

open scoped nonZeroDivisors

namespace Canon.MarkedSurface

open TriangleGluing

universe u

/-- A unit of a domain becomes the inverse of a square in a field over it. -/
theorem exists_sq_eq_inv {R : Type u} [CommRing R] [IsDomain R] (A : Rˣ) :
    ∃ (K : Type u) (_ : Field K) (φ : R →+* K) (ω : Kˣ), Function.Injective φ ∧
      ω ^ (-2 : ℤ) = Units.map (φ : R →* K) A := by
  let L := AlgebraicClosure (FractionRing R)
  let φ : R →+* L := (algebraMap (FractionRing R) L).comp (algebraMap R (FractionRing R))
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (φ (A⁻¹ : Rˣ)) two_pos
  have hz0 : z ≠ 0 := fun h =>
    ((A⁻¹).isUnit.map φ).ne_zero (by rw [← hz, h, zero_pow two_ne_zero])
  refine ⟨L, inferInstance, φ, Units.mk0 z hz0,
    ((algebraMap (FractionRing R) L).injective.comp
      (IsFractionRing.injective R (FractionRing R)) : Function.Injective φ), ?_⟩
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, inv_eq_iff_eq_inv,
    ← map_inv]
  exact Units.ext hz

variable (S : MarkedSurface) {R : Type u} {B : Type*} [CommRing R] [Ring B] [Algebra R B] {A : Rˣ}
  (T : IdealTriangulation S) {K : Type*} [Field K] {φ : R →+* K} {ω : Kˣ}

/-- **The reduced algebra from normal classes.** -/
theorem finiteType_and_ore_reduced_of_normal (hG : T.gluing.HasNoEar)
    (hφ : Function.Injective φ) (hω : ω ^ (-2 : ℤ) = Units.map (φ : R →* K) A)
    (f : S.MarkedSkeinAlgebra R A →+* T.gluing.ChekhovFockAlgebra ω)
    (hf : ∀ (r : R) a, f (r • a) = φ r • f a)
    (hnn : ∀ a y, (BasedQuantumTorus.basis ω T.gluing.skewAdjacency).repr (f a) y ≠ 0 →
      T.gluing.IsFirstNonneg y)
    (hpar : ∀ α h, S.HasBoundaryParallelArc α → ∀ y,
      (BasedQuantumTorus.basis ω T.gluing.skewAdjacency).repr
        (f (MarkedSkeinAlgebra.mk R A α h)) y ≠ 0 → ¬T.gluing.IsFlat y)
    (hplus : ∀ α h c, α.toTangle.IsPositivelyOrdered → T.IsNormalWithColour α.toTangle c →
      (∃ u : Rˣ, (BasedQuantumTorus.basis ω T.gluing.skewAdjacency).repr
          (f (MarkedSkeinAlgebra.mk R A α h))
            (T.gluing.edgeSum fun k => (c k : ℤ)) ^ 2 = φ u) ∧
        ∀ y, (BasedQuantumTorus.basis ω T.gluing.skewAdjacency).repr
          (f (MarkedSkeinAlgebra.mk R A α h)) y ≠ 0 →
          y ≤ T.gluing.edgeSum fun k => (c k : ℤ))
    (hsigned : ∀ α h c H, α.toTangle.IsPositivelyOrdered → T.IsNormalWithColour α.toTangle c →
      T.gluing.IsHug c H →
      (BasedQuantumTorus.basis ω T.gluing.skewAdjacency).repr
          (f (MarkedSkeinAlgebra.mk R A α h)) (T.gluing.signedExponent c H) ≠ 0 ∧
        ∀ y, (BasedQuantumTorus.basis ω T.gluing.skewAdjacency).repr
          (f (MarkedSkeinAlgebra.mk R A α h)) y ≠ 0 → T.gluing.IsFlat y →
          y ≤ T.gluing.signedExponent c H)
    (hexists : ∀ c, T.gluing.IsCornerData (fun k => (c k : ℤ)) → ∃ α, S.IsLink α ∧
      α.toTangle.IsPositivelyOrdered ∧ T.IsNormalWithColour α.toTangle c)
    (huniq : ∀ α α' h h' c, α.toTangle.IsPositivelyOrdered → α'.toTangle.IsPositivelyOrdered →
      T.IsNormalWithColour α.toTangle c → T.IsNormalWithColour α'.toTangle c →
      MarkedSkeinAlgebra.mk R A α h = MarkedSkeinAlgebra.mk R A α' h')
    (hspan : ∀ a, ∃ a' ∈ Submodule.span R {x : S.MarkedSkeinAlgebra R A | ∃ α h c,
      α.toTangle.IsPositivelyOrdered ∧ T.IsNormalWithColour α.toTangle c ∧
      x = MarkedSkeinAlgebra.mk R A α h},
      f a' = f a ∧ S.toReducedSkeinAlgebra R A a' = S.toReducedSkeinAlgebra R A a)
    (hchain : ∀ α h c, α.toTangle.IsPositivelyOrdered → T.IsNormalWithColour α.toTangle c →
      T.gluing.HasBoundaryChain c →
      S.toReducedSkeinAlgebra R A (MarkedSkeinAlgebra.mk R A α h) = 0)
    (incl : B →ₐ[R] S.ReducedSkeinAlgebra R A) (proj : S.ReducedSkeinAlgebra R A →ₐ[R] B)
    (hproj : proj.comp incl = AlgHom.id R B) :
    Algebra.FiniteType R B ∧ IsDomain B ∧ Nonempty (OreLocalization.OreSet B⁰) ∧
      Nonempty (OreLocalization.OreSet Bᵐᵒᵖ⁰) := by
  classical
  choose α hα hord hnorm using hexists
  let b : (Fin T.numFaces × Fin 3 → ℕ) → S.MarkedSkeinAlgebra R A := fun c =>
    if h : T.gluing.IsCornerData fun k => (c k : ℤ) then
      MarkedSkeinAlgebra.mk R A (α c h) (hα c h) else 0
  have hω' : ∃ u : Rˣ, (ω : K) ^ 2 = φ u := by
    refine ⟨A⁻¹, ?_⟩
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, inv_eq_iff_eq_inv,
      ← map_inv] at hω
    exact congrArg Units.val hω
  refine S.finiteType_and_ore_reduced_of_trace hG hφ hω' f hf hnn hpar b ?_ (fun c hc hch => ?_)
    (fun c hc => ?_) (fun c hc H hH => ?_) incl proj hproj
  · intro a
    obtain ⟨a', ha', heq⟩ := hspan a
    refine ⟨a', Submodule.span_mono ?_ ha', heq⟩
    rintro x ⟨β, h, c, ho, hn, rfl⟩
    exact ⟨c, hn.isCornerData, (dif_pos hn.isCornerData).trans
      (huniq _ _ _ _ c (hord c _) ho (hnorm c _) hn)⟩
  · simp only [b, dif_pos hc]
    exact hchain _ _ c (hord c hc) (hnorm c hc) hch
  · simp only [b, dif_pos hc]
    exact hplus _ _ c (hord c hc) (hnorm c hc)
  · simp only [b, dif_pos hc.1]
    exact hsigned _ _ c H (hord c hc.1) (hnorm c hc.1) hH

end Canon.MarkedSurface

end
