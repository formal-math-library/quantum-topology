import Canon.Lemmas.Homfly.AugmentationForm
import Canon.Published2.HomflyCoefficients.Skein

/-!
# Tests for the change of coefficients in the framed Homfly skein

The class of a link goes to the class of the same link and scalars to their images, and the second
skein is the extension of scalars of the first one.
-/

namespace Published2.HomflyCoefficientsTests

open Homfly HomflyCoefficients

variable {R R' : Type*} [CommRing R] [CommRing R'] (r : R →+* R') {F : Set ℂ} {x v : Rˣ} {z : R}
  {x' v' : R'ˣ} {z' : R'} (hx : r x = x') (hv : r v = v') (hz : r z = z')

/-- A multiple of the class of a link goes to the multiple of the class of the same link by the
image of the scalar. -/
theorem skeinMap_smul_mk (a : R) (L : ClosedLink F) :
    skeinMap r hx hv hz (a • ClosedSkein.mk x v z L) = r a • ClosedSkein.mk x' v' z' L := by
  rw [LinearMap.map_smulₛₗ]
  exact congrArg (r a • ·) ((Submodule.mapQ_apply ..).trans (congrArg _ (by simp)))

/-- The universal coefficient property: every map from the first skein to a module over the second
ring that is semilinear over `r` factors in one way over the change of coefficients. So the second
skein is the extension of scalars of the first one. -/
theorem existsUnique_comp_skeinMap {N : Type*} [AddCommGroup N] [Module R' N]
    (f : ClosedSkein F x v z →ₛₗ[r] N) :
    ∃! g : ClosedSkein F x' v' z' →ₗ[R'] N, g.comp (skeinMap r hx hv hz) = f := by
  let π : (Quot (α := ClosedLink F) (FramedCurves.Isotopic _) →₀ R) →ₗ[R] ClosedSkein F x v z :=
    Submodule.mkQ _
  let c : (Quot (α := ClosedLink F) (FramedCurves.Isotopic _) →₀ R') →ₗ[R'] N :=
    Finsupp.linearCombination R' fun q => f (π (Finsupp.single q 1))
  have hc (w : Quot (α := ClosedLink F) (FramedCurves.Isotopic _) →₀ R) :
      c (w.mapRange r r.map_zero) = f (π w) := by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [Finsupp.mapRange_add r.map_add, map_add, ha, hb, map_add, map_add]
    | single q a =>
      have h : π (Finsupp.single q a) = a • π (Finsupp.single q 1) := by
        rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h, LinearMap.map_smulₛₗ]
      simp [c]
  have hle : Submodule.span R' (skeinRelators (thickening F) (IsSurfaceTangle F ∅ ∅) x' v' z' ∪
      circleRelators F v' z') ≤ LinearMap.ker c := by
    refine Submodule.span_le.2 ?_
    have hx' : r ↑x⁻¹ = ↑x'⁻¹ := by rw [← (Units.ext hx : Units.map (r : R →* R') x = x')]; rfl
    have hv' : r ↑v⁻¹ = ↑v'⁻¹ := by rw [← (Units.ext hv : Units.map (r : R →* R') v = v')]; rfl
    have key {w : Quot (α := ClosedLink F) (FramedCurves.Isotopic _) →₀ R}
        (hw : w ∈ skeinRelators (thickening F) (IsSurfaceTangle F ∅ ∅) x v z ∪
          circleRelators F v z) : c (w.mapRange r r.map_zero) = 0 := by
      have h : π w = 0 := (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span hw)
      rw [hc, h, map_zero]
    rintro w ((⟨φ, Tp, Tm, Tz, h1, h2, h3, h4, h5, h6, rfl⟩ | ⟨φ, T, T', h1, h2, h3, h4, rfl⟩) |
      ⟨φ, T, T', h1, h2, h3, h4, rfl⟩)
    · have h := key (Or.inl (Or.inl ⟨φ, Tp, Tm, Tz, h1, h2, h3, h4, h5, h6, rfl⟩))
      simpa [Finsupp.mapRange_sub r.map_sub, hx, hx', hz] using h
    · have h := key (Or.inl (Or.inr ⟨φ, T, T', h1, h2, h3, h4, rfl⟩))
      simpa [Finsupp.mapRange_sub r.map_sub, hx, hv'] using h
    · have h := key (Or.inr ⟨φ, T, T', h1, h2, h3, h4, rfl⟩)
      simpa [Finsupp.mapRange_sub r.map_sub, hv, hv', hz] using h
  refine ⟨Submodule.liftQ _ c hle, ?_, fun g hg => ?_⟩
  · ext s
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ s
    exact hc w
  · refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun q => LinearMap.ext_ring ?_)
    have h : skeinMap r hx hv hz (π (Finsupp.single q 1)) =
        Submodule.mkQ _ (Finsupp.single q 1) :=
      (Submodule.mapQ_apply ..).trans (congrArg _ (by simp))
    have e := hc (Finsupp.single q 1)
    rw [Finsupp.mapRange_single, map_one] at e
    exact (congrArg g h.symm).trans ((LinearMap.congr_fun hg _).trans e.symm)

/-- The class of a link does not go to zero: for `v = x` and `z = x⁻¹ - x` the image of the class
of a link is zero over no ring but the zero ring. -/
theorem skeinMap_mk_ne_zero [Nontrivial R'] (L : ClosedLink F) (hvx : v' = x')
    (hzx : z' = (↑x'⁻¹ : R') - x') : skeinMap r hx hv hz (ClosedSkein.mk x v z L) ≠ 0 := fun h => by
  obtain ⟨φ, hφ⟩ := exists_augmentationForm x' v' z' F hvx hzx
  have e := skeinMap_smul_mk r hx hv hz 1 L
  rw [one_smul, h, map_one, one_smul] at e
  exact one_ne_zero ((hφ L).symm.trans ((congrArg φ e.symm).trans (map_zero φ)))

end Published2.HomflyCoefficientsTests
