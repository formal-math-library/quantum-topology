import Canon.Other.Proofs.Lemmas.Algebra.Chebyshev.Cancellation.Deformation
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.CrossingSwitch
import Canon.Other.Proofs.Lemmas.Skein.Coefficients.FirstOrderExtension
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedSymmetry
import Canon.Other.Proofs.Skein.ChebyshevFrobenius

/-!
# The derivation of a threaded curve at a crossing

Let a punctured torus be embedded in a surface without boundary, and let `γ` and `η` be the images
of its longitude and meridian. To first order at an `N`-th root of unity `ζ` the commutator with
`T_N(γ)` sends `T_N(η)` to `2N²/ζ` times the difference of `T_N` at the two resolutions of the
crossing.

## Main results

* `SkeinAlgebra.commute_map_aeval_chebyshev`: `T_N(γ)` is central downstairs;
* `SkeinAlgebra.curveDerivation`: the derivation of `T_N(γ)`;
* `SkeinAlgebra.curveDerivation_aeval_chebyshev`: its value at a crossing.
-/

noncomputable section

open scoped Manifold ContDiff
open Polynomial

namespace Canon.SkeinAlgebra

open Skein.Torus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F}

/-- The reduction from the dual numbers to the parameter `ζ`. -/
abbrev reduction (o : ManifoldOrientation I F) (ζ : ℂˣ) :
    SkeinAlgebra o (DualNumber ℂ) (dualUnit ζ) →+* SkeinAlgebra o ℂ ζ :=
  coeffRingHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ : DualNumber ℂ →+* ℂ) (map_fst_dualUnit ζ)

omit [I.Boundaryless] [T2Space F] in
/-- The reduction of the skein of a curve. -/
lemma reduction_skein (ζ : ℂˣ) (γ : SimpleClosedCurve I F) :
    reduction o ζ (γ.skein o (DualNumber ℂ) (dualUnit ζ)) = γ.skein o ℂ ζ :=
  coeffMap_mk _ _ _

omit [I.Boundaryless] [T2Space F] in
/-- The reduction of a threaded curve. -/
lemma reduction_aeval_chebyshev (ζ : ℂˣ) (γ : SimpleClosedCurve I F) (N : ℤ) :
    reduction o ζ (aeval (γ.skein o (DualNumber ℂ) (dualUnit ζ))
      (Chebyshev.C (DualNumber ℂ) N)) = aeval (γ.skein o ℂ ζ) (Chebyshev.C ℂ N) := by
  have h := coeffMap_aeval (o := o) (TrivSqZeroExt.fstHom ℂ ℂ ℂ : DualNumber ℂ →+* ℂ)
    (map_fst_dualUnit ζ) (γ.skein o (DualNumber ℂ) (dualUnit ζ)) (Chebyshev.C (DualNumber ℂ) N)
  rw [Chebyshev.map_C] at h
  exact h.trans (congrArg (fun x => aeval x _) (reduction_skein ζ γ))

/-- At an `N`-th root of unity a threaded curve is central after reduction. -/
theorem commute_map_aeval_chebyshev (hE : Module.finrank ℝ E = 2) {ζ : ℂˣ} {N : ℕ}
    (hζN : (ζ : ℂ) ^ N = 1) (γ : SimpleClosedCurve I F) (x : SkeinAlgebra o ℂ ζ) :
    Commute (reduction o ζ (aeval (γ.skein o (DualNumber ℂ) (dualUnit ζ))
      (Chebyshev.C (DualNumber ℂ) (N : ℤ)))) x := by
  rw [reduction_aeval_chebyshev]
  exact (Subalgebra.mem_center_iff.1 (Skein.aeval_chebyshev_flatLift_mem_center o hE
    (A := ζ) (N := N) (by rw [mul_comm, pow_mul, hζN, one_pow]) γ) x).symm



/-- The derivation of the skein algebra at `ζ` given by the commutator with `T_N(γ)`. -/
def curveDerivation (hE : Module.finrank ℝ E = 2) {N : ℕ} {ζ : ℂˣ} (hζN : (ζ : ℂ) ^ N = 1)
    [Module.Free (DualNumber ℂ) (SkeinAlgebra o (DualNumber ℂ) (dualUnit ζ))]
    (γ : SimpleClosedCurve I F) : SkeinAlgebra o ℂ ζ →+ SkeinAlgebra o ℂ ζ :=
  (isFirstOrderExtension_dualNumber ζ).derivation (commute_map_aeval_chebyshev hE hζN γ)

/-- The derivation of a curve is linear over the scalars. -/
lemma curveDerivation_smul (hE : Module.finrank ℝ E = 2) {N : ℕ} {ζ : ℂˣ} (hζN : (ζ : ℂ) ^ N = 1)
    [Module.Free (DualNumber ℂ) (SkeinAlgebra o (DualNumber ℂ) (dualUnit ζ))]
    (γ : SimpleClosedCurve I F) (r : ℂ) (y : SkeinAlgebra o ℂ ζ) :
    curveDerivation hE hζN γ (r • y) = r • curveDerivation hE hζN γ y := by
  have hr : algebraMap ℂ (SkeinAlgebra o ℂ ζ) r =
      reduction o ζ (algebraMap (DualNumber ℂ) _ (TrivSqZeroExt.inl r)) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact ((map_smulₛₗ (coeffMap _ _) _ _).trans (by simp [coeffMap_one])).symm
  rw [Algebra.smul_def, curveDerivation, IsFirstOrderExtension.derivation_mul, hr,
    IsFirstOrderExtension.derivation_map_eq_zero _ _ (Algebra.commutes _ _).symm, zero_mul,
    zero_add, ← hr, ← Algebra.smul_def]

/-- Where an embedded punctured torus has `γ` as longitude and `η` as meridian, the derivation of
`γ` sends `T_N(η)` to a multiple of the difference of `T_N` at the two resolutions. -/
theorem curveDerivation_aeval_chebyshev (hE : Module.finrank ℝ E = 2) {N : ℕ} (hN : 0 < N)
    {ζ : ℂˣ} (hζ : IsPrimitiveRoot ((ζ : ℂ) ^ 4) N) (hζN : (ζ : ℂ) ^ N = 1)
    [Module.Free (DualNumber ℂ) (SkeinAlgebra o (DualNumber ℂ) (dualUnit ζ))]
    {Φ : punctured → F} (hΦ : ContMDiff ((𝓡 1).prod (𝓡 1)) I ∞ Φ) (hinj : Function.Injective Φ)
    (ho : IsOrientationPreserving puncturedOrientation o Φ) {γ η κ μ : SimpleClosedCurve I F}
    (hγ : Φ '' x₁.range = γ.range) (hη : Φ '' x₂.range = η.range) (hκ : Φ '' x₃.range = κ.range)
    (hμ : Φ '' otherResolution.range = μ.range) :
    curveDerivation hE hζN γ (aeval (η.skein o ℂ ζ) (Chebyshev.C ℂ (N : ℤ))) =
      (2 * (N : ℂ) ^ 2 / ζ) • (aeval (κ.skein o ℂ ζ) (Chebyshev.C ℂ (N : ℤ)) -
        aeval (μ.skein o ℂ ζ) (Chebyshev.C ℂ (N : ℤ))) := by
  have hmap : ∀ {R : Type} [CommRing R] (A : Rˣ) (δ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured)
      (δ' : SimpleClosedCurve I F), Φ '' δ.range = δ'.range →
      inducedMap R A hΦ hinj ho (puncturedClass A δ) = δ'.skein o R A :=
    fun A δ δ' h => map_mk_flatLift_of_range_eq A hΦ hinj ho δ δ' h
  set u := dualUnit ζ
  have htriple : IsSkewCommTriple u (γ.skein o (DualNumber ℂ) u) (η.skein o (DualNumber ℂ) u)
      (κ.skein o (DualNumber ℂ) u) := by
    obtain ⟨r₁, r₂, r₃⟩ := commutator_relations (R := DualNumber ℂ) u
    have e₁ := congrArg (inducedMap (DualNumber ℂ) u hΦ hinj ho) r₁
    have e₂ := congrArg (inducedMap (DualNumber ℂ) u hΦ hinj ho) r₂
    have e₃ := congrArg (inducedMap (DualNumber ℂ) u hΦ hinj ho) r₃
    simp only [map_sub, map_smul, map_mul, hmap u _ _ hγ, hmap u _ _ hη, hmap u _ _ hκ] at e₁ e₂ e₃
    exact ⟨e₁, e₂, e₃⟩
  have hab : γ.skein o ℂ ζ * η.skein o ℂ ζ =
      (ζ : ℂ) • κ.skein o ℂ ζ + ((ζ⁻¹ : ℂˣ) : ℂ) • μ.skein o ℂ ζ := by
    have e := congrArg (inducedMap ℂ ζ hΦ hinj ho) (x₁_mul_x₂ (R := ℂ) ζ)
    rw [← otherResolution] at e
    simp only [map_mul, map_add, map_smul, hmap ζ _ _ hγ, hmap ζ _ _ hη, hmap ζ _ _ hκ,
      hmap ζ _ _ hμ] at e
    exact e
  have key := htriple.derivation_aeval_chebyshev (isFirstOrderExtension_dualNumber ζ)
    (fun r x => by exact map_smulₛₗ (coeffMap _ _) r x) (ζ := ζ) (by simp [u, dualUnit])
    (by simp [u, dualUnit]) hN hζ hζN (commute_map_aeval_chebyshev hE hζN γ)
  erw [reduction_skein, reduction_skein, reduction_skein] at key
  rw [curveDerivation, key, hab]
  congr 3
  rw [smul_add, smul_smul, smul_smul, Units.mul_inv, one_smul, ← sq, add_sub_cancel_left]

end Canon.SkeinAlgebra

end
