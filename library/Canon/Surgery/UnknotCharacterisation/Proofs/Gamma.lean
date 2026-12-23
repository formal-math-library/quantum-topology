/-
Walker's `Γ` of a knot from one of its surgeries.
-/
import Canon.Bridge.Proofs.Lescop.GeneralSlope
import Canon.Bridge.Proofs.Lescop.UnitSlope
import Canon.Bridge.Proofs.Lescop.WalkerValue
import Canon.Casson.Walker
import Canon.Lemmas.Alexander.Unknot
import Canon.Lemmas.Casson.GammaUnits
import Canon.Lemmas.Casson.WalkerValues
import Canon.Lemmas.LinkPoly.SymmetrizedAlexanderKnot
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph
import Canon.Manifold.OrientedDiffeomorphic
import Canon.Surgery.UnknotCharacterisation.Proofs.Diffeomorph

/-!
# `Γ` of a knot from one surgery

Walker's invariant of the `p / q` surgery on a knot `K` of the 3-sphere, `p ≠ 0`, is a term that
depends on `p` and `q` alone plus `q / p` times `Γ(K)`, where `Γ(K)` is `Δ''(1)` for the
normalised Alexander polynomial `Δ` of `K`.  So for `p`, `q ≠ 0` one surgery, as an oriented
manifold, fixes `Γ`.

## Main results

* `Knot.gamma_eq_of_surgery_diffeomorphic`: two knots with orientation-preservingly diffeomorphic
  `p / q` surgeries have the same `Γ`.
* `Knot.gamma_eq_zero_of_surgery_diffeomorphic_unknot`: if the other knot is the unknot, `Γ = 0`.
* `Knot.gamma_eq_zero_of_surgery_homeomorphPreserves_unknot`: a homeomorphism is enough.
-/

noncomputable section

open Metric
open scoped Manifold ContDiff LaurentPolynomial

namespace Knot

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

open Casson.IsWalkerInvariant

/-- An oriented surgery on a knot of the sphere has a closed oriented copy, related to it by an
orientation-preserving diffeomorphism. -/
private theorem exists_closed_copy
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K} {p q : ℤ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
      (fun _ => p) (fun _ => q) oM) :
    ∃ M₀ : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
        (fun _ => p) (fun _ => q) M₀.orientation ∧
      ∃ φ : M₀.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, M₀.orientation.Preserves oM φ := by
  have hcop : ∀ _i : Fin 1, IsCoprime p q := fun i => by
    obtain ⟨-, -, -, -, r, s, -, -, -, -, -, -, hdet, -⟩ := hM
    exact ⟨s i, -r i, by linear_combination hdet i⟩
  obtain ⟨M₀, h₀⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 } T hM.2.1
    (p := fun _ => p) (q := fun _ => q) hcop
  exact ⟨M₀, h₀, h₀.exists_diffeomorph hM⟩

/-- A polynomial of the complement of a knot is an order of the Alexander module at the base
point of any tube, for some surjection onto the integers. -/
private theorem exists_isOrder
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Tube K) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsAlexanderPolynomial K.complement Δ) :
    ∃ (φ : FundamentalGroup K.complement (T.basePoint 0) →* Multiplicative ℤ)
      (hφ : Function.Surjective φ),
      Module.IsOrderB (AddMonoidAlgebra ℤ ℤ) (Alexander.Module φ hφ) Δ := by
  obtain ⟨φ, hφ, -, hord⟩ := hΔ.forall_basepoint (T.basePoint 0)
  exact ⟨φ, hφ, hord⟩

/-- **One surgery fixes `Γ`.**  If the `p / q` surgeries, `p, q ≠ 0`, on two knots of the
3-sphere along zero-framed tubes are diffeomorphic by a map preserving the orientations, then all
Alexander polynomials of the two complements have the same `Γ`. -/
theorem gamma_eq_of_surgery_diffeomorphic
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {T : Tube K} (hT : T.IsZeroFramed) {T' : Tube K'} (hT' : T'.IsZeroFramed)
    {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![p] ![q] oN)
    (hd : oM.Diffeomorphic oN) {Δ Δ' : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsAlexanderPolynomial K.complement Δ)
    (hΔ' : Alexander.IsAlexanderPolynomial K'.complement Δ') :
    gamma Δ = gamma Δ' := by
  have ep : (![p] : Fin 1 → ℤ) = fun _ => p := funext fun i => by fin_cases i; rfl
  have eq₁ : (![q] : Fin 1 → ℤ) = fun _ => q := funext fun i => by fin_cases i; rfl
  rw [ep, eq₁] at hM hN
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨M₀, hM₀, α, hα⟩ := exists_closed_copy hM
  obtain ⟨N₀, hN₀, β, hβ⟩ := exists_closed_copy hN
  obtain ⟨f, hf⟩ := hd
  have hd₀ : M₀.orientation.Diffeomorphic N₀.orientation :=
    ⟨(α.trans f).trans β.symm, (hα.diffeomorph_trans hf).diffeomorph_trans hβ.diffeomorph_symm⟩
  -- only two clauses of Walker's invariant are needed: the invariance and the surgery formula
  have hinv : ∀ (A B : BordismB.ClosedOrientedManifold 3) (hA hB),
      A.orientation.Diffeomorphic B.orientation →
      Lescop.walkerValue A hA = Lescop.walkerValue B hB :=
    fun _ _ hA hB hd => Lescop.walkerValue_diffeomorphic hA hB hd
  have hsurg := surgeryFormula_of_integral hinv Lescop.walkerValue_sub_eq_surgeryJump_of_unit
  have hS : Manifold3.IsRationalHomologySphere (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
      haveI := Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace
        (X := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
      Finite.of_subsingleton⟩
  have hRM := hM₀.isRationalHomologySphere hT hp
  have hRN := hN₀.isRationalHomologySphere hT' hp
  obtain ⟨φ, hφ, hord⟩ := exists_isOrder T hΔ
  obtain ⟨φ', hφ', hord'⟩ := exists_isOrder T' hΔ'
  have e₁ := hsurg
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 }
    M₀ hS hRM K T (p, q) (1, 0) (0, 1) 1 φ hφ Δ hM₀ (isLongitude_of_isZeroFramed hT) hord
  have e₂ := hsurg
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 }
    N₀ hS hRN K' T' (p, q) (1, 0) (0, 1) 1 φ' hφ' Δ' hN₀ (isLongitude_of_isZeroFramed hT') hord'
  have h := e₁.symm.trans ((congrArg (· - _) (hinv M₀ N₀ hRM hRN hd₀)).trans e₂)
  simp only [surgeryJump, bracket] at h
  have hpq : (q : ℚ) / (p : ℚ) ≠ 0 := div_ne_zero (by exact_mod_cast hq) (by exact_mod_cast hp)
  refine mul_left_cancel₀ hpq ?_
  ring_nf at h ⊢
  linarith

/-- The number `Γ` of the constant polynomial `1` is `0`. -/
theorem gamma_one : gamma 1 = 0 := by
  rw [gamma, AddMonoidAlgebra.one_def]
  simp only [AddMonoidAlgebra.coeff_single]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp)]
  norm_num

/-- **A knot with a surgery of the unknot has `Γ = 0`.**  If the `p / q` surgery, `p, q ≠ 0`, on
`K` is diffeomorphic to that on the unknot by a map preserving the orientations, then every
Alexander polynomial of the complement of `K` has `Γ = 0`. -/
theorem gamma_eq_zero_of_surgery_diffeomorphic_unknot
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {T : Tube K} (hT : T.IsZeroFramed) {U : Tube unknot.toSphere} (hU : U.IsZeroFramed)
    {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![p] ![q] oN)
    (hd : oM.Diffeomorphic oN) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsAlexanderPolynomial K.complement Δ) : gamma Δ = 0 := by
  have h1 : Alexander.IsAlexanderPolynomial unknot.toSphere.complement 1 :=
    (Alexander.isAlexanderPolynomial_unknot_complement_iff 1).2 isUnit_one
  rw [gamma_eq_of_surgery_diffeomorphic hT hU hp hq hM hN hd hΔ h1, gamma_one]

/-- A knot of the sphere with a surgery of the unknot, `p, q ≠ 0`, has a normalised Alexander
polynomial, and its `Γ` is `0`. -/
theorem exists_normalizedAlexander_gamma_eq_zero
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {T : Tube K} (hT : T.IsZeroFramed) {U : Tube unknot.toSphere} (hU : U.IsZeroFramed)
    {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![p] ![q] oN)
    (hd : oM.Diffeomorphic oN) :
    ∃ Δ, Alexander.IsNormalizedAlexanderPolynomial K.complement Δ ∧ gamma Δ = 0 := by
  obtain ⟨Δ, hΔ, -⟩ := Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K
  exact ⟨Δ, hΔ, gamma_eq_zero_of_surgery_diffeomorphic_unknot hT hU hp hq hM hN hd hΔ.1⟩

/-- If the `p / q` surgery, `p, q ≠ 0`, on `K` has an orientation-preserving homeomorphism onto
that on the unknot, then every Alexander polynomial of the complement of `K` has `Γ = 0`. -/
theorem gamma_eq_zero_of_surgery_homeomorphPreserves_unknot
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {T : Tube K} (hT : T.IsZeroFramed) {U : Tube unknot.toSphere} (hU : U.IsZeroFramed)
    {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![p] ![q] oN)
    {f : M ≃ₜ N} (hf : oM.HomeomorphPreserves oN f) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsAlexanderPolynomial K.complement Δ) : gamma Δ = 0 :=
  gamma_eq_zero_of_surgery_diffeomorphic_unknot hT hU hp hq hM hN
    (diffeomorphic_of_surgery_homeomorphPreserves hM hN hf) hΔ

end Knot
