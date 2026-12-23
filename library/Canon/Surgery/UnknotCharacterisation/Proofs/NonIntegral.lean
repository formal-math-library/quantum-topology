/-
Non-integral surgeries that tell the unknot apart.
-/
import Canon.Lemmas.FurtherProofs.IntegralGamma.Proofs.Knots
import Canon.Surgery.UnknotCharacterisation.Proofs.CableAlexander
import Canon.Surgery.UnknotCharacterisation.Proofs.CableGenus
import Canon.Surgery.UnknotCharacterisation.Proofs.CableLSpace
import Canon.Surgery.UnknotCharacterisation.Proofs.CableSurgery
import Canon.Surgery.UnknotCharacterisation.Proofs.Mirror

/-!
# Non-integral slopes and the unknot

Let the `p / q` surgery on `K`, `p ≥ 1` and `q ≥ 2`, be that on the unknot.  The surgery of slope
`p q` on the `(p, q)` cable of `K` is then that on the torus knot `T(p, q)`, an L-space.  So the
cable has a positive L-space surgery and the same `Γ` as `T(p, q)`; this makes `Δ_K` one, and the
genus of the cable is at most the degree of its polynomial, so `K` is the unknot.

## Main results

* `Knot.isotopicB_unknot_of_posNonIntegralSurgery_homeomorph`
* `Knot.isotopicB_unknot_of_nonIntegralSurgery_homeomorph`
-/

noncomputable section

open Metric HeegaardFloer FurtherProofs.IntegralGamma FurtherProofs.UnknotSurgery
open scoped Manifold ContDiff LaurentPolynomial

namespace Knot

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K}
  {U : Tube unknot.toSphere}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}

/-- A knot whose surgery of slope `p / q`, `p ≥ 1` and `q ≥ 2` coprime, is homeomorphic, preserving
orientations, to that of the unknot is isotopic to the unknot. -/
theorem isotopicB_unknot_of_posNonIntegralSurgery_homeomorph (hT : T.IsZeroFramed)
    (hU : U.IsZeroFramed) {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) (hpq : p.Coprime q)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
      ![(p : ℤ)] ![(q : ℤ)] oM)
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U
      ![(p : ℤ)] ![(q : ℤ)] oN)
    {f : M ≃ₜ N} (hf : oM.HomeomorphPreserves oN f) :
    K.IsotopicB unknot.toSphere := by
  have hpq' : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 hpq
  have hgcd : Int.gcd (p : ℤ) (q : ℤ) = 1 := Int.isCoprime_iff_gcd_eq_one.1 hpq'
  have hpos : (1 : ℤ) ≤ (p : ℤ) * q := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  -- the cable and the torus knot with their surgeries
  set C := T.torusKnot 0 (p : ℤ) (q : ℤ) 1 one_ne_zero hpq' with hCdef
  have hC : T.IsTorusCurve (p : ℤ) (q : ℤ) C := fun t => by
    rw [hCdef, Tube.torusKnot_apply, one_mul]
  obtain ⟨TC, hTC, hTCo, -⟩ := Tube.exists_isZeroFramed_preservesOrientation_sphere C isOpen_univ
    (Set.subset_univ _)
  obtain ⟨TT, hTT, hTTo⟩ := TorusKnotTube.exists_isZeroFramed_preservesOrientation _ _ hgcd
  have h1 : ∀ i : Fin 1, IsCoprime (![(p : ℤ) * q] i) (![(1 : ℤ)] i) := fun i => by
    rw [Subsingleton.elim i 0]
    exact isCoprime_one_right
  obtain ⟨P, _, _, _, oP, hP⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere TC hTCo h1
  obtain ⟨Q, _, _, _, oQ, hQ⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere TT hTTo h1
  obtain ⟨Φ, hΦ⟩ := diffeomorphic_cable_surgery_torusKnot hT hU hM hN hf hC hTC hP hgcd hTT hQ
  have := hP.1
  have := hQ.1
  have hL : IsLSpace P := isLSpace_of_homeomorph
    (isLSpace_torusKnot_surgery_mul hgcd (by omega) (by omega) hTT hQ) Φ.symm.toHomeomorph
  have e : ∀ k : ℤ, (![k] : Fin 1 → ℤ) = fun _ => k := fun k => funext fun i => by fin_cases i; rfl
  have hY : DehnSurgery.IsKnotFilling TC ((p : ℤ) * q) 1 P :=
    ⟨hTC, oP, by rw [e, e] at hP; exact hP⟩
  -- the companion has polynomial one, and the genus of the cable is the degree of its polynomial
  obtain ⟨Δ, hΔ, -⟩ := Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K
  obtain ⟨ΔC, hΔC, -⟩ := Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement C
  obtain ⟨ΔT, hΔT, -⟩ :=
    Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement (torusKnot (p : ℤ) q hgcd)
  obtain rfl := alexander_eq_one_of_isTorusCurve hT hp (by omega) hgcd hC hpos hY hL hΔ hΔC hΔT
    (gamma_eq_of_integralSurgery_diffeomorphic hTC hTT hP hQ ⟨Φ, hΦ⟩ hΔC hΔT)
  obtain ⟨-, -, d, hd', -, hg⟩ := alexander_shape_of_isLSpace hpos hY hL hΔC
  exact isotopicB_unknot_of_cable_genus hT (by omega) (by omega) hpq hC hΔ hΔC hg hd'.1

/-- A knot whose surgery of slope `p / q`, `q ≥ 2`, is homeomorphic, preserving orientations, to
that of the unknot is isotopic to the unknot: for negative `p` pass to the mirror image. -/
theorem isotopicB_unknot_of_nonIntegralSurgery_homeomorph (hT : T.IsZeroFramed)
    (hU : U.IsZeroFramed) {p q : ℤ} (hpq : IsCoprime p q) (hq : 2 ≤ q)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM)
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![p] ![q] oN)
    (f : M ≃ₜ N) (hf : oM.HomeomorphPreserves oN f) :
    K.IsotopicB unknot.toSphere := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    rcases Int.isUnit_iff.1 (isCoprime_zero_left.1 hpq) with h | h <;> omega
  have hgcd : Nat.Coprime p.natAbs q.natAbs := Int.isCoprime_iff_nat_coprime.1 hpq
  have hqn : ((q.natAbs : ℕ) : ℤ) = q := Int.natAbs_of_nonneg (by omega)
  rcases hp0.lt_or_gt with h | h
  · obtain ⟨T', U', hT', hU', hM', hN', hf'⟩ :=
      exists_mirror_of_homeomorphPreserves hT hU hM hN hf
    have hpn : ((p.natAbs : ℕ) : ℤ) = -p := by omega
    rw [← hpn, ← hqn] at hM' hN'
    exact isotopicB_unknot_mapDiffeo_reflect_iff.1
      (isotopicB_unknot_of_posNonIntegralSurgery_homeomorph hT' hU' (by omega) (by omega) hgcd
        hM' hN' hf')
  · have hpn : ((p.natAbs : ℕ) : ℤ) = p := Int.natAbs_of_nonneg h.le
    rw [← hpn, ← hqn] at hM hN
    exact isotopicB_unknot_of_posNonIntegralSurgery_homeomorph hT hU (by omega) (by omega) hgcd
      hM hN hf

end Knot

end
