/-
The certificates of one knot combined.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.CoreIntegral
import Canon.VolumeConjecture.Modularity.Proofs.Effective.RegionCertificate

/-!
# The estimate at large levels from the certificates

The numbers over the region, the tests of the plane certificate and the certificates of the core
give that neither the sum at `exp (2πi / N)` nor the twist at the saddle vanishes from the level of
the budget on.  An instance is then data with decidable comparisons.

## Main definitions

* `VolumeConjecture.ModularityAux.RegionNumbers.coreTest`: the budget against the core.

## Main results

* `VolumeConjecture.ModularityAux.RegionNumbers.nonvanishing_of_certificates`: the join.
-/

noncomputable section

open Complex Canon Canon.QuantumDilog VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.ModularityAux.RegionNumbers

variable {n : ℕ} {D : DilogData n} {X : RegionNumbers n D.numTerms}

/-- The core certificate serves the budget: it holds from an earlier level with a larger
constant, over a basis. -/
def coreTest (D : DilogData n) (X : RegionNumbers n D.numTerms)
    (C : CoreCertificate n D.numTerms) (S : SaddleData n) : Bool :=
  decide (0 < n) && decide (32 ≤ C.level) && decide (C.level ≤ X.budget.level) &&
    decide ((Matrix.of C.basis).det ≠ 0) &&
    decide (X.budget.core ≤ |(Matrix.of C.basis).det| * (1 - C.lossUpper S X.cert.plane))

variable {Q : PlaneProgram} {pieces : ℕ} {C : CoreCertificate n D.numTerms}
  {F : PlaneForm n D.numTerms} {S : SaddleData n} {u : ℂ}

/-- **The sum and the twist from the level of the budget on.** -/
theorem nonvanishing_of_certificates (hu : S.root.IsRoot u) (hS : S.check D = true)
    (hD : HasRootPhase D) (hX : X.check D = true) (ht : Tested D X Q pieces)
    (hC : C.check S X.cert.plane = true) (hF : F.check C S X.cert.plane = true)
    (hsaddle : X.cert.plane.saddleTest S = true) (hregion : C.regionTest D X.cert = true)
    (hcore : coreTest D X C S = true) :
    ∀ N : ℕ, X.budget.level ≤ N → sumAt D N (root N) ≠ 0 ∧
      cuspTwist D N (exp (2 * π * I / N)) (fun i => exp (2 * π * I * S.point u i / N)) ≠ 0 := by
  simp only [coreTest, Bool.and_eq_true, decide_eq_true_eq] at hcore
  obtain ⟨⟨⟨⟨hn, h32⟩, hlevel⟩, hB⟩, hK⟩ := hcore
  set x₀ : Fin n → ℝ := fun k => (S.point u k).re
  set v : Fin n → ℝ := fun k => (S.point u k).im
  have hz : complexPoint x₀ v = S.point u := funext fun i => by
    simp [x₀, v, complexPoint_apply, Complex.re_add_im]
  have hP := PlaneData.fits_point hu hS hsaddle
  have hG := CoreCertificate.core_subset_planeEllipsoid (x₀ := x₀) hB hregion
  have hI : CoreLevel D X x₀ v (planeEllipsoid x₀ C.basisMatrix C.radiusSq) :=
    ⟨hG (by simp [PlaneCertificate.core, sq_nonneg]),
      fun x hx hx' => (PlaneCertificate.far_le ht.valid ht.program hP ht.far hx
        fun h => hx' (hG h)).trans (by linarith [PlaneCertificate.value_le ht.valid hP ht.value]),
      CoreCertificate.planeEllipsoid_subset_innerSet hP hregion, measurableSet_planeEllipsoid,
      fun N hN => CoreCertificate.le_re_setIntegral_core hn hu hS hC hF h32 hB hK
        (hlevel.trans hN)⟩
  intro N hN
  refine ⟨sumAt_root_ne_zero hX ht.bounded hP hD hI hN, ?_⟩
  have h := cuspTwist_root_ne_zero hX ht.bounded hP hD hI hN
  rw [hz] at h
  exact h

end VolumeConjecture.ModularityAux.RegionNumbers

end
