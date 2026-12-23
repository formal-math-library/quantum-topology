/-
The certificates of one knot combined, with the decay on a shell.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.CertifiedLevels
import Canon.VolumeConjecture.Modularity.Proofs.Effective.ShellLevel

/-!
# The estimate at large levels from certificates on two balls

The integral is taken over a smaller ball, where the loss is small, and the cover of the plane
stops at a larger one: between the two the decay gives the gap below the value at the saddle.
Covers off a larger ellipsoid need far fewer boxes, and only the tests of the ranges and the
shares depend on the radius.

## Main results

* `VolumeConjecture.ModularityAux.CoreCertificate.check_resize`,
  `VolumeConjecture.ModularityAux.PlaneForm.check_resize`: the tests at another radius.
* `VolumeConjecture.ModularityAux.RegionNumbers.nonvanishing_of_shell`: the join.
-/

noncomputable section

open Complex Matrix Canon Canon.QuantumDilog VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.ModularityAux

variable {n : ℕ} {D : DilogData n} {S : SaddleData n} {P : PlaneData n}

/-- A checked certificate with other ranges and shares: only those are tested again. -/
theorem CoreCertificate.check_resize {C C' : CoreCertificate n D.numTerms}
    (hC : C.check S P = true)
    (hforms : (C'.basis, C'.value, C'.error, C'.hessRe, C'.hessIm, C'.quadRe, C'.quadIm, C'.cubic,
        C'.cubicErr) =
      (C.basis, C.value, C.error, C.hessRe, C.hessIm, C.quadRe, C.quadIm, C.cubic, C.cubicErr))
    (hterm : decide (∀ j, C'.termTest S P j = true) = true) (hshare : C'.shareTest S P = true) :
    C'.check S P = true := by
  obtain ⟨⟩ := C
  obtain ⟨⟩ := C'
  simp only [Prod.mk.injEq] at hforms
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hforms
  simp only [CoreCertificate.check, Bool.and_eq_true] at hC ⊢
  exact ⟨⟨⟨hC.1.1.1, hterm⟩, hC.1.2⟩, hshare⟩

/-- A checked quadratic bound with other shares on another ball: the forms are not tested
again. -/
theorem PlaneForm.check_resize {C C' : CoreCertificate n D.numTerms}
    {F F' : PlaneForm n D.numTerms} (hF : F.check C S P = true)
    (hforms : (C'.basis, C'.value, C'.error, F'.cubic, F'.cubicErr, F'.quartic) =
      (C.basis, C.value, C.error, F.cubic, F.cubicErr, F.quartic))
    (hshare : 0 < F'.share) (hrest : decide (∀ j, F'.remainderTest C' S P j = true) = true)
    (hschur : DilogData.schurPos n (F'.intEntry C' P) = true) :
    F'.check C' S P = true := by
  obtain ⟨⟩ := C
  obtain ⟨⟩ := C'
  obtain ⟨⟩ := F
  obtain ⟨⟩ := F'
  simp only [Prod.mk.injEq] at hforms
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hforms
  simp only [PlaneForm.check, Bool.and_eq_true] at hF ⊢
  exact ⟨⟨⟨⟨decide_eq_true hshare, hrest⟩, hF.1.1.2⟩, hF.1.2⟩, hschur⟩

namespace RegionNumbers

variable {X : RegionNumbers n D.numTerms} {Q : PlaneProgram}
  {pieces : ℕ} {C C' : CoreCertificate n D.numTerms} {F F' : PlaneForm n D.numTerms}
  {u : ℂ}

/-- **The sum and the twist from the level of the budget on, with a shell.**  `C` carries the
integral and `C'`, on the same basis and a larger ball, the decay up to the cover. -/
theorem nonvanishing_of_shell (hu : S.root.IsRoot u) (hS : S.check D = true)
    (hD : HasRootPhase D) (hX : X.check D = true) (ht : Tested D X Q pieces)
    (hC : C.check S X.cert.plane = true) (hF : F.check C S X.cert.plane = true)
    (hC' : C'.check S X.cert.plane = true) (hF' : F'.check C' S X.cert.plane = true)
    (hbasis : C'.basis = C.basis) (hsaddle : X.cert.plane.saddleTest S = true)
    (hregion : C'.regionTest D X.cert = true) (hR : 0 ≤ C.radiusSq ∧ C.radiusSq ≤ C'.radiusSq)
    (hshell : X.cert.shellTest C'.decay C.radiusSq = true) (hcore : coreTest D X C S = true) :
    ∀ N : ℕ, X.budget.level ≤ N → sumAt D N (root N) ≠ 0 ∧
      cuspTwist D N (exp (2 * π * I / N)) (fun i => exp (2 * π * I * S.point u i / N)) ≠ 0 := by
  simp only [coreTest, Bool.and_eq_true, decide_eq_true_eq] at hcore
  obtain ⟨⟨⟨⟨hn, h32⟩, hlevel⟩, hB⟩, hK⟩ := hcore
  set x₀ : Fin n → ℝ := fun k => (S.point u k).re
  set v : Fin n → ℝ := fun k => (S.point u k).im
  have hz : complexPoint x₀ v = S.point u := funext fun i => by
    simp [x₀, v, complexPoint_apply, Complex.re_add_im]
  have hP := PlaneData.fits_point hu hS hsaddle
  have hB' : C'.basisMatrix = C.basisMatrix := by
    unfold CoreCertificate.basisMatrix
    rw [hbasis]
  have hin := CoreCertificate.planeEllipsoid_subset_innerSet (x₀ := x₀) hP hregion
  have hsub := CoreCertificate.core_subset_planeEllipsoid (x₀ := x₀)
    (show (Matrix.of C'.basis).det ≠ 0 by rwa [hbasis]) hregion
  have hdecay := fun (w : Fin n → ℝ) (hw : sqSum w ≤ (C'.radiusSq : ℝ)) =>
    PlaneForm.potential_le (x₀ := x₀) (v := v) hu hS hC' hF' hz
      (fun q => by rw [hz]; exact SaddleData.lineDeriv_eq_zero hu hS q) (w := w) hw
  rw [hB'] at hin hsub hdecay
  have hI : CoreLevel D X x₀ v (planeEllipsoid x₀ C.basisMatrix C.radiusSq) :=
    ⟨⟨0, by simpa [sqSum] using hR.1, by simp⟩,
      fun x hx hx' => PlaneCertificate.plane_le_of_shell ht.valid ht.program hP ht.far
        (PlaneCertificate.value_le ht.valid hP ht.value) hshell hsub hdecay hx hx',
      (Set.image_mono fun w hw => le_trans (show sqSum w ≤ (C.radiusSq : ℝ) from hw)
        (Rat.cast_le.2 hR.2)).trans hin,
      measurableSet_planeEllipsoid,
      fun N hN => CoreCertificate.le_re_setIntegral_core hn hu hS hC hF h32 hB hK
        (hlevel.trans hN)⟩
  intro N hN
  refine ⟨sumAt_root_ne_zero hX ht.bounded hP hD hI hN, ?_⟩
  have h := cuspTwist_root_ne_zero hX ht.bounded hP hD hI hN
  rw [hz] at h
  exact h

end RegionNumbers

end VolumeConjecture.ModularityAux

end
