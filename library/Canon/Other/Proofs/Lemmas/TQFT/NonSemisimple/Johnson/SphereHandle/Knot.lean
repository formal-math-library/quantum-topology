import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.CoreLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.TubeSystem
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SliceSurgery.BoxTube

/-!
# The unknot in the middle slice of a box in space

The unit circle of the middle slice of a box in space, with the tube of the box round it, is a
knot whose tube realises the framing zero: the disc of the slice misses the longitude.

## Main definitions

* `Canon.SphereHandle.boxTube`, `Canon.SphereHandle.boxKnot`

## Main results

* `Canon.SphereHandle.hasTubeFramings_boxKnot`, `Canon.SphereHandle.framingNumber_boxKnot`
* `Canon.SphereHandle.exists_surgery_boxKnot`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.SphereHandle

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {Φ : E3 → E3}

/-- The tube of the box round the unit circle of its middle slice. -/
def boxTube (Φ : E3 → E3) : Fin 1 → ℝ × ℂ → E3 := fun _ p ↦ Φ (SliceBox.tube p)

theorem isTubeSystem_boxTube (hΦ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ) (hinj : Injective Φ) :
    IsTubeSystem (boxTube Φ) :=
  SliceBox.isTubeSystem_single.comp (U := univ) (fun _ _ ↦ trivial) (fun x _ ↦ hΦ x) hinj.injOn

/-- The unit circle of the middle slice, framed towards the longitude of its tube. -/
def boxKnot (hΦ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ) (hinj : Injective Φ) : SpatialFramedLink :=
  ⟨(isTubeSystem_boxTube hΦ hinj).coreLink, Link.tubeVector (boxTube Φ),
    (isTubeSystem_boxTube hΦ hinj).isOpenTubeFamily.isFraming_tubeVector⟩

/-- The longitude of the tube does not link the circle. -/
theorem hasTubeFramings_zero (hΦ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ) (hinj : Injective Φ) :
    (boxKnot hΦ hinj).toLink.HasTubeFramings (boxTube Φ) 0 := by
  set h := (isTubeSystem_boxTube hΦ hinj).isOpenTubeFamily
  refine ⟨h, fun i ↦ ?_⟩
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
  have hd : AreDisjointLoops ((boxKnot hΦ hinj).curve (0 : Fin 1))
      fun t ↦ boxTube Φ 0 (t, 1) := by
    exact h.areDisjointLoops (0 : Fin 1) (c := 1) one_ne_zero
  refine ⟨hd, linkingNumber_eq_of_eq_intCast _ ?_⟩
  set c : ℝ → E3 := fun t ↦ SliceBox.tube (t, 0)
  have hc : ContDiff ℝ ∞ c :=
    (SliceBox.isTubeSystem_single.contDiff 0).comp (contDiff_id.prodMk contDiff_const)
  have hΦ' : ContDiff ℝ ∞ Φ := contMDiff_iff_contDiff.1 hΦ.contMDiff
  let Γ : unitInterval → ℝ → E3 := fun u t ↦ Φ ((u : ℝ) • c t)
  have hderiv : ∀ (u : unitInterval) t, deriv (Γ u) t =
      fderiv ℝ Φ ((u : ℝ) • c t) ((u : ℝ) • deriv c t) := fun u t ↦
    ((hΦ'.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hc.differentiable (by simp) t).hasDerivAt.const_smul (u : ℝ))).deriv
  have hu : Continuous fun q : unitInterval × ℝ ↦ (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hsm : ∀ u, ContDiff ℝ 1 (Γ u) := fun u ↦
    (hΦ'.comp (hc.const_smul (u : ℝ))).of_le (by simp)
  have hne : ∀ (u : unitInterval) s t, Γ u s ≠ boxTube Φ 0 (t, 1) := fun u s t e ↦ by
    have e' := congrArg (fun y : E3 ↦ y 1 ^ 2 + y 2 ^ 2) (hinj e)
    have hw : 0 < (squeeze (1 / 2) (1 : ℂ)).re := by
      rw [squeeze_eq (by norm_num)]
      simp
    simp only [c, SliceBox.tube, squeeze_zero, PiLp.smul_apply, smul_eq_mul, mul_pow,
      ← mul_add, SliceBox.sq_add_sq_cylinder, Complex.zero_re, add_zero, one_pow, mul_one] at e'
    nlinarith [u.2.1, u.2.2]
  have key := gaussLinkingIntegral_eq_of_homotopy (Γ := Γ)
    (Δ := fun _ t ↦ boxTube Φ 0 (t, 1))
    (hΦ'.continuous.comp (hu.smul (hc.continuous.comp continuous_snd)))
    ((continuous_congr fun q : unitInterval × ℝ ↦ hderiv q.1 q.2).2
      (((hΦ'.continuous_fderiv (by simp)).comp (hu.smul
        (hc.continuous.comp continuous_snd))).clm_apply
        (hu.smul ((hc.continuous_deriv (by simp)).comp continuous_snd))))
    (hd.contDiff_right.continuous.comp continuous_snd)
    ((hd.contDiff_right.continuous_deriv le_rfl).comp continuous_snd)
    (fun u ↦ ⟨hsm u, hd.contDiff_right, fun t ↦ by
      show Φ ((u : ℝ) • c (t + 1)) = Φ ((u : ℝ) • c t)
      rw [show c (t + 1) = c t from SliceBox.isTubeSystem_single.periodic 0 t 0],
      hd.periodic_right, hne u⟩) 1 0
  rw [show (boxKnot hΦ hinj).curve (0 : Fin 1) = Γ 1 by funext t; simp [Γ, c]; rfl, key,
    show Γ 0 = fun _ ↦ Φ 0 by funext t; simp [Γ]]
  simp [gaussLinkingIntegral, Matrix.det_fin_three]
  exact Int.cast_zero.symm

/-- The knot has framing number zero. -/
theorem framingNumber_boxKnot (hΦ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ) (hinj : Injective Φ) :
    (boxKnot hΦ hinj).framingNumber = 0 :=
  funext fun i ↦ (boxKnot hΦ hinj).framingNumber_eq_of_hasPushOffLinking i
    ((hasTubeFramings_zero hΦ hinj).hasPushOffLinking i)

/-- The tube of the box realises the framing of the knot. -/
theorem hasTubeFramings_boxKnot (hΦ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ) (hinj : Injective Φ) :
    (boxKnot hΦ hinj).toLink.HasTubeFramings (boxTube Φ) (boxKnot hΦ hinj).framingNumber := by
  rw [framingNumber_boxKnot]
  exact hasTubeFramings_zero hΦ hinj

/-- The circle of the middle slice lies on the cores of the tube read in the sphere. -/
theorem tubeCores_boxTube (hΦ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ) (hinj : Injective Φ) :
    tubeCores (fun (_ : Fin 1) p ↦ toSphereThree (Φ (SliceBox.tube p))) =
      (boxKnot hΦ hinj).toLink.sphereImage :=
  (isTubeSystem_boxTube hΦ hinj).isOpenTubeFamily.tubeCores_toSphereThree

/-- Surgery of the sphere along the tube exists, as an exchange and as a gluing on the knot. -/
theorem exists_surgery_boxKnot (hΦ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ) (hinj : Injective Φ) :
    ∃ (N : ClosedOrientedManifold 3) (σ : Fin 1 → ℝ × ℂ → N.carrier)
      (ψ : SphereThree → N.carrier),
      IsSurgeryExchange (ManifoldOrientation.sphere 3) N.orientation
        (fun _ p ↦ toSphereThree (Φ (SliceBox.tube p))) σ ψ ∧
      (boxKnot hΦ hinj).toLink.IsSurgeryGluing N.orientation (boxTube Φ) ψ σ := by
  have h := (isTubeSystem_boxTube hΦ hinj).isOpenTubeFamily
  obtain ⟨N, σ, ψ, g⟩ :=
    h.isTubeSystem_toSphereThree.exists_isSurgeryExchange (ManifoldOrientation.sphere 3)
  exact ⟨N, σ, ψ, g, h.isSurgeryGluing_of_isSurgeryExchange g⟩

end Canon.SphereHandle

end
