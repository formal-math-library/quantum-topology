/-
The Chern–Simons invariant of the reversed orientation.
-/
import Canon.Lemmas.Hyperbolic.CommutingPair
import Canon.Lemmas.Hyperbolic.ConjugateModel
import Canon.Lemmas.Hyperbolic.IsometryClassification
import Canon.Lemmas.Hyperbolic.ParabolicPair
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Covariance
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Transport
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The Chern–Simons invariant of the reversed orientation

Conjugating by the reflection `(z, t) ↦ (conj z, t)` turns a positive structure into one positive
for the opposite orientation and a gauge `g` into `p ↦ conj (g (conj p))`; the integral of the
form becomes minus its conjugate.  So `c` becomes `-c`.

## Main results

* `VolumeConjecture.Expansion.isChernSimonsInvariant_neg`
* `VolumeConjecture.Expansion.isChernSimonsInvariant_neg_of_reverses`
-/

noncomputable section

open scoped Manifold ContDiff MatrixGroups Real
open MeasureTheory ComplexConjugate Hyperbolic

namespace VolumeConjecture.Expansion

/-- Complex conjugation of the horizontal coordinate. -/
def reflectCoords : (ℂ × ℝ) ≃L[ℝ] (ℂ × ℝ) :=
  Complex.conjCLE.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

/-- Entrywise conjugation of the values of a gauge. -/
def conjMatrixEntries : (Fin 2 → Fin 2 → ℂ) ≃L[ℝ] (Fin 2 → Fin 2 → ℂ) :=
  ContinuousLinearEquiv.piCongrRight fun _ =>
    ContinuousLinearEquiv.piCongrRight fun _ => Complex.conjCLE

/-- The gauge conjugated by the reflection. -/
def reflectGauge (g : UpperHalfSpace → SL(2, ℂ)) (p : UpperHalfSpace) : SL(2, ℂ) :=
  Matrix.SpecialLinearGroup.map (starRingEnd ℂ) (g (reflection p))

variable {X : Type*} [TopologicalSpace X]

/-- The reflection is an involution. -/
theorem reflection_apply_reflection (p : UpperHalfSpace) : reflection (reflection p) = p :=
  DFunLike.congr_fun reflection_mul_reflection p

/-- Conjugation by the reflection, applied to a point. -/
theorem conjReflection_apply (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p : UpperHalfSpace) :
    (MulAut.conj reflection).toMonoidHom γ p = reflection (γ (reflection p)) := by
  show (reflection * γ * reflection⁻¹) p = _
  rw [Hyperbolic.reflection_inv]
  rfl

/-- The orbit space of the conjugated group is the orbit space. -/
def reflectOrbits (S : CompleteStructure X) :
    MulAction.orbitRel.Quotient S.Γ UpperHalfSpace ≃ₜ
      MulAction.orbitRel.Quotient (S.conjugate reflection).Γ UpperHalfSpace :=
  Homeomorph.Quotient.congr reflection.toHomeomorph fun p q => by
    rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply]
    constructor
    · rintro ⟨⟨γ, hγ⟩, rfl⟩
      exact ⟨⟨_, Subgroup.mem_map_of_mem _ hγ⟩, (conjReflection_apply γ _).trans
        (congrArg (fun u => reflection (γ u)) (reflection_apply_reflection q))⟩
    · rintro ⟨⟨_, γ, hγ, rfl⟩, h⟩
      have h' : reflection (γ q) = reflection p := by
        have h₁ := (conjReflection_apply γ (reflection q)).symm
        rw [reflection_apply_reflection] at h₁
        exact h₁.trans h
      exact ⟨⟨γ, hγ⟩, reflection.injective h'⟩

/-- The structure conjugated by the reflection. -/
def reflectStructure (S : CompleteStructure X) : CompleteStructure X :=
  (S.conjugate reflection).transport (S.homeomorph.trans (reflectOrbits S))

/-- The projection of the conjugated structure. -/
theorem reflectStructure_proj (S : CompleteStructure X) (p : UpperHalfSpace) :
    (reflectStructure S).proj p = S.proj (reflection p) := by
  refine (reflectStructure S).homeomorph.symm_apply_eq.2 ?_
  show Quotient.mk _ p = reflectOrbits S (S.homeomorph (S.proj (reflection p)))
  rw [CompleteStructure.proj, Homeomorph.apply_symm_apply]
  show _ = Quotient.mk _ (reflection (reflection p))
  rw [reflection_apply_reflection]

/-- The conjugated structure has the same volume. -/
theorem reflectStructure_volume (S : CompleteStructure X) :
    (reflectStructure S).volume = S.volume :=
  (CompleteStructure.transport_volume _ _).trans (S.conjugate_volume reflection)

/-- The image of a fundamental domain is one of the conjugated group. -/
theorem isFundamentalDomain_reflect (S : CompleteStructure X) {F : Set UpperHalfSpace}
    (hF : IsFundamentalDomain S.Γ F) :
    IsFundamentalDomain (reflectStructure S).Γ (reflection '' F) :=
  hF.image_of_equiv reflection.toEquiv
    (UpperHalfSpace.measurePreserving_isometryEquiv reflection.symm).quasiMeasurePreserving
    ((MulAut.conj reflection).subgroupMap S.Γ).symm.toEquiv fun γ q => by
    obtain ⟨γ, rfl⟩ := ((MulAut.conj reflection).subgroupMap S.Γ).surjective γ
    show reflection (((MulAut.conj reflection).subgroupMap S.Γ).symm _ • q) = _
    rw [MulEquiv.symm_apply_apply]
    exact (congrArg (fun u => reflection (γ.1 u)) (reflection_apply_reflection q).symm).trans
      (conjReflection_apply γ.1 (reflection q)).symm

/-- The entries of the gauge conjugated entrywise. -/
theorem gaugeEntries_map_conj (g : UpperHalfSpace → SL(2, ℂ)) :
    gaugeEntries (fun p => Matrix.SpecialLinearGroup.map (starRingEnd ℂ) (g p)) =
      conjMatrixEntries ∘ gaugeEntries g := by
  funext y i j
  show _ = conj (gaugeEntries g y i j)
  by_cases hy : 0 < y.2
  · simp only [gaugeEntries, dif_pos hy]
    rfl
  · simp [gaugeEntries, hy]

/-- Entrywise conjugation of the gauge conjugates the density. -/
theorem chernSimonsDensity_conj (g : UpperHalfSpace → SL(2, ℂ)) (x : ℂ × ℝ) :
    chernSimonsDensity (fun p => Matrix.SpecialLinearGroup.map (starRingEnd ℂ) (g p)) x =
      conj (chernSimonsDensity g x) := by
  set P := Matrix.of (gaugeEntries g x) with hP
  have hinv : ((starRingEnd ℂ).mapMatrix P)⁻¹ = (starRingEnd ℂ).mapMatrix P⁻¹ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two, Ring.inverse_eq_inv]
  have hA : ∀ v, (Matrix.of
      (gaugeEntries (fun p => Matrix.SpecialLinearGroup.map (starRingEnd ℂ) (g p)) x))⁻¹ *
      Matrix.of (fderiv ℝ
        (gaugeEntries fun p => Matrix.SpecialLinearGroup.map (starRingEnd ℂ) (g p)) x v) =
        (starRingEnd ℂ).mapMatrix (P⁻¹ * Matrix.of (fderiv ℝ (gaugeEntries g) x v)) := fun v => by
    rw [map_mul, ← hinv, gaugeEntries_map_conj, ContinuousLinearEquiv.comp_fderiv]
    rfl
  have htr : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      ((starRingEnd ℂ).mapMatrix M).trace = conj M.trace := fun M => by
    simp [Matrix.trace_fin_two]
  simp only [chernSimonsDensity, hA, ← map_mul, ← map_sub, htr]
  simp [map_ofNat, hP]

/-- The entries of a gauge composed with the reflection. -/
theorem gaugeEntries_comp_reflection (g : UpperHalfSpace → SL(2, ℂ)) :
    (gaugeEntries fun p => g (reflection p)) = gaugeEntries g ∘ reflectCoords := by
  funext x
  by_cases hx : 0 < x.2
  · simp only [gaugeEntries, Function.comp_apply, dif_pos hx,
      dif_pos (show 0 < (reflectCoords x).2 from hx)]
    rfl
  · simp [gaugeEntries, hx, show ¬ 0 < (reflectCoords x).2 from hx]

/-- The entries of the conjugated gauge. -/
theorem gaugeEntries_reflectGauge (g : UpperHalfSpace → SL(2, ℂ)) :
    gaugeEntries (reflectGauge g) = conjMatrixEntries ∘ gaugeEntries g ∘ reflectCoords := by
  rw [← gaugeEntries_comp_reflection]
  exact gaugeEntries_map_conj fun p => g (reflection p)

/-- The image of a horoball under the reflection. -/
theorem reflection_image_horoball (h : SL(2, ℂ)) :
    reflection '' horoball h = horoball (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) h) := by
  have key : ∀ p, reflection (h • p) =
      Matrix.SpecialLinearGroup.map (starRingEnd ℂ) h • reflection p := fun p => by
    show (reflection * moebius h) p =
      moebius (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) h) (reflection p)
    rw [← reflection_mul_moebius_mul_reflection]
    exact congrArg (fun u => reflection (h • u)) (reflection_apply_reflection p).symm
  ext q
  simp only [horoball, Set.image_image, key, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨p, hp, e⟩ => ⟨reflection p, hp, e⟩, fun ⟨p, hp, e⟩ =>
    ⟨reflection p, hp, by rw [reflection_apply_reflection]; exact e⟩⟩

/-- The conjugated gauge is a gauge of the conjugated structure. -/
theorem isGauge_reflect {S : CompleteStructure X} {g : UpperHalfSpace → SL(2, ℂ)}
    (hg : S.IsGauge g) : (reflectStructure S).IsGauge (reflectGauge g) := by
  obtain ⟨hd, he, K, hK, hB⟩ := hg
  refine ⟨?_, ?_, reflection '' K, hK.image reflection.continuous, fun p hp => ?_⟩
  · rw [gaugeEntries_reflectGauge]
    exact conjMatrixEntries.contDiff.comp_contDiffOn
      (hd.comp reflectCoords.contDiff.contDiffOn fun x hx => hx)
  · rintro _ ⟨γ, hγ, rfl⟩ p
    simp only [reflectGauge, conjReflection_apply, reflection_apply_reflection,
      ← reflection_mul_moebius_mul_reflection, he γ hγ]
    show _ = reflection * γ * reflection⁻¹ * _
    rw [Hyperbolic.reflection_inv]
    simp only [mul_assoc, ← mul_assoc reflection reflection, reflection_mul_reflection, one_mul]
  · obtain ⟨h, hh, hh'⟩ := hB (reflection p) fun γ hγ hmem =>
      hp _ (Subgroup.mem_map_of_mem _ hγ) ⟨_, hmem, (conjReflection_apply γ p).symm⟩
    refine ⟨Matrix.SpecialLinearGroup.map (starRingEnd ℂ) h, ?_, fun q hq => ?_⟩ <;>
      rw [← reflection_image_horoball] at *
    · exact ⟨_, hh, reflection_apply_reflection p⟩
    · obtain ⟨q, hq, rfl⟩ := hq
      rw [reflectGauge, reflection_apply_reflection, ← map_inv, ← map_mul]
      show conj _ = _
      rw [hh' q hq, map_zero]

/-- The reflection of the coordinates reverses the orientation. -/
theorem det_reflectCoords : (reflectCoords : ℂ × ℝ →L[ℝ] ℂ × ℝ).det = -1 := by
  show LinearMap.det ((LinearMap.prodMap Complex.conjAe.toLinearMap LinearMap.id :
      ℂ × ℝ →ₗ[ℝ] ℂ × ℝ)) = -1
  rw [LinearMap.det_prodMap, Complex.det_conjAe, LinearMap.det_id, mul_one]

/-- The density of the conjugated gauge is minus the conjugate of the density. -/
theorem chernSimonsDensity_reflectGauge (g : UpperHalfSpace → SL(2, ℂ)) (x : ℂ × ℝ) :
    chernSimonsDensity (reflectGauge g) x = -conj (chernSimonsDensity g (reflectCoords x)) := by
  have hone : ∀ G, mulLeftEntries (1 : SL(2, ℂ)) G = G := fun G => by
    ext i j
    simp [mulLeftEntries]
  have h := chernSimonsDensity_eq_det_mul (g := g) (h := fun p => g (reflection p)) 1
    (x := x) (x' := reflectCoords x) (reflectCoords : ℂ × ℝ →L[ℝ] ℂ × ℝ)
    ((congrFun (gaugeEntries_comp_reflection g) x).trans (hone _).symm) fun v => by
      rw [hone, gaugeEntries_comp_reflection, ContinuousLinearEquiv.comp_right_fderiv]
      rfl
  refine (chernSimonsDensity_conj (fun p => g (reflection p)) x).trans ?_
  rw [h, det_reflectCoords]
  simp

/-- The integral of the conjugated gauge over the reflected domain. -/
theorem chernSimonsIntegral_reflectGauge (g : UpperHalfSpace → SL(2, ℂ))
    (F : Set UpperHalfSpace) :
    chernSimonsIntegral (reflectGauge g) (reflection '' F) = -conj (chernSimonsIntegral g F) := by
  have hμ : MeasurePreserving (reflectCoords : ℂ × ℝ → ℂ × ℝ) volume volume :=
    Complex.conjLIE.measurePreserving.prod (MeasurePreserving.id _)
  have him : (fun p : UpperHalfSpace => (p.z, p.t)) '' (reflection '' F) =
      reflectCoords '' ((fun p : UpperHalfSpace => (p.z, p.t)) '' F) := by
    rw [Set.image_image, Set.image_image]
    rfl
  rw [chernSimonsIntegral, chernSimonsIntegral, him,
    hμ.setIntegral_image_emb reflectCoords.toHomeomorph.measurableEmbedding]
  simp [chernSimonsDensity_reflectGauge, show ∀ x, reflectCoords (reflectCoords x) = x from
    fun x => by simp [reflectCoords], integral_neg, integral_conj]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- The reflection `(x, y, s) ↦ (x, -y, s)` of the coordinates. -/
def flipMiddle : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 3 => if i = 1 then LinearIsometryEquiv.neg ℝ
    else LinearIsometryEquiv.refl ℝ ℝ).toContinuousLinearEquiv

/-- The coordinates of a reflected point. -/
theorem flipMiddle_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    flipMiddle x i = ![(1 : ℝ), -1, 1] i * x i := by
  fin_cases i <;> simp [flipMiddle]

/-- The conjugated structure is positive for the opposite orientation. -/
theorem isPositive_reflect {S : CompleteStructure M} (h : S.IsPositive o) :
    (reflectStructure S).IsPositive (-o) := by
  have hmat : (flipMiddle.toLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        Matrix.toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (Matrix.diagonal ![(1 : ℝ), -1, 1]) := by
    refine LinearMap.ext fun x => PiLp.ext fun i => ?_
    show flipMiddle x i = _
    rw [flipMiddle_apply]
    fin_cases i <;>
      simp [Matrix.toLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        EuclideanSpace.basisFun_apply]
  have hrev := (Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff flipMiddle).2
    (by rw [hmat, LinearMap.det_toLin]; simp [Matrix.det_diagonal, Fin.prod_univ_three])
  set f : EuclideanSpace ℝ (Fin 3) → M := fun x => S.proj
    (UpperHalfSpace.mk (x 0 + x 1 * Complex.I) (Real.exp (x 2)) (Real.exp_pos _))
  have hf : (fun x : EuclideanSpace ℝ (Fin 3) => (reflectStructure S).proj
      (UpperHalfSpace.mk (x 0 + x 1 * Complex.I) (Real.exp (x 2)) (Real.exp_pos _))) =
        f ∘ flipMiddle := by
    funext x
    rw [reflectStructure_proj]
    exact congrArg S.proj (UpperHalfSpace.ext (by simp [flipMiddle_apply])
      (by simp [flipMiddle_apply]))
  rw [CompleteStructure.IsPositive, hf]
  exact fun x => (Manifold.Orientation.preservesAt_neg_neg_iff.2 (h (flipMiddle x))).comp (hrev x)
    (Virtual.mdifferentiableAt_of_preservesAt (h (flipMiddle x)))
    ((flipMiddle.contDiff (n := 1)).contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero)

/-- **Reversing the orientation changes the sign of the Chern–Simons invariant.** -/
theorem isChernSimonsInvariant_neg {c : ℝ} (h : IsChernSimonsInvariant o c) :
    IsChernSimonsInvariant (-o) (-c) := by
  obtain ⟨⟨S, g, F, h1, h2, h3, h4⟩, hall⟩ := h
  refine ⟨⟨reflectStructure S, reflectGauge g, reflection '' F, isPositive_reflect h1,
    reflectStructure_volume S ▸ h2, isGauge_reflect h3, isFundamentalDomain_reflect S h4⟩,
    fun S' g' F' h1' h2' h3' h4' => ?_⟩
  have hn := hall _ _ _ (Manifold.Orientation.neg_neg o ▸ isPositive_reflect h1')
    (reflectStructure_volume S' ▸ h2') (isGauge_reflect h3') (isFundamentalDomain_reflect S' h4')
  rw [chernSimonsClass, chernSimonsIntegral_reflectGauge] at hn
  rw [chernSimonsClass, AddCircle.coe_neg, hn]
  simp

/-- **A diffeomorphism that reverses orientation changes the sign of the Chern–Simons
invariant.** -/
theorem isChernSimonsInvariant_neg_of_reverses {M' : Type*} [TopologicalSpace M']
    [ChartedSpace H M'] [IsManifold I 1 M'] {o' : Manifold.Orientation I M'}
    (φ : M ≃ₘ^∞⟮I, I⟯ M') (hφ : o.Reverses o' φ) {c : ℝ} (h : IsChernSimonsInvariant o c) :
    IsChernSimonsInvariant o' (-c) := by
  have h' := isChernSimonsInvariant_neg (isChernSimonsInvariant_of_preserves φ hφ h)
  rwa [Manifold.Orientation.neg_neg] at h'

end VolumeConjecture.Expansion

end
