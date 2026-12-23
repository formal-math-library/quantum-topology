/-
Deformed gauges pulled back from the fillings of the figure-eight knot.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.ConjugateEquivariant
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.FillingGauge
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.GaugeIndependence
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.FilledGauge
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.StripSign

/-!
# Deformed gauges from the fillings

Let `D` carry the universal cover of the figure-eight knot complement onto that of the surgery of
slope `p` off the translates of the core, equivariantly for a map `ρ` onto the group of a complete
structure that kills the slope.  A gauge of the structure that is triangular on a tube about the
core pulls back along `D`, after a constant matrix and possibly the entrywise conjugation, to a
deformed gauge at the filling parameter, with `p U + W = 0` and the integral of any gauge of the
structure up to periods.

## Main results

* `WRT.FigureEightAsymptotics.exists_isStripGauge_of_fillingMap`: the pulled back gauge.
-/

noncomputable section

open MeasureTheory Set Matrix
open scoped Manifold ContDiff MatrixGroups Real ComplexConjugate

namespace WRT.FigureEightAsymptotics

open Canon.UpperHalfSpace3.FigureEight
open Canon.UpperHalfSpace3.FigureEight.Surgery (strip meridian)
open Hyperbolic Hyperbolic.UpperHalfSpace
open VolumeConjecture.Expansion

/-- A cusp shift in the first model moves the points by a translation. -/
theorem otherElement_symm_cuspShift_smul (n j : ℤ) (q : UpperHalfSpace) :
    otherElement.symm (toGroup (cuspShift n j)) • q =
      Hyperbolic.translation (n + j * (2 * Real.sqrt 3 * Complex.I)) q := by
  rw [← cuspTranslation_one, ← coe_otherElement_symm_cuspShift]
  rfl

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p : ℤ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- **The pulled back gauge of a filling**: from an equivariant map off the core that kills the
slope, every gauge of the structure has the integral, up to periods, of a deformed gauge at the
filling parameter with the branches `(a, -p a)`. -/
theorem exists_isStripGauge_of_fillingMap (hK : K.IsotopicB Knot.figureEight.toSphere)
    (hM : Kirby.IsSurgery ⟨K, fun _ => p⟩ M oM) (hp : 5 ≤ |p|) {S : CompleteStructure M}
    {ρ : complementGroup →* S.Γ} (hρ : Function.Surjective ρ)
    (hslope : ρ (otherElement.symm (toGroup (cuspShift p (-1)))) = 1)
    {D : UpperHalfSpace → UpperHalfSpace} (hD : ContDiffOn ℝ ∞ (mapCoords D) {y | 0 < y.2})
    (hdet : ∀ y : ℂ × ℝ, 0 < y.2 → 0 < (fderiv ℝ (mapCoords D) y).det)
    (hDe : ∀ (x : complementGroup) q, D (x • q) = ρ x • D q)
    (hDsep : ∀ q q' (γ : S.Γ), γ • D q = D q' → ∃ x : complementGroup, x • q = q')
    {C : Set UpperHalfSpace} (hC : IsCompact C) {A₀ : S.Γ}
    (hsep : ∀ δ : S.Γ, ∀ q ∈ C, δ • q ∈ C → δ ∈ Subgroup.zpowers A₀)
    (hcov : ∀ q, (∀ (γ : S.Γ) q', γ • D q' ≠ q) → ∃ γ : S.Γ, γ • q ∈ C)
    (hend : ∀ O, IsOpen O → C ⊆ O →
      ∃ T : ℝ, ∀ q : UpperHalfSpace, T < q.t → ∃ γ : S.Γ, γ • D q ∈ O)
    {F : Set UpperHalfSpace} (hF : IsFundamentalDomain complementGroup F)
    {g : UpperHalfSpace → SL(2, ℂ)} (hg : S.IsGauge g) {F' : Set UpperHalfSpace}
    (hF' : IsFundamentalDomain S.Γ F') :
    ∃ v ∈ strip, ∃ (a : ℤ) (g' : UpperHalfSpace → SL(2, ℂ)),
      -(p : ℂ) * meridian v + 2 * v = 2 * π * Complex.I ∧
      IsStripGauge v (meridianPeriod a v) (longitudePeriod (-p * a) v) g' ∧
      chernSimonsIntegral g F' - chernSimonsIntegral g' F ∈ periodGroup := by
  obtain ⟨L, hL⟩ := exists_lift hK hM hp S
  have := compactSpace_surgery hK hM
  obtain ⟨S₀, hS₀, -⟩ := exists_completeStructure_complementGroup
  have : Countable complementGroup := hS₀ ▸ countable_group S₀
  obtain ⟨F₀, hm₀, hF₀⟩ : ∃ F₀ : Set UpperHalfSpace, MeasurableSet F₀ ∧
      ∀ q, ∃! x : complementGroup, x • q ∈ F₀ := by
    rw [← hS₀]
    exact exists_measurableSet_existsUnique S₀
  -- the holonomy of the filling shapes, up to an isometry
  obtain ⟨v, hv, heq, h, hh⟩ := exists_conj_ofStrip_holonomy hK hM hp S
    (ρ.comp otherElement.symm.toMonoidHom) (hρ.comp otherElement.symm.surjective) hslope
  have hhol : ∀ x : complementGroup, (ρ x).1 = h * stripHolonomy v x * h⁻¹ := fun x => by
    have e := hh (otherElement x)
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at e
    exact e
  obtain ⟨A, τ, hτ, hAτ, hmap⟩ := exists_map_conj h
  have hLσ : ∀ x : complementGroup,
      moebius (SpecialLinearGroup.map τ (A * L (ρ x) * A⁻¹)) = stripHolonomy v x := fun x => by
    rw [hAτ, hL, hhol]
    group
  -- the eigenline of the meridian
  set m := otherElement.symm (toGroup (cuspShift 1 0)) with hm_def
  set m' := otherElement.symm (toGroup (cuspShift 0 (-1))) with hm'_def
  set X := A * L (ρ m) * A⁻¹ with hX
  set eu := Complex.exp (meridian v / 2) with heu
  obtain ⟨s, hs, hXm⟩ : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧
      (SpecialLinearGroup.map τ X : Matrix (Fin 2) (Fin 2) ℂ) = s • !![eu, 1; 0, eu⁻¹] := by
    have e := hLσ m
    rw [← moebius_stripLift hv, hm_def, MulEquiv.apply_symm_apply] at e
    rcases eq_or_eq_neg_of_moebius_eq e with e | e
    · exact ⟨1, .inl rfl, by rw [one_smul, hX, e, ← stripLift_meridian hv]⟩
    · exact ⟨-1, .inr rfl, by rw [neg_one_smul, hX, e, ← stripLift_meridian hv]; rfl⟩
  have hX10 : X 1 0 = 0 := by
    have e := congrFun (congrFun hXm 1) 0
    simpa using e
  have hτX : τ (X 0 0) = s * eu := by
    have e := congrFun (congrFun hXm 0) 0
    simpa using e
  have hm1 : ρ m ≠ 1 := fun e => by
    have e01 := congrFun (congrFun hXm 0) 1
    rw [hX, e, map_one, mul_one, mul_inv_cancel] at e01
    rcases hs with rfl | rfl <;> simp at e01
  have hb : (L (ρ m) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![(A⁻¹ 0 0 : ℂ), A⁻¹ 1 0] =
      X 0 0 • ![(A⁻¹ 0 0 : ℂ), A⁻¹ 1 0] := by
    have e' : L (ρ m) * A⁻¹ = A⁻¹ * X := by
      rw [hX, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
    have e : (L (ρ m) : Matrix (Fin 2) (Fin 2) ℂ) * ((A⁻¹ : SL(2, ℂ)) : Matrix _ _ ℂ) =
        ((A⁻¹ : SL(2, ℂ)) : Matrix _ _ ℂ) * (X : Matrix (Fin 2) (Fin 2) ℂ) :=
      congrArg Subtype.val e'
    have e0 := congrFun (congrFun e 0) 0
    have e1 := congrFun (congrFun e 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hX10] at e0 e1
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    · linear_combination e0
    · linear_combination e1
  -- the gauge on the tube, pulled back
  obtain ⟨g₂, T, l, U, W, hg₂, hge, hsm, hT, hl, htri, hper, hU, hker, hint⟩ :=
    exists_filledGauge hL
      (fun γ hγ => MonoidHom.mem_range.1 (complementGroup_le_orientationPreserving hγ))
      hD hdet hDe hDsep hC hsep hcov hend
      (otherElement_symm_cuspShift_smul 1 0) (otherElement_symm_cuspShift_smul 0 (-1))
      hm1 hb hm₀ hF₀
  obtain ⟨hsmooth, hre⟩ := hmap _ hsm
  -- the periods
  have hUW : (p : ℂ) * U + W = 0 := by
    have e : m ^ p * m' ^ (1 : ℤ) = otherElement.symm (toGroup (cuspShift p (-1))) := by
      rw [_root_.zpow_one, hm_def, hm'_def, ← map_zpow, ← map_mul, toGroup_cuspShift_eq p (-1),
        toGroup_cuspShift_eq 0 (-1), _root_.zpow_zero, one_mul]
    have := hker p 1 (by rw [e]; exact hslope)
    simpa using this
  have hexpτ : ∀ z : ℂ, Complex.exp (τ z) = τ (Complex.exp z) := fun z => by
    rcases hτ with rfl | rfl
    · rfl
    · exact Complex.exp_conj z
  obtain ⟨a, ha⟩ : ∃ a : ℤ, τ U = meridianPeriod a v := by
    have e : Complex.exp (2 * (τ U - meridian v / 2)) = 1 := by
      rw [two_mul, Complex.exp_add, Complex.exp_sub, hexpτ, hU, hτX, ← heu,
        mul_div_assoc, div_self (Complex.exp_ne_zero _)]
      rcases hs with rfl | rfl <;> simp
    obtain ⟨a, ha⟩ := Complex.exp_eq_one_iff.1 e
    exact ⟨a, by rw [meridianPeriod]; linear_combination ha / 2⟩
  have hW : τ W = longitudePeriod (-p * a) v := by
    have e := congrArg τ hUW
    rw [map_add, map_mul, map_intCast, map_zero, ha, meridianPeriod] at e
    rw [longitudePeriod]
    push_cast
    linear_combination e + heq / 2
  refine ⟨v, hv, a, fun q => SpecialLinearGroup.map τ (A * g₂ (D q)), heq,
    ⟨hsmooth, fun x q => ?_, T, fun y => τ (l y), hT, ?_, fun q hq => ?_, fun y hy => ?_⟩, ?_⟩
  · beta_reduce
    rw [← hLσ x, ← map_mul moebius, ← map_mul, hDe, hge]
    group
  · rcases hτ with rfl | rfl
    · exact hl
    · exact Complex.conjCLE.contDiff.comp_contDiffOn hl
  · obtain ⟨h10, h00⟩ := htri q hq
    rw [inv_inv] at h10 h00
    show τ _ = 0 ∧ τ _ = Complex.exp (τ (l (q.z, q.t)))
    rw [h10, h00, map_zero, hexpτ]
    exact ⟨rfl, rfl⟩
  · obtain ⟨e1, e2⟩ := hper y hy
    refine ⟨?_, ?_⟩
    · rw [← ha, ← map_add, ← e1]
      simp
    · rw [← hW, ← map_add, ← e2]
      simp [sub_eq_add_neg]
  · obtain ⟨k, hk⟩ := exists_int_re_chernSimonsIntegral_sub hg₂ hg hF' hF'
    refine mem_periodGroup.2 ⟨k, ?_⟩
    rw [Complex.sub_re, hre F, hint F F' hF hF']
    exact hk

end WRT.FigureEightAsymptotics

end
