/-
The pullback of a gauge by an equivariant local diffeomorphism.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.GaugeProduct
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.StructureIndependence

/-!
# Pulling a gauge back

A map `D` of hyperbolic space with positive Jacobian in the coordinates `(z, t)` pulls the density
of a gauge back to the density of the composite.  When `D` is equivariant from a group `Γ₀` to a
group `Γ` and separates the orbits of `Γ₀` modulo `Γ`, the integral of an invariant density that
vanishes off the translates of its range is the integral of the pullback over a domain of `Γ₀`.

## Main definitions

* `VolumeConjecture.Expansion.mapCoords`: a map of hyperbolic space in the coordinates.

## Main results

* `VolumeConjecture.Expansion.chernSimonsDensity_comp`
* `VolumeConjecture.Expansion.exists_moved_comp`
* `VolumeConjecture.Expansion.chernSimonsIntegral_comp`
-/

noncomputable section

open MeasureTheory Set Filter Topology Matrix
open scoped MatrixGroups ContDiff

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace
open SpineCalculus.InfinitesimalRigidity (tangentBasis isAddHaarMeasure_volume)

/-- A map of hyperbolic space read in the coordinates `(z, t)`, zero outside the half-space. -/
def mapCoords (D : UpperHalfSpace → UpperHalfSpace) (y : ℂ × ℝ) : ℂ × ℝ :=
  if h : 0 < y.2 then coords (D (UpperHalfSpace.mk y.1 y.2 h)) else 0

/-- At the coordinates of a point the map gives those of its image. -/
theorem mapCoords_coords (D : UpperHalfSpace → UpperHalfSpace) (p : UpperHalfSpace) :
    mapCoords D (coords p) = coords (D p) := by
  rw [mapCoords, dif_pos (show 0 < (coords p).2 from p.t_pos)]
  rfl

/-- The coordinates of the images are in the half-space. -/
theorem mapCoords_pos (D : UpperHalfSpace → UpperHalfSpace) {y : ℂ × ℝ} (hy : 0 < y.2) :
    0 < (mapCoords D y).2 := by
  rw [mapCoords, dif_pos hy]
  exact UpperHalfSpace.t_pos _

variable {g : UpperHalfSpace → SL(2, ℂ)} {D : UpperHalfSpace → UpperHalfSpace}

/-- On the half-space the entries of a composite are the composite of the entries. -/
theorem gaugeEntries_comp {y : ℂ × ℝ} (hy : 0 < y.2) :
    gaugeEntries (fun q => g (D q)) y = gaugeEntries g (mapCoords D y) := by
  have h := mapCoords_pos D hy
  rw [gaugeEntries, dif_pos hy, gaugeEntries, dif_pos h]
  simp only [mapCoords, dif_pos hy]
  rfl

/-- A composite with a smooth map has smooth entries. -/
theorem contDiffOn_gaugeEntries_comp {n : WithTop ℕ∞}
    (hg : ContDiffOn ℝ n (gaugeEntries g) {x | 0 < x.2})
    (hD : ContDiffOn ℝ n (mapCoords D) {x | 0 < x.2}) :
    ContDiffOn ℝ n (gaugeEntries fun q => g (D q)) {x | 0 < x.2} :=
  (hg.comp hD fun _ hy => mapCoords_pos D hy).congr fun _ hy => gaugeEntries_comp hy

/-- **The pullback of the density**: the Jacobian times the density. -/
theorem chernSimonsDensity_comp {y : ℂ × ℝ} (hy : 0 < y.2)
    (hg : DifferentiableAt ℝ (gaugeEntries g) (mapCoords D y))
    (hD : DifferentiableAt ℝ (mapCoords D) y) :
    chernSimonsDensity (fun q => g (D q)) y =
      (fderiv ℝ (mapCoords D) y).det * chernSimonsDensity g (mapCoords D y) := by
  have hone : ∀ G, mulLeftEntries (1 : SL(2, ℂ)) G = G := fun G => by
    ext i j
    simp [mulLeftEntries]
  refine chernSimonsDensity_eq_det_mul 1 _ ((gaugeEntries_comp hy).trans (hone _).symm) fun v => ?_
  rw [hone, ((hg.hasFDerivAt.comp y hD.hasFDerivAt).congr_of_eventuallyEq
    (eventuallyEq_of_mem (isOpen_upperHalf.mem_nhds hy) fun z hz => gaugeEntries_comp hz)).fderiv]
  rfl

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {Γ₀ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {ρ : Γ₀ → S.Γ}

/-- The composite of a gauge with an equivariant continuous map is moved by constants. -/
theorem exists_moved_comp (hor : ∀ γ ∈ Γ₀, ∃ a, moebius a = γ) (hg : S.IsGauge g)
    (hD : Continuous D) (hDe : ∀ (x : Γ₀) p, D (x • p) = ρ x • D p) (x : Γ₀) (p : UpperHalfSpace) :
    ∃ a c : SL(2, ℂ), moebius a = x ∧ ∀ᶠ q in 𝓝 p, g (D q) = c * g (D (moebius a q)) := by
  obtain ⟨a, ha⟩ := hor x x.2
  obtain ⟨b, hb, hev⟩ := exists_moebius_eventually_eq hg (ρ x) (D p)
  refine ⟨a, b⁻¹, ha, ?_⟩
  filter_upwards [hD.continuousAt.eventually hev] with q hq
  rw [hq, show D (moebius a q) = moebius b (D q) by
    rw [ha, hb]
    exact hDe x q]

/-- **The integral of the pullback**: for a gauge whose density vanishes off the translates of the
range of `D`. -/
theorem chernSimonsIntegral_comp [Countable Γ₀] (hg : S.IsGauge g)
    (hor : ∀ γ ∈ Γ₀, ∃ a, moebius a = γ) (hD : ContDiffOn ℝ 1 (mapCoords D) {y | 0 < y.2})
    (hdet : ∀ y : ℂ × ℝ, 0 < y.2 → 0 < (fderiv ℝ (mapCoords D) y).det)
    (hDe : ∀ (x : Γ₀) p, D (x • p) = ρ x • D p)
    (hsep : ∀ p q (γ : S.Γ), γ • D p = D q → ∃ x : Γ₀, x • p = q)
    (hvan : ∀ q, (∀ (γ : S.Γ) p, γ • D p ≠ q) → hyperbolicDensity (chernSimonsDensity g) q = 0)
    {F₀ : Set UpperHalfSpace} (hm₀ : MeasurableSet F₀) (hF₀ : ∀ p, ∃! x : Γ₀, x • p ∈ F₀)
    {F F' : Set UpperHalfSpace} (hF : IsFundamentalDomain Γ₀ F)
    (hF' : IsFundamentalDomain S.Γ F') :
    chernSimonsIntegral (fun q => g (D q)) F = chernSimonsIntegral g F' := by
  have := countable_group S
  have := smulInvariantMeasure_subgroup (Γ := S.Γ)
  have := measurableConstSMul_subgroup (Γ := S.Γ)
  have := smulInvariantMeasure_subgroup (Γ := Γ₀)
  have := measurableConstSMul_subgroup (Γ := Γ₀)
  have hDc : Continuous D := by
    have h := hD.continuousOn.comp_continuous continuous_coords fun p => p.t_pos
    rw [isOpenEmbedding_coords.isInducing.continuous_iff]
    exact h.congr fun p => mapCoords_coords D p
  have h1 : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hinj : InjOn D F₀ := fun p hp q hq h => by
    obtain ⟨x, rfl⟩ := hsep p q 1 (by rw [one_smul]; exact h)
    rw [show x = 1 from (hF₀ p).unique hq (by rwa [one_smul]), one_smul]
  set E := D '' F₀ with hE
  have hEm : MeasurableSet E := hm₀.image_of_continuousOn_injOn hDc.continuousOn hinj
  set R : Set UpperHalfSpace := ⋃ γ : S.Γ, (fun q => γ • q) ⁻¹' E with hR
  have hRm : MeasurableSet R :=
    MeasurableSet.iUnion fun γ => (measurable_const_smul γ) hEm
  obtain ⟨F₁, hF₁m, hF₁⟩ := exists_measurableSet_existsUnique S
  have hfd : IsFundamentalDomain S.Γ (E ∪ F₁ \ R) := by
    refine IsFundamentalDomain.mk' (hEm.union (hF₁m.diff hRm)).nullMeasurableSet fun q => ?_
    by_cases hq : q ∈ R
    · obtain ⟨γ, p, hp, hpq⟩ := mem_iUnion.1 hq
      refine ⟨γ, Or.inl ⟨p, hp, hpq⟩, fun δ hδ => ?_⟩
      rcases hδ with ⟨p', hp', hpq'⟩ | hδ
      · obtain ⟨x, rfl⟩ := hsep p p' (δ * γ⁻¹) (by rw [mul_smul, hpq, inv_smul_smul, hpq'])
        have hx : x = 1 := (hF₀ p).unique hp' (by rwa [one_smul])
        rw [hx, one_smul, hpq] at hpq'
        exact eq_of_inv_mul_eq_one (Subtype.ext (S.free _ (δ⁻¹ * γ).2 q (by
          show (δ⁻¹ * γ) • q = q
          rw [mul_smul, inv_smul_eq_iff]
          exact hpq')))
      · exact absurd (mem_iUnion.2 ⟨γ * δ⁻¹, by
          rw [mem_preimage, mul_smul, inv_smul_smul]
          exact ⟨p, hp, hpq⟩⟩) hδ.2
    · obtain ⟨γ, hγ, huniq⟩ := hF₁ q
      have hout : ∀ δ : S.Γ, δ • q ∉ R := fun δ hδ => by
        obtain ⟨η, hη⟩ := mem_iUnion.1 hδ
        exact hq (mem_iUnion.2 ⟨η * δ, by rwa [mem_preimage, mul_smul]⟩)
      refine ⟨γ, Or.inr ⟨hγ, hout γ⟩, fun δ hδ => huniq δ ?_⟩
      rcases hδ with hδ | hδ
      · exact absurd (mem_iUnion.2 ⟨1, by rwa [mem_preimage, one_smul]⟩) (hout δ)
      · exact hδ.1
  have hzero : ∀ q ∈ F₁ \ R, hyperbolicDensity (chernSimonsDensity g) q = 0 := fun q hq =>
    hvan q fun γ p hpq => by
      obtain ⟨x, hx, -⟩ := hF₀ p
      refine hq.2 (mem_iUnion.2 ⟨ρ x * γ⁻¹, ?_⟩)
      rw [mem_preimage, mul_smul, ← hpq, inv_smul_smul, ← hDe]
      exact ⟨_, hx, rfl⟩
  have hgc : ContDiffOn ℝ 1 (gaugeEntries fun q => g (D q)) {y | 0 < y.2} :=
    contDiffOn_gaugeEntries_comp (hg.1.of_le h1) hD
  have hF₀' : IsFundamentalDomain Γ₀ F₀ := IsFundamentalDomain.mk' hm₀.nullMeasurableSet hF₀
  unfold chernSimonsIntegral
  rw [show (fun p : UpperHalfSpace => (p.z, p.t)) = coords from rfl,
    setIntegral_image_coords _ hF.nullMeasurableSet,
    hF.setIntegral_eq hF₀' (hyperbolicDensity_chernSimonsDensity_moved hgc
      (exists_moved_comp hor hg hDc hDe)),
    setIntegral_image_coords _ hF'.nullMeasurableSet,
    hF'.setIntegral_eq hfd (hyperbolicDensity_chernSimonsDensity_smul hg),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hEm.union (hF₁m.diff hRm))
      subset_union_left (fun q hq => hzero q (hq.1.resolve_left hq.2)),
    ← setIntegral_image_coords _ hm₀.nullMeasurableSet,
    ← setIntegral_image_coords _ hEm.nullMeasurableSet]
  have himg : coords '' E = mapCoords D '' (coords '' F₀) := by
    rw [hE, image_image, image_image]
    exact image_congr fun p _ => (mapCoords_coords D p).symm
  have hs : MeasurableSet (coords '' F₀) := measurableEmbedding_coords.measurableSet_image.2 hm₀
  have hpos : ∀ y ∈ coords '' F₀, 0 < y.2 := by
    rintro _ ⟨p, -, rfl⟩
    exact p.t_pos
  have hdiff : ∀ y : ℂ × ℝ, 0 < y.2 → DifferentiableAt ℝ (mapCoords D) y := fun y hy =>
    (hD.contDiffAt (isOpen_upperHalf.mem_nhds hy)).differentiableAt one_ne_zero
  have := isAddHaarMeasure_volume
  rw [himg, integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun y hy => (hdiff y (hpos y hy)).hasFDerivAt.hasFDerivWithinAt) ?_]
  · refine setIntegral_congr_fun hs fun y hy => ?_
    rw [chernSimonsDensity_comp (hpos y hy)
      (((hg.1.of_le h1).contDiffAt (isOpen_upperHalf.mem_nhds (mapCoords_pos D (hpos y hy)))
        ).differentiableAt one_ne_zero) (hdiff y (hpos y hy)),
      abs_of_pos (hdet y (hpos y hy)), Complex.real_smul]
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    rw [mapCoords_coords, mapCoords_coords] at h
    rw [hinj hp hq (coords_injective h)]

end VolumeConjecture.Expansion

end
