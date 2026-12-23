/-
The integral of an invariant density as a sum over the cells of an ideal gluing.
-/
import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.Volume
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.InvariantIntegral

/-!
# Integrals over an ideal gluing

If the group of a complete structure is the group of a matched gluing of ideal tetrahedra, the
open tetrahedra form a fundamental domain, so the integral of an invariant density over any
fundamental domain is the sum of its integrals over the tetrahedra.

## Main results

* `VolumeConjecture.Expansion.measurePreserving_toOther`
* `VolumeConjecture.Expansion.isFundamentalDomain_preimage_cells`
* `VolumeConjecture.Expansion.setIntegral_image_coords_eq_sum_cells`
-/

noncomputable section

open MeasureTheory Set

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace
open Canon.UpperHalfSpace3 (hyperbolicMeasure)
open Canon.IdealTetrahedron (cell isOpen_cell)

/-- The identity of the coordinates between the two models keeps the volume. -/
theorem measurePreserving_toOther :
    MeasurePreserving (toOther : UpperHalfSpace → Canon.UpperHalfSpace3) volume
      hyperbolicMeasure := by
  refine ⟨toOther.continuous.measurable, Measure.ext fun A hA => ?_⟩
  have hpre : MeasurableSet (toOther ⁻¹' A) := toOther.continuous.measurable hA
  rw [Measure.map_apply toOther.continuous.measurable hA, ← hyperbolicMeasure_image_toOther hpre,
    image_preimage_eq _ toOther.surjective]

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {ι : Type*}
  {D : Canon.IdealGluing ι}

/-- **The open tetrahedra of a gluing of the group form a fundamental domain.** -/
theorem isFundamentalDomain_preimage_cells [Finite ι] [Nonempty ι] (hD : D.IsMatched)
    (hp : D.IsGauge D.pairingIsometry) (hS : otherGroup S.Γ = D.group) :
    IsFundamentalDomain S.Γ (⋃ i, toOther ⁻¹' cell (D.vertex i)) := by
  have h : IsFundamentalDomain (otherGroup S.Γ) (⋃ i, cell (D.vertex i)) hyperbolicMeasure :=
    hS ▸ Canon.IdealGluing.isFundamentalDomain_cells hD hp
  rw [← preimage_iUnion]
  exact h.preimage_of_equiv measurePreserving_toOther.quasiMeasurePreserving
    (otherGroupEquiv S.Γ).symm.bijective fun δ p => by
      obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
      rw [MulEquiv.symm_apply_apply]
      exact (otherGroupEquiv_smul γ p).symm

/-- **The integral of an invariant density over a fundamental domain is the sum of its integrals
over the tetrahedra.** -/
theorem setIntegral_image_coords_eq_sum_cells [Fintype ι] [Nonempty ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hD : D.IsMatched) (hp : D.IsGauge D.pairingIsometry)
    (hS : otherGroup S.Γ = D.group) {ω : ℂ × ℝ → E}
    (hinv : ∀ γ ∈ S.Γ, ∀ p, hyperbolicDensity ω (γ p) = hyperbolicDensity ω p)
    {F : Set UpperHalfSpace} (hF : IsFundamentalDomain S.Γ F)
    (hint : IntegrableOn (hyperbolicDensity ω) F) :
    ∫ x in coords '' F, ω x = ∑ i, ∫ x in coords '' (toOther ⁻¹' cell (D.vertex i)), ω x := by
  have := countable_group S
  have := smulInvariantMeasure_subgroup (Γ := S.Γ)
  have := measurableConstSMul_subgroup (Γ := S.Γ)
  have hm : ∀ i, MeasurableSet (toOther ⁻¹' cell (D.vertex i)) := fun i =>
    toOther.continuous.measurable (isOpen_cell (hD.independent i)).measurableSet
  have hC := isFundamentalDomain_preimage_cells hD hp hS
  have hinv' : ∀ (γ : S.Γ) p, hyperbolicDensity ω (γ • p) = hyperbolicDensity ω p :=
    fun γ p => hinv γ.1 γ.2 p
  rw [setIntegral_image_coords ω hF.nullMeasurableSet, hF.setIntegral_eq hC hinv']
  simp_rw [setIntegral_image_coords ω (hm _).nullMeasurableSet]
  refine integral_iUnion_fintype hm (fun i j hij => Set.disjoint_left.2 fun p hi hj => hij ?_)
    fun i => ?_
  · exact (congrArg Prod.snd (Canon.IdealGluing.eq_of_mem_cell hD hp hi fun k =>
      (Canon.IdealGluing.tileCoord_pos_of_mem_cell hD hj k).le)).symm
  · exact ((hC.integrableOn_iff hF hinv').2 hint).mono_set
      (subset_iUnion (fun j => toOther ⁻¹' cell (D.vertex j)) i)

end VolumeConjecture.Expansion

end
