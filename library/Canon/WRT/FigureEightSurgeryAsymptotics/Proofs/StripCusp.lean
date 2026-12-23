import Canon.Bridge.Proofs.Hyperbolic.FiniteVolume
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.CuspSystem
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Transfer
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Covolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.PeripheralPair
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.StripGauge

/-!
# The figure-eight group in the first model and its cusp

The group of the deformed gauges is the figure-eight group in the first model.  It is the group
of a complete structure of finite volume, its translations at infinity are those of the lattice
of the meridian `1` and the longitude `-2√3 i`, and the horoball above height one is a cusp
system.

## Main definitions

* `WRT.FigureEightAsymptotics.cuspPeriods`: a basis of the translations at infinity.

## Main results

* `WRT.FigureEightAsymptotics.exists_isUnfolding_complementGroup`
* `WRT.FigureEightAsymptotics.cuspTranslation_mem_complementGroup_iff`
* `WRT.FigureEightAsymptotics.isCuspSystem_complementGroup`
-/

noncomputable section

open Complex MeasureTheory Set
open scoped Real MatrixGroups

namespace WRT.FigureEightAsymptotics

open Hyperbolic
open Canon.UpperHalfSpace3.FigureEight (figureEightGroup toGroup cuspShift)
open SpineCalculus.InfinitesimalRigidity (cuspTranslation IsCuspSystem IsUnfolding)

/-- The group, by the figure-eight group in the second model. -/
theorem mem_complementGroup {x : UpperHalfSpace ≃ᵢ UpperHalfSpace} :
    x ∈ complementGroup ↔ isometryGroupEquiv x ∈ figureEightGroup :=
  Iff.rfl

/-- The group corresponding to `complementGroup` in the second model is the figure-eight
group. -/
theorem otherGroup_complementGroup : otherGroup complementGroup = figureEightGroup :=
  Subgroup.map_comap_eq_self_of_surjective isometryGroupEquiv.surjective _

/-- The group consists of Möbius transformations. -/
theorem complementGroup_le_orientationPreserving : complementGroup ≤ orientationPreserving := by
  intro x hx
  obtain ⟨g, -, hg⟩ := Canon.UpperHalfSpace3.FigureEight.exists_riley_of_mem hx
  refine ⟨Canon.EisensteinInt.toSL g, isometryGroupEquiv.injective ?_⟩
  rw [isometryGroupEquiv_moebius]
  exact hg

/-- The orbit space of the figure-eight group has a complete structure of finite volume with the
group of the deformed gauges. -/
theorem exists_completeStructure_complementGroup :
    ∃ S : CompleteStructure
        (MulAction.orbitRel.Quotient figureEightGroup Canon.UpperHalfSpace3),
      S.Γ = complementGroup ∧ S.volume ≠ ⊤ := by
  obtain ⟨S, hS⟩ := CompleteStructure.exists_otherGroup_eq
    Canon.UpperHalfSpace3.FigureEight.isUniformizingGroup_figureEightGroup
  have hΓ : S.Γ = complementGroup := by
    have h := congrArg (Subgroup.comap isometryGroupEquiv.toMonoidHom) hS
    rwa [otherGroup, Subgroup.comap_map_eq_self_of_injective isometryGroupEquiv.injective] at h
  refine ⟨S, hΓ, ?_⟩
  rw [S.volume_eq_hyperbolicMeasure
      (s := Canon.UpperHalfSpace3.FigureEight.openCell 0 ∪
        Canon.UpperHalfSpace3.FigureEight.openCell 1)
      (by rw [hS]; exact Canon.UpperHalfSpace3.FigureEight.isFundamentalDomain_openCells),
    Canon.UpperHalfSpace3.FigureEight.hyperbolicMeasure_openCells]
  exact ENNReal.ofReal_ne_top

/-- The group has a measurable fundamental set. -/
theorem exists_isUnfolding_complementGroup : ∃ U, IsUnfolding complementGroup U := by
  obtain ⟨S, hS, -⟩ := exists_completeStructure_complementGroup
  exact hS ▸ SpineCalculus.InfinitesimalRigidity.exists_isUnfolding S

/-- A positively oriented basis of the translations at infinity: the meridian and the reverse of
the longitude, along which a deformed gauge has the periods `U` and `-W`. -/
def cuspPeriods : Fin 2 → ℂ :=
  ![1, 2 * Real.sqrt 3 * I]

/-- The basis is positive. -/
theorem pairDet_cuspPeriods_pos :
    0 < (cuspPeriods 0).re * (cuspPeriods 1).im - (cuspPeriods 0).im * (cuspPeriods 1).re := by
  simp [cuspPeriods]

/-- The cusp translation of the identity is the translation. -/
theorem cuspTranslation_one (l : ℂ) : cuspTranslation 1 l = translation l := by
  simp [cuspTranslation]

/-- The translation of a lattice point is the cusp shift. -/
theorem isometryGroupEquiv_cuspTranslation (n j : ℤ) :
    isometryGroupEquiv (cuspTranslation 1 (n + j * (2 * Real.sqrt 3 * I))) =
      toGroup (cuspShift n j) := by
  rw [cuspTranslation_one, ← moebius_translationMatrix, isometryGroupEquiv_moebius,
    Canon.UpperHalfSpace3.FigureEight.coe_toGroup_cuspShift,
    Canon.UpperHalfSpace3.FigureEight.toComplex_longitude,
    show (⟨0, 2 * √3⟩ : ℂ) = 2 * Real.sqrt 3 * I by apply Complex.ext <;> simp]
  rfl

/-- **The translations at infinity** are those of the lattice of the periods. -/
theorem cuspTranslation_mem_complementGroup_iff (l : ℂ) :
    cuspTranslation 1 l ∈ complementGroup ↔
      ∃ m n : ℤ, l = m * cuspPeriods 0 + n * cuspPeriods 1 := by
  simp only [mem_complementGroup, cuspPeriods, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro h
    obtain ⟨n, j, hnj⟩ := Canon.UpperHalfSpace3.FigureEight.eq_cuspShift_of_height
      (γ := ⟨_, h⟩) (p := UpperHalfSpace.toOther (UpperHalfSpace.mk 0 2 two_pos)) one_lt_two <| by
        show 1 < (isometryGroupEquiv _ (UpperHalfSpace.toOther _)).height
        rw [isometryGroupEquiv_apply, cuspTranslation_one, UpperHalfSpace.toOther_height,
          translation_apply_t]
        exact one_lt_two
    have e := (congrArg Subtype.val hnj).trans (isometryGroupEquiv_cuspTranslation n j).symm
    have hp := congrArg (fun x : UpperHalfSpace ≃ᵢ UpperHalfSpace =>
      (x (UpperHalfSpace.mk 0 2 two_pos)).z) (isometryGroupEquiv.injective e)
    simp only [cuspTranslation_one, translation_apply_z] at hp
    refine ⟨n, j, ?_⟩
    linear_combination hp
  · rintro ⟨m, n, rfl⟩
    rw [mul_one, isometryGroupEquiv_cuspTranslation]
    exact (toGroup (cuspShift m n)).2

/-- **The cusp system**: the horoball above height one at infinity. -/
theorem isCuspSystem_complementGroup :
    IsCuspSystem complementGroup (fun _ : Unit => (1 : SL(2, ℂ))) (fun _ => 1) := by
  refine ⟨fun _ => one_pos, fun i j g hg p hp hp' => ⟨Subsingleton.elim _ _, ?_⟩,
    fun _ => ?_, ?_⟩
  · simp only [map_one, inv_one, IsometryEquiv.coe_one, id_eq] at hp'
    obtain ⟨n, k, hnk⟩ := Canon.UpperHalfSpace3.FigureEight.eq_cuspShift_of_height
      (γ := ⟨isometryGroupEquiv g, hg⟩) (p := UpperHalfSpace.toOther p) hp <| by
        show 1 < (isometryGroupEquiv g (UpperHalfSpace.toOther p)).height
        rw [isometryGroupEquiv_apply]
        exact hp'
    exact ⟨_, isometryGroupEquiv.injective
      ((congrArg Subtype.val hnk).trans (isometryGroupEquiv_cuspTranslation n k).symm)⟩
  · refine ⟨Icc 0 1 ×ℂ Icc 0 (2 * √3), isCompact_Icc.reProdIm isCompact_Icc, fun z => ?_⟩
    have h3 : 0 < 2 * √3 := by positivity
    refine ⟨((-⌊z.re⌋ : ℤ) : ℂ) * cuspPeriods 0 + ((-⌊z.im / (2 * √3)⌋ : ℤ) : ℂ) * cuspPeriods 1,
      (cuspTranslation_mem_complementGroup_iff _).2 ⟨_, _, rfl⟩, ?_⟩
    have h1 := Int.floor_le (z.im / (2 * √3))
    have h2 := Int.lt_floor_add_one (z.im / (2 * √3))
    rw [le_div_iff₀ h3] at h1
    rw [div_lt_iff₀ h3] at h2
    simp only [cuspPeriods, mem_reProdIm, mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [Int.floor_le z.re, Int.lt_floor_add_one z.re]
  · obtain ⟨K, hK, hcov⟩ :=
      Canon.UpperHalfSpace3.FigureEight.exists_compact_core (M := 1) zero_le_one
    refine ⟨UpperHalfSpace.toOther.symm '' K, hK.image UpperHalfSpace.toOther.symm.continuous,
      fun p => ?_⟩
    have key : ∀ γ : figureEightGroup, ∃ g ∈ complementGroup,
        γ • UpperHalfSpace.toOther p = UpperHalfSpace.toOther (g p) := fun γ => by
      obtain ⟨g, hg⟩ := isometryGroupEquiv.surjective γ.1
      exact ⟨g, mem_complementGroup.2 (hg ▸ γ.2), by
        rw [← isometryGroupEquiv_apply, hg]; rfl⟩
    rcases hcov (UpperHalfSpace.toOther p) with ⟨γ, h⟩ | ⟨γ, h⟩ <;>
      obtain ⟨g, hg, he⟩ := key γ <;> rw [he] at h
    · exact ⟨g, hg, Or.inl ⟨_, h, UpperHalfSpace.toOther.symm_apply_apply _⟩⟩
    · refine ⟨g, hg, Or.inr ⟨(), ?_⟩⟩
      simpa using h

end WRT.FigureEightAsymptotics

end
