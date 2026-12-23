import Canon.Bridge.Proofs.Hyperbolic.FigureEightSurgery
import Canon.Knot.Complement
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Surgery.Conjugation
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.SmoothPositive
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Orientation.SmoothLift
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.StripCusp

/-!
# The positive structure of the figure-eight knot complement

The complement in the sphere of a knot isotopic to the figure-eight knot has a smooth structure,
positive for the orientation of the sphere, whose group is the group of the deformed gauges: if a
smooth structure with that group is negative, the mirror of the knot, which normalises the group,
makes it positive.

## Main results

* `WRT.FigureEightAsymptotics.exists_isPositive_complementGroup`
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff MatrixGroups

namespace WRT.FigureEightAsymptotics

open Hyperbolic VolumeConjecture.Expansion
open Canon.UpperHalfSpace3.FigureEight (figureEightGroup)
open Canon.EisensteinInt (omegaComplex)

/-- The reflection followed by the translation by `ω` is the mirror in the second model. -/
theorem isometryGroupEquiv_mirror :
    isometryGroupEquiv (moebius (Canon.UpperHalfSpace3.translationMatrix omegaComplex) *
      reflection) = Canon.UpperHalfSpace3.FigureEight.Surgery.mirror := by
  rw [map_mul, isometryGroupEquiv_moebius]
  refine congrArg _ (IsometryEquiv.ext fun p => ?_)
  obtain ⟨q, rfl⟩ := UpperHalfSpace.toOther.surjective p
  rw [isometryGroupEquiv_apply]
  rfl

/-- The mirror normalises the group of the deformed gauges. -/
theorem map_mirror_complementGroup :
    (complementGroup.map (MulAut.conj reflection).toMonoidHom).map
        (MulAut.conj (moebius
          (Canon.UpperHalfSpace3.translationMatrix omegaComplex))).toMonoidHom =
      complementGroup := by
  set T := moebius (Canon.UpperHalfSpace3.translationMatrix omegaComplex)
  have key : ∀ x, T * (reflection * x * reflection⁻¹) * T⁻¹ ∈ complementGroup ↔
      x ∈ complementGroup := fun x => by
    rw [mem_complementGroup, mem_complementGroup,
      Canon.UpperHalfSpace3.FigureEight.Surgery.mem_figureEightGroup_iff,
      ← (show isometryGroupEquiv (T * reflection) = _ from isometryGroupEquiv_mirror), ← map_inv,
      ← map_mul, ← map_mul]
    group
  ext y
  simp only [Subgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (key x).2 hx
  · intro hy
    obtain ⟨x, rfl⟩ : ∃ x, T * (reflection * x * reflection⁻¹) * T⁻¹ = y :=
      ⟨reflection⁻¹ * (T⁻¹ * y * T) * reflection, by group⟩
    exact ⟨_, ⟨x, (key x).1 hy, rfl⟩, rfl⟩

/-- **The positive structure of the complement**, smooth, of finite volume and with the group of
the deformed gauges. -/
theorem exists_isPositive_complementGroup
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    ∃ S : CompleteStructure ↥K.complement,
      S.Γ = complementGroup ∧
      S.IsPositive ((Manifold.sphereOrientation 3).restrictOpens K.complement) ∧
      (ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => S.proj (CoordinateModels.logChart x)) ∧
      S.volume ≠ ⊤ := by
  set o := (Manifold.sphereOrientation 3).restrictOpens K.complement
  obtain ⟨S₁, hΓ, hvol⟩ := exists_completeStructure_complementGroup
  obtain ⟨e⟩ := nonempty_compl_carrier_homeomorph_orbitSpace hK
  set S₂ : CompleteStructure ↥K.complement :=
    S₁.transport ((Homeomorph.setCongr (s := (K.complement : Set (sphere (0 : EuclideanSpace ℝ
      (Fin 4)) 1))) (t := K.carrierᶜ) rfl).trans e)
  obtain ⟨f, hf⟩ := exists_isLocalDiffeomorph_proj S₂
  have hΓ' : (S₂.transport f).Γ = complementGroup := hΓ
  have hvol' : (S₂.transport f).volume ≠ ⊤ := by
    simpa only [S₂, CompleteStructure.transport_volume] using hvol
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
    (Manifold.Orientation.euclidean 3) o (n := ∞) (by simp) isPreconnected_univ
    (fun x _ => hf x) with h | h
  · exact ⟨S₂.transport f, hΓ', fun x => h x trivial, hf.contMDiff, hvol'⟩
  · set T := Canon.UpperHalfSpace3.translationMatrix omegaComplex
    set S₃ := reflectStructure (S₂.transport f)
    have hpos : S₃.IsPositive o := by
      have hp : (S₂.transport f).IsPositive (-o) := fun x => h x trivial
      simpa only [Manifold.Orientation.neg_neg] using isPositive_reflect hp
    have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x => S₃.proj (CoordinateModels.logChart x) := by
      refine (hf.contMDiff.comp flipMiddle.toDiffeomorph.contMDiff).congr fun z => ?_
      simp only [Function.comp_apply, S₃, reflectStructure_proj, reflection_logChart]
      rfl
    refine ⟨S₃.moved (moebius T), ?_, isPositive_moved hpos T,
      Orientation.contMDiff_proj_moved hsm _, ?_⟩
    · show ((S₂.transport f).Γ.map _).map _ = _
      rw [hΓ']
      exact map_mirror_complementGroup
    · rwa [moved_volume, reflectStructure_volume]

end WRT.FigureEightAsymptotics

end
