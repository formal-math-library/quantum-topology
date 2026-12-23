/-
Smooth positive structures on a hyperbolic manifold.
-/
import Canon.Lemmas.Hyperbolic.CoordinateModels
import Canon.Lemmas.Hyperbolic.Horospherical
import Canon.Lemmas.Hyperbolic.StructureHausdorff
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.QuotientManifold
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Reversal

/-!
# Smooth positive structures

A complete structure is given by a homeomorphism onto an orbit space.  The orbit space is a smooth
manifold covered by the coordinates `(x, y, log t)`, so by the uniqueness of smooth structures in
dimension three the homeomorphism may be replaced by a diffeomorphism; then the projection is a
local diffeomorphism of a connected space, and after a reflection, if need be, it preserves a given
orientation.

## Main results

* `VolumeConjecture.Expansion.exists_isLocalDiffeomorph_proj`: a structure with smooth projection.
* `VolumeConjecture.Expansion.exists_isPositive_isLocalDiffeomorph`: one that is positive.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff
open Hyperbolic Hyperbolic.CoordinateModels

namespace VolumeConjecture.Expansion

/-- An isometry read in the coordinates `(x, y, log t)` is smooth. -/
theorem contDiff_logChart_isometry (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    ContDiff ℝ ∞ fun x => logChartHomeomorph.symm (γ (logChart x)) := by
  have hl : ∀ x : EuclideanSpace ℝ (Fin 3),
      UpperHalfSpace.horo.symm !₂[-(x 2), x 0, x 1] = logChart x := fun x => by
    refine (Homeomorph.symm_apply_eq _).2 ?_
    ext i
    fin_cases i <;> simp [logChart, UpperHalfSpace.horo_apply]
  have hout : ∀ q : UpperHalfSpace, logChartHomeomorph.symm q =
      !₂[UpperHalfSpace.horo q 1, UpperHalfSpace.horo q 2, -(UpperHalfSpace.horo q 0)] :=
    fun q => by
      ext i
      show (![q.z.re, q.z.im, Real.log q.t] : Fin 3 → ℝ) i = _
      fin_cases i <;> simp [UpperHalfSpace.horo_apply]
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => x i := fun i =>
    contDiff_euclidean.1 contDiff_id i
  have hin : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) =>
      (!₂[-(x 2), x 0, x 1] : EuclideanSpace ℝ (Fin 3)) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · simpa using (hc 2).neg
    · simpa using hc 0
    · simpa using hc 1
  have h := (contDiff_horo_isometry γ).comp hin
  refine contDiff_euclidean.2 fun i => ?_
  simp only [hout, ← hl]
  fin_cases i
  · exact (hc 1).comp h
  · exact (hc 2).comp h
  · exact ((hc 0).comp h).neg

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A structure on a smooth manifold can be moved by a homeomorphism to one with the same group
whose projection, read in the coordinates `(x, y, log t)`, is a local diffeomorphism. -/
theorem exists_isLocalDiffeomorph_proj (S : CompleteStructure M) :
    ∃ e : M ≃ₜ M, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      fun x => (S.transport e).proj (logChart x) := by
  set N := MulAction.orbitRel.Quotient S.Γ UpperHalfSpace
  set f : EuclideanSpace ℝ (Fin 3) → N := fun x => Quotient.mk _ (logChart x) with hfdef
  have hfS : IsLocalHomeomorph f := by
    have h := S.homeomorph.isLocalHomeomorph.comp
      (S.proj_isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph.comp
        logChartHomeomorph.isLocalHomeomorph)
    convert h using 1
    funext x
    exact (S.homeomorph.apply_symm_apply _).symm
  have hsurj : Function.Surjective f :=
    Quotient.mk_surjective.comp logChartHomeomorph.surjective
  have hdeck : ∀ x y, f x = f y → ∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ x ∧ φ x = y ∧ ∀ᶠ z in 𝓝 x, f (φ z) = f z := by
    intro x y h
    obtain ⟨γ, hγ⟩ : ∃ γ : S.Γ, γ • logChart y = logChart x := Quotient.eq''.1 h
    refine ⟨fun z => logChartHomeomorph.symm ((γ⁻¹).1 (logChart z)),
      (contDiff_logChart_isometry _).contMDiff.contMDiffAt, ?_, Eventually.of_forall fun z => ?_⟩
    · show logChartHomeomorph.symm (γ⁻¹ • logChart x) = y
      rw [← hγ, inv_smul_smul]
      exact logChartHomeomorph.symm_apply_apply y
    · refine (congrArg (Quotient.mk _) (logChartHomeomorph.apply_symm_apply _)).trans ?_
      exact Quotient.eq''.2 ⟨γ⁻¹, rfl⟩
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N :=
    hfS.chartedSpaceOfRightInverse hsurj.hasRightInverse.choose_spec
  have hman : IsManifold (𝓡 3) ∞ N :=
    hfS.isManifold_of_chartedSpaceOfRightInverse hsurj.hasRightInverse.choose_spec rfl hdeck
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f :=
    hfS.isLocalDiffeomorph_of_chartedSpaceOfRightInverse hsurj.hasRightInverse.choose_spec rfl hdeck
  have hMt := S.t2Space_and_secondCountableTopology
  have := hMt.1
  have := hMt.2
  have : T2Space N := S.homeomorph.t2Space
  have : SecondCountableTopology N :=
    S.homeomorph.symm.isInducing.secondCountableTopology
  obtain ⟨φ⟩ := Manifold3.munkresWhitehead_nonempty_diffeomorph_proved S.homeomorph
  refine ⟨φ.toHomeomorph.trans S.homeomorph.symm, fun x => ?_⟩
  have h := (hloc x).comp (K := 𝓡 3) (P := M) (φ.symm.isLocalDiffeomorph _)
  convert h using 1
  funext z
  show φ.symm (S.homeomorph (S.homeomorph.symm (f z))) = _
  rw [S.homeomorph.apply_symm_apply]
  rfl

/-- The coordinates of a reflected point. -/
theorem reflection_logChart (x : EuclideanSpace ℝ (Fin 3)) :
    reflection (logChart x) = logChart (flipMiddle x) :=
  UpperHalfSpace.ext (by simp [logChart, flipMiddle_apply]) (by simp [logChart, flipMiddle_apply])

/-- A hyperbolic manifold has, for each of its orientations, a positive structure with the volume
of a given one whose projection is a local diffeomorphism. -/
theorem exists_isPositive_isLocalDiffeomorph (o : Manifold.Orientation (𝓡 3) M)
    (S : CompleteStructure M) :
    ∃ S' : CompleteStructure M, S'.IsPositive o ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun x => S'.proj (logChart x)) ∧
      S'.volume = S.volume := by
  obtain ⟨e, he⟩ := exists_isLocalDiffeomorph_proj S
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
    (Manifold.Orientation.euclidean 3) o (n := ∞) (by simp) isPreconnected_univ
    (fun x _ => he x) with h | h
  · exact ⟨S.transport e, fun x => h x trivial, he, rfl⟩
  · refine ⟨reflectStructure (S.transport e), ?_, fun x => ?_,
      (reflectStructure_volume _).trans rfl⟩
    · have hp : (S.transport e).IsPositive (-o) := fun x => h x trivial
      simpa only [Manifold.Orientation.neg_neg] using isPositive_reflect hp
    · have hf : (fun x => (reflectStructure (S.transport e)).proj (logChart x)) =
          (fun x => (S.transport e).proj (logChart x)) ∘ flipMiddle :=
        funext fun z => by
          rw [Function.comp_apply, reflectStructure_proj, reflection_logChart]
      rw [hf]
      exact (flipMiddle.toDiffeomorph.isLocalDiffeomorph x).comp (K := 𝓡 3) (P := M) (he _)

end VolumeConjecture.Expansion

end
