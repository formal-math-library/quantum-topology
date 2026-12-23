/-
Surgeries with coefficient `±1/q` on the unknot: the 3-sphere as an oriented manifold.
-/
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold3.TorusKnotSurgery.Bridge
import Canon.Lemmas.Manifold3.UnknotSurgeryMirror
import Canon.Manifold.OrientedHomeomorphic
import Canon.Surgery.UnknotCharacterisation.Proofs.UnknotTube
import Canon.Surgery.Witnesses.UnknotLensSpace
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Surgeries on the unknot that give the 3-sphere

The surgeries with coefficient `±1/q` on the unknot are the 3-sphere, and as the sphere has a
diffeomorphism that reverses its orientation, they are the sphere as oriented manifolds too.

## Main results

* `FurtherProofs.UnknotSurgery.nonempty_homeomorph_sphere_of_unknot_surgery`
* `FurtherProofs.UnknotSurgery.exists_homeomorphPreserves_sphere_of_unknot_surgery`
-/

noncomputable section

open Knot Set Topology Metric
open scoped Manifold ContDiff

namespace FurtherProofs.UnknotSurgery

/-- The surgeries with coefficient `±1/q` on the unknot, along a zero-framed tube that preserves
orientation, are homeomorphic to the 3-sphere. -/
theorem nonempty_homeomorph_sphere_of_unknot_surgery
    {U : Tube unknot.toSphere} (hU : U.IsZeroFramed)
    (hU' : U.PreservesOrientation (Manifold.sphereOrientation 3)) {p q : ℤ}
    (hp : p = 1 ∨ p = -1) {W : Type*} [TopologicalSpace W]
    (hW : Manifold3.IsDehnSurgery U (fun _ => p) (fun _ => q) W) :
    Nonempty (W ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  (isDehnSurgery_tube_zero_of_unknot_surgery hU hU' hW).nonempty_homeomorph
    ((Surgery.Unknot.isDehnSurgery_tube_zero_sphere_iff p q).2 hp)

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A closed oriented smooth 3-manifold homeomorphic to the 3-sphere has a homeomorphism onto it
that preserves orientation. -/
theorem exists_homeomorphPreserves_sphere (oN : Manifold.Orientation (𝓡 3) N)
    (e : N ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ g : N ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      oN.HomeomorphPreserves (Manifold.sphereOrientation 3) g := by
  have : T2Space N := e.symm.t2Space
  have : SecondCountableTopology N := e.isEmbedding.secondCountableTopology
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : PreconnectedSpace N := e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  obtain ⟨Φ⟩ := Manifold3.munkresWhitehead_nonempty_diffeomorph_proved e
  obtain ⟨x₀⟩ : Nonempty N := e.toEquiv.nonempty
  have hbij : ∀ x, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) Φ x) := fun x =>
    (Φ.mfderivToContinuousLinearEquiv (by simp) x).bijective
  have hd : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) Φ x := fun x => Φ.mdifferentiable (by simp) x
  have key : ∀ o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      oN.PreservesAt o Φ x₀ → oN.HomeomorphPreserves o Φ.toHomeomorph := fun o h =>
    Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt (fun x _ => hd x) fun x _ =>
      Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
        isPreconnected_univ (Φ.contMDiff.of_le (by simp)).contMDiffOn (fun y _ => hbij y)
        (mem_univ x₀) h (mem_univ x)
  rcases Manifold.carriesOrientation_or_neg (E := EuclideanSpace ℝ (Fin 3))
    (E' := EuclideanSpace ℝ (Fin 3)) (oN.toFun x₀)
    ((Manifold.sphereOrientation 3).toFun (Φ x₀)) (hbij x₀) with h | h
  · exact ⟨_, key _ h⟩
  · have hc := Manifold3.UnknotSurgery.conjDiffeomorph_preserves_neg
    refine ⟨_, (key (-Manifold.sphereOrientation 3) h).trans_of_isInteriorPoint
      (Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
        (h := Kirby.conjDiffeomorph.toHomeomorph)
        (fun x _ => Kirby.conjDiffeomorph.mdifferentiable (by simp) x)
        fun x _ => ?_) fun _ _ => BoundarylessManifold.isInteriorPoint⟩
    have h2 := Manifold.Orientation.preservesAt_neg_neg_iff.2 (hc x)
    rwa [show -(-Manifold.sphereOrientation 3) = Manifold.sphereOrientation 3 from
      Manifold.Orientation.neg_neg _] at h2

/-- Surgery with coefficient `±1/q` on the unknot gives the 3-sphere as an oriented manifold. -/
theorem exists_homeomorphPreserves_sphere_of_unknot_surgery {U : Tube unknot.toSphere}
    (hU : U.IsZeroFramed) {p q : ℤ} (hp : p = 1 ∨ p = -1) (oN : Manifold.Orientation (𝓡 3) N)
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![p] ![q] oN) :
    ∃ g : N ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      oN.HomeomorphPreserves (Manifold.sphereOrientation 3) g := by
  have e₀ : (![p] : Fin 1 → ℤ) = fun _ => p := funext fun i => by fin_cases i; rfl
  have e₁ : (![q] : Fin 1 → ℤ) = fun _ => q := funext fun i => by fin_cases i; rfl
  rw [e₀, e₁] at hN
  obtain ⟨e⟩ := nonempty_homeomorph_sphere_of_unknot_surgery hU hN.2.1 hp
    (Manifold3.TorusKnotSurgery.isDehnSurgery_of_isOrientedDehnSurgery hN)
  exact exists_homeomorphPreserves_sphere oN e

end FurtherProofs.UnknotSurgery
