/-
Homeomorphic closed smooth 3-manifolds are diffeomorphic: the oriented proof.
-/
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmallOrientedModel
import Canon.Lemmas.Port.Compare.OrientedHomeomorph
import Canon.Lemmas.Port.Manifold.Chartwise.Diffeomorph
import Canon.Port.Manifold.Diffeomorph.Statements

/-!
# Smoothing orientation preserving homeomorphisms of 3-manifolds: proof

## Main results

* `Canon.Port.exists_diffeomorph_of_homeomorph_proved`
-/

open scoped Manifold ContDiff

namespace Canon.Port

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {M' : Type*} [TopologicalSpace M'] [T2Space M'] [CompactSpace M'] [ConnectedSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']

/-- An orientation preserving homeomorphism of closed connected oriented smooth 3-manifolds gives
an orientation preserving diffeomorphism.

Route: both manifolds get models in the lowest universe, where the ported lemmas apply; the
deformation in charts is read as local degree one on small spheres, and preservation by
differentials is composed with the models. -/
theorem exists_diffeomorph_of_homeomorph_proved (o : Manifold.Orientation (𝓡 3) M)
    (o' : Manifold.Orientation (𝓡 3) M')
    (h : ∃ f : M ≃ₜ M', o.HomeomorphPreserves o' f) :
    ∃ D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M', o.Preserves o' D := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨N, _, _, _, oN, Φ, hΦ⟩ := Manifold.exists_type_zero_diffeomorph o
  obtain ⟨N', _, _, _, oN', Φ', hΦ'⟩ := Manifold.exists_type_zero_diffeomorph o'
  have : T2Space N := Φ.toHomeomorph.symm.t2Space
  have : T2Space N' := Φ'.toHomeomorph.symm.t2Space
  have : CompactSpace N := Φ.toHomeomorph.symm.compactSpace
  have : CompactSpace N' := Φ'.toHomeomorph.symm.compactSpace
  have : ConnectedSpace N :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  have : ConnectedSpace N' :=
    Φ'.toHomeomorph.symm.surjective.connectedSpace Φ'.toHomeomorph.symm.continuous
  have h1 : oN.HomeomorphPreserves o Φ.toHomeomorph :=
    Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun x _ => (Φ.contMDiff x).mdifferentiableAt (by simp)) fun x _ => hΦ x
  have hΦs := hΦ'.diffeomorph_symm
  have h2 : o'.HomeomorphPreserves oN' Φ'.toHomeomorph.symm :=
    Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun x _ => (Φ'.symm.contMDiff x).mdifferentiableAt (by simp)) fun x _ => hΦs x
  have h3 : oN.HomeomorphPreserves oN' ((Φ.toHomeomorph.trans f).trans Φ'.toHomeomorph.symm) :=
    (h1.trans_of_isInteriorPoint hf fun _ _ =>
      BoundarylessManifold.isInteriorPoint).trans_of_isInteriorPoint
        h2 fun _ _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨Ψ, hΨ⟩ := _root_.Port.exists_diffeomorph_of_homeomorph oN.toPort oN'.toPort _
    h3.portPreserves
  rw [Manifold.Orientation.preserves_toPort_iff] at hΨ
  refine ⟨(Φ.symm.trans Ψ).trans Φ', fun x => ?_⟩
  have h4 : o.PreservesAt oN' (Ψ ∘ Φ.symm) x :=
    (hΨ (Φ.symm x)).comp (hΦ.diffeomorph_symm x)
      ((Ψ.contMDiff _).mdifferentiableAt (by simp))
      ((Φ.symm.contMDiff x).mdifferentiableAt (by simp))
  exact Manifold.Orientation.PreservesAt.comp (f := ⇑Ψ ∘ ⇑Φ.symm) (x := x) (hΦ' (Ψ (Φ.symm x))) h4
    ((Φ'.contMDiff _).mdifferentiableAt (by simp))
    (((Φ.symm.trans Ψ).contMDiff x).mdifferentiableAt (by simp))

end Canon.Port
