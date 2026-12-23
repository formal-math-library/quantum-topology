import Canon.Other.Proofs.Lemmas.Manifold.Surface.PointedSphere
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SurfaceTransport
import Canon.Other.Proofs.TQFT.NonSemisimple.GradingSphere

/-!
# Simply connected decorated surfaces as spheres with points on a line

A simply connected decorated surface is relabelled to the round sphere with the south pole as
base point and any prescribed distinct real stereographic coordinates as points, all framed along
the real direction, as the grading spheres are.

## Main results

* `Canon.DecoratedSurface.exists_transport_sphere`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedSurface

open SphereCurves (sphere₂ southPole)

variable {r : ℕ} [r.AtLeastTwo]

/-- A point of the real line of the sphere, with its vector along the line. -/
def linePoint (x : ℝ) : TangentBundle (𝓡 2) sphere₂.carrier :=
  ⟨SpherePlane.point !₂[x, 0],
    differential (𝓡 2) (𝓡 2) SpherePlane.point !₂[x, 0] (EuclideanSpace.single 0 1)⟩

lemma linePoint_ne_southPole (x : ℝ) : (linePoint x).proj ≠ southPole := fun h ↦ by
  have h' := congrArg (fun p : UnitSphere 2 ↦ 1 + (p : EuclideanSpace ℝ (Fin 3)) 2) h
  simp only [linePoint, SpherePlane.point, SpherePlane.one_add_embedding] at h'
  simp [southPole] at h'
  nlinarith [sq_nonneg x]

lemma linePoint_injective : Injective fun x ↦ (linePoint x).proj := fun x y h ↦ by
  have h' := congrArg (fun p : UnitSphere 2 ↦ SpherePlane.projection p.1 0) h
  simpa [linePoint, SpherePlane.point, SpherePlane.projection_embedding] using h'

/-- A simply connected decorated surface is carried to the sphere with the south pole as base
point and its points at any distinct places of the real line, framed along it. -/
theorem exists_transport_sphere (S : DecoratedSurface r) [SimplyConnectedSpace S.surface.carrier]
    {x : Fin S.numPoints → ℝ} (hx : Injective x) :
    ∃ (D : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ sphere₂.carrier)
      (hD : IsOrientationPreserving S.surface.orientation sphere₂.orientation D),
      (∀ j, (S.transport D hD).basePoint j = southPole) ∧
        ∀ i, (S.transport D hD).point i = linePoint (x i) := by
  have hc : Subsingleton (Fin S.numComponents) :=
    ⟨fun a b ↦ S.bijective_component.1 (Subsingleton.elim _ _)⟩
  obtain ⟨j₀, -⟩ := S.bijective_component.2
    (ConnectedComponents.mk (Classical.arbitrary S.surface.carrier))
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hu : u ≠ 0 := by simp [u]
  let p : Option (Fin S.numPoints) → TangentBundle (𝓡 2) S.surface.carrier :=
    fun i ↦ i.elim ⟨S.basePoint j₀, u⟩ S.point
  let q : Option (Fin S.numPoints) → TangentBundle (𝓡 2) sphere₂.carrier :=
    fun i ↦ i.elim ⟨southPole, u⟩ fun k ↦ linePoint (x k)
  have hp : Injective fun i ↦ (p i).proj := by
    rintro (_ | i) (_ | k) h
    · rfl
    · exact absurd h.symm (S.point_ne_basePoint k j₀)
    · exact absurd h (S.point_ne_basePoint i j₀)
    · exact congrArg some (S.injective_point h)
  have hq : Injective fun i ↦ (q i).proj := by
    rintro (_ | i) (_ | k) h
    · rfl
    · exact absurd h.symm (linePoint_ne_southPole _)
    · exact absurd h (linePoint_ne_southPole _)
    · exact congrArg some (hx (linePoint_injective h))
  obtain ⟨D, hD, hpq⟩ := S.surface.exists_diffeomorph_sphere_vectors hp hq
    (by rintro (_ | i); exacts [hu, S.vector_ne_zero i])
    (by rintro (_ | i); exacts [hu, SpherePlane.differential_point_ne_zero _ _ hu])
  exact ⟨D, hD, fun j ↦ Subsingleton.elim j₀ j ▸
    (congrArg Bundle.TotalSpace.proj (hpq none)).symm, fun i ↦ (hpq (some i)).symm⟩

end Canon.DecoratedSurface

end
