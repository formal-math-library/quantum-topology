/-
Tests for the trivial links in the thickened sphere.
-/
import Canon.Published2.VirtualLink.Latitudes
import Canon.Published2.VirtualLink.OfLink.Sanity
import Canon.Virtual.VirtualLinkOf.Sanity

/-!
# Tests for the trivial links in the thickened sphere

The circles of different latitudes have a diagram without crossings on the sphere, so the link has
the virtual link of the trivial link in `ℝ³` with as many components, and not the virtual Hopf link.
The circles run around the axis in the positive direction.
-/

namespace Published2.VirtualLinkSanity

open Published2.VirtualLink GaussDiagramB Module Virtual
open scoped Manifold

variable {n : ℕ} [NeZero n] (c : Fin n ↪ Set.Ioo (-1 : ℝ) 1)

/-- Value. The component `i` lies over the points `(r cos t, r sin t, c i)` of the sphere. -/
theorem proj_latitudes (i : Fin n) (t : ℝ) (k : Fin 3) :
    ((latitudes c).proj i t : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).1 k =
      ![√(1 - c i ^ 2) * Real.cos t, √(1 - c i ^ 2) * Real.sin t, (c i : ℝ)] k :=
  rfl

/-- Value. The sphere carries its standard orientation. -/
theorem orientation_latitudes : (latitudes c).orientation = Manifold.sphereOrientation 2 :=
  rfl

/-- Value. The whole link lies at the height `1/2`, so there are no crossings. -/
theorem height_latitudes (i : Fin n) (t : ℝ) : (latitudes c).height i t = 1 / 2 :=
  rfl

/-- Property. The projection of the link to the sphere is regular. -/
theorem isRegular_latitudes : (latitudes c).IsRegular := by
  refine ⟨fun i t h => mfderiv_latitude_ne_zero (c i) t (ContinuousLinearMap.ext fun v : ℝ => ?_),
    fun i j k s t u _ _ => Or.inl ((height_latitudes c i s).trans (height_latitudes c j t).symm),
    fun i j s t _ h => absurd ((height_latitudes c i s).trans (height_latitudes c j t).symm) h⟩
  have h1 : v = v • (1 : ℝ) := by simp
  rw [h1]
  exact (map_smul (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (latitude (c i)) t) v (1 : ℝ)).trans
    ((congrArg (fun w : EuclideanSpace ℝ (Fin 2) => v • w) h).trans (smul_zero v))

/-- Value. The Gauss diagrams of the link are those without arrows. -/
theorem hasGaussDiagram_latitudes_iff (G : GaussDiagramB n) :
    (latitudes c).HasGaussDiagram G ↔ G.arrows = 0 :=
  (and_iff_right (isRegular_latitudes c)).trans
    (Witnesses.no_crossings_iff
      (fun i s j t => (latitudes c).proj i s = (latitudes c).proj j t ∧
        (latitudes c).height j t < (latitudes c).height i s)
      (fun i s j t => IsPositivePair ((latitudes c).orientation.toFun ((latitudes c).proj i s))
        ((latitudes c).tangent i s) ((latitudes c).tangent j t))
      (fun i s j t _ _ _ _ h =>
        h.2.ne ((height_latitudes c j t).trans (height_latitudes c i s).symm)) G)

/-- Value. The link has the virtual link of the trivial link with `n` components. -/
theorem hasVirtualLink_latitudes :
    HasVirtualLink (latitudes c).orientation (latitudes c).link (ofLink (Knot.unlink n)) :=
  hasVirtualLink_of_hasGaussDiagram
    ((hasGaussDiagram_latitudes_iff c (SurfaceLink.emptyGauss n)).2 rfl)
    ((ofGaussDiagram_eq_iff_mem _ _).1 (ofLink_unlink (SurfaceLink.emptyGauss n) rfl).symm)

/-- Non-example. Two circles of different latitudes are not a virtual Hopf link. -/
theorem not_hasGaussDiagram_latitudes (c : Fin 2 ↪ Set.Ioo (-1 : ℝ) 1) (s : ℤˣ) :
    ¬ (latitudes c).HasGaussDiagram (virtualHopfDiagram s) :=
  fun h => one_ne_zero ((hasGaussDiagram_latitudes_iff c _).1 h)

end Published2.VirtualLinkSanity
