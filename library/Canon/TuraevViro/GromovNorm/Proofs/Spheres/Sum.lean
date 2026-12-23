/-
The bound of the growth rate of a connected sum, as the assembly uses it.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.ReductionCover
import Canon.TuraevViro.GromovNorm.Proofs.Basic.TrivialCircle
import Canon.TuraevViro.GromovNorm.Proofs.Spheres.ConnectedSum

/-!
# Connected sums

The rates of two manifolds bounded by tori add up to a bound for the rate of their connected sum.

## Main results

* `TuraevViro.sumBound`
-/

open Set Topology TopologicalSpace

noncomputable section

namespace TuraevViro

/-- Taking a solid torus of revolution out of a chart in the interior keeps a bound. -/
theorem upperGrowthRate_le_of_isToralManifold_trivialCircle {M : Type} [TopologicalSpace M]
    (hM : Assembly.IsToralManifold M) {e : EuclideanSpace ℝ (Fin 3) → M} (he : IsOpenEmbedding e)
    {a : ℝ} (ha : ∀ T : GluedTetrahedra M, T.upperGrowthRate ≤ (a : EReal)) :
    ∀ T : GluedTetrahedra ↥(e '' {x | (√(x 0 ^ 2 + x 1 ^ 2) - 2) ^ 2 + x 2 ^ 2 < 1})ᶜ,
      T.upperGrowthRate ≤ (a : EReal) := by
  have := hM.compactSpace
  have := hM.t2Space
  obtain ⟨cs, -⟩ := Manifold3.exists_smoothStructure_halfSpace hM.manifold
  let : ChartedSpace (EuclideanHalfSpace 3) M := cs
  obtain ⟨k, B, -⟩ := Manifold3.exists_boundaryTori hM.tori
  obtain ⟨μ⟩ := hM.oriented
  refine upperGrowthRate_le_of_trivialCircle B μ he
    (fun x hx => ?_) ha
  have h := (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) he (x := x)).1 hx
  rwa [TopManifold.boundary_eq_empty_of_chartedSpace, mem_empty_iff_false] at h

/-- **The rates of two manifolds add up to a bound for the rate of their connected sum.** -/
theorem sumBound : Assembly.SumBound :=
  fun _ _ _ hA _ hB _ hP hsum _ _ ha hb =>
    upperGrowthRate_le_add_of_isConnectedSum hA hB hP hsum
      (fun _ _ hM _ he _ h => upperGrowthRate_le_of_isToralManifold_trivialCircle hM he h) ha hb

end TuraevViro

end
