/-
The reducible surgeries on torus knots are L-spaces.
-/
import Canon.Lemmas.FloerAnalysis.INV.Proofs.MoveInputs
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.HatTriangleOfFredholm
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LSpaceSucc
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFactsOfRectangles
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFredholmAtComplexStructure
import Canon.Lemmas.Manifold3.TorusKnotSurgery.LensSurgery
import Canon.Surgery.UnknotCharacterisation.Proofs.LensLSpace

/-!
# The reducible surgeries on torus knots are L-spaces

For coprime `p ≥ 1` and `q ≥ 2` the surgery of slope `p q - 1` on `T(p, q)` is a lens space, so, by
the exact triangle, the surgery of slope `p q` is an L-space.

## Main results

* `FurtherProofs.UnknotSurgery.isLSpace_succ`: the slope after a positive L-space surgery.
* `Knot.isLSpace_torusKnot_surgery_mul`
-/

noncomputable section

open FloerAnalysis FloerAnalysis.Surgery HeegaardFloer
open scoped Manifold ContDiff ENNReal
open Metric (sphere)

namespace FurtherProofs.UnknotSurgery

open Knot

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- **The slope after a positive L-space surgery is an L-space surgery.** -/
theorem isLSpace_succ {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K}
    {n : ℤ} (hn : 1 ≤ n) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (hY : DehnSurgery.IsKnotFilling T n 1 Y) (hL : IsLSpace Y) {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hM : DehnSurgery.IsKnotFilling T (n + 1) 1 M) : IsLSpace M := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have h2 : (2 : ℝ≥0∞) < 3 := by norm_num
  have h3 : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hfred := fun (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (i j l : Fin 4)
      (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) =>
    Δ.hasTriangleFredholm_and_index_complexStructurePath h2 h3 hij hjl hil 1
  have htri := fun (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (z : Finset M.Surface) =>
    Δ.holdsForGenericPaths_triangleFacts (z := z)
  exact isLSpace_succ_of_isLSpace
    (INV.moveInputs_of_isotopy_of_handleslide
      (Isotopy.areEquivalent_of_triangles_and_models htri
        (Isotopy.hasBandModels_of_fredholm h2 h3 hfred))
      fun D D' z z' hz hD hD' e => HS.areEquivalent_of_triangles h2 h3 hfred htri D D' z z' hz
        hD hD' e)
    (fun _ _ _ _ _ _ _ h₀ _ _ _ _ _ _ h₁ =>
      (exists_hat_triangle_of_fredholm h2 h3 hfred htri h₀ h₁).2) hn hY hL hM

end FurtherProofs.UnknotSurgery

namespace Knot

/-- **The reducible surgery on a torus knot is an L-space.** For coprime `p ≥ 1` and `q ≥ 2` the
surgery of slope `p q` on `T(p, q)` is an L-space.

Route: the slope `p q - 1` gives the lens space `L(p q - 1, p²)`
(`Manifold3.TorusKnotSurgery.nonempty_homeomorph_lensSpace`), and the slope after an L-space
surgery gives an L-space. -/
theorem isLSpace_torusKnot_surgery_mul {p q : ℤ} (h : Int.gcd p q = 1) (hp : 1 ≤ p) (hq : 2 ≤ q)
    {T : Tube (torusKnot p q h)} (hT : T.IsZeroFramed) {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p * q] ![1] oM) :
    IsLSpace M := by
  have e : ∀ k : ℤ, (![k] : Fin 1 → ℤ) = fun _ => k := fun k => funext fun i => by
    fin_cases i; rfl
  have hn : 1 ≤ p * q - 1 := by nlinarith
  obtain ⟨Y, _, _, _, oY, hY⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere T hM.2.1
    (p := fun _ => p * q - 1) (q := fun _ => 1) fun _ => isCoprime_one_right
  have := hY.1
  obtain ⟨f⟩ := Manifold3.TorusKnotSurgery.nonempty_homeomorph_lensSpace h hT hM.2.1
    (P := p * q - 1) (Q := 1) (by norm_num) (by omega)
    (Manifold3.TorusKnotSurgery.isDehnSurgery_of_isOrientedDehnSurgery hY)
  have hco : IsCoprime (((p * q - 1).natAbs : ℕ) : ℤ) (1 * p ^ 2) := by
    rw [one_mul, Int.natAbs_of_nonneg (by omega)]
    exact IsCoprime.pow_right ⟨-1, q, by ring⟩
  refine FurtherProofs.UnknotSurgery.isLSpace_succ hn ⟨hT, oY, hY⟩
    (isLSpace_lensSpace_of_homeomorph (by omega) hco f.symm) ⟨hT, oM, ?_⟩
  rw [e, e] at hM
  rwa [sub_add_cancel]

end Knot

end
