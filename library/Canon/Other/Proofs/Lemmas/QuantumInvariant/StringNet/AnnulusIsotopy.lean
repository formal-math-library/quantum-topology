import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.AnnulusStackSpace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.PlaneMove

/-!
# Radial isotopies of annulus graphs

A change of radius that fixes both circles moves every graph of the annulus by an isotopy, which
leaves its class in the string-net space unchanged.
-/

open CategoryTheory MonoidalCategory Set Function

noncomputable section

namespace Canon.StringNet

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {V W : BoundaryValue Circle C}
  (G : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W))

omit [PivotalCategory C] in
/-- A change of radius that fixes both circles is a move of the annulus. -/
theorem isPlaneMove_radialMap {f : ℝ → ℝ} (hf : IsRadiusChange f) (h1 : f 1 = 1) (h2 : f 2 = 2) :
    IsPlaneMove annulus (range (annulusValue V W).point) (radialMap f) := by
  refine ⟨continuous_radialMap hf, radialMap_injective hf, fun z hz => ?_, ?_,
    isPlaneOrientationPreservingAt_radialMap hf⟩
  · show 1 < ‖radialMap f z‖ ∧ ‖radialMap f z‖ < 2
    rw [norm_radialMap hf]
    exact ⟨h1 ▸ hf.strictMono hz.1, h2 ▸ hf.strictMono hz.2⟩
  · rintro z ⟨b, rfl⟩
    rw [radialMap_congr (g := id) ?_, radialMap_id]
    rcases norm_annulusValue_point (V := V) (W := W) b with ⟨hn, -⟩ | ⟨hn, -⟩ <;>
      simp [hn, h1, h2]

/-- A graph of the annulus moved by a change of radius that fixes both circles. -/
def ColouredGraph.mapRadial {f : ℝ → ℝ} (hf : IsRadiusChange f) (h1 : f 1 = 1) (h2 : f 2 = 2) :
    ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W) :=
  G.mapPlane (isPlaneMove_radialMap hf h1 h2)

omit [PivotalCategory C] in
/-- Moving by a change of radius that fixes both circles is an isotopy. -/
theorem ColouredGraph.isIsotopic_mapRadial {f : ℝ → ℝ} (hf : IsRadiusChange f) (h1 : f 1 = 1)
    (h2 : f 2 = 2) : G.IsIsotopic (G.mapRadial hf h1 h2) :=
  G.isIsotopic_mapPlane (fun t => radialMap fun r => (1 - t) * r + t * f r)
    (continuous_radialMap_interpolate hf)
    (fun t ht => isPlaneMove_radialMap (hf.interpolate ht) (by simp [h1])
      (by simp only [h2]; ring))
    (fun z => (radialMap_congr (by simp)).trans (radialMap_id z))
    (fun z => radialMap_congr (by simp)) (isPlaneMove_radialMap hf h1 h2)

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- A change of radius that fixes both circles keeps the class of a graph. -/
theorem toSpace_mapRadial {f : ℝ → ℝ} (hf : IsRadiusChange f) (h1 : f 1 = 1) (h2 : f 2 = 2) :
    toSpace k _ _ _ (G.mapRadial hf h1 h2) = toSpace k _ _ _ G :=
  ((G.isIsotopic_mapRadial hf h1 h2).toSpace_eq k).symm

end Canon.StringNet
