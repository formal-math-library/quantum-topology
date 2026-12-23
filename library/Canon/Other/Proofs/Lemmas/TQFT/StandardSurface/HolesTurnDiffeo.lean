import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PlanarSymmetry
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HolesTurn

/-!
# Half turns of consecutive holes as diffeomorphisms

The faded half turn of the disc about consecutive holes is a symmetry of the profile, so it gives
a diffeomorphism of the standard surface, which preserves orientation and fixes the surface beyond
the annulus.

## Main definitions

* `Canon.StandardSurface.holesTurnSymmetry`: the symmetry;
* `Canon.StandardSurface.holesTurnDiffeo`: the diffeomorphism of the surface.
-/

noncomputable section

open Set Filter
open scoped Manifold Topology ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction
open Skein.Torus (planeManifoldOrientation)

variable {g i j : ℕ}

/-- The turn preserves the orientation of the plane. -/
theorem isOrientationPreserving_holesTurn (h : i < j) (n : ℤ) :
    IsOrientationPreserving planeManifoldOrientation planeManifoldOrientation
      (holesTurn i j n) := by
  let w₀ : ℝ × ℝ := (3 * (i : ℝ), 0)
  have hid : holesTurn i j n =ᶠ[𝓝 w₀] id := by
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
      (show w₀.1 < 3 * (i : ℝ) + 8 / 5 by simp [w₀])] with w hw
    exact holesTurn_eq_self_of_le h n (le_of_lt hw)
  exact fun p => PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ => ((contDiff_holesTurn i j n).contMDiff.of_le (by simp)) y)
    (fun y _ => bijective_differential_of_leftInverse
      ((contDiff_holesTurn i j n).contMDiff.mdifferentiableAt (by simp))
      ((contDiff_holesTurn i j (-n)).contMDiff.mdifferentiableAt (by simp))
      (holesTurn_leftInverse i j n))
    (mem_univ w₀) ((preservesOrientationAt_id w₀).congr hid) (mem_univ p)

variable (g) in
/-- The turn as a symmetry of the profile. -/
def holesTurnSymmetry (h : i < j) (hj : j ≤ g) (n : ℤ) : PlanarSymmetry g where
  toFun := holesTurn i j n
  invFun := holesTurn i j (-n)
  contDiff_toFun := contDiff_holesTurn i j n
  contDiff_invFun := contDiff_holesTurn i j (-n)
  left_inv := holesTurn_leftInverse i j n
  right_inv w := by simpa using holesTurn_leftInverse i j (-n) w
  isOrientationPreserving_toFun := isOrientationPreserving_holesTurn h n
  profile_eq := profile_holesTurn h hj n

variable (g) in
/-- The turn of the surface. -/
def holesTurnDiffeo (h : i < j) (hj : j ≤ g) (n : ℤ) : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g :=
  (holesTurnSymmetry g h hj n).surfaceDiffeo

/-- The coordinates of a turned point. -/
theorem incl_holesTurnDiffeo (h : i < j) (hj : j ≤ g) (n : ℤ) (p : Surface g) :
    incl (holesTurnDiffeo g h hj n p) =
      !₂[(holesTurn i j n (plane p)).1, (holesTurn i j n (plane p)).2, incl p 2] := rfl

/-- Beyond the annulus the turn fixes the surface. -/
theorem holesTurnDiffeo_eq_self (h : i < j) (hj : j ≤ g) (n : ℤ) {p : Surface g}
    (hp : holesOuter i j ^ 2 ≤ sqDist i j (plane p)) : holesTurnDiffeo g h hj n p = p := by
  refine isEmbedding_incl.injective ?_
  rw [incl_holesTurnDiffeo, holesTurn_eq_self h n hp]
  ext l
  fin_cases l <;> simp [plane]

/-- Near the point furthest to the left the turn does nothing. -/
theorem holesTurnDiffeo_eventuallyEq_id (h : i < j) (hj : j ≤ g) (n : ℤ) :
    ⇑(holesTurnDiffeo g h hj n) =ᶠ[𝓝 (base g)] id := by
  have hb : (plane (base g)).1 < 3 * (i : ℝ) + 8 / 5 := by
    simp [plane]
    linarith [i.cast_nonneg (α := ℝ), g.cast_nonneg (α := ℝ)]
  filter_upwards [(isOpen_lt (continuous_fst.comp continuous_plane) continuous_const).mem_nhds hb]
    with p hp
  refine isEmbedding_incl.injective ?_
  rw [incl_holesTurnDiffeo, holesTurn_eq_self_of_le h n (le_of_lt hp)]
  ext l
  fin_cases l <;> simp [plane]

/-- The turn fixes the point furthest to the left. -/
theorem holesTurnDiffeo_base (h : i < j) (hj : j ≤ g) (n : ℤ) :
    holesTurnDiffeo g h hj n (base g) = base g :=
  (holesTurnDiffeo_eventuallyEq_id h hj n).eq_of_nhds

/-- The turn preserves each orientation of the connected surface. -/
theorem isOrientationPreserving_holesTurnDiffeo [PreconnectedSpace (Surface g)]
    (o : ManifoldOrientation (𝓡 2) (Surface g)) (h : i < j) (hj : j ≤ g) (n : ℤ) :
    IsOrientationPreserving o o (holesTurnDiffeo g h hj n) := fun p =>
  PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ => ((holesTurnDiffeo g h hj n).contMDiff.of_le (by simp)) y)
    (fun y _ => bijective_differential ((holesTurnDiffeo g h hj n).isLocalDiffeomorph y) (by simp))
    (mem_univ (base g))
    ((preservesOrientationAt_id _).congr (holesTurnDiffeo_eventuallyEq_id h hj n)) (mem_univ p)

end Canon.StandardSurface

end
