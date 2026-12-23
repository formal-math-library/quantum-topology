import Canon.Other.Proofs.Lemmas.Manifold.Surface.Orientation
import Canon.Other.Proofs.QuantumInvariant.StringNet.Graph

/-!
# The shear that straightens a picture of a two-valent vertex

The picture of a single vertex with two ends is carried onto a straight interval of the real axis
by an orientation-preserving piecewise linear map of the plane.
-/

open Set Function
open scoped Complex

noncomputable section

namespace Canon.StringNet

/-- The map `x + y i ↦ (x - 1/2) + (y - 1/4 + 3/2 |x - 1/2|) i`. -/
def shear (z : ℂ) : ℂ := ⟨z.re - 1 / 2, z.im - 1 / 4 + 3 / 2 * |z.re - 1 / 2|⟩

/-- The open square is open. -/
theorem isOpen_openUnitSquare : IsOpen openUnitSquare :=
  isOpen_Ioo.reProdIm isOpen_Ioo

/-- The shear is continuous. -/
theorem continuous_shear : Continuous shear := by
  have h : shear = fun z : ℂ => ((z.re - 1 / 2 : ℝ) : ℂ) +
      ((z.im - 1 / 4 + 3 / 2 * |z.re - 1 / 2| : ℝ) : ℂ) * Complex.I := by
    funext z; apply Complex.ext <;> simp [shear]
  rw [h]
  fun_prop

/-- The shear is injective. -/
theorem shear_injective : Injective shear := fun z w h => by
  simp only [shear, Complex.ext_iff] at h
  have hre : z.re = w.re := by linarith [h.1]
  refine Complex.ext hre ?_
  rw [hre] at h
  linarith [h.2]

/-- The shear preserves the orientation of the plane. -/
theorem isPlaneOrientationPreservingAt_shear (p : ℂ) : IsPlaneOrientationPreservingAt shear p := by
  refine isPlaneOrientationPreservingAt_of_isotopy (fun t z => ((z.re - t / 2 : ℝ) : ℂ) +
    ((z.im - t / 4 + t * (3 / 2) * |z.re - 1 / 2| : ℝ) : ℂ) * Complex.I) (by fun_prop) ?_ ?_ ?_ p
  · intro t _ z w h
    simp [Complex.ext_iff] at h
    have hre : z.re = w.re := by linarith [h.1]
    refine Complex.ext hre ?_
    rw [hre] at h
    linarith [h.2]
  · funext z; apply Complex.ext <;> simp
  · funext z; apply Complex.ext <;> simp [shear]

/-- The image of the square is within distance `2` of the origin. -/
theorem norm_shear_le {z : ℂ} (hz : z ∈ unitSquare) : ‖shear z‖ ≤ 2 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  have habs : |z.re - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have h0 := abs_nonneg (z.re - 1 / 2)
  calc ‖shear z‖ ≤ |(shear z).re| + |(shear z).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 1 / 2 + 3 / 2 := add_le_add habs (abs_le.2 ⟨by
        simp only [shear]; linarith, by simp only [shear]; linarith⟩)
    _ = 2 := by norm_num

/-- The real points of the image of the square lie between `-1/6` and `1/6`. -/
theorem abs_re_shear_le {z : ℂ} (hz : z ∈ unitSquare) (h : (shear z).im = 0) :
    |(shear z).re| ≤ 1 / 6 := by
  obtain ⟨-, h3, -⟩ := hz
  simp only [shear] at h ⊢
  linarith

variable {C : Type*}

/-- The segments of the picture of a vertex with two ends go onto the intervals `[-1/6, 0]` and
`[0, 1/6]`. -/
theorem shear_path (X : C) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    shear (SlicedNet.Segment.path ⟨SlicedNet.bottomPoint 2 0, SlicedNet.eventPoint 0 0 0 2, X⟩
        t) = ((-(1 - t) / 6 : ℝ) : ℂ) ∧
      shear (SlicedNet.Segment.path ⟨SlicedNet.bottomPoint 2 1, SlicedNet.eventPoint 0 0 0 2, X⟩
        t) = (((1 - t) / 6 : ℝ) : ℂ) := by
  have h1 := ht.1
  have h2 := ht.2
  constructor
  all_goals
    simp only [shear, SlicedNet.Segment.path, SlicedNet.Segment.start, SlicedNet.Segment.finish,
      SlicedNet.bottomPoint, SlicedNet.abscissa,
      SlicedNet.eventPoint]
    apply Complex.ext <;> norm_num
  · ring
  · rw [abs_of_nonpos (by linarith)]; ring
  · ring
  · rw [abs_of_nonneg (by linarith)]; ring

end Canon.StringNet
