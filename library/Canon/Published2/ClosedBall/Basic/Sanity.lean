/-
Tests for the closed unit ball as an oriented manifold with boundary.
-/
import Canon.Lasagna.Transport
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Manifold.Models.ClosedBallBoundary
import Canon.Models.Published2.ClosedBall.Orientation
import Canon.Models.Published2.ClosedBall.SphereOrientation
import Canon.Published2.ClosedBall.Basic

/-!
# Tests for the closed unit ball

The smooth maps into the ball are the smooth maps into `ℝⁿ` with values in the ball, which
determines its smooth structure.  The boundary of the ball is the unit sphere, and its orientation
is the only one for which the inclusion preserves orientation.  With this orientation the oriented
boundary of the ball is the unit sphere with its standard orientation.
-/

namespace Published2.ClosedBall.BasicSanity

open scoped Manifold ContDiff

/-- Value. The points of the closed ball are the points `x` of `ℝⁿ` with `‖x‖ ≤ 1`. -/
theorem range_val (n : ℕ) : Set.range (val : ClosedBall n → _) = {x | ‖x‖ ≤ 1} := by
  ext x
  simp [val, ClosedBall]

variable {n : ℕ} [NeZero n]

/-- Property. The inclusion into `ℝⁿ` is a smooth embedding, and a map into the closed ball is
smooth as soon as it is smooth as a map into `ℝⁿ`. -/
theorem isSmoothDomain_val : Manifold.IsSmoothDomain (𝓡∂ n) (val : ClosedBall n → _) :=
  isSmoothDomain

/-- Value. The boundary of the closed ball is the unit sphere. -/
theorem boundary_eq : (𝓡∂ n).boundary (ClosedBall n) = {x | ‖x.val‖ = 1} :=
  Set.ext isBoundaryPoint_iff

/-- Property. The inclusion of the closed ball into `ℝⁿ` preserves orientation. -/
theorem preserves_euclidean : (orientation n).Preserves (Manifold.Orientation.euclidean n) val :=
  preserves_val

/-- Uniqueness. The standard orientation is the only one for which the inclusion of the closed ball
into `ℝⁿ` preserves orientation. -/
theorem eq_orientation {o : Manifold.Orientation (𝓡∂ n) (ClosedBall n)}
    (h : o.Preserves (Manifold.Orientation.euclidean n) val) : o = orientation n :=
  h.eq_left preserves_val

/-- The opposite orientation is another one. -/
theorem neg_orientation_ne : -orientation n ≠ orientation n := by
  intro h
  have h1 := Manifold.Orientation.preserves_neg_neg_iff.2 (preserves_val (n := n))
  rw [h] at h1
  exact (preserves_val (mk 0 (by simp))).not_neg (h1 _)

/-- Link. The closed ball is the oriented manifold of the same name that the tests of the library
use, whose charts are inversions. -/
theorem exists_diffeomorph_closedBall :
    ∃ Φ : ClosedBall n ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ Manifold.ClosedBall n,
      (∀ x, (Φ x).val = x.val) ∧
        (orientation n).Preserves (Manifold.ClosedBall.orientation n) Φ :=
  ⟨(Published.Links.ClosedBallOrientation.diffeomorph n).symm, fun _ => rfl,
    (Published.Links.ClosedBallOrientation.preserves_diffeomorph n).diffeomorph_symm⟩

/-- Value. The oriented boundary of the closed ball is the unit sphere with its standard
orientation, outward normal first. -/
theorem isBoundary_sphere (n : ℕ) : (Manifold.sphereOrientation n).IsBoundary
    (fun x => mk x.1 (mem_sphere_zero_iff_norm.1 x.2).le) (orientation (n + 1)) := by
  obtain ⟨Φ, hΦ, h⟩ := exists_diffeomorph_closedBall (n := n + 1)
  let Ψ : ClosedBall (n + 1) ≃ₘ^1⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ Manifold.ClosedBall (n + 1) :=
    { toEquiv := Φ.toEquiv
      contMDiff_toFun := Φ.contMDiff.of_le (by simp)
      contMDiff_invFun := Φ.symm.contMDiff.of_le (by simp) }
  convert Manifold.Orientation.IsBoundary.of_diffeomorph
    ((Checks.SphereOrientation.isBoundary_sphereInclusion_iff n _).2 rfl) rfl Ψ h using 1
  exact funext fun x => (Φ.symm_apply_eq.2 (Subtype.ext (hΦ _).symm)).symm

/-- Value. In dimension one the ball is the segment `[-1, 1]`, with the direction of increasing
parameter. -/
theorem preserves_segment [Fact ((-1 : ℝ) < 1)] : (Manifold.Orientation.icc (-1) 1).Preserves
    (orientation 1) fun s : Set.Icc (-1 : ℝ) 1 => mk (EuclideanSpace.single 0 (s : ℝ))
      ((PiLp.norm_single _ _ _ _).trans_le (abs_le.2 s.2)) := by
  have hs : ContDiff ℝ ∞ fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t :=
    contDiff_euclidean.2 fun k => by simpa [Subsingleton.elim k 0] using contDiff_fun_id
  exact fun x => Manifold.Orientation.PreservesAt.of_comp_left (preserves_val _)
    (Manifold.Orientation.preserves_icc_euclidean (-1) 1 x)
    (isSmoothDomain.contMDiff.mdifferentiableAt (by simp))
    ((isSmoothDomain.contMDiff_of_comp
      (hs.contMDiff.comp contMDiff_subtypeVal_Icc)).mdifferentiableAt (by simp))

/-- Link. In dimension four the closed ball is the one of the skein lasagna modules. -/
theorem isUnitBall_val : Lasagna.IsUnitBall (orientation 4) val :=
  ⟨inferInstance, isSmoothDomain.contMDiff, isSmoothDomain.injective, Subtype.range_val,
    preserves_val⟩

end Published2.ClosedBall.BasicSanity
