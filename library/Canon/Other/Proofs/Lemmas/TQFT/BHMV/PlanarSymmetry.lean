import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PlaneTransport
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Twist

/-!
# Symmetries of the profile of a standard handlebody

A diffeomorphism of the plane of the holes that keeps the planar profile, times the identity of
the height, keeps the rounded profile and the open standard handlebody. So it restricts to
diffeomorphisms of the standard surface and of the handlebody.

## Main definitions

* `Canon.HandlebodyProfile.PlanarSymmetry`: such a diffeomorphism of the plane;
* `Canon.HandlebodyProfile.PlanarSymmetry.surfaceDiffeo`: its restriction to the surface;
* `Canon.HandlebodyProfile.PlanarSymmetry.handlebodyDiffeo`: its restriction to the handlebody.
-/

noncomputable section

open Set Filter
open scoped Manifold Topology ContDiff

namespace Canon.HandlebodyProfile

open BHMVPlanar (spaceLift contMDiff_spaceLift spaceLift_leftInverse
  isOrientationPreserving_spaceLift)
open Skein.Torus (planeManifoldOrientation)
open RegularFunction
open StandardSurface (plane Space)

/-- A diffeomorphism of the plane, preserving its orientation, that keeps the profile of genus
`g`. -/
structure PlanarSymmetry (g : ℕ) where
  /-- The map. -/
  toFun : ℝ × ℝ → ℝ × ℝ
  /-- Its inverse. -/
  invFun : ℝ × ℝ → ℝ × ℝ
  contDiff_toFun : ContDiff ℝ ∞ toFun
  contDiff_invFun : ContDiff ℝ ∞ invFun
  left_inv : Function.LeftInverse invFun toFun
  right_inv : Function.RightInverse invFun toFun
  isOrientationPreserving_toFun :
    IsOrientationPreserving planeManifoldOrientation planeManifoldOrientation toFun
  profile_eq : ∀ w z,
    profile g !₂[(toFun w).1, (toFun w).2, z] = profile g !₂[w.1, w.2, z]

namespace PlanarSymmetry

variable {g : ℕ} (P : PlanarSymmetry g)

/-- The inverse symmetry. -/
def symm : PlanarSymmetry g where
  toFun := P.invFun
  invFun := P.toFun
  contDiff_toFun := P.contDiff_invFun
  contDiff_invFun := P.contDiff_toFun
  left_inv := P.right_inv
  right_inv := P.left_inv
  isOrientationPreserving_toFun := fun q => by
    refine PreservesOrientationAt.of_comp_left (o'' := planeManifoldOrientation) (g := P.toFun)
      (P.isOrientationPreserving_toFun (P.invFun q)) ?_
      (P.contDiff_toFun.contMDiff.mdifferentiableAt (by simp))
      (P.contDiff_invFun.contMDiff.mdifferentiableAt (by simp))
    rw [P.right_inv.comp_eq_id]
    exact preservesOrientationAt_id q
  profile_eq w z := by rw [← P.profile_eq (P.invFun w) z, P.right_inv w]

/-- The map of space: the map of the plane times the identity of the height. -/
def space : Space → Space := spaceLift P.toFun

lemma contMDiff_space : ContMDiff (𝓡 3) (𝓡 3) ∞ P.space := contMDiff_spaceLift P.contDiff_toFun

lemma symm_space_space (q : Space) : P.symm.space (P.space q) = q :=
  spaceLift_leftInverse P.left_inv q

lemma space_symm_space (q : Space) : P.space (P.symm.space q) = q :=
  spaceLift_leftInverse P.right_inv q

lemma isOrientationPreserving_space :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) P.space :=
  isOrientationPreserving_spaceLift P.contDiff_toFun P.contDiff_invFun P.left_inv
    P.isOrientationPreserving_toFun

lemma space_two (q : Space) : P.space q 2 = q 2 := by simp [space, spaceLift]

/-- The map of space keeps the profile. -/
lemma profile_space (q : Space) : profile g (P.space q) = profile g q :=
  (profile_congr (q' := !₂[(P.toFun (q 0, q 1)).1, (P.toFun (q 0, q 1)).2, q 2])
    (by simp [space, spaceLift]) (by simp [space, spaceLift])).trans
    ((P.profile_eq _ _).trans (profile_congr (by simp) (by simp)))

/-- The map of space keeps the rounded profile. -/
lemma rounded_space (q : Space) : rounded g (P.space q) = rounded g q := by
  rw [rounded, rounded, profile_space, space_two]

/-- The map of space commutes with squeezing. -/
lemma space_squeeze (q : Space) : P.space (squeeze g q) = squeeze g (P.space q) := by
  ext i
  fin_cases i <;> simp [squeeze, profile_space, space_two] <;> simp [space, spaceLift]

/-- The restriction to the surface. -/
def surfaceMap (a : Surface g) : Surface g :=
  ⟨P.space (incl a), (P.rounded_space _).trans (toFun_incl a)⟩

lemma incl_surfaceMap (a : Surface g) : incl (P.surfaceMap a) = P.space (incl a) := rfl

lemma contMDiff_surfaceMap : ContMDiff (𝓡 2) (𝓡 2) ∞ P.surfaceMap :=
  contMDiff_of_incl (P.contMDiff_space.comp contMDiff_incl)

/-- The diffeomorphism of the surface. -/
def surfaceDiffeo : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g where
  toFun := P.surfaceMap
  invFun := P.symm.surfaceMap
  left_inv _ := isEmbedding_incl.injective (P.symm_space_space _)
  right_inv _ := isEmbedding_incl.injective (P.space_symm_space _)
  contMDiff_toFun := P.contMDiff_surfaceMap
  contMDiff_invFun := P.symm.contMDiff_surfaceMap

/-- The restriction to the handlebody. -/
def handlebodyMap (x : standardHandlebodyUnion [g]) : standardHandlebodyUnion [g] :=
  ⟨P.space x, mem_handlebody.2 (by
    obtain ⟨h0, h1, h2⟩ := mem_handlebody.1 x.2
    rw [profile_space, space_two]
    exact ⟨h0, h1, h2⟩)⟩

lemma contMDiff_handlebodyMap : ContMDiff (𝓡 3) (𝓡 3) ∞ P.handlebodyMap := fun x =>
  (ContMDiffWithinAt.subtypeVal_comp_iff _ P.handlebodyMap univ x).1
    ((P.contMDiff_space.comp contMDiff_subtype_val) x)

/-- The diffeomorphism of the handlebody. -/
def handlebodyDiffeo : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardHandlebodyUnion [g] where
  toFun := P.handlebodyMap
  invFun := P.symm.handlebodyMap
  left_inv _ := Subtype.ext (P.symm_space_space _)
  right_inv _ := Subtype.ext (P.space_symm_space _)
  contMDiff_toFun := P.contMDiff_handlebodyMap
  contMDiff_invFun := P.symm.contMDiff_handlebodyMap

lemma isOrientationPreserving_handlebodyDiffeo :
    IsOrientationPreserving (standardHandlebodyOrientation [g])
      (standardHandlebodyOrientation [g]) P.handlebodyDiffeo := fun x =>
  PreservesOrientationAt.of_comp_left (o'' := standardOrientation 3) (g := Subtype.val)
    (isOrientationPreserving_standardHandlebodyOrientation _ _)
    ((P.isOrientationPreserving_space.comp
      (isOrientationPreserving_standardHandlebodyOrientation [g])
      (P.contMDiff_space.mdifferentiable (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))) x)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (P.contMDiff_handlebodyMap.mdifferentiableAt (by simp))

end PlanarSymmetry

end Canon.HandlebodyProfile

end
