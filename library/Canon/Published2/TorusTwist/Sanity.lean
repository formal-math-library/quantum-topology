/-
Tests for the Dehn twists of the torus.
-/
import Canon.Knot.Peripheral
import Canon.Published2.SolidTorusTwist
import Canon.Published2.TorusTwist
import Canon.Surface.DehnTwist.Sanity

/-!
# Tests for the Dehn twists of the torus

The values in angles and on the two factor circles; the twists form an infinite cyclic group; the
mapping class of the twist by one turn is a right-handed Dehn twist about the circle `S¹ × {w}`, and
that of the twist by `n` turns is its `n`-th power; the twist of the solid torus restricts to the
twist of its boundary torus.
-/

namespace Published2.TorusTwistSanity

open TorusTwist
open scoped Manifold ContDiff

/-- Value. In angles the twist is the shear `(s, t) ↦ (s + n t, t)`. -/
theorem twist_exp (n : ℤ) (s t : ℝ) :
    twist n (Circle.exp s, Circle.exp t) = (Circle.exp (s + n * t), Circle.exp t) := by
  refine Prod.ext ?_ rfl
  change Circle.exp t ^ n * Circle.exp s = Circle.exp (s + n * t)
  rw [← Circle.exp_intCast_mul, ← Circle.exp_add, add_comm]

/-- Value. The twist fixes every point of the circle `S¹ × {1}` along which it is made. -/
theorem twist_fst (n : ℤ) (a : Circle) : twist n (a, 1) = (a, 1) := by
  refine Prod.ext ?_ rfl
  change (1 : Circle) ^ n * a = a
  rw [one_zpow, one_mul]

/-- Value. The circle `{1} × S¹` goes to the curve that runs once along it and `n` times along the
first factor. -/
theorem twist_snd (n : ℤ) (b : Circle) : twist n (1, b) = (b ^ n, b) :=
  Prod.ext (mul_one _) rfl

/-- Property. The twists of the torus form a group: twisting by `n` turns after `m` turns is
twisting by `m + n` turns. -/
theorem twist_trans (m n : ℤ) : (twist m).trans (twist n) = twist (m + n) := by
  refine Homeomorph.ext fun p => Prod.ext ?_ rfl
  change p.2 ^ n * (p.2 ^ m * p.1) = p.2 ^ (m + n) * p.1
  rw [← mul_assoc, ← zpow_add, add_comm]

/-- The twist by `n` turns is the linear map of the torus with the rows `(1, n)` and `(0, 1)`. -/
theorem coe_slDiffeo_shearMatrix (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (n : ℤ) :
    (Torus.slDiffeo o (Surface.TorusShear.shearMatrix n) : Circle × Circle ≃ₜ Circle × Circle) =
      twist n := by
  refine Homeomorph.ext fun p => ?_
  rw [Torus.slDiffeo_apply]
  refine Prod.ext ?_ ?_
  · change p.1 ^ (1 : ℤ) * p.2 ^ n = p.2 ^ n * p.1
    rw [zpow_one, mul_comm]
  · change p.1 ^ (0 : ℤ) * p.2 ^ (1 : ℤ) = p.2
    rw [zpow_zero, zpow_one, one_mul]

/-- Link. The twist by one turn is an orientation-preserving diffeomorphism whose mapping class is a
right-handed Dehn twist about each circle `S¹ × {w}` of the oriented torus. -/
theorem isDehnTwist_twist_one (w : Circle) :
    ∃ h : twist 1 ∈ Surface.diffeoGroup Surface.torusOrientation (∅ : Set (Circle × Circle)),
      Surface.IsDehnTwist Surface.torusOrientation ∅ (Set.range fun z : Circle => (z, w))
        (QuotientGroup.mk ⟨twist 1, h⟩) := by
  have h := coe_slDiffeo_shearMatrix Surface.torusOrientation 1
  refine ⟨h ▸ (Torus.slDiffeo Surface.torusOrientation (Surface.TorusShear.shearMatrix 1)).2, ?_⟩
  convert Surface.DehnTwistSanity.isDehnTwist_torus w using 1
  rw [Torus.modHom_apply, ← Surface.TorusShear.shearMatrix_one]
  exact congrArg _ (Subtype.ext h.symm)

/-- Non-example. The twists by different numbers of turns are not even homotopic; in particular only
the twist by `0` turns is homotopic to the identity. -/
theorem twist_homotopic_iff (m n : ℤ) :
    (twist m : C(Circle × Circle, Circle × Circle)).Homotopic (twist n) ↔ m = n := by
  rw [← coe_slDiffeo_shearMatrix Surface.torusOrientation m,
    ← coe_slDiffeo_shearMatrix Surface.torusOrientation n, Torus.coe_slDiffeo, Torus.coe_slDiffeo,
    Torus.monomialMap_homotopic_iff]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  simpa [Surface.TorusShear.shearMatrix] using congrFun (congrFun h 0) 1

/-- Link. On the boundary of the solid torus `S¹ × D²` the twist of the solid torus by `n` turns is
the twist of the torus by `n` turns, the meridian being the first factor. -/
theorem solidTorusTwist_torusInclusion (n : ℤ) (a b : Circle) :
    SolidTorusTwist.twist n (Knot.torusInclusion (b, a)) =
      Knot.torusInclusion (twist n (a, b)).swap :=
  rfl

end Published2.TorusTwistSanity
