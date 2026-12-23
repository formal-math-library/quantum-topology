/-
Tests for the opposite of an extended surface.
-/
import Canon.Published3.Bordism.OppositeSurface
import Canon.Published2.DecoratedSurface.Opposite
import Canon.Bordism.ThreeDimExtendedTQFT.Sanity

/-!
# Tests for `Published3.ExtendedSurface.opposite`

The opposite surface has the same points, the opposite orientation and the same subspace, and its
intersection form is the negative one.  An extended surface with a point differs from its opposite,
and the opposite of the opposite is the surface itself.  The opposite of a surface with coloured
points and a cohomology class, for which the signs and vectors of the points change too, is this one
when the points and the class are forgotten.
-/

noncomputable section

namespace Published3.ExtendedSurface.OppositeSanity

open scoped Manifold
open AlgebraicTopology

/-- The opposite surface has the same points and the opposite orientation. -/
theorem surface_opposite (S : BordismB.ExtendedSurface) :
    (opposite S).surface = S.surface.reverse :=
  rfl

/-- The subspace is the same. -/
theorem lagrangian_opposite (S : BordismB.ExtendedSurface) :
    HEq (opposite S).lagrangian S.lagrangian :=
  HEq.rfl

/-- The opposite of a decorated surface, whose coloured points change their signs and vectors, is
the opposite of its underlying extended surface when the decoration is forgotten. -/
theorem toExtendedSurface_opposite {r : ℕ} (S : CGP.DecoratedSurface r) :
    (Published2.DecoratedSurface.opposite S).toExtendedSurface = opposite S.toExtendedSurface :=
  rfl

/-- The opposite of the opposite surface is the surface. -/
theorem opposite_opposite (S : BordismB.ExtendedSurface) : opposite (opposite S) = S :=
  BordismB.ThreeDimExtendedTQFTSanity.reverse_reverse S

/-- An extended surface with a point is not its own opposite. -/
theorem opposite_ne (S : BordismB.ExtendedSurface) [Nonempty S.surface.carrier] :
    opposite S ≠ S := by
  intro h
  have ho := congr_arg_heq (fun T : BordismB.ExtendedSurface => T.surface.orientation) h
  have hx := congrArg (fun o : Manifold.Orientation (𝓡 2) S.surface.carrier =>
    o.toFun (Classical.arbitrary _)) (eq_of_heq ho)
  exact Module.Ray.ne_neg_self _ hx.symm

/-- For instance, the extended sphere is not its own opposite. -/
theorem opposite_twoSphere_ne : opposite BordismB.extendedTwoSphere ≠ BordismB.extendedTwoSphere :=
  have := BordismB.nonempty_extendedTwoSphere_carrier
  opposite_ne _

/-- The intersection form of the opposite surface is the negative of that of the surface. -/
theorem isCupPairing_opposite (S : BordismB.ExtendedSurface)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)}
    (h : S.surface.IsCupPairing (p := 1) (q := 1) ℝ β) :
    (opposite S).surface.IsCupPairing (p := 1) (q := 1) ℝ
      (-β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)) :=
  (BordismB.ThreeDimExtendedTQFTSanity.reverse_lagrangian_isotropic S h).1

end Published3.ExtendedSurface.OppositeSanity

end
