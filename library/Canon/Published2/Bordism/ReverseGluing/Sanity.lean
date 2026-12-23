/-
Tests of the diffeomorphism that turns a gluing around.
-/
import Canon.Bordism.TwoDim
import Canon.Published2.Bordism.ReverseGluing

namespace Published2.ReverseGluingTest

open scoped Manifold ContDiff
open BordismB Published2.Bordism

variable {m : ℕ} {M N P : ClosedOrientedManifold m} (W₁ : BordismB M N) (W₂ : BordismB N P)

/-- The points of the first piece stay where they are; the piece is now the second one. -/
theorem reverseGlue_glueInl (w : W₁.carrier) :
    reverseGlue W₁ W₂ (glueInl W₁ W₂ w) = glueInr W₂.reverse W₁.reverse w :=
  rfl

/-- The points of the second piece stay where they are; the piece is now the first one. -/
theorem reverseGlue_glueInr (w : W₂.carrier) :
    reverseGlue W₁ W₂ (glueInr W₁ W₂ w) = glueInl W₂.reverse W₁.reverse w :=
  rfl

/-- A map that is the identity on both pieces is the diffeomorphism. -/
theorem eq_reverseGlue {f : (glue W₁ W₂).carrier → (glue W₂.reverse W₁.reverse).carrier}
    (h₁ : ∀ w, f (glueInl W₁ W₂ w) = glueInr W₂.reverse W₁.reverse w)
    (h₂ : ∀ w, f (glueInr W₁ W₂ w) = glueInl W₂.reverse W₁.reverse w) :
    f = reverseGlue W₁ W₂ :=
  GluedSpace.hom_ext h₁ h₂

/-- The diffeomorphism preserves the orientations of the two bordisms from `P` to `M`. -/
theorem preserves_reverseGlue :
    (glue W₁ W₂).reverse.orientation.Preserves (glue W₂.reverse W₁.reverse).orientation
      (reverseGlue W₁ W₂) :=
  (isGluing_glue W₁ W₂).reverse.preserves_comparison (isGluing_glue W₂.reverse W₁.reverse)
    (fun _ => rfl) fun _ => rfl

/-- It does not preserve orientation when the gluing keeps its own orientation. -/
theorem not_preserves_reverseGlue (w : W₁.carrier) :
    ¬ (glue W₁ W₂).orientation.Preserves (glue W₂.reverse W₁.reverse).orientation
      (reverseGlue W₁ W₂) := fun h =>
  (h (glueInl W₁ W₂ w)).not_neg
    (Manifold.Orientation.neg_preserves_iff.1 (preserves_reverseGlue W₁ W₂) (glueInl W₁ W₂ w))

/-- The diffeomorphism carries the two collars to the two collars. -/
theorem reverseGlue_collars (p : EuclideanHalfSpace 1 × P.carrier)
    (q : EuclideanHalfSpace 1 × M.carrier) :
    reverseGlue W₁ W₂ ((glue W₁ W₂).reverse.inCollar p) =
        (glue W₂.reverse W₁.reverse).inCollar p ∧
      reverseGlue W₁ W₂ ((glue W₁ W₂).reverse.outCollar q) =
        (glue W₂.reverse W₁.reverse).outCollar q :=
  ⟨rfl, rfl⟩

/-- So the two bordisms from `P` to `M` are equivalent: reversing a composite gives the composite
of the reverses in the other order. -/
theorem reverse_glue_equiv : (glue W₁ W₂).reverse.Equiv (glue W₂.reverse W₁.reverse) :=
  ⟨reverseGlue W₁ W₂, preserves_reverseGlue W₁ W₂, ⟨1, one_pos, fun _ _ => rfl⟩,
    ⟨1, one_pos, fun _ _ => rfl⟩⟩

/-- The sphere glued from a disc and a cap, turned around, is glued from the disc and the cap
again. -/
theorem reverse_sphere_equiv : (glue disc cap).reverse.Equiv (glue disc cap) := by
  have h := reverse_glue_equiv disc cap
  rwa [show cap.reverse = disc from BordismB.reverse_reverse _] at h

end Published2.ReverseGluingTest
