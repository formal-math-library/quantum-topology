import Canon.Lemmas.Bordism.ReverseCylinder
import Canon.Published2.Bordism.OrientationReversal

/-!
# Tests for the orientation reversal of a bordism

* The manifold and the two collars stay, the orientation becomes the opposite one.
* It is compatible with equivalence, gluing and cylinders, so it is a functor from the bordism
  category to itself, and it is an involution.
-/

noncomputable section

namespace Published2.Bordism.OrientationReversalSanity

open scoped Manifold ContDiff
open BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

/-- The orientation of the manifold is reversed. -/
theorem orientation_eq (W : BordismB M N) :
    (orientationReversal W).orientation = -W.orientation :=
  rfl

/-- The incoming end stays the incoming end, with the same collar. -/
theorem inCollar_eq (W : BordismB M N) : (orientationReversal W).inCollar = W.inCollar :=
  rfl

/-- The outgoing end stays the outgoing end, with the same collar. -/
theorem outCollar_eq (W : BordismB M N) : (orientationReversal W).outCollar = W.outCollar :=
  rfl

/-- A bordism with a point is changed. -/
theorem orientation_ne (W : BordismB M N) [Nonempty W.carrier] :
    (orientationReversal W).orientation ≠ W.orientation := by
  obtain ⟨x⟩ := ‹Nonempty W.carrier›
  intro h
  have h' : -W.orientation.toFun x = W.orientation.toFun x := congrArg (fun o => o.toFun x) h
  exact Module.Ray.ne_neg_self _ h'.symm

/-- The two reversals of which it is made can be done in either order. -/
theorem eq_reverse_timeReversal (W : BordismB M N) :
    orientationReversal W = W.timeReversal.reverse :=
  rfl

/-- Reversing twice gives the orientation back. -/
theorem orientation_twice (W : BordismB M N) :
    (orientationReversal (orientationReversal W)).orientation = W.orientation :=
  Manifold.Orientation.neg_neg _

/-- Equivalent bordisms have equivalent reversals. -/
theorem equiv_orientationReversal {W W' : BordismB M N} (h : W.Equiv W') :
    (orientationReversal W).Equiv (orientationReversal W') := by
  obtain ⟨ψ, hψ, hin, hout⟩ := h
  exact ⟨ψ, Manifold.Orientation.preserves_neg_neg_iff.2 hψ, hin, hout⟩

/-- The reversal of a gluing is the gluing of the reversals, in the same order. -/
theorem isGluing_orientationReversal {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    IsGluing (orientationReversal W₁) (orientationReversal W₂) (orientationReversal X) j₁ j₂ :=
  IsGluing.mk (W₁ := orientationReversal W₁) (W₂ := orientationReversal W₂)
    (X := orientationReversal X) h.continuous_left h.continuous_right h.injective_left
    h.injective_right h.range_union h.eq_iff
    (fun w hw => h.isLocalDiffeomorphAt_left w hw)
    (fun w hw => Manifold.Orientation.preservesAt_neg_neg_iff.2 (h.preservesAt_left w hw))
    (fun w hw => h.isLocalDiffeomorphAt_right w hw)
    (fun w hw => Manifold.Orientation.preservesAt_neg_neg_iff.2 (h.preservesAt_right w hw))
    h.isLocalDiffeomorphAt_bicollar h.exists_inCollar h.exists_outCollar

/-- The reversal of the cylinder over `M` is the cylinder over `M̄`. -/
theorem orientationReversal_cylinder (M : ClosedOrientedManifold m) :
    (orientationReversal (cylinder M)).Equiv (cylinder M.reverse) :=
  equiv_cylinder_of_diffeomorph (orientationReversal (cylinder M)) (cylinderDiffeomorph M)
    (fun _ => rfl) (fun _ => rfl)

end Published2.Bordism.OrientationReversalSanity

end
