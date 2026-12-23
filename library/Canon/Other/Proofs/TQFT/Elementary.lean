import Canon.Other.Proofs.Manifold.Morse
import Canon.Other.Proofs.TQFT.Bordism

/-!
# Elementary bordisms

A bordism is cut by a Morse function, along regular values between the critical values, into
bordisms each with at most one critical point. These are the elementary bordisms.

## Main definitions

* `Canon.Bordism.IsElementary`: some Morse function adapted to the bordism has at most one
  critical point.
-/

open scoped Manifold

noncomputable section

namespace Canon.Bordism

variable {d : ℕ} {X Y : ClosedOrientedManifold d}

/-- A bordism is elementary if it has a Morse function, `0` on the incoming and `1` on the
outgoing boundary, with at most one critical point. A cylinder is elementary, by a Morse function
without critical points.

-/
def IsElementary (W : Bordism X Y) : Prop :=
  ∃ f : W.carrier → ℝ,
    IsAdaptedMorseFunction (collarModel d) f W.inBoundary W.outBoundary ∧
    {x | IsCriticalPoint (collarModel d) f x}.Subsingleton

end Canon.Bordism
