import Canon.Other.Proofs.Manifold.Surface.IdealTriangulation
import Canon.Other.Proofs.Skein.FramedLink
import Canon.Other.Proofs.Skein.QuantumTrace.ClassicalTrace

/-!
# Closed curves transverse to an ideal triangulation

An immersed closed curve on a marked surface that crosses the edges of an ideal triangulation
transversally, and has transverse self-crossings inside the faces, is recorded by the word of its
passages through faces: the side of entry, the turn, and the sign of the turning of its tangent,
read from the self-crossings of the passage and, for a U-turn, from its direction.
-/

noncomputable section

open scoped Manifold ContDiff
open Set

namespace Canon

namespace IdealTriangulation

variable {S : MarkedSurface}

/-- The crossing of the open edge `e` by the curve `γ` at time `t` is transverse. -/
def CrossesTransversally (T : IdealTriangulation S) (γ : ℝ → S.carrier) (t : ℝ)
    (e : Fin T.numEdges) : Prop :=
  ∃ s ∈ Ioo (0 : ℝ) 1, T.edge e s = γ t ∧
    LinearIndependent ℝ ![(curveVelocity (𝓡∂ 2) (T.edge e).toFun s : EuclideanSpace ℝ (Fin 2)),
      (curveVelocity (𝓡∂ 2) γ t : EuclideanSpace ℝ (Fin 2))]

/-- The pairs of times strictly between `a` and `b` at which the curve `γ` crosses itself. -/
def doublePairs (γ : ℝ → S.carrier) (a b : ℝ) : Set (ℝ × ℝ) :=
  {z | a < z.1 ∧ z.1 < z.2 ∧ z.2 < b ∧ γ z.1 = γ z.2}

open scoped Classical in
/-- The sign of a passage without self-crossings from the point `x` of the side `n` of the
standard triangle to the point `y`: one, except for a U-turn to the right, that is one with `y`
after `x` on the side `n` run anticlockwise. -/
def simpleSign (n : Fin 3) (x y : EuclideanSpace ℝ (Fin 2)) : TriangleGluing.Turn → ℤˣ
  | .back => if y ∈ openSegment ℝ (stdTriangleVertex n) x then 1 else -1
  | _ => 1

/-- Between the times `a` and `b` the curve `γ` makes the passage `p`: it runs inside the face
from the side of entry to the side of exit, returning to another point for a U-turn, crosses
itself finitely many times, each transversally, and `p` has the sign of a passage without
self-crossings, changed once for each self-crossing. -/
def RunsAcross (T : IdealTriangulation S) (γ : ℝ → S.carrier) (a b : ℝ)
    (p : TriangleGluing.Step (Fin T.numFaces)) : Prop :=
  ∃ δ : ℝ → EuclideanSpace ℝ (Fin 2),
    ContinuousOn δ (Icc a b) ∧ δ a ∈ stdTriangleSide p.entry.2 ∧
      δ b ∈ stdTriangleSide p.exit.2 ∧ MapsTo δ (Ioo a b) stdTriangleInterior ∧
      (∀ x ∈ Icc a b, T.face p.entry.1 (δ x) = γ x) ∧
      (p.turn = .back → δ a ≠ δ b) ∧
      (doublePairs γ a b).Finite ∧
      (∀ z ∈ doublePairs γ a b,
        LinearIndependent ℝ ![(curveVelocity (𝓡∂ 2) γ z.1 : EuclideanSpace ℝ (Fin 2)),
          (curveVelocity (𝓡∂ 2) γ z.2 : EuclideanSpace ℝ (Fin 2))]) ∧
      p.sign = simpleSign p.entry.2 (δ a) (δ b) p.turn * (-1) ^ (doublePairs γ a b).ncard

/-- A closed immersed curve, given as a map of period one, is transverse to `T` and reads the word
`w`: there is an increasing sequence of crossing times, one for each passage in a period, at which
it crosses the edge of entry of the passage transversally, and up to the next crossing it makes
the passage, with its sign.


-/
def ReadsWord (T : IdealTriangulation S) (γ : ℝ → S.carrier) (w : T.gluing.CrossingWord) : Prop :=
  Function.Periodic γ 1 ∧ ContMDiff 𝓘(ℝ) (𝓡∂ 2) 1 γ ∧
    (∀ x, (curveVelocity (𝓡∂ 2) γ x : EuclideanSpace ℝ (Fin 2)) ≠ 0) ∧
    ∃ t : ℕ → ℝ, StrictMono t ∧ (∀ j, t (j + w.steps.length) = t j + 1) ∧
      ∀ j,
        let p := w.steps[j % w.steps.length]'(Nat.mod_lt _
          (List.length_pos_of_ne_nil w.steps_ne_nil))
        T.CrossesTransversally γ (t j) (T.side p.entry.1 p.entry.2) ∧
          T.RunsAcross γ (t j) (t (j + 1)) p

end IdealTriangulation

end Canon

end
