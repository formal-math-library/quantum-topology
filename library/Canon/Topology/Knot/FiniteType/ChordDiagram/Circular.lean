import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Group

/-!
# Chord diagrams on the oriented circle

A chord diagram of order `n` is a set of `n` disjoint pairs of distinct points of an oriented
circle, up to the diffeomorphisms of the circle that keep its orientation. Such a diffeomorphism
can move the `2 n` points anywhere, but keeps their cyclic order. So a chord diagram is the same
as a way to join the points `0, …, 2 n - 1`, numbered along the orientation from a base point, in
pairs, up to moving the base point: up to the rotation `i ↦ i + 1` modulo `2 n`.
-/

namespace CircularChordDiagram

/-- A chord diagram of order `n` with a base point: the `2 n` endpoints are numbered
`0, …, 2 n - 1` along the orientation of the circle, starting after the base point, and the
pairing is given by the permutation that exchanges the two ends of every chord, which is an
involution without fixed points. -/
abbrev Pairing (n : ℕ) : Type :=
  {σ : Equiv.Perm (Fin (2 * n)) // σ * σ = 1 ∧ ∀ x, σ x ≠ x}

/-- The permutation of the endpoints `0, …, 2 n - 1` that exchanges the two ends of every chord. -/
def Pairing.toPerm {n : ℕ} (σ : Pairing n) : Equiv.Perm (Fin (2 * n)) :=
  σ.1

/-- Moving the base point back past one endpoint: every endpoint `i` is renumbered `i + 1` modulo
`2 n`, and the pairing is conjugated by this rotation. -/
def Pairing.rotate {n : ℕ} (σ : Pairing n) : Pairing n :=
  ⟨finRotate (2 * n) * σ.toPerm * (finRotate (2 * n))⁻¹, by
    rw [show ∀ g a : Equiv.Perm (Fin (2 * n)), g * a * g⁻¹ * (g * a * g⁻¹) = g * (a * a) * g⁻¹
      from fun g a => by group, show σ.toPerm * σ.toPerm = 1 from σ.2.1, mul_one,
      mul_inv_cancel], fun x h =>
    σ.2.2 ((finRotate (2 * n)).symm x) (by
      have h' : (finRotate (2 * n)).symm (finRotate (2 * n) (σ.1 ((finRotate (2 * n)).symm x))) =
          (finRotate (2 * n)).symm x := congrArg (finRotate (2 * n)).symm h
      rwa [Equiv.symm_apply_apply] at h')⟩

/-- The second pairing is the first one seen from a base point moved back past one endpoint.
Chord diagrams are the classes of the equivalence relation that this generates. -/
def Pairing.IsRotation {n : ℕ} (σ τ : Pairing n) : Prop :=
  τ = σ.rotate

end CircularChordDiagram

/-- The set `A_n` of chord diagrams of order `n` on the oriented circle: the ways to join `2 n`
points of the circle in `n` pairs, two of them identified when an orientation preserving
diffeomorphism of the circle carries one to the other. It is given here as the set of pairings of
the points `0, …, 2 n - 1`, numbered along the orientation, up to the rotations of the numbering.

See more: cdm-vassiliev-book p.80
See more: bar-natan-vassiliev-invariants p.4 -/
def CircularChordDiagram (n : ℕ) : Type :=
  Quot (CircularChordDiagram.Pairing.IsRotation (n := n))
