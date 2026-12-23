import Mathlib.Topology.Homotopy.Path

/-!
# Classes of paths with cast end points

Casting the end points of a composite of classes of paths casts those of its parts, reversing
a class twice gives it back, and maps carry composites and reverses to composites and reverses.

## Main results

* `Canon.quotient_cast_trans`: a composite cast at all three points.
* `Canon.quotient_trans_cast_right`: a composite cast at its last point.
* `Canon.quotient_symm_symm`, `Canon.quotient_trans_symm`: reverses of reverses and composites.
* `Canon.quotient_map_trans`, `Canon.quotient_map_symm`: images of composites and reverses.
-/

noncomputable section

open Path.Homotopic (Quotient)

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- A composite cast at its ends is the composite of the parts cast at any equal middle point. -/
theorem quotient_cast_trans {x y z x' y' z' : X} (γ : Quotient x y) (δ : Quotient y z)
    (hx : x' = x) (hy : y' = y) (hz : z' = z) :
    (γ.trans δ).cast hx hz = (γ.cast hx hy).trans (δ.cast hy hz) := by
  subst hx hy hz
  simp

/-- A composite cast at its last point is the composite with the second part cast. -/
theorem quotient_trans_cast_right {x y z z' : X} (hz : z' = z) (p : Quotient x y)
    (q : Quotient y z) : (p.trans q).cast rfl hz = p.trans (q.cast rfl hz) := by
  subst hz
  simp

/-- A class reversed twice is the class. -/
theorem quotient_symm_symm {x y : X} (γ : Quotient x y) : γ.symm.symm = γ := by
  induction γ using Path.Homotopic.Quotient.ind with | mk a => ?_
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]

/-- The reverse of a composite is the composite of the reverses in the other order. -/
theorem quotient_trans_symm {x y z : X} (γ : Quotient x y) (δ : Quotient y z) :
    (γ.trans δ).symm = δ.symm.trans γ.symm := by
  induction γ, δ using Path.Homotopic.Quotient.ind₂
  simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    Path.trans_symm]

/-- A map carries composites of path classes to composites. -/
theorem quotient_map_trans {Y : Type*} [TopologicalSpace Y] {x y z : X} (f : C(X, Y))
    (p : Quotient x y) (q : Quotient y z) : (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using Path.Homotopic.Quotient.ind with | mk a => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk b => ?_
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map, Path.map_trans]
  rfl

/-- A map carries reversed path classes to reversed ones. -/
theorem quotient_map_symm {Y : Type*} [TopologicalSpace Y] {x y : X} (f : C(X, Y))
    (p : Quotient x y) : p.symm.map f = (p.map f).symm := by
  induction p using Path.Homotopic.Quotient.ind with | mk a => ?_
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_symm]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

end Canon

end
