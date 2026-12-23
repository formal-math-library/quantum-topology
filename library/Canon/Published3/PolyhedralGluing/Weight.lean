import Canon.Published3.PolyhedralGluing.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Pi

/-!
# Surfaces made of parallel copies of given discs

Given disjoint discs in the polyhedra of a 3-manifold, one can take several parallel copies of each.
The copies fit together to a surface when their numbers solve the matching equations.

## Main definitions

* `Published3.PolyhedralGluing.DiscSystem.arcWeight`: the number of arcs from one side of a face to
  another.
* `Published3.PolyhedralGluing.DiscSystem.matchingSolutions`: the solutions of the matching
  equations.
* `Published3.PolyhedralGluing.DiscSystem.IsParallelCopies`: the copies.
-/

namespace Published3.PolyhedralGluing.DiscSystem

variable {D : Type*} [Finite D] {G : PolyhedralGluing D} (A : G.DiscSystem)

/-- The discs of a system. A disc is the class of the crossings on its boundary curve, which goes
from crossing to crossing along the arcs and changes the face at each of them. -/
def Disc : Type _ :=
  Quot fun p q : Crossing A.count => q = A.arc p ∨ q = p.reverse G.flip A.count_flip

/-- The disc with a given crossing on its boundary. -/
def disc (p : Crossing A.count) : A.Disc :=
  Quot.mk _ p

variable {R : Type*} [DecidableEq D]

/-- The **number of arcs** from the side `d` to the side `e` of a face, in the boundary curves of
`x δ` parallel copies of every disc `δ` of the system.

See more: lackenby-certification-knottedness p.52
See more: lackenby-polynomial-reidemeister p.48
Convention: an arc with both ends on the side `d` is counted twice for `e = d`, once for each end. -/
def arcWeight [AddCommMonoid R] (x : A.Disc → R) (d e : D) : R :=
  ∑ i with (A.arc ⟨d, i⟩).1 = e, x (A.disc ⟨d, i⟩)

/-- The solutions `x` of the **matching equations** of a system of discs. There is one unknown for
each disc, and one equation for every two sides `d` and `e` of a glued face: the discs have as many
arcs from `d` to `e` as between the sides to which `d` and `e` are glued, when the disc `δ` is
counted `x δ` times.

See more: lackenby-certification-knottedness p.52
See more: lackenby-polynomial-reidemeister p.48
Convention: polyhedra and glued faces in place of 0-handles and 1-handles, and unknowns only for the discs of the given system, which are disjoint, so of pairwise compatible types. -/
def matchingSolutions (R : Type*) [Semiring R] : Submodule R (A.Disc → R) where
  carrier := {x | ∀ d e, G.glue d ≠ d → A.arcWeight x (G.glue d) (G.glue e) = A.arcWeight x d e}
  zero_mem' d e _ := by simp [arcWeight]
  add_mem' hx hy d e h := by
    have h1 := hx d e h
    have h2 := hy d e h
    simp only [arcWeight, Pi.add_apply, Finset.sum_add_distrib] at h1 h2 ⊢
    rw [h1, h2]
  smul_mem' c x hx d e h := by
    have h1 := hx d e h
    simp only [arcWeight, Pi.smul_apply, ← Finset.smul_sum] at h1 ⊢
    rw [h1]

omit [DecidableEq D] in
/-- The system of discs `S` is made of `x δ` **parallel copies** of every disc `δ` of the system
`A`. Each crossing of `S` is then a copy of a crossing of `A` on the same side. The copies of a
crossing are next to each other, in the place of that crossing, and an arc is a copy of an arc.

See more: lackenby-certification-knottedness p.52
See more: lackenby-polynomial-reidemeister p.48 -/
def IsParallelCopies (x : A.Disc → ℕ) (S : G.DiscSystem) : Prop :=
  ∃ π : Crossing S.count → Crossing A.count,
    (∀ p, (π p).1 = p.1) ∧
    (∀ d, Monotone fun i => (π ⟨d, i⟩).2.1) ∧
    (∀ p, π (S.arc p) = A.arc (π p)) ∧
    ∀ q, Nat.card {p // π p = q} = x (A.disc q)

end Published3.PolyhedralGluing.DiscSystem
