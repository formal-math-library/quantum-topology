/-
Peripheral classes of normal loops and the Neumann–Zagier matrices of an ideal triangulation.
-/
import Canon.KnotResurgence.OneLoopInvariant
import Canon.ThreeDIndex.CuspTriangulation
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Neumann–Zagier matrices

A normal loop on the cusps has a class in the peripheral homology, given by its flux: at each side
of a truncation triangle, the number of times that the loop leaves the triangle there less the
number of times that it enters.  A choice of a pair of opposite edges in each tetrahedron, of an
edge to give up and of such a loop determines the Neumann–Zagier matrices `A` and `B`.

## Main definitions

* `SpineCalculus.loopClass`: the peripheral homology class of a normal loop.
* `SpineCalculus.neumannZagierA`, `SpineCalculus.neumannZagierB`: the matrices `A = G - G'` and
  `B = G'' - G'`.
-/

noncomputable section

open Finset

namespace SpineCalculus

open TuraevViro TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The side glued to the side `x = (t, a, b)` of the truncation triangle at the vertex `a` of
`t` that lies in the face opposite to `b`. -/
def gluedTriangleSide (T : GluedTetrahedra M) (x : T.Tet × Fin 4 × Fin 4) :
    T.Tet × Fin 4 × Fin 4 :=
  ((T.neighbourSide x.1 x.2.2).1, T.gluingPerm x.1 x.2.2 x.2.1, (T.neighbourSide x.1 x.2.2).2)

/-- Crossing a side of a truncation triangle twice leads back to it. -/
theorem gluedTriangleSide_involutive : Function.Involutive (gluedTriangleSide T) := by
  rintro ⟨t, a, b⟩
  simp only [gluedTriangleSide, neighbourSide, gluingPerm, Prod.mk.eta,
    Equiv.symm_apply_apply]
  obtain ⟨⟨f, s⟩, hs⟩ := T.side.surjective (t, b)
  have hs' : T.side.symm (t, b) = (f, s) := T.side.symm_apply_eq.2 hs.symm
  cases s <;> simp [hs, hs']

/-- The side at which the `i`-th step of a loop enters its triangle. -/
def entrySide (L : T.CuspLoop) (i : Fin (L.n + 1)) : T.Tet × Fin 4 × Fin 4 :=
  ((L.step i).1, (L.step i).2 0, (L.step i).2 2)

/-- The side at which the `i`-th step of a loop leaves its triangle. -/
def exitSide (L : T.CuspLoop) (i : Fin (L.n + 1)) : T.Tet × Fin 4 × Fin 4 :=
  ((L.step i).1, (L.step i).2 0, (L.step i).2 3)

/-- Each step enters at the side glued to that at which the previous one left. -/
theorem entrySide_succ (L : T.CuspLoop) (i : Fin (L.n + 1)) :
    entrySide L (i + 1) = gluedTriangleSide T (exitSide L i) := by
  have h := L.tet_step_succ i
  simp only [entrySide, exitSide, gluedTriangleSide, ← L.vertex_step_succ i, ← h]

open Classical in
/-- The flux of a loop through the sides of the truncation triangles: at the side `(t, a, b)`,
the number of steps that leave there less the number of those that enter there. -/
def loopFlux (L : T.CuspLoop) (t : T.Tet) (a b : Fin 4) : ℤ :=
  ∑ i, ((if exitSide L i = (t, a, b) then 1 else 0) -
    (if entrySide L i = (t, a, b) then 1 else 0))

/-- The flux of a loop is a cycle of the cusp triangulation. -/
theorem loopFlux_mem_peripheralCycles (L : T.CuspLoop) :
    loopFlux L ∈ T.peripheralCycles := by
  classical
  refine ⟨fun t a => ?_, fun t a => ?_, fun f a _ => ?_, fun t a b ht => ?_⟩
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg, if_neg, sub_zero] <;> intro h <;>
      simp only [entrySide, exitSide, Prod.mk.injEq] at h <;>
      exact absurd ((L.step i).2.injective (h.2.1.trans h.2.2.symm)) (by decide)
  · simp only [loopFlux, entrySide, exitSide]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [Prod.ext_iff, ite_and, Finset.sum_sub_distrib]
  · set x : T.Tet × Fin 4 × Fin 4 := ((T.side (f, false)).1, a, (T.side (f, false)).2) with hx
    have hy : gluedTriangleSide T x =
        ((T.side (f, true)).1, T.perm f a, (T.side (f, true)).2) := by
      simp [hx, gluedTriangleSide, neighbourSide, gluingPerm]
    have key : ∀ y, ∑ i, (if entrySide L i = gluedTriangleSide T y then (1 : ℤ) else 0) =
        ∑ i, if exitSide L i = y then (1 : ℤ) else 0 := fun y => by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin (L.n + 1)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Equiv.coe_addRight, entrySide_succ, gluedTriangleSide_involutive.injective.eq_iff]
    have key' := key (gluedTriangleSide T x)
    rw [gluedTriangleSide_involutive x] at key'
    simp only [loopFlux, Finset.sum_sub_distrib, ← hy, key, ← key', neg_sub]
    rw [hx]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg, if_neg, sub_zero] <;> intro h <;>
      simp only [entrySide, exitSide, Prod.mk.injEq] at h <;>
      exact ht (h.1 ▸ h.2.1 ▸ L.ideal_step i)

/-- The **peripheral homology class** of a normal loop on the cusps: that of its flux.

See more: ghrs-1-efficient-triangulations p.20
Convention: the loop need not be simple; the flux is positive out of a triangle, as for the normal multicurves of `ThreeDIndex`, so a simple loop and its multicurve have one class. -/
def loopClass (L : T.CuspLoop) : T.PeripheralHomology :=
  QuotientAddGroup.mk ⟨loopFlux L, loopFlux_mem_peripheralCycles L⟩

variable (T)

/-- The incidence numbers `G`, `G'`, `G''` (`k = 0, 1, 2`) for the choice `Q` of the pairs of
opposite edges that carry `z`: the type of `z` in the tetrahedron `t` is `Q t`, and `z'`, `z''`
follow it in cyclic order; the row of the edge `e t₀` gives way to that of the loop `L`. -/
def shapeIncidence (Q : T.Tet → Fin 3) (e : T.Tet ≃ T.Edge) (t₀ : T.Tet) (L : T.CuspLoop)
    (k : Fin 3) : Matrix T.Tet T.Tet ℤ :=
  Matrix.of fun i t => T.gluingMatrix e
    ⟨fun _ : Unit => t₀, Function.injective_of_subsingleton _⟩ (fun _ => L) (Q t + k) i t

/-- The **Neumann–Zagier matrix** `A = G - G'` for the pairs `Q` of opposite edges that carry the
shapes: the rows are those of the edges listed by `e`, but `e t₀` is given up and its row replaced
by the signed corner counts of the peripheral loop `L`.

See more: dimofte-garoufalidis-quantum-content-gluing p.10
Convention: meant for one-cusped `T.IsOrientedIdeal`: there the vertex numberings give the orientation, so their cyclic order of types `z, z', z''` is the source's; elsewhere a default. Row `t₀` holds the signed corner counts of `L`; any normal loop is accepted, the source takes a simple one. -/
def neumannZagierA (Q : T.Tet → Fin 3) (e : T.Tet ≃ T.Edge) (t₀ : T.Tet) (L : T.CuspLoop) :
    Matrix T.Tet T.Tet ℤ :=
  shapeIncidence T Q e t₀ L 0 - shapeIncidence T Q e t₀ L 1

/-- The **Neumann–Zagier matrix** `B = G'' - G'`, with rows as for `neumannZagierA`.

See more: dimofte-garoufalidis-quantum-content-gluing p.10
Convention: meant for one-cusped `T.IsOrientedIdeal`: there the vertex numberings give the orientation, so their cyclic order of types `z, z', z''` is the source's; elsewhere a default. Row `t₀` holds the signed corner counts of `L`; any normal loop is accepted, the source takes a simple one. -/
def neumannZagierB (Q : T.Tet → Fin 3) (e : T.Tet ≃ T.Edge) (t₀ : T.Tet) (L : T.CuspLoop) :
    Matrix T.Tet T.Tet ℤ :=
  shapeIncidence T Q e t₀ L 2 - shapeIncidence T Q e t₀ L 1

end SpineCalculus

end
