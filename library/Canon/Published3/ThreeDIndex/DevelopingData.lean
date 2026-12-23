/-
Developing data of triangulations and their holonomy on the cusps.
-/
import Canon.ThreeDIndex.CuspTriangulation
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Developing data of a triangulation

An equivariant map from the vertices of the lift of a triangulation to the universal covering to a
set with a group action is determined by its values on one lift of every tetrahedron, and by the
group elements that lead from these lifts to their neighbours. Once around an edge these elements
have the product one.

## Main definitions

* `Published3.DevelopingData`: these values and group elements.
* `Published3.DevelopingData.changeLifts`: other lifts of the tetrahedra.
* `Published3.DevelopingData.peripheralHolonomy`: the holonomy of the cusps.
-/

namespace Published3

open TuraevViro

variable {M : Type*} [TopologicalSpace M]

section Around

variable {T : GluedTetrahedra M} {G : Type*} [Group G]

variable (T) in
/-- The next tetrahedron at an edge. The pair `(t, π)` stands for the tetrahedron `t` at its edge
from `π 0` to `π 1`, which is left through the side opposite to `π 2`. -/
def turnAtEdge (x : T.Tet × Equiv.Perm (Fin 4)) : T.Tet × Equiv.Perm (Fin 4) :=
  ((T.neighbourSide x.1 (x.2 2)).1, T.gluingPerm x.1 (x.2 2) * x.2 * Equiv.swap 2 3)

/-- The group element that leads from the tetrahedron `t` through its side opposite to `b`, for
group elements `deck` that lead through each face from its first side to its second. -/
def sideHolonomy (deck : T.Face → G) (t : T.Tet) (b : Fin 4) : G :=
  if (T.side.symm (t, b)).2 then (deck (T.side.symm (t, b)).1)⁻¹ else deck (T.side.symm (t, b)).1

/-- The product of the group elements that lead once around an edge. -/
noncomputable def deckHolonomy (deck : T.Face → G) (x : T.Tet × Equiv.Perm (Fin 4)) : G :=
  ((List.range (Function.minimalPeriod (turnAtEdge T) x)).map fun i =>
    sideHolonomy deck ((turnAtEdge T)^[i] x).1 (((turnAtEdge T)^[i] x).2 2)).prod

end Around

/-- **Developing data** of the triangulation `T` in a set `X` on which the group `G` acts: an
equivariant map to `X` from the vertices of the lifted triangulation of the universal covering, read
on one lift of each tetrahedron.  The lift of the tetrahedron `t` has its vertices at `vertex t`.
The neighbour of the lift of the first tetrahedron of a face `f` is the translate by `deck f` of the
lift of the second one, so the vertices that are glued agree, and the lifts close up around every
edge.

See more: baseilhac-benedetti-classical-quantum-dilogarithmic p.33
Convention: `G` and `X` are `PSL(2, ℂ)` and the sphere at infinity in the source; `PseudoDevelopingMap` is this case. -/
@[ext]
structure DevelopingData (T : GluedTetrahedra M) (G X : Type*) [Group G] [MulAction G X] where
  /-- The vertices of the lift of each tetrahedron. -/
  vertex : T.Tet → Fin 4 → X
  /-- The holonomy through each face, from its first side to its second. -/
  deck : T.Face → G
  /-- Vertices that are glued agree. -/
  deck_smul_vertex : ∀ f b, b ≠ (T.side (f, false)).2 →
    deck f • vertex (T.side (f, true)).1 (T.perm f b) = vertex (T.side (f, false)).1 b
  /-- The lifts close up around each edge. -/
  deckHolonomy_eq_one : ∀ x, deckHolonomy deck x = 1

namespace DevelopingData

variable {T : GluedTetrahedra M} {G X : Type*} [Group G] [MulAction G X]

/-- Under a change of the lifts by `k` the product of the group elements along an edge changes by
the elements at its ends. -/
private theorem prod_changeLifts (deck : T.Face → G) (k : T.Tet → G)
    (x : T.Tet × Equiv.Perm (Fin 4)) (n : ℕ) :
    ((List.range n).map fun i => sideHolonomy
        (fun f => k (T.side (f, false)).1 * deck f * (k (T.side (f, true)).1)⁻¹)
        ((turnAtEdge T)^[i] x).1 (((turnAtEdge T)^[i] x).2 2)).prod =
      k x.1 * ((List.range n).map fun i =>
        sideHolonomy deck ((turnAtEdge T)^[i] x).1 (((turnAtEdge T)^[i] x).2 2)).prod *
          (k ((turnAtEdge T)^[n] x).1)⁻¹ := by
  have key : ∀ t b, sideHolonomy
      (fun f => k (T.side (f, false)).1 * deck f * (k (T.side (f, true)).1)⁻¹) t b =
        k t * sideHolonomy deck t b * (k (T.neighbourSide t b).1)⁻¹ := by
    intro t b
    have h : (T.side (T.side.symm (t, b))).1 = t := congrArg Prod.fst (T.side.apply_symm_apply _)
    rw [sideHolonomy, sideHolonomy, GluedTetrahedra.neighbourSide]
    generalize T.side.symm (t, b) = y at h
    obtain ⟨f, _ | _⟩ := y <;> obtain rfl := h <;> simp [mul_assoc]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.prod_range_succ, ih, key, List.prod_range_succ, Function.iterate_succ_apply']
    simp only [turnAtEdge, mul_assoc, inv_mul_cancel_left]

/-- The **change of lifts** of developing data: the lift of each tetrahedron `t` is replaced by its
translate by `k t`.

See more: baseilhac-benedetti-classical-quantum-dilogarithmic p.33
Convention: `k t` is any element of `G`; the translate is again a lift when `k t` is the holonomy of a deck transformation. -/
def changeLifts (D : DevelopingData T G X) (k : T.Tet → G) : DevelopingData T G X where
  vertex t a := k t • D.vertex t a
  deck f := k (T.side (f, false)).1 * D.deck f * (k (T.side (f, true)).1)⁻¹
  deck_smul_vertex f b hb := by
    rw [mul_smul, mul_smul, inv_smul_smul, D.deck_smul_vertex f b hb]
  deckHolonomy_eq_one x := by
    rw [deckHolonomy, prod_changeLifts, Function.iterate_minimalPeriod, ← deckHolonomy,
      D.deckHolonomy_eq_one, mul_one, mul_inv_cancel]

/-- The **holonomy on the cusps** of developing data.  A curve on a cusp has as its holonomy an
element of `G` that fixes the image of the cusp, and a cocycle `c` of the action measures such
elements by an abelian group, for example by the logarithm of the derivative at the fixed point.
The value at a cycle is the sum of the values of `c` over the sides of the cusp triangulation that
are crossed.

See more: thurston-gt3m-notes p.64
See more: neumann-extended-bloch-group p.44
Convention: `c` is any cocycle, `c (g * h) x = c g (h • x) + c h x`; the sources have the derivative or its logarithm. -/
def peripheralHolonomy {A : Type*} [AddCommGroup A] (D : DevelopingData T G X) (c : G → X → A)
    (_hc : ∀ g h x, c (g * h) x = c g (h • x) + c h x) : T.peripheralCycles →+ A where
  toFun φ := ∑ f, ∑ a, φ.1 (T.side (f, false)).1 a (T.side (f, false)).2 •
    c (D.deck f) (D.vertex (T.side (f, true)).1 (T.perm f a))
  map_zero' := by simp
  map_add' φ ψ := by simp [add_smul, Finset.sum_add_distrib]

end DevelopingData

end Published3
