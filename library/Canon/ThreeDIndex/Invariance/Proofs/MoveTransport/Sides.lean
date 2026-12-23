/-
The holonomy as a sum over sides, and the index at a class from one representative.
-/
import Canon.Lemmas.ThreeDIndex.EssentialRep
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Identifies
import Canon.ThreeDIndex.Invariance.Proofs.Development

/-!
# Holonomy summed over the sides

Twice the holonomy of a cycle is the sum over all sides of the shifts weighted by the fluxes, since
both change sign across a face.  So the holonomies of two developed triangulations agree as soon as
these sums do.

## Main results

* `SpineCalculus.MoveTransport.sum_sideShift`
* `SpineCalculus.MoveTransport.crossing_eq`
* `SpineCalculus.MoveTransport.holonomy_eq_of_homologyClass_eq`
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.MoveTransport

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {G P A : Type*} [Group G]
  [MulAction G P] [AddCommGroup A] (D : Development T G P) (ξ : Shift G P A)

/-- The shift across a side, read from the vertex of its tetrahedron. -/
theorem crossing_eq (t : T.Tet) {a b : Fin 4} (h : a ≠ b) :
    D.crossing ξ t a b = ξ.shift (D.deck t b) ((D.deck t b)⁻¹ • D.vertex t a) := by
  rw [Development.crossing, ← D.vertex_neighbour t b a h, inv_smul_smul]

/-- A trivial deck transformation gives no shift. -/
theorem crossing_eq_zero {t : T.Tet} {b : Fin 4} (h : D.deck t b = 1) (a : Fin 4) :
    D.crossing ξ t a b = 0 := by
  rw [Development.crossing, h, ξ.shift_one]

/-- The shifts across a side weighted by the fluxes. -/
def sideShift (φ : T.Tet → Fin 4 → Fin 4 → ℤ) (x : T.Tet × Fin 4) : A :=
  ∑ a with a ≠ x.2, φ x.1 a x.2 • D.crossing ξ x.1 a x.2

/-- **The sum over all sides is twice the holonomy.** -/
theorem sum_sideShift (φ : T.peripheralCycles) :
    ∑ x, sideShift D ξ φ.1 x = D.holonomy ξ φ + D.holonomy ξ φ := by
  rw [Fintype.sum_prod_type, Development.sum_sides, sum_add_distrib, Development.holonomy_apply]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun f _ => ?_)
  rw [sideShift, Development.sum_perm f]
  refine sum_congr rfl fun a ha => ?_
  have hne := (mem_filter.1 ha).2
  have hc := D.crossing_neighbour ξ (T.side (f, false)).1 a (T.side (f, false)).2 hne
  rw [T.neighbourSide_side_false, T.gluingPerm_side_false] at hc
  rw [peripheralCycle_glue φ.2 f hne, hc, neg_zsmul, zsmul_neg, neg_neg]

/-- The two sides of a face have equal weighted shifts. -/
theorem sideShift_neighbour (φ : T.peripheralCycles) (x : T.Tet × Fin 4) :
    sideShift D ξ φ.1 (T.neighbourSide x.1 x.2) = sideShift D ξ φ.1 x := by
  symm
  refine sum_equiv (T.gluingPerm x.1 x.2) (fun a => ?_) fun a ha => ?_
  · simp [← T.gluingPerm_apply_self]
  · have hne := (mem_filter.1 ha).2
    rw [flux_neighbourSide φ.2 x.1 hne, D.crossing_neighbour ξ x.1 a x.2 hne, neg_zsmul, zsmul_neg,
      neg_neg]

/-- The holonomy of a cycle depends only on its class. -/
theorem holonomy_eq_of_homologyClass_eq (hT : T.IsOrientedIdeal)
    (hfree : ∀ (g : G) (p q : P), p ≠ q → g • p = p → g • q = q → g = 1)
    (hinj : ∀ t, Function.Injective (D.vertex t)) {φ ψ : T.peripheralCycles}
    (h : (φ : T.PeripheralHomology) = (ψ : T.PeripheralHomology)) :
    D.holonomy ξ φ = D.holonomy ξ ψ := by
  have h0 := D.holonomy_eq_zero_of_mem_boundaries ξ hfree hinj hT.2 (-φ + ψ)
    (AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq.1 h))
  rw [map_add, map_neg, neg_add_eq_zero] at h0
  exact h0

end SpineCalculus.MoveTransport

end
