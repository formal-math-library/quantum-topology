/-
Charges passing between the decorations of one H-triangulation by one holonomy.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.EdgeCount
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.HolonomyDecoration
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Moves.Renaming
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.VectorChange

/-!
# Vectors and numberings of one H-triangulation

For one H-triangulation and one path holonomy charges pass between any two full choices of
vectors and positive numberings, as soon as they pass along every change of one vector.

## Main results

* `SpineCalculus.passes_holonomyDecoration_of_setPoint`: the passing.
-/

noncomputable section

open TuraevViro
open Equiv (Perm)
open scoped Manifold

namespace SpineCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {L : Set M} {H : HTriangulation M L}
  {π π' : H.tri.Tet → Perm (Fin 4)}

/-- Full vectors of one H-triangulation for one holonomy pass charges to each other, for any
positive numberings, if charges pass along every change of one vector. -/
theorem passes_holonomyDecoration_of_setPoint {N : ℕ} [NeZero N] (hN : Odd N) (P : PathHolonomy M)
    (hπ : H.tri.IsPositiveNumbering o π) (hπ' : H.tri.IsPositiveNumbering o π')
    (hV : ∀ (D : (toTetComplex H hπ).Decoration) (v : (toTetComplex H hπ).Vertex)
      (y : Fin 2 → ℂ), D.IsFull → (D.setPoint v y).IsFull →
        QuantumHyperbolic.det2 (D.point v) y ≠ 0 → D.Passes N (D.setPoint v y))
    {u u' : M → Fin 2 → ℂ} (hu : IsFullOn H P u) (hu' : IsFullOn H P u') :
    (holonomyDecoration H P u hπ).Passes N (holonomyDecoration H P u' hπ') := by
  have hne := exists_vertex_toTetComplex hπ
  have hfull := isFull_holonomyDecoration hπ hu'
  refine (TetComplex.Decoration.passes_of_value_eq hN hne hV
    (D := holonomyDecoration H P u hπ) (D' := holonomyDecoration H P u' hπ) rfl
    (isFull_holonomyDecoration hπ hu) hfull).trans
    (passes_of_numberings hN hπ hπ' hfull fun e => ?_)
  obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
  exact (sqBracket_holonomyDecoration H P u' hπ' t hab).trans
    (sqBracket_holonomyDecoration H P u' hπ t hab).symm

end SpineCalculus

end
