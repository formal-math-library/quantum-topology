import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.TriangleCount
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FlipRegion
import Canon.Other.Proofs.Lemmas.Skein.Stated.EndEdge
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.FaceMap
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.StateSum

/-!
# Sign sums on an ideal triangle are balanced

The sums of the signs of a stated tangle over the three edges of an ideal triangle have an even
total, so they are balanced exponents.

## Main results

* `Canon.IdealTriangulation.isBalanced_signSum_endEdge`
-/

noncomputable section

open scoped Manifold
open MulOpposite

namespace Canon

open Skein BasedQuantumTorus QuantumTrace

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- The sums of the signs over the edges of an ideal triangle are balanced. -/
theorem isBalanced_signSum_endEdge (hS : S.IsIdealTriangle) (α : StatedTangle S.punctured) :
    T.gluing.IsBalanced (signSum (T.endEdge α.toTangle) α.state) := by
  classical
  obtain ⟨hF, hinj⟩ := hS.numFaces_eq_one_and_side_injective T
  intro f
  have hsurj : Function.Surjective (T.gluing.side f) := fun e => by
    obtain ⟨⟨g, k⟩, hk⟩ := T.gluing.exists_side_eq e
    exact ⟨k, by rw [show f = g from Fin.ext (by omega)]; exact hk⟩
  have htot : ∑ k, signSum (T.endEdge α.toTangle) α.state (T.gluing.side f k) =
      ∑ p, (α.state p : ℤ) :=
    (Equiv.sum_comp (Equiv.ofBijective _ ⟨hinj f, hsurj⟩) _).trans
      (Finset.sum_fiberwise _ _ _)
  rw [← Fin.sum_univ_three (fun k => signSum (T.endEdge α.toTangle) α.state (T.gluing.side f k)),
    htot]
  show Even (∑ p : Fin α.numArcs × Bool, (α.state p : ℤ))
  rw [Fintype.sum_prod_type]
  refine Finset.even_sum _ fun i _ => ?_
  rcases Int.units_eq_one_or (α.state (i, true)) with h | h <;>
    rcases Int.units_eq_one_or (α.state (i, false)) with h' | h' <;> simp [h, h']

end IdealTriangulation

end Canon

end
