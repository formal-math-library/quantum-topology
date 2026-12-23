import Canon.PrTensor.Presentation.Proofs.Model4.Glue.PlaneGlue

/-!
# Gluing planes on simplices

Morita planes on `[a]` and on `[1]` which agree at the shared vertex are the
front and the last edge of a Morita plane on `[a + 1]`.

## Main results

* `Plane.exists_simplex_glue`: gluing on simplices.
-/

noncomputable section

open Canon CategoryTheory

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {P Q I : Type} [Preorder P] [Preorder Q] [Preorder I]

namespace Plane

/-- Morita planes on `[a]` and on `[1]` which agree at the shared vertex are the front and the
last edge of a Morita plane on `[a + 1]`. -/
theorem exists_simplex_glue {a : ℕ} {x : Plane k (Fin (a + 1)) Q} (hx : x.IsMorita)
    {y : Plane k (Fin 2) Q} (hy : y.IsMorita)
    (h : x.restrict (lastVertexPoint a) OrderHom.id =
      y.restrict firstVertexPoint OrderHom.id) :
    ∃ z : Plane k (Fin (a + 2)) Q, z.IsMorita ∧ z.restrict (frontPoints a) OrderHom.id = x ∧
      z.restrict (backPoints a) OrderHom.id = y := by
  obtain ⟨A, hA, h₁, h₂⟩ := exists_glue (hx.restrict (ofTopLast a) OrderHom.id)
    (hy.restrict ofEdgePoints OrderHom.id) (atFirst_eq_atTop h)
  exact ⟨A.ofSpine, hA.restrict _ _, ofSpine_sides h₁ h₂⟩

end Plane

end BraidedDualizability.BrTensModel

end
