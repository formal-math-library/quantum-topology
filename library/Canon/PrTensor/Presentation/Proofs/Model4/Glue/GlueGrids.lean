import Canon.PrTensor.Presentation.Proofs.Model4.Colour.OfPlane
import Canon.PrTensor.Presentation.Proofs.Model4.Glue.PlaneSpine

/-!
# Gluing grids on one colour

On one colour a grid with canonical units is the grid of its plane, so Morita grids with canonical
units on `[a]` and on `[1]` which agree at the shared vertex are the front and
the last edge of such a grid on `[a + 1]`.

## Main results

* `BraidedDualizability.BrTensModel.GridData.exists_glue_grid`: the glued grid.
-/

noncomputable section

open Canon CategoryTheory

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {Q : Type} [Preorder Q] {a : ℕ}

namespace GridData

/-- Morita grids on one colour with canonical units which agree at the shared vertex are the front
and the last edge of one. -/
theorem exists_glue_grid {x : GridData k 1 (Fin (a + 1)) Q} {y : GridData k 1 (Fin 2) Q}
    (hx : x.IsMorita) (ux : x.HasCanonicalUnits) (hy : y.IsMorita) (uy : y.HasCanonicalUnits)
    (h : x.pullback (ColourMap.id 1) (lastVertexPoint a) OrderHom.id =
      y.pullback (ColourMap.id 1) firstVertexPoint OrderHom.id) :
    ∃ z : GridData k 1 (Fin (a + 2)) Q, z.IsMorita ∧ z.HasCanonicalUnits ∧
      z.pullback (ColourMap.id 1) (frontPoints a) OrderHom.id = x ∧
        z.pullback (ColourMap.id 1) (backPoints a) OrderHom.id = y := by
  obtain ⟨A, hA, h₁, h₂⟩ := Plane.exists_simplex_glue (hx.plane (fullColour 1))
    (hy.plane (fullColour 1)) (congrArg (fun L : GridData k 1 (Fin 1) Q ↦ L.plane (fullColour 1)) h)
  exact ⟨ofPlane A, isMorita_ofPlane hA, hasCanonicalUnits_ofPlane A,
    by rw [pullback_id_ofPlane, h₁, ← ux.eq_ofPlane],
    by rw [pullback_id_ofPlane, h₂, ← uy.eq_ofPlane]⟩

end GridData

end BraidedDualizability.BrTensModel

end
