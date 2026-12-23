import Canon.Other.Proofs.Lemmas.Skein.NormalColouring.BoundaryHug
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Balanced
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.SignedStateSum

/-!
# Exponents at the first corners

The corner coordinate of an exponent as a linear form, and the ends over the side of a tangle cut
at the sides of the triangles.

## Main definitions

* `Canon.TriangleGluing.cornerForm`: twice the corner coordinate, as a linear form.
-/

noncomputable section

open scoped TensorProduct Manifold

namespace Canon

namespace TriangleGluing

variable {E F : Type*} (G : TriangleGluing E F)

/-- Twice the corner coordinate of an exponent vector at a corner. -/
def cornerForm (k : F × Fin 3) : (E → ℤ) →+ ℤ :=
  Pi.evalAddMonoidHom (fun _ : E => ℤ) (G.side k.1 k.2) +
    Pi.evalAddMonoidHom (fun _ : E => ℤ) (G.side (nextSide k).1 (nextSide k).2) -
    Pi.evalAddMonoidHom (fun _ : E => ℤ) (G.side (prevSide k).1 (prevSide k).2)

theorem cornerForm_apply (k : F × Fin 3) (x : E → ℤ) :
    G.cornerForm k x = x (G.side k.1 k.2) + x (G.side k.1 (k.2 + 1)) -
      x (G.side k.1 (k.2 + 2)) :=
  rfl

end TriangleGluing

section Count

variable {K : Type*} [DecidableEq K] {n : ℕ} {onEdge : Fin n × Bool → K} {b : Fin n → Bool}
  {s : Fin n × Bool → ℤˣ}

end Count

namespace SurfaceGluing

open Skein

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- An end of a tangle in a piece over a boundary edge lies over an end of the tangle that has
been cut. -/
theorem IsCompatible.exists_endPoint_over (hG : G.IsCompatible T Tp π) {α : Tangle S.punctured}
    {β : ∀ k, Tangle (G.piece k).punctured} (hβ : G.IsPreimage α β) {k : Fin G.numPieces}
    {p : (β k).End} {e : Fin (Tp k).numEdges} (hp : (Tp k).EndOnEdge (β k) p e)
    (he : T.gluing.IsBoundaryEdge (π k e)) :
    ∃ q, G.thickProj k ((β k).endPoint p).proj = (α.endPoint q).proj := by
  have hy : (G.proj k ((β k).endPoint p).proj.1 : S.carrier) ∈ (T.edge (π k e)).inner :=
    (hG.1 k e).subset ⟨_, hp, rfl⟩
  obtain ⟨q, hq⟩ := α.exists_endPoint_of_mem_support
    ((hβ k).subset ((β k).endPoint_mem_support p))
    (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2
      ((T.gluing_isBoundaryEdge_iff _).1 he hy))
  exact ⟨q, (congrArg (·.proj) hq).symm⟩

end SurfaceGluing

namespace IdealTriangulation

open Skein BasedQuantumTorus MulOpposite

variable {S : MarkedSurface} {R : Type*} [CommRing R] (T : IdealTriangulation S) (ω : Rˣ)
  (G : SurfaceGluing S) (Tp : ∀ k, IdealTriangulation (G.piece k))
  (π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges)
  (g : ∀ k, StatedSkeinAlgebra (G.piece k).puncturedOrientation ω⁻¹ →ₐ[R]
    ((Tp k).gluing.ChekhovFockAlgebra ω)ᵐᵒᵖ)

end IdealTriangulation

end Canon

end
