/-
The curves of moved pieces.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedUnion
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Transport

/-!
# The curves of moved pieces

A renumbering of a piece along a map which carries the ends through two maps with correspondences
carries the vertices of the two curves along the correspondences.  When the correspondences keep
the order on each component it keeps the directions of the sides of the discs.

## Main results

* `Piece.moved_outVertex`, `Piece.moved_inVertex`: the vertices of the curves.
* `Piece.lt_iff_of_monotone`: **directions are kept on the discs.**
-/

noncomputable section

open Set Function BordismB DefectTQFT TuraevViro StringNet
open TuraevViro.Surfaces (IsFree isFree_iff)
open scoped Manifold ContDiff

namespace ShortProofs.TuraevViroExtended.Pieces.Piece

open ShortProofs.TuraevViro (eq_of_toHomeomorph_vertex)

variable {M N M₁ N₁ : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {A₁ : MarkedCurve M₁} {B₁ : MarkedCurve N₁} {f : BordismB M N} {f₁ : BordismB M₁ N₁}
  {P : Piece A B f} {P₁ : Piece A₁ B₁ f₁} {p : f.carrier → f₁.carrier}
  {φ : M.carrier → M₁.carrier} {ψ : N.carrier → N₁.carrier}
  {σ : Fin P.surface.triangulation.numVertices ≃ Fin P₁.surface.triangulation.numVertices}
  (hpt : ∀ (x : P.surface.triangulation.complex.stdRealization)
    (x' : P₁.surface.triangulation.complex.stdRealization),
    (∀ u, (x' : Fin P₁.surface.triangulation.numVertices → ℝ) (σ u) =
      (x : Fin P.surface.triangulation.numVertices → ℝ) u) →
    P₁.surface.triangulation.toHomeomorph x' = p (P.surface.triangulation.toHomeomorph x))
  (cA : MarkedCurve.Correspondence A A₁ φ) (cB : MarkedCurve.Correspondence B B₁ ψ)

include hpt in
/-- The point of the image of a vertex is the image of its point. -/
theorem toHomeomorph_moved (v : Fin P.surface.triangulation.numVertices) :
    P₁.surface.triangulation.toHomeomorph (P₁.surface.triangulation.complex.vertex (σ v)) =
      p (P.surface.triangulation.toHomeomorph (P.surface.triangulation.complex.vertex v)) :=
  hpt _ _ fun w => by
    classical
    simp only [AbstractSimplicialComplex.coe_vertex, Pi.single_apply, σ.injective.eq_iff]

include hpt in
/-- The vertices of the outgoing curve move along the correspondence. -/
theorem moved_outVertex (hout : ∀ y, p (f.outEnd y) = f₁.outEnd (ψ y))
    (u : Fin B.triangulation.numVertices) : σ (P.outVertex u) = P₁.outVertex (cB.ends.e u) := by
  classical
  refine eq_of_toHomeomorph_vertex ((toHomeomorph_moved hpt _).trans ?_)
  rw [P.toHomeomorph_outVertex, P₁.toHomeomorph_outVertex, hout,
    cB.ends.apply (B.triangulation.complex.vertex u) (B₁.triangulation.complex.vertex (cB.ends.e u))
      fun w => by
        simp only [AbstractSimplicialComplex.coe_vertex, Pi.single_apply,
          cB.ends.e.injective.eq_iff]]

include hpt in
/-- The vertices of the incoming curve move along the correspondence. -/
theorem moved_inVertex (hin : ∀ x, p (f.inEnd x) = f₁.inEnd (φ x))
    (u : Fin A.triangulation.numVertices) : σ (P.inVertex u) = P₁.inVertex (cA.ends.e u) := by
  classical
  refine eq_of_toHomeomorph_vertex ((toHomeomorph_moved hpt _).trans ?_)
  rw [P.toHomeomorph_inVertex, P₁.toHomeomorph_inVertex, hin,
    cA.ends.apply (A.triangulation.complex.vertex u) (A₁.triangulation.complex.vertex (cA.ends.e u))
      fun w => by
        simp only [AbstractSimplicialComplex.coe_vertex, Pi.single_apply,
          cA.ends.e.injective.eq_iff]]

include hpt in
/-- **Directions are kept on the discs**, the correspondences keeping the order on each
component. -/
theorem lt_iff_of_monotone (hin : ∀ x, p (f.inEnd x) = f₁.inEnd (φ x))
    (hout : ∀ y, p (f.outEnd y) = f₁.outEnd (ψ y))
    (hA : ∀ u w, A.letter u = A.letter w → u < w → cA.ends.e u < cA.ends.e w)
    (hB : ∀ u w, B.letter u = B.letter w → u < w → cB.ends.e u < cB.ends.e w)
    (j : (B.sum A.reverse).Letter) :
    ∀ d ∈ walk P.surface.closure.toMap (P.surface.closure.base.1 (Sum.inr j)),
      (d.1.2 < d.1.1 ↔ σ d.1.2 < σ d.1.1) := by
  intro d hd
  have hface : P.surface.closure.face d = Sum.inr j :=
    ((mem_walk_iff _ _ _).1 hd).trans (P.surface.closure.base.2 _)
  have hfree : IsFree P.orderings d :=
    (isFree_iff (isTriangleOrder_positive P.surface.smooth) P.surface.closure d).2 ⟨j, hface⟩
  rcases P.exists_vertex_of_isFree hfree with ⟨u, hu⟩ | ⟨u, hu⟩
  · obtain ⟨w, hw, hne, he⟩ := P.isRim_outVertex.end_of_free d hfree u hu
    have hl : B.letter u = B.letter w := B.letter_eq u w he
    rw [hu, hw, moved_outVertex hpt cB hout, moved_outVertex hpt cB hout,
      P.isRim_outVertex.strictMono.lt_iff_lt, P₁.isRim_outVertex.strictMono.lt_iff_lt]
    refine ⟨hB w u hl.symm, fun h => ?_⟩
    exact (lt_or_gt_of_ne hne.symm).resolve_right fun h' => (hB u w hl h').asymm h
  · obtain ⟨w, hw, hne, he⟩ := P.isRim_inVertex.end_of_free d hfree u hu
    have hl : A.letter u = A.letter w := A.letter_eq u w he
    rw [hu, hw, moved_inVertex hpt cA hin, moved_inVertex hpt cA hin,
      P.isRim_inVertex.strictMono.lt_iff_lt, P₁.isRim_inVertex.strictMono.lt_iff_lt]
    refine ⟨hA w u hl.symm, fun h => ?_⟩
    exact (lt_or_gt_of_ne hne.symm).resolve_right fun h' => (hA u w hl h').asymm h

end ShortProofs.TuraevViroExtended.Pieces.Piece

end
