/-
The cyclic state sum across a bubble H-move.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Moves.Bubble
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Steps.Lune
import Canon.RelativeModular.Spherical.StateSum.Proofs.Steps.BubbleStep

/-!
# Charges across a bubble H-move

A bubble H-move adds one vertex and keeps every old edge in a kept tetrahedron, so decorations
which give the edges of each kept tetrahedron the squared brackets they had pass charges to each
other in both directions, for any positive numberings and any vector at the new vertex.

## Main results

* `SpineCalculus.BubbleHMove.passes`: charges pass in both directions.
-/

noncomputable section

open TuraevViro
open Equiv (Perm)
open scoped Manifold

namespace SpineCalculus.BubbleHMove

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {L L' : Set M}
  {H : HTriangulation M L} {H' : HTriangulation M L'} (m : BubbleHMove H H')
  {π : H.tri.Tet → Perm (Fin 4)} {π' : H'.tri.Tet → Perm (Fin 4)}

include m in
/-- **Charges across a bubble H-move.** Decorations for any positive numberings which give the
edges of the kept tetrahedra the same squared brackets pass charges to each other, if the one of
the larger side is full. -/
theorem passes {N : ℕ} [NeZero N] (hN : Odd N) (hπ : H.tri.IsPositiveNumbering o π)
    (hπ' : H'.tri.IsPositiveNumbering o π') {D : (toTetComplex H hπ).Decoration}
    {D' : (toTetComplex H' hπ').Decoration} (hD' : D'.IsFull)
    (hsq : ∀ t a b, a ≠ b →
      D'.sqBracket (edgeOf H'.tri (m.keep t).1 a b) = D.sqBracket (edgeOf H.tri t a b)) :
    D.Passes N D' ∧ D'.Passes N D := by
  obtain ⟨π'', hπ'', hkeep⟩ := exists_isPositiveNumbering_of_crushesTo m.crushes
    (Subtype.val_injective.comp m.keep.injective) H.quasiRegular H'.quasiRegular hπ
  obtain ⟨μ, hμ⟩ := m.exists_bubble hπ hπ'' hkeep
  obtain ⟨V, -⟩ := m.exists_vertexEquiv
  have hcard : Fintype.card (toTetComplex H' hπ'').Vertex =
      Fintype.card (toTetComplex H hπ).Vertex + 1 := by
    show Fintype.card (cornerSet H') = Fintype.card (cornerSet H) + 1
    rw [← Fintype.card_congr V, Fintype.card_sum, Fintype.card_unit]
  let D'' := renumberDecoration hπ' hπ'' D'
  have hD'' : D''.IsFull := hD'
  have hDD : ∀ e, D''.sqBracket (μ.edge (.inl e)) = D.sqBracket e := fun e => by
    obtain ⟨t, a, b, hab, rfl⟩ := (toTetComplex H hπ).exists_edge_eq e
    rw [← μ.edge_kept t a b hab, hμ]
    change D'.sqBracket (edgeOf H'.tri _ (π'' _ a) (π'' _ b)) =
      D.sqBracket (edgeOf H.tri t (π t a) (π t b))
    rw [hkeep, hsq t _ _ ((π t).injective.ne hab)]
  have hsame : ∀ e, D'.sqBracket e = D''.sqBracket e := fun _ => rfl
  have hto : D''.Passes N D' := passes_of_numberings hN hπ'' hπ' hD'' hsame
  have hof : D'.Passes N D'' := passes_of_numberings hN hπ' hπ'' hD' fun e => (hsame e).symm
  exact ⟨(μ.passes_big hN hcard hD'' hDD
      (μ.vertexMap_ne_point (exists_vertex_toTetComplex hπ'') hcard)).trans hto,
    hof.trans (μ.passes_small hN hcard hD'' hDD)⟩

end SpineCalculus.BubbleHMove

end
