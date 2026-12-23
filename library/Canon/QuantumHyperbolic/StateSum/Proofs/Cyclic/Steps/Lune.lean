/-
The cyclic state sum across a lune H-move.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.EdgeCount
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Moves.Lune
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Moves.Renaming
import Canon.RelativeModular.Spherical.StateSum.Proofs.Steps.LuneStep

/-!
# Charges across a lune H-move

Across a lune H-move every edge that remains is an edge of a kept tetrahedron, so decorations
which give the edges of each kept tetrahedron the squared brackets they had pass charges to each
other in both directions, for any positive numberings.

## Main definitions and results

* `SpineCalculus.renumberDecoration`: a decoration read in another numbering.
* `SpineCalculus.LuneHMove.passes`: charges pass in both directions.
-/

noncomputable section

open TuraevViro
open Equiv (Perm)
open scoped Manifold

namespace SpineCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {L L' : Set M}
  {H : HTriangulation M L} {H' : HTriangulation M L'}

/-- A decoration of the complex of an H-triangulation read in another numbering: the edges, the
vertices and the values are the same. -/
def renumberDecoration {π π' : H.tri.Tet → Perm (Fin 4)} (hπ : H.tri.IsPositiveNumbering o π)
    (hπ' : H.tri.IsPositiveNumbering o π') (D : (toTetComplex H hπ).Decoration) :
    (toTetComplex H hπ').Decoration where
  value := D.value
  value_inv := D.value_inv
  value_mul t a b c hab hbc hac := by
    have hne : ∀ {i j}, i ≠ j → (π t).symm (π' t i) ≠ (π t).symm (π' t j) := fun h =>
      (π t).symm.injective.ne ((π' t).injective.ne h)
    have key := D.value_mul t _ _ _ (hne hab) (hne hbc) (hne hac)
    dsimp only [toTetComplex] at key ⊢
    simp only [Equiv.apply_symm_apply] at key
    exact key
  point := D.point

namespace LuneHMove

variable (m : LuneHMove H H') {π : H.tri.Tet → Perm (Fin 4)} {π' : H'.tri.Tet → Perm (Fin 4)}

include m in
/-- **Charges across a lune H-move.** Decorations for any positive numberings which give the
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
  obtain ⟨μ, hμ, hocc⟩ := m.exists_lune hπ hπ'' hkeep
  let D'' := renumberDecoration hπ' hπ'' D'
  have hD'' : D''.IsFull := hD'
  have hDD : ∀ x, D''.sqBracket (μ.edge (.inl x)) = D.sqBracket (μ.edgeMerge x) := fun x => by
    obtain ⟨t, a, b, hab, he⟩ := hocc x
    obtain ⟨y, hy, hy'⟩ := μ.edge_kept t a b hab
    rw [hμ, he] at hy
    obtain rfl : x = y := Sum.inl_injective (μ.edge.injective hy)
    rw [← he, show μ.edgeMerge x = (toTetComplex H hπ).edge t a b from hy'.symm]
    change D'.sqBracket (edgeOf H'.tri _ (π'' _ a) (π'' _ b)) =
      D.sqBracket (edgeOf H.tri t (π t a) (π t b))
    rw [hkeep, hsq t _ _ ((π t).injective.ne hab)]
  have hsame : ∀ e, D'.sqBracket e = D''.sqBracket e := fun _ => rfl
  have hto : D''.Passes N D' := passes_of_numberings hN hπ'' hπ' hD'' hsame
  have hof : D'.Passes N D'' := passes_of_numberings hN hπ' hπ'' hD' fun e => (hsame e).symm
  exact ⟨(μ.passes_big hN hD'' hDD (hasConnectedStars_toTetComplex hπ)).trans hto,
    hof.trans (μ.passes_small hN hD'' hDD)⟩

end LuneHMove

end SpineCalculus

end
