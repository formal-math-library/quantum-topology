import Canon.Other.Proofs.Lemmas.Manifold.ComponentInduction
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.ClosedSides
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.ComponentsOn

/-!
# Component decompositions exist

A closed decorated cobordism is a closed oriented manifold, so it has finitely many components;
each, with the part of the graph and the class it holds, is an admissible coloured triple.

## Main results

* `Canon.DecoratedCobordism.exists_isComponentDecomposition`
-/

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo]

/-- A closed decorated cobordism has a decomposition into admissible connected triples. -/
theorem exists_isComponentDecomposition
    (C : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r)) :
    ∃ (n : ℕ) (Y : Fin n → ColouredTriple r) (ι : ∀ i, (Y i).manifold.carrier → C.Carrier),
      C.IsComponentDecomposition Y ι ∧ ∀ i, (Y i).IsAdmissible := by
  have : IsEmpty (DecoratedSurface.empty r).toExtendedSurface.surface.carrier :=
    inferInstanceAs (IsEmpty Empty)
  obtain ⟨M, κ, hκ⟩ := C.bordism.exists_closedOrientedManifold_diffeomorph
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  obtain ⟨α, hα, U, hcov, hdisj, hU⟩ := exists_connected_opens M.carrier
  obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin α
  let V : Fin n → Opens M.carrier := fun i ↦ U (ε.symm i)
  have hV : ∀ i, IsClosed (V i : Set M.carrier) := fun i ↦
    (isCompact_iff_compactSpace.2 (hU _).1).isClosed
  let e : ∀ i, (M.part (V i) (hV i)).carrier → C.Carrier := fun i x ↦ κ (x : V i).1
  obtain ⟨G, hG, om, h⟩ := C.exists_isComponentDecomposition_of_pieces
    (A := fun i ↦ M.part (V i) (hV i)) (e := e) (fun i ↦ (hU _).2)
    (fun i x ↦ ((V i).isLocalDiffeomorph_val x).comp (K := collarModel 2) (P := C.Carrier)
      (κ.isLocalDiffeomorph _))
    (fun i x ↦ PreservesOrientationAt.comp (hκ _)
      (M.orientation.isOrientationPreserving_restrict _ x) (κ.mdifferentiable (by simp) _)
      ((V i).isLocalDiffeomorph_val.mdifferentiable (n := ∞) (by simp) x))
    ⟨fun a b he ↦ by
      obtain ⟨i, x⟩ := a
      obtain ⟨k, y⟩ := b
      have he' : (x : V i).1 = (y : V k).1 := κ.injective he
      obtain rfl : i = k := by
        by_contra hne
        exact Set.disjoint_left.1 (hdisj (ε.symm.injective.ne hne)) (x : V i).2
          (he' ▸ (y : V k).2)
      obtain rfl : x = y := Subtype.ext he'
      rfl, fun p ↦ by
      obtain ⟨a, ha⟩ := hcov (κ.symm p)
      exact ⟨⟨ε a, (⟨κ.symm p, by simpa [V] using ha⟩ : V (ε a))⟩, κ.apply_symm_apply p⟩⟩
  exact ⟨n, _, e, h, h.isAdmissible⟩

end Canon.DecoratedCobordism

end
