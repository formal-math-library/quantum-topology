/-
The cyclic state sum across an isotopy of H-triangulations.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.HolonomyDecoration
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Moves.Renaming
import Canon.RelativeModular.Spherical.StateSum.Proofs.IsotopyStep

/-!
# Charges across an isotopy

An isotopy with a renumbering renames the complexes for any positive numberings. Charges pass
between decorations whose squared brackets correspond along the end of a deformation.

## Main results

* `SpineCalculus.IsIsotopic.exists_passes`: the deformation and the passing of charges.
* `SpineCalculus.IsIsotopic.exists_passes_holonomy`: the step for a path holonomy.
-/

noncomputable section

open QuantumHyperbolic (corner edgePath)
open TuraevViro
open Equiv (Perm)
open scoped Manifold unitInterval

namespace SpineCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {L L' : Set M}
  {H : HTriangulation M L} {H' : HTriangulation M L'} {π : H.tri.Tet → Perm (Fin 4)}
  {π' : H'.tri.Tet → Perm (Fin 4)} {N : ℕ} [NeZero N]

/-- **Charges across an isotopy.** An isotopy is a deformation `F` from the identity such that
full decorations for any positive numberings, with squared brackets given by functions `β`, `β'`
of the paths of the edges that correspond along the end of `F`, pass charges. -/
theorem IsIsotopic.exists_passes (h : IsIsotopic H H') (hN : Odd N)
    (hπ : H.tri.IsPositiveNumbering o π) (hπ' : H'.tri.IsPositiveNumbering o π') :
    ∃ F : C(I × M, M), (∀ x, F (0, x) = x) ∧
      (∀ t a b, a ≠ b → ∃ t' a' b', a' ≠ b' ∧ ∀ s,
        edgePath H'.tri H'.quasiRegular.1 t' a' b' s =
          F (1, edgePath H.tri H.quasiRegular.1 t a b s)) ∧
      ∀ (D : (toTetComplex H hπ).Decoration) (D' : (toTetComplex H' hπ').Decoration), D.IsFull →
        ∀ β β' : ∀ ⦃x y : M⦄, Path x y → ℂ,
          (∀ t a b, a ≠ b →
            D.sqBracket (edgeOf H.tri t a b) = β (edgePath H.tri H.quasiRegular.1 t a b)) →
          (∀ t a b, a ≠ b →
            D'.sqBracket (edgeOf H'.tri t a b) = β' (edgePath H'.tri H'.quasiRegular.1 t a b)) →
          (∀ ⦃x y x' y' : M⦄ (γ : Path x y) (γ' : Path x' y'), (∀ s, γ' s = F (1, γ s)) →
            β' γ' = β γ) →
          D.Passes N D' := by
  obtain ⟨g, e, ρ, hg, hg0, hmap, hlink⟩ := h
  refine ⟨⟨fun p => g p.1 p.2, hg⟩, fun x => by simp [hg0],
    fun t a b hab => ⟨e t, ρ t a, ρ t b, (ρ t).injective.ne hab, fun s =>
      (hmap t (segmentPoint H.quasiRegular.1 t a b s)
        (segmentPoint H'.quasiRegular.1 (e t) (ρ t a) (ρ t b) s)
        fun i => by simp [segmentPoint, Pi.single_apply]).symm⟩,
    fun D D' hD β β' hDβ hD'β hββ' => ?_⟩
  let R := renamingOfCarried (g 1).toEquiv e ρ hmap hπ hπ'
    (sign_numbering_of_isIsotopic hg hg0 hmap hπ hπ') hlink
  refine R.passes hN hD fun x => ?_
  obtain ⟨t, a, b, hab, rfl⟩ := (toTetComplex H hπ).exists_edge_eq x
  rw [← R.edge_eq t a b hab]
  have he : ∀ i, π' (e t) (R.relist t i) = ρ t (π t i) := fun i => by
    simp [R, renamingOfCarried, Equiv.Perm.mul_def]
  change D'.sqBracket (edgeOf H'.tri (e t) (π' (e t) _) (π' (e t) _)) =
    D.sqBracket (edgeOf H.tri t (π t a) (π t b))
  rw [he, he, hD'β _ _ _ ((ρ t).injective.ne ((π t).injective.ne hab)),
    hDβ _ _ _ ((π t).injective.ne hab)]
  refine hββ' _ _ fun s => ?_
  exact (hmap t (segmentPoint H.quasiRegular.1 t (π t a) (π t b) s)
    (segmentPoint H'.quasiRegular.1 (e t) (ρ t (π t a)) (ρ t (π t b)) s)
    fun i => by simp [segmentPoint, Pi.single_apply]).symm

/-- **The step across an isotopy.** For a path holonomy and vectors full on the target there are
vectors full on the source whose decoration passes charges to that of the target. -/
theorem IsIsotopic.exists_passes_holonomy (h : IsIsotopic H H') (hN : Odd N) (P : PathHolonomy M)
    (hπ : H.tri.IsPositiveNumbering o π) (hπ' : H'.tri.IsPositiveNumbering o π')
    {u' : M → Fin 2 → ℂ} (hu' : IsFullOn H' P u') :
    ∃ u : M → Fin 2 → ℂ, IsFullOn H P u ∧
      (holonomyDecoration H P u hπ).Passes N (holonomyDecoration H' P u' hπ') := by
  obtain ⟨F, hF, hedge, hpass⟩ := h.exists_passes hN hπ hπ'
  have hu : IsFullOn H P fun x => QuantumHyperbolic.moveVec (P.track F x) (u' (F (1, x))) :=
    fun t a b hab => by
      obtain ⟨t', a', b', hab', hs⟩ := hedge t a b hab
      rw [P.bracket_deformation F hF u' _ _ hs]
      exact hu' t' a' b' hab'
  exact ⟨_, hu, hpass _ _ (isFull_holonomyDecoration hπ hu) (fun _ _ γ => P.bracket _ γ)
    (fun _ _ γ => P.bracket u' γ)
    (fun t _ _ hab => sqBracket_holonomyDecoration H P _ hπ t hab)
    (fun t _ _ hab => sqBracket_holonomyDecoration H' P u' hπ' t hab)
    fun _ _ _ _ γ γ' hs => (P.bracket_deformation F hF u' γ γ' hs).symm⟩

end SpineCalculus

end
