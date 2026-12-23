/-
The cyclic state sum across a 2-3 H-move.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.EdgeCount
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.GenericVectors
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.HolonomyDecoration
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Moves.Renaming
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Moves.TwoThree
import Canon.RelativeModular.Spherical.StateSum.Proofs.TwoThreeStep

/-!
# Charges across a 2-3 H-move

A 2-3 H-move keeps the vertices and the paths of the old edges, so decorations on both sides whose
squared brackets are one function of the paths of the edges agree on the common edges, and charges
pass in both directions for any positive numberings.

## Main results

* `SpineCalculus.TwoThreeHMove.exists_twoThree`: the move of complexes for any numberings.
* `SpineCalculus.TwoThreeHMove.passes`: charges pass in both directions.
* `SpineCalculus.TwoThreeHMove.exists_passes_holonomy`: the step for a path holonomy.
-/

noncomputable section

open QuantumHyperbolic (corner edgePath)
open TuraevViro TuraevViro.GluedTetrahedra
open Equiv (Perm)
open scoped Manifold

namespace SpineCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {L L' : Set M}
  {H : HTriangulation M L} {H' : HTriangulation M L'}

namespace TwoThreeHMove

variable (m : TwoThreeHMove H H') {π : H.tri.Tet → Perm (Fin 4)}
  {π' : H'.tri.Tet → Perm (Fin 4)}

include m in
/-- After a change of the numbering on the larger side the two complexes differ by a move, which
keeps every edge with the points of its path. -/
theorem exists_twoThree (hπ : H.tri.IsPositiveNumbering o π)
    (hπ' : H'.tri.IsPositiveNumbering o π') :
    ∃ (π'' : H'.tri.Tet → Perm (Fin 4)) (hπ'' : H'.tri.IsPositiveNumbering o π'')
      (μ : TetComplex.TwoThree (toTetComplex H hπ) (toTetComplex H' hπ'')),
      ∀ (t : H.tri.Tet) (a c : Fin 4), a ≠ c → ∃ (t' : H'.tri.Tet) (a' c' : Fin 4), a' ≠ c' ∧
        μ.edgeMap (.inl (edgeOf H.tri t a c)) = edgeOf H'.tri t' a' c' ∧
        ∀ s, edgePath H'.tri H'.quasiRegular.1 t' a' c' s =
          edgePath H.tri H.quasiRegular.1 t a c s := by
  obtain ⟨π'', hπ'', hkeep, hnew⟩ := m.exists_adapted_numbering hπ hπ'
  obtain ⟨b, hb⟩ : ∃ b, Perm.sign (π (m.oldTet 0)) = orientationSign b := by
    rcases Int.units_eq_one_or (Perm.sign (π (m.oldTet 0))) with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  refine ⟨_, hπ'', m.twoThree hπ hπ'' hkeep b
    (fun j => ((hnew j 0).symm.trans (hnew 0 0)).trans hb) (fun k => (hnew 0 k).trans hb),
    fun t a c hac => ?_⟩
  obtain ⟨d, x', φ, hda, hdc, hx⟩ := m.exists_sideCorr_containing t a c
  refine ⟨x'.1, φ a, φ c, φ.injective.ne hac, m.edgeEquiv_sideCorr hx hac hda.symm hdc.symm,
    fun s => m.map_outer (t, d) x' φ hx _ _ ?_ fun i => ?_⟩
  · simp [hda, hdc]
  · simp [Pi.single_apply]

variable {N : ℕ} [NeZero N]

include m in
/-- **Charges across a 2-3 H-move.** Full decorations for any positive numberings whose squared
brackets are given by one function `β` of the paths of the edges pass charges to each other. -/
theorem passes (hN : Odd N) (hπ : H.tri.IsPositiveNumbering o π)
    (hπ' : H'.tri.IsPositiveNumbering o π') {D : (toTetComplex H hπ).Decoration}
    {D' : (toTetComplex H' hπ').Decoration} (hD' : D'.IsFull) (β : ∀ ⦃x y : M⦄, Path x y → ℂ)
    (hβ : ∀ ⦃x y x' y' : M⦄ (γ : Path x y) (γ' : Path x' y'), (∀ s, γ s = γ' s) → β γ = β γ')
    (hDβ : ∀ t a b, a ≠ b →
      D.sqBracket (edgeOf H.tri t a b) = β (edgePath H.tri H.quasiRegular.1 t a b))
    (hD'β : ∀ t a b, a ≠ b →
      D'.sqBracket (edgeOf H'.tri t a b) = β (edgePath H'.tri H'.quasiRegular.1 t a b)) :
    D.Passes N D' ∧ D'.Passes N D := by
  obtain ⟨π'', hπ'', μ, hμ⟩ := m.exists_twoThree hπ hπ'
  have hs : ∀ t, Perm.sign (π'' t) = Perm.sign (π' t) := fun t => by
    have h := sign_symm_mul_of_isPositiveNumbering H'.quasiRegular hπ' hπ'' t
    have key : ∀ x y : ℤˣ, x * y = 1 → y = x := by decide
    rw [map_mul, Perm.sign_symm] at h
    exact key _ _ h
  let R : TetComplex.Renaming (toTetComplex H' hπ') (toTetComplex H' hπ'') :=
    renamingOfCarried (Equiv.refl M) (Equiv.refl H'.tri.Tet) 1
      (fun t p p' hp => by
        obtain rfl : p' = p := Subtype.ext (funext hp)
        rfl) hπ' hπ'' (fun t => by simp [hs t])
      fun t s s' hs' => by
        obtain rfl : s' = s := Subtype.ext (hs'.trans Finset.image_id)
        rfl
  have hR : ∀ e : H'.tri.Edge, R.edge e = e := fun e => by
    obtain ⟨t, a, b, hab, rfl⟩ := (toTetComplex H' hπ').exists_edge_eq e
    rw [← R.edge_eq t a b hab]
    simp [R, renamingOfCarried, Equiv.Perm.mul_def]
  have heq : ∀ e : H'.tri.Edge, (R.decoration D').sqBracket e = D'.sqBracket e := fun e => by
    rw [← R.sqBracket_decoration D' e, hR]
  have hne := exists_vertex_toTetComplex hπ''
  have hDD' : ∀ e, (R.decoration D').sqBracket (μ.edgeMap (.inl e)) = D.sqBracket e := fun e => by
    obtain ⟨t, a, c, hac, rfl⟩ := exists_edgeOf_eq e
    obtain ⟨t', a', c', hac', he, hp⟩ := hμ t a c hac
    rw [he, heq, hD'β _ _ _ hac', hDβ _ _ _ hac, hβ _ _ hp]
  exact ⟨(μ.passes_big hN hne (R.isFull_decoration hD') hDD').trans
      (passes_of_numberings hN hπ'' hπ' (R.isFull_decoration hD') fun e => (heq e).symm),
    (passes_of_numberings hN hπ' hπ'' hD' heq).trans
      (μ.passes_small hN hne (R.isFull_decoration hD') hDD')⟩

include m in
/-- **The step across a 2-3 H-move.** A path holonomy has vectors full on both triangulations,
whose decorations pass charges in both directions for any positive numberings. -/
theorem exists_passes_holonomy (hN : Odd N) (P : PathHolonomy M) :
    ∃ u : M → Fin 2 → ℂ, IsFullOn H P u ∧ IsFullOn H' P u ∧
      ∀ {π : H.tri.Tet → Perm (Fin 4)} {π' : H'.tri.Tet → Perm (Fin 4)}
        (hπ : H.tri.IsPositiveNumbering o π) (hπ' : H'.tri.IsPositiveNumbering o π'),
        (holonomyDecoration H P u hπ).Passes N (holonomyDecoration H' P u hπ') ∧
          (holonomyDecoration H' P u hπ').Passes N (holonomyDecoration H P u hπ) := by
  obtain ⟨u, hu⟩ := P.exists_bracket_ne_zero
    (ι := H.tri.Tet × {p : Fin 4 × Fin 4 // p.1 ≠ p.2} ⊕
      H'.tri.Tet × {p : Fin 4 × Fin 4 // p.1 ≠ p.2})
    (Sum.elim (fun i => corner H.tri H.quasiRegular.1 i.1 i.2.1.1)
      fun i => corner H'.tri H'.quasiRegular.1 i.1 i.2.1.1)
    (Sum.elim (fun i => corner H.tri H.quasiRegular.1 i.1 i.2.1.2)
      fun i => corner H'.tri H'.quasiRegular.1 i.1 i.2.1.2)
    (by
      rintro (i | i)
      · exact (cornerPoint_injective H.quasiRegular _).ne i.2.2
      · exact (cornerPoint_injective H'.quasiRegular _).ne i.2.2)
    (Sum.rec (fun i => edgePath H.tri H.quasiRegular.1 i.1 i.2.1.1 i.2.1.2)
      fun i => edgePath H'.tri H'.quasiRegular.1 i.1 i.2.1.1 i.2.1.2)
  have hu' : IsFullOn H' P u := fun t a b hab => hu (.inr (t, ⟨(a, b), hab⟩))
  refine ⟨u, fun t a b hab => hu (.inl (t, ⟨(a, b), hab⟩)), hu', fun hπ hπ' => ?_⟩
  exact m.passes hN hπ hπ' (isFull_holonomyDecoration hπ' hu') (fun _ _ γ => P.bracket u γ)
    (fun _ _ _ _ γ γ' h => P.bracket_congr u γ γ' h)
    (fun t _ _ hab => sqBracket_holonomyDecoration H P u hπ t hab)
    (fun t _ _ hab => sqBracket_holonomyDecoration H' P u hπ' t hab)

end TwoThreeHMove

end SpineCalculus

end
