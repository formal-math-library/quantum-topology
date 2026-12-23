/-
Vectors in general position on the two sides of a crushing.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.GenericVectors
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.HolonomyDecoration
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Steps.Bubble
import Canon.RelativeModular.Spherical.StateSum.Proofs.CrushSteps

/-!
# Charges of holonomy decorations across a lune or bubble

A lune or bubble H-move is crushed by a deformation `F` from the identity. Vectors at the points
of the larger side are those at their images under the end of `F` carried back along the tracks,
but for the new vertex of a bubble, where the vector is free; so generic vectors give no edge of
either side the bracket zero and every kept edge the bracket it had, and charges pass both ways.

## Main results

* `SpineCalculus.exists_vectors_of_crushesTo`: the vectors.
* `SpineCalculus.LuneHMove.exists_passes`, `SpineCalculus.BubbleHMove.exists_passes`: the moves.
-/

noncomputable section

open TuraevViro QuantumHyperbolic
open Equiv (Perm)
open scoped Manifold unitInterval

namespace SpineCalculus

variable {M : Type} [TopologicalSpace M] {L L' : Set M}
  {H : HTriangulation M L} {H' : HTriangulation M L'}

open Classical in
/-- Vectors on the two sides of a crushing which keeps the corners at one point and whose
remaining corners form a set `W` apart from the kept ones: neither side has an edge with bracket
zero, and the kept edges have the same brackets. -/
theorem exists_vectors_of_crushesTo (P : PathHolonomy M) {keep : H.tri.Tet → H'.tri.Tet}
    (hc : CrushesTo H'.tri H.tri keep) (W : Set M)
    (hW : ∀ t a, corner H'.tri H'.quasiRegular.1 (keep t) a ∉ W)
    (hrest : ∀ t' a, corner H'.tri H'.quasiRegular.1 t' a ∈ W ∨
      ∃ t b, corner H'.tri H'.quasiRegular.1 t' a =
        corner H'.tri H'.quasiRegular.1 (keep t) b)
    (hsame : ∀ t u a b, corner H.tri H.quasiRegular.1 t a =
        corner H.tri H.quasiRegular.1 u b →
      corner H'.tri H'.quasiRegular.1 (keep t) a =
        corner H'.tri H'.quasiRegular.1 (keep u) b) :
    ∃ u u' : M → Fin 2 → ℂ, IsFullOn H P u ∧ IsFullOn H' P u' ∧
      ∀ t a b, P.bracket u' (edgePath H'.tri H'.quasiRegular.1 (keep t) a b) =
        P.bracket u (edgePath H.tri H.quasiRegular.1 t a b) := by
  obtain ⟨F, hF0, -, hmap⟩ := hc
  have hpath : ∀ t a b s, edgePath H.tri H.quasiRegular.1 t a b s =
      F (1, edgePath H'.tri H'.quasiRegular.1 (keep t) a b s) := fun t a b s =>
    (hmap t _ _ rfl).symm
  have hend : ∀ t a, F (1, corner H'.tri H'.quasiRegular.1 (keep t) a) =
      corner H.tri H.quasiRegular.1 t a := fun t a => by
    have h := hpath t a a 0
    rw [Path.source, Path.source] at h
    exact h.symm
  -- the point whose vector is used at a point, and the element that carries it there
  let π : M → M ⊕ M := fun x => if x ∈ W then .inr x else .inl (F (1, x))
  let h : M → PSL2 := fun x => if x ∈ W then 1 else P.track F x
  let ι := H.tri.Tet × {p : Fin 4 × Fin 4 // p.1 ≠ p.2}
  let ι' := H'.tri.Tet × {p : Fin 4 × Fin 4 // p.1 ≠ p.2}
  let pt : ι ⊕ ι' → (Fin 4 × Fin 4 → Fin 4) → M ⊕ M := fun i k =>
    i.elim (fun p => .inl (corner H.tri H.quasiRegular.1 p.1 (k p.2.1)))
      fun p => π (corner H'.tri H'.quasiRegular.1 p.1 (k p.2.1))
  let g : ι ⊕ ι' → PSL2 := fun i =>
    i.elim (fun p => P.toFun (edgePath H.tri H.quasiRegular.1 p.1 p.2.1.1 p.2.1.2))
      fun p => (h (corner H'.tri H'.quasiRegular.1 p.1 p.2.1.1))⁻¹ *
        P.toFun (edgePath H'.tri H'.quasiRegular.1 p.1 p.2.1.1 p.2.1.2) *
        h (corner H'.tri H'.quasiRegular.1 p.1 p.2.1.2)
  have hne : ∀ i, pt i Prod.fst ≠ pt i Prod.snd := by
    rintro (⟨t, ⟨a, b⟩, hab⟩ | ⟨t', ⟨a, b⟩, hab⟩) he
    · exact hab (cornerPoint_injective H.quasiRegular _ (Sum.inl.inj he))
    have hinj : corner H'.tri H'.quasiRegular.1 t' a ≠
        corner H'.tri H'.quasiRegular.1 t' b :=
      fun e => hab (cornerPoint_injective H'.quasiRegular _ e)
    simp only [pt, π, Sum.elim_inr] at he
    split_ifs at he with ha hb hb
    · exact hinj (Sum.inr.inj he)
    · obtain ⟨t, x, hx⟩ := (hrest t' a).resolve_left ha
      obtain ⟨u, y, hy⟩ := (hrest t' b).resolve_left hb
      rw [hx, hy, Sum.inl.injEq, hend, hend] at he
      exact hinj (by rw [hx, hy]; exact hsame _ _ _ _ he)
  obtain ⟨v, hv⟩ :=
    exists_vectors_det2_ne_zero (fun i => pt i Prod.fst) (fun i => pt i Prod.snd) hne g
  refine ⟨fun x => v (.inl x), fun x => moveVec (h x) (v (π x)), fun t a b hab =>
    pow_ne_zero 2 (hv (.inl (t, ⟨(a, b), hab⟩))), fun t a b hab => ?_, fun t a b => ?_⟩
  · rw [PathHolonomy.bracket, ← sq_det2_moveVec_conj]
    exact pow_ne_zero 2 (hv (.inr (t, ⟨(a, b), hab⟩)))
  · have hh : ∀ c, moveVec (h (corner H'.tri H'.quasiRegular.1 (keep t) c))
          (v (π (corner H'.tri H'.quasiRegular.1 (keep t) c))) =
        moveVec (P.track F (corner H'.tri H'.quasiRegular.1 (keep t) c))
          (v (.inl (F (1, corner H'.tri H'.quasiRegular.1 (keep t) c)))) := fun c => by
      simp only [h, π, if_neg (hW t c)]
    rw [← P.bracket_deformation F hF0 (fun x => v (.inl x)) _ _ (hpath t a b)]
    simp only [PathHolonomy.bracket, hh]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {π : H.tri.Tet → Perm (Fin 4)}
  {π' : H'.tri.Tet → Perm (Fin 4)} {N : ℕ} [NeZero N] (P : PathHolonomy M)

/-- **Holonomy decorations across a lune H-move.** Some vectors make both sides full and pass
charges both ways. -/
theorem LuneHMove.exists_passes (m : LuneHMove H H') (hN : Odd N)
    (hπ : H.tri.IsPositiveNumbering o π) (hπ' : H'.tri.IsPositiveNumbering o π') :
    ∃ u u', IsFullOn H P u ∧ IsFullOn H' P u' ∧
      (holonomyDecoration H P u hπ).Passes N (holonomyDecoration H' P u' hπ') ∧
      (holonomyDecoration H' P u' hπ').Passes N (holonomyDecoration H P u hπ) := by
  obtain ⟨u, u', hu, hu', h⟩ := exists_vectors_of_crushesTo P m.crushes ∅
    (fun _ _ => Set.notMem_empty _)
    (fun t' a => .inr (exists_corner_eq_of_lune H'.quasiRegular.1 m.toZeroTwoMove t' a))
    fun _ _ _ _ h =>
      corner_keep_of_lune H.quasiRegular.1 H'.quasiRegular.1 m.toZeroTwoMove h
  refine ⟨u, u', hu, hu',
    m.passes hN hπ hπ' (isFull_holonomyDecoration hπ' hu') fun t a b hab => ?_⟩
  rw [sqBracket_holonomyDecoration H P u hπ t hab, sqBracket_holonomyDecoration H' P u' hπ' _ hab]
  exact h t a b

/-- **Holonomy decorations across a bubble H-move.** Some vectors make both sides full and pass
charges both ways. -/
theorem BubbleHMove.exists_passes (m : BubbleHMove H H') (hN : Odd N)
    (hπ : H.tri.IsPositiveNumbering o π) (hπ' : H'.tri.IsPositiveNumbering o π') :
    ∃ u u', IsFullOn H P u ∧ IsFullOn H' P u' ∧
      (holonomyDecoration H P u hπ).Passes N (holonomyDecoration H' P u' hπ') ∧
      (holonomyDecoration H' P u' hπ').Passes N (holonomyDecoration H P u hπ) := by
  obtain ⟨u, u', hu, hu', h⟩ := exists_vectors_of_crushesTo P m.crushes
    {corner H'.tri H'.quasiRegular.1 (m.pillow 0) (m.label 0 3)}
    (fun t a => corner_keep_ne_of_bubble H'.quasiRegular.1 m.toBubbleMove t a)
    (fun t' a => exists_corner_eq_of_bubble H'.quasiRegular.1 m.toBubbleMove t' a)
    fun _ _ _ _ h =>
      corner_keep_of_bubble H.quasiRegular.1 H'.quasiRegular.1 m.toBubbleMove h
  refine ⟨u, u', hu, hu',
    m.passes hN hπ hπ' (isFull_holonomyDecoration hπ' hu') fun t a b hab => ?_⟩
  rw [sqBracket_holonomyDecoration H P u hπ t hab, sqBracket_holonomyDecoration H' P u' hπ' _ hab]
  exact h t a b

end SpineCalculus

end
