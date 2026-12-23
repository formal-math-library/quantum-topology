/-
Free steps star edges with embedded rings.
-/
import Canon.Lemmas.SpineCalculus.Moves.EdgeStarring
import Canon.Lemmas.SpineCalculus.Moves.Addition.Reroute
import Canon.SpineCalculus.HMoves.Proofs.Assembly

/-!
# Free steps star edges

An edge with an embedded ring is starred by isotopies, flips, 1–4 moves and reroutings through the
vertex that such a move adds. All of these are chains of free steps: a flip of three tetrahedra is
a flip step read backwards, and a rerouting through the new vertex undoes the addition up to moves.

## Main results

* `SpineCalculus.LinkedTriangulation.exists_isStarring_freeStep`
-/

noncomputable section

open Finset TuraevViro Relation SpineCalculus.EdgeStar

namespace SpineCalculus.LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  {R : LinkedTriangulation M → LinkedTriangulation M → Prop}

/-- A flip of two or three tetrahedra is a chain of free steps. -/
theorem FlipSite.eqvGen_freeStep (hle : ∀ X Y : LinkedTriangulation M, IsStep X Y → R X Y)
    {A : LinkedTriangulation M} {P : Finset (Fin 5)} (s : A.FlipSite P)
    (ord : ↥Pᶜ → Equiv.Perm (Fin 4)) (h₁ : P.card ≠ 1) (h₄ : Pᶜ.card ≠ 1) :
    EqvGen (FreeStep R) A (s.flip ord) := by
  have h0 := s.nonempty.card_pos
  have h5 := s.nonempty_compl.card_pos
  have hsum := card_add_card_compl P
  rw [Fintype.card_fin] at hsum
  obtain h | h : P.card = 2 ∨ P.card = 3 := by omega
  · exact .rel _ _ (Or.inl (Or.inr (hle _ _ (Or.inl (s.isFlipStep h ord)))))
  · exact .symm _ _ (.rel _ _ (Or.inl (Or.inr (hle _ _ (Or.inl (s.isFlipStep_back h ord))))))

/-- **Free steps star edges with embedded rings.** -/
theorem exists_isStarring_freeStep (hle : ∀ X Y : LinkedTriangulation M, IsStep X Y → R X Y)
    (X : LinkedTriangulation M) (φ : X.tri.Tet × Equiv.Perm (Fin 4)) (y : stdSimplex ℝ (Fin 4))
    (hy2 : y.1 2 = 0) (hy3 : y.1 3 = 0) (hy0 : 0 < y.1 0) (hy1 : 0 < y.1 1)
    (hn : 3 ≤ ringLength φ)
    (hinj : Set.InjOn (fun i => cornerPoint X.quasiRegular (flagAt φ i).1 ((flagAt φ i).2 2))
      (Set.Iio (ringLength φ))) :
    ∃ Y, EqvGen (FreeStep R) X Y ∧ X.IsStarring (flagPoint X.quasiRegular φ y) Y := by
  obtain ⟨Y, hXY, hY⟩ := exists_isStarring_flagPoint (r := EqvGen (FreeStep R))
    (fun _ _ h => .rel _ _ (Or.inl (Or.inl h)))
    (fun s ord h₁ h₄ => s.eqvGen_freeStep hle ord h₁ h₄)
    (fun s ord h => .rel _ _ (Or.inr ⟨s.addMarked ord h, s.add_addMarked ord h, rfl⟩))
    (fun s ord h c hc => .rel _ _ ((s.eqvGen_reroute_centre ord h c hc).1.mono fun _ _ hm =>
      Or.inl (Move.mono hle hm)))
    X φ y hy2 hy3 hy0 hy1 hn hinj
  refine ⟨Y, ?_, hY⟩
  clear hY hn hinj φ
  induction hXY with
  | rel _ _ h => exact h
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

end SpineCalculus.LinkedTriangulation

end
