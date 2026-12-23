/-
H-moves connect H-triangulations, from free steps and absorption.
-/
import Canon.Lemmas.SpineCalculus.Moves.StageStarring
import Canon.Lemmas.SpineCalculus.Moves.System
import Canon.SpineCalculus.HMoves.Proofs.Connected
import Canon.SpineCalculus.HMoves.Proofs.DerivedState

/-!
# Connection by H-moves from free steps and absorption

Free steps are moves and additions of free vertices. Two H-triangulations of links isotopic to one
tame link are joined by free steps once these star edges, for then they reach derived
subdivisions; the absorption system turns the chain into moves, which are H-moves.

## Main definitions

* `SpineCalculus.LinkedTriangulation.FreeStep R`: a move or an addition.

## Main results

* `SpineCalculus.LinkedTriangulation.exists_derivedState_of_edgeStarring`
* `SpineCalculus.LinkedTriangulation.isHMoveConnected_of_absorption`
-/

noncomputable section

open Set TuraevViro Relation SpineCalculus.EdgeStar
open scoped unitInterval

namespace SpineCalculus.LinkedTriangulation

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- A move of `R`, or the addition of a free vertex. -/
def FreeStep (R : LinkedTriangulation M → LinkedTriangulation M → Prop)
    (X Y : LinkedTriangulation M) : Prop :=
  Move R X Y ∨ ∃ P, Add X P ∧ P.base = Y

/-- **Free steps reach the second derived subdivision** once they star edges with embedded
rings: they star tetrahedra and faces already. -/
theorem exists_derivedState_of_edgeStarring
    {R : LinkedTriangulation M → LinkedTriangulation M → Prop}
    (hle : ∀ X Y : LinkedTriangulation M, IsStep X Y → R X Y)
    (hstar : ∀ (X : LinkedTriangulation M) (φ : X.tri.Tet × Equiv.Perm (Fin 4))
      (y : stdSimplex ℝ (Fin 4)), y.1 2 = 0 → y.1 3 = 0 → 0 < y.1 0 → 0 < y.1 1 →
      3 ≤ ringLength φ →
      InjOn (fun i => cornerPoint X.quasiRegular (flagAt φ i).1 ((flagAt φ i).2 2))
        (Iio (ringLength φ)) →
      ∃ Y, EqvGen (FreeStep R) X Y ∧ X.IsStarring (flagPoint X.quasiRegular φ y) Y)
    (X : LinkedTriangulation M) :
    ∃ Y, EqvGen (FreeStep R) X Y ∧ Y.carrier = X.carrier ∧ ∀ z, ∃ x : FlagTwo X.tri.Tet,
      Y.IsPiece z (fun y => derivedPoint (T := X.tri) X.quasiRegular.1 ⟨x, y⟩) :=
  exists_derivedState (fun _ _ _ _ _ _ hW hq => hW.exists_isStarring
    (fun _ _ h => Or.inl (Or.inl h))
    (fun _ _ s ord h => Or.inr ⟨s.addMarked ord h, s.add_addMarked ord h, rfl⟩)
    (fun _ s ord => Or.inl (Or.inr (hle _ _ (Or.inl (s.isFlipStep (by decide) ord))))) hstar hq) X

variable [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [PreconnectedSpace M]
  {R : LinkedTriangulation M → LinkedTriangulation M → Prop}

/-- **Connection from free steps and absorption.** H-triangulations of links isotopic to one tame
link are connected by H-moves, if moves absorb and free steps star edges. -/
theorem isHMoveConnected_of_absorption (hR : IsStepRelation R)
    (hle : ∀ X Y : LinkedTriangulation M, IsStep X Y → R X Y)
    (red_red : ∀ {P : Marked M} {x y}, P.Red x → P.Red y →
      EqvGen (Move R) x y ∨ ∃ Q, P.Grow Q)
    (markedMove_step : ∀ {P P' : Marked M}, MarkedMove R P P' →
      (∃ x x', Reaches Marked.Grow Marked.Red P x ∧ Reaches Marked.Grow Marked.Red P' x' ∧
          EqvGen (Move R) x x') ∨
        ∃ Q Q', ReflTransGen Marked.Grow P Q ∧ ReflTransGen Marked.Grow P' Q' ∧
          MarkedMove R Q Q' ∧ Q.outside < P.outside)
    (exists_add : ∀ P : Marked M, ∃ x P', EqvGen (Marked.JoinStep R) P P' ∧ Add x P')
    (hstar : ∀ (X : LinkedTriangulation M) (φ : X.tri.Tet × Equiv.Perm (Fin 4))
      (y : stdSimplex ℝ (Fin 4)), y.1 2 = 0 → y.1 3 = 0 → 0 < y.1 0 → 0 < y.1 1 →
      3 ≤ ringLength φ →
      InjOn (fun i => cornerPoint X.quasiRegular (flagAt φ i).1 ((flagAt φ i).2 2))
        (Iio (ringLength φ)) →
      ∃ Y, EqvGen (FreeStep R) X Y ∧ X.IsStarring (flagPoint X.quasiRegular φ y) Y)
    {L L₁ L₂ : Set M} (hL : QuantumHyperbolic.IsTameLink L) (hne : L.Nonempty)
    (H₁ : HTriangulation M L₁) (H₂ : HTriangulation M L₂) (h₁ : Knot.AmbientIsotopic L L₁)
    (h₂ : Knot.AmbientIsotopic L L₂) : IsHMoveConnected L H₁ H₂ := by
  have key : ∀ {L' : Set M}, HTriangulation M L' → Knot.AmbientIsotopic L L' →
      L'.Nonempty := fun {L'} _ h => by
    obtain ⟨f, hf⟩ := Knot.AmbientIsotopic.exists_homeomorph h
    exact hf ▸ hne.image f
  have hne₁ := key H₁ h₁
  have hne₂ := key H₂ h₂
  obtain ⟨g₁, hc₁, hz₁, he₁⟩ := h₁.symm
  obtain ⟨g₂, hc₂, hz₂, he₂⟩ := h₂.symm
  have hi₁ := (ofHTriangulation H₁ hne₁).isIsotopicTo_image hc₁ hz₁
  have hi₂ := (ofHTriangulation H₂ hne₂).isIsotopicTo_image hc₂ hz₂
  have hY₁ : ((ofHTriangulation H₁ hne₁).image (g₁ 1)).carrier = L := by
    rw [carrier_image, carrier_ofHTriangulation, he₁]
  have hY₂ : ((ofHTriangulation H₂ hne₂).image (g₂ 1)).carrier = L := by
    rw [carrier_image, carrier_ofHTriangulation, he₂]
  have hl₁ := hi₁.level_eq.trans (level_ofHTriangulation H₁ hne₁)
  have hl₂ := hi₂.level_eq.trans (level_ofHTriangulation H₂ hne₂)
  have hfree := eqvGen_of_carrier_eq (r := FreeStep R) (fun X Y h => Or.inl (Or.inl h)) hstar
    (exists_derivedState_of_edgeStarring hle hstar) hl₁ hl₂ (hY₁.trans hY₂.symm) (hY₁.symm ▸ hL)
  have hmove := (absorptionSystem hR hle red_red markedMove_step
    exists_add).eqvGen_move_of_eqvGen_free hfree hl₁ hl₂
  have e₁ : EqvGen (Move R) (ofHTriangulation H₁ hne₁)
      ((ofHTriangulation H₁ hne₁).image (g₁ 1)) := .rel _ _ (Or.inl hi₁)
  have e₂ : EqvGen (Move R) (ofHTriangulation H₂ hne₂)
      ((ofHTriangulation H₂ hne₂).image (g₂ 1)) := .rel _ _ (Or.inl hi₂)
  exact isHMoveConnected_of_eqvGen hR H₁ H₂ h₁ h₂ hne₁ hne₂
    (e₁.trans _ _ _ (hmove.trans _ _ _ (e₂.symm _ _)))

end SpineCalculus.LinkedTriangulation

end
