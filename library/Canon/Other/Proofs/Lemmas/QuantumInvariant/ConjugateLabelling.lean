import Canon.Other.Proofs.Lemmas.Braid.Closure.Linking
import Canon.Other.Proofs.Lemmas.Braid.Closure.ComponentFramingParity
import Canon.Other.Proofs.Lemmas.Braid.Closure.CrossingSumMoves
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedClosure
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Block.Closure

/-!
# Words conjugate to a labelled closure

A word conjugate, with its labels carried along, to a word of a labelled closure has the same
cycles, linking sums and strand counts of the components. Any component may be brought to the last
position, and the closures of blocks are plain isotopic all the way.

## Main definitions

* `Canon.BraidGroup.IsConjugateLabelling`

## Main results

* `Canon.BraidGroup.IsConjugateLabelling.crossingLabelSum_eq`
* `Canon.BraidGroup.IsConjugateLabelling.exists_last`
-/

noncomputable section

namespace Canon.BraidGroup

open BraidWord SlicedTangle

variable {n : ℕ} {F : SpatialFramedLink}

/-- The word with its labels is conjugate, the labels carried along, to a word of a labelled
closure of `F`. -/
def IsConjugateLabelling (w : BraidWord n) (F : SpatialFramedLink)
    (f : Fin n → Fin F.numComponents) : Prop :=
  ∃ (w₀ : BraidWord n) (f₀ : Fin n → Fin F.numComponents) (γ : BraidGroup n),
    IsLabelledClosure (ofWord w₀) F f₀ ∧ ofWord w = γ⁻¹ * ofWord w₀ * γ ∧ f = f₀ ∘ toPerm γ

variable {w : BraidWord n} {f : Fin n → Fin F.numComponents}

theorem IsLabelledClosure.isConjugateLabelling (h : IsLabelledClosure (ofWord w) F f) :
    IsConjugateLabelling w F f :=
  ⟨w, f, 1, h, by simp, by simp⟩

namespace IsConjugateLabelling

theorem surjective (h : IsConjugateLabelling w F f) : Function.Surjective f := by
  obtain ⟨w₀, f₀, γ, h₀, -, rfl⟩ := h
  exact h₀.surjective.comp (toPerm γ).surjective

theorem apply_eq_iff (h : IsConjugateLabelling w F f) (p q : Fin n) :
    f p = f q ↔ (toPerm (ofWord w)).SameCycle p q := by
  obtain ⟨w₀, f₀, γ, h₀, hw, rfl⟩ := h
  rw [hw, map_mul, map_mul, map_inv]
  refine (h₀.apply_eq_iff _ _).trans ?_
  have := Equiv.Perm.sameCycle_conj (f := toPerm (ofWord w₀)) (g := (toPerm γ)⁻¹) (x := p) (y := q)
  rw [inv_inv] at this
  exact this.symm

/-- A symmetric sum over the crossings is that weighted by the linking matrix. -/
theorem crossingLabelSum_eq {κ M : Type*} [AddCommGroup M] [IsAddTorsionFree M]
    (h : IsConjugateLabelling w F f) {G : κ → κ → M} (hG : ∀ x y, G x y = G y x)
    (v : Fin F.numComponents → κ) :
    crossingLabelSum G w (v ∘ f) = ∑ j, ∑ k, F.linkingMatrix j k • G (v j) (v k) := by
  obtain ⟨w₀, f₀, γ, h₀, hw, rfl⟩ := h
  obtain ⟨u, hu, e⟩ := exists_crossingLabelSum_conj hG w₀ γ (v ∘ f₀) fun p =>
    congrArg v ((h₀.apply_eq_iff _ p).2 (Equiv.Perm.SameCycle.refl _ _).apply_left)
  rw [← Function.comp_assoc, crossingLabelSum_eq_of_ofWord_eq hG (hw.trans hu.symm), e,
    h₀.crossingLabelSum_eq hG v]

/-- The framing number of a component has the parity of its number of strands less one. -/
theorem neg_one_zpow_framingNumber (h : IsConjugateLabelling w F f) (i : Fin F.numComponents) :
    (-1 : ℤˣ) ^ F.framingNumber i = (-1) ^ ((Finset.univ.filter fun p => f p = i).card - 1) := by
  obtain ⟨w₀, f₀, γ, h₀, -, rfl⟩ := h
  rw [h₀.neg_one_zpow_framingNumber i]
  congr 2
  exact (Finset.card_equiv (toPerm γ) fun p => by simp).symm

/-- Conjugation by a letter. -/
theorem conj (h : IsConjugateLabelling w F f) (i : Fin (n - 1)) :
    IsConjugateLabelling (((i, false) :: (w ++ [(i, true)])) : BraidWord n) F
      (f ∘ Equiv.swap (left i) (right i)) := by
  obtain ⟨w₀, f₀, γ, h₀, hw, rfl⟩ := h
  refine ⟨w₀, f₀, γ * σ i, h₀, ?_, ?_⟩
  · rw [ofWord_cons, ofWord_append, hw, ofWord_cons, ofWord_nil]
    simp [mul_assoc]
  · rw [map_mul, toPerm_σ]
    rfl

end IsConjugateLabelling

variable {m : ℕ} {w : BraidWord (m + 1)} {f : Fin (m + 1) → Fin F.numComponents}

/-- The colours come back on top of the word read from the other side. -/
theorem IsConjugateLabelling.topColours_rev (h : IsConjugateLabelling w F f) :
    topColours (f ∘ Fin.rev) (w.map (Prod.map Fin.rev _root_.id) : BraidWord (m + 1)) =
      f ∘ Fin.rev :=
  funext fun q => by
    rw [← Fin.rev_rev q, topColours_map_rev]
    simp only [Function.comp_apply, Fin.rev_rev]
    exact (h.apply_eq_iff _ _).2 (Equiv.Perm.SameCycle.refl _ _).apply_left

/-- **Any component in the last position.** -/
theorem IsConjugateLabelling.exists_last : ∀ (d : ℕ) (p : Fin (m + 1)), (p : ℕ) + d = m →
    ∀ (w : BraidWord (m + 1)) (f : Fin (m + 1) → Fin F.numComponents),
    IsConjugateLabelling w F f →
    ∃ (w' : BraidWord (m + 1)) (f' : Fin (m + 1) → Fin F.numComponents),
      IsConjugateLabelling w' F f' ∧ f' (Fin.last m) = f p ∧
      ∀ {κ' : Type} (B : Fin F.numComponents → List (TangleEnd κ')),
        PlainIsotopic [] [] (blockClosure B (f ∘ Fin.rev) (w.map (Prod.map Fin.rev _root_.id)))
          (blockClosure B (f' ∘ Fin.rev) (w'.map (Prod.map Fin.rev _root_.id)))
  | 0, p, hp, w, f, h => ⟨w, f, h, congrArg f (Fin.ext (by simpa using hp.symm)), fun B =>
      PlainIsotopic.refl (by
        have hb := (isPath_blockSlices B (w.map (Prod.map Fin.rev _root_.id) : BraidWord (m + 1))
          (f ∘ Fin.rev)).whisker [] (dualEnds (blockLine B (upEnds (f ∘ Fin.rev))))
        rw [h.topColours_rev] at hb
        exact (isPath_cupsWord _).append
          ((by simpa using hb : IsPath (_ ++ _) _ (_ ++ _)).append (isPath_capsWord _)))⟩
  | d + 1, p, hp, w, f, h => by
    have hp' : (p : ℕ) < m := by omega
    let i : Fin (m + 1 - 1) := ⟨p, hp'⟩
    obtain ⟨w', f', h', hlast, hiso⟩ := IsConjugateLabelling.exists_last d (right i)
      (by simp [right, i]; omega) _ _ (h.conj i)
    refine ⟨w', f', h', hlast.trans ?_, fun B => PlainIsotopic.trans ?_ (hiso B)⟩
    · exact congrArg f ((Equiv.swap_apply_right _ _).trans (Fin.ext rfl))
    · have hc : coloursAbove (f ∘ Fin.rev) i.rev = (f ∘ Equiv.swap (left i) (right i)) ∘ Fin.rev :=
        funext fun q => by
          conv_lhs => rw [← Fin.rev_rev q]
          rw [coloursAbove_rev]
          simp [Function.comp]
      have hmap : ((((i, false) :: (w ++ [(i, true)])) : BraidWord (m + 1)).map
          (Prod.map Fin.rev _root_.id) : BraidWord (m + 1)) =
          ((i.rev, false) : Fin (m + 1 - 1) × Bool) :: (w.map (Prod.map Fin.rev _root_.id) ++
            [((i.rev, true) : Fin (m + 1 - 1) × Bool)]) := by
        simp
      rw [← hc, hmap]
      exact plainIsotopic_blockClosure_conj B _ _ h.topColours_rev i.rev

end Canon.BraidGroup

end
