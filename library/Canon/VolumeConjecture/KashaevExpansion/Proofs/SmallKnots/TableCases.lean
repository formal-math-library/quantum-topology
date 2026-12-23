/-
From the braid words of the table to the words for which the expansions are proved.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.Cases
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.ClosureKnot
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.NormalForm

/-!
# The knots of a braid word of the table

The expansion is proved for one braid word of each knot, which need not be the word of the table:
the two words have codes joined by a checked chain of moves, where a code may also be read
backwards as the direction of the knot is free, and the mirror images are included.

## Main results

* `VolumeConjecture.Expansion.isClosureKnot_of_reverse`
* `VolumeConjecture.Expansion.isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot`
-/

noncomputable section

open scoped Manifold
open Metric

namespace VolumeConjecture.Expansion

open SignedWord

/-- Braid words with targets joined by a checked chain from the one read backwards to the other
present the same knots: a knot has both codes. -/
theorem isClosureKnot_of_reverse {V V' : SignedWord} {ms : List Move}
    {m m' : ℕ} {w : List (Fin (m - 1) × Bool)} {w' : List (Fin (m' - 1) × Bool)}
    (h : IsClosureTarget V w) (h' : IsClosureTarget V' w')
    (hU : (⟨V.word.reverse, V.signs⟩ : SignedWord).IsPlanarWord)
    (hms : chainEnd? ⟨V.word.reverse, V.signs⟩ ms = some V')
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : IsClosureKnot ⟨m, w⟩ K) : IsClosureKnot ⟨m', w'⟩ K :=
  (((h.isCodeOf hK).reverse hU.1 rfl rfl).of_chainEnd? hU hms).isClosure_of_isClosureTarget h'

/-- **A word for which the expansion is proved serves a word of the table**, if the code of the
one is carried to the code of the other, or of its mirror word, by a checked chain. -/
theorem isHyperbolic_and_hasKashaevExpansion_of_isClosureKnot
    {m m' : ℕ} {x : List (Fin (m - 1) × Bool)} {w : List (Fin (m' - 1) × Bool)}
    (hw : ∀ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosure (Braid.BraidGroup.mk m' (FreeGroup.mk w)) L₀ →
        L₀.toSphere.IsHyperbolic ∧ ∀ oU : Manifold.Orientation (𝓡 3) ↥L₀.toSphere.complement,
          oU.Preserves (Manifold.sphereOrientation 3) Subtype.val →
            HasKashaevExpansion L₀.toSphere oU)
    {V V' : SignedWord} {ms : List Move} (hx : IsClosureTarget V x)
    (hms : chainEnd? V ms = some V' ∨ (⟨V.word.reverse, V.signs⟩ : SignedWord).IsPlanarWord ∧
      chainEnd? ⟨V.word.reverse, V.signs⟩ ms = some V')
    (hV' : IsClosureTarget V' w ∨ IsClosureTarget V' (w.map fun y => (y.1, !y.2)))
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : IsClosureKnot ⟨m, x⟩ K) {oU : Manifold.Orientation (𝓡 3) ↥K.complement}
    (hU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val) :
    K.IsHyperbolic ∧ HasKashaevExpansion K oU := by
  have key : ∀ {w' : List (Fin (m' - 1) × Bool)},
      IsClosureTarget V' w' → IsClosureKnot ⟨m', w'⟩ K :=
    fun h => hms.elim (fun c => isClosureKnot_of_chainEnd? hx h c hK)
      fun c => isClosureKnot_of_reverse hx h c.1 c.2 hK
  rcases hV' with h | h
  · obtain ⟨L₀, hL, hdir⟩ := key h
    exact isHyperbolic_and_hasKashaevExpansion_of_closure hw (.inl hL) hdir hU
  · obtain ⟨L₀, hL, hdir⟩ := key h
    exact isHyperbolic_and_hasKashaevExpansion_of_closure hw (.inr hL) hdir hU

end VolumeConjecture.Expansion

end
