import Canon.TangleGeneral.Assembly.Proofs.Relative
import Canon.TangleGeneral.DimensionOne.Proofs.Composition
import Canon.TangleGeneral.Local.Proofs.PairStep
import Canon.TangleGeneral.Local.Proofs.Subdiagram

/-!
# Restriction along a filtration of the labelled tangles

Let labelled tangles be filtered so that the first step attaches the caps to those without
critical points of the last time, the second extends maps over chosen components of maps out of the
first, into which every map falls, and the later steps do not change maps into the target.  Then restriction along the filtration is a weak
equivalence as soon as it is one on the chosen components, which
`TangleGeneral.DimensionOne.isWeakEquivalence_minima_of_pairs` reads on pairs.  In dimension one
the filtration has two steps.

## Main results

* `TangleGeneral.isWeakEquivalence_precomp_of_filtration`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open Canon (mapSpace componentsSubcomplex)

noncomputable section

namespace TangleGeneral

namespace Local

variable {N : ℕ} {Z : Diagram N} {D : Diagram N} {F : ℕ → Sub D}

end Local

open Local (Sub classesOver ExtendsOver)

variable {N : ℕ} {Z D P₀ : Local.Diagram N} {F : ℕ → Sub D}

/-- **Restriction along a filtration.** Let maps out of `F 1` in the components `U` extend to
`F 2`, every map out of `F 2` restrict into `U`, and the later steps not change maps into `Z`.  If
restriction along `p` is a weak equivalence on `U`, it is one on the maps out of `F top`. -/
theorem isWeakEquivalence_precomp_of_filtration (hZ : Canon.IsInjectivelyFibrant Z)
    (hF : Monotone F) {top : ℕ} (htop : 2 ≤ top) {p : P₀ ⟶ (F 0).toDiagram}
    (U : Set (SSet.π₀ (mapSpace (F 1).toDiagram Z)))
    (hone : ExtendsOver Z U (Sub.homOfLE (hF (Nat.le_succ 1))))
    (hforced : ∀ y : (mapSpace (F 2).toDiagram Z) _⦋0⦌,
      SSet.π₀.mk y ∈ classesOver Z (Sub.homOfLE (hF (Nat.le_succ 1))) U)
    (hstep : ∀ j, 2 ≤ j → j < top →
      Canon.IsWeakEquivalence (mapSpace.precomp (Sub.homOfLE (hF j.le_succ)) Z))
    (hbase : Canon.IsWeakEquivalence ((componentsSubcomplex _ U).ι ≫
      mapSpace.precomp (p ≫ Sub.homOfLE (hF (Nat.zero_le 1))) Z)) :
    Canon.IsWeakEquivalence
      (mapSpace.precomp (p ≫ Sub.homOfLE (hF (Nat.zero_le top))) Z) := by
  have e : Sub.homOfLE (hF (Nat.zero_le top)) = Sub.homOfLE (hF (Nat.zero_le 1)) ≫
      Sub.homOfLE (hF (Nat.le_succ 1)) ≫ Sub.homOfLE (hF htop) :=
    rfl
  rw [e]
  have hlater : ∀ b (hb : 2 ≤ b), b ≤ top →
      Canon.IsWeakEquivalence (mapSpace.precomp (Sub.homOfLE (hF hb)) Z) := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base =>
      rw [show Sub.homOfLE (hF (le_refl 2)) = 𝟙 _ from rfl, mapSpace.precomp_id]
      exact fun _ ↦ .of_isIso _
    | succ b hb ih =>
      intro hbt
      rw [show Sub.homOfLE (hF (hb.trans b.le_succ)) =
        Sub.homOfLE (hF hb) ≫ Sub.homOfLE (hF b.le_succ) from rfl, mapSpace.precomp_comp]
      exact (hstep b hb hbt).comp (ih (b.le_succ.trans hbt))
  exact DimensionOne.isWeakEquivalence_precomp_of_generators hZ (hlater top htop le_rfl) U hone
    hforced hbase

end TangleGeneral
