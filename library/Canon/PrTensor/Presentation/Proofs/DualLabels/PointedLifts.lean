/-
Duals of pointed objects over a monoidal functor.
-/
import Canon.PrTensor.Presentation.Proofs.DualLabels.FixedPoints
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Duals from pointings of two kinds

Let a monoidal functor have a class `I` of morphisms in its source, invertible as soon as their
images are, and a class `U` detecting invertibility of the endomorphisms that fix its members,
both kept by whiskering. Let morphisms downstairs lift through members of `I` on one side and of
`U` on the other. Then a point in `I` and a copoint in `U` whose images are exchanged by a pair
with invertible zigzags give an exact pairing upstairs.

* `BraidedDualizability.DualLabels.exists_exactPairing_of_lifts`: the pairings.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.DualLabels

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D] {C : Type u₂}
  [Category.{v₂} C] [MonoidalCategory C] (G : D ⥤ C) [G.Monoidal] (I U : MorphismProperty D)

/-- Lifts through two classes of morphisms give duals over pairs with invertible zigzags. -/
theorem exists_exactPairing_of_lifts
    (hI : ∀ {x y z : D} (i : x ≅ y) (f : y ⟶ z), I f → I (i.hom ≫ f))
    (hIw : ∀ {x y : D} (f : x ⟶ y) (z : D), I f → I (f ▷ z))
    (hIc : ∀ {x y z : D} (f : x ⟶ y) (g : y ⟶ z), I f → I (f ≫ g) → I g)
    (hIi : ∀ {x : D} (a : x ⟶ x), I a → IsIso (G.map a) → IsIso a)
    (hU : ∀ {x y z : D} (f : x ⟶ y) (i : y ≅ z), U f → U (f ≫ i.hom))
    (hUw : ∀ {x y : D} (f : x ⟶ y) (z : D), U f → U (f ▷ z))
    (hUi : ∀ {x y : D} (c : x ⟶ y) (b : x ⟶ x), U c → IsIso (G.map b) → b ≫ c = c → IsIso b)
    (hIl : ∀ {x z : D} (s : x ⟶ z) (c : x ⟶ 𝟙_ D) (f : G.obj z ⟶ G.obj (𝟙_ D)), I s → U c →
      G.map s ≫ f = G.map c → ∃ e, G.map e = f ∧ s ≫ e = c)
    (hUl : ∀ {x z : D} (k : z ⟶ x) (p : 𝟙_ D ⟶ x) (f : G.obj (𝟙_ D) ⟶ G.obj z), U k → I p →
      f ≫ G.map k = G.map p → ∃ g, G.map g = f ∧ g ≫ k = p)
    (hobj : ∀ x, ∃ (y : D) (p : 𝟙_ D ⟶ x) (c : y ⟶ 𝟙_ D) (coev : 𝟙_ C ⟶ G.obj y ⊗ G.obj x)
      (ev : G.obj x ⊗ G.obj y ⟶ 𝟙_ C), I p ∧ U c ∧
        (λ_ (G.obj y)).inv ≫ (ε G ≫ G.map p) ▷ G.obj y ≫ ev = G.map c ≫ η G ∧
        coev ≫ (G.map c ≫ η G) ▷ G.obj x ≫ (λ_ (G.obj x)).hom = ε G ≫ G.map p ∧
        IsIso (rightSnake coev ev) ∧ IsIso (leftSnake coev ev))
    (x : D) : ∃ y, Nonempty (ExactPairing x y) := by
  obtain ⟨y, p, c, coev, ev, hp, hc, hev, hcoev, hr, hl⟩ := hobj x
  obtain ⟨e, he, he'⟩ := hIl ((λ_ y).inv ≫ p ▷ y) c (δ G x y ≫ ev ≫ ε G)
    (hI (λ_ y).symm _ (hIw p y hp)) hc (by
      rw [← cancel_mono (η G), ← hev]
      simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight,
        Functor.Monoidal.map_leftUnitor_inv, comp_whiskerRight, Category.assoc,
        Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.ε_η, Category.comp_id])
  obtain ⟨g, hg, hg'⟩ := hUl (c ▷ x ≫ (λ_ x).hom) p (η G ≫ coev ≫ μ G y x)
    (hU _ _ (hUw c x hc)) hp (by
      rw [← cancel_epi (ε G), ← hcoev]
      simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight,
        Functor.Monoidal.map_leftUnitor, comp_whiskerRight, Category.assoc,
        Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.ε_η_assoc])
  obtain ⟨P⟩ := nonempty_exactPairing_of_fixed G g e p c (by simpa using he') hg'
    (fun a ha ha' => hIi a (hIc p a hp (ha'.symm ▸ hp)) ha) (fun b hb hb' => hUi c b hc hb hb')
    (by rw [hg, he]; simpa using hr) (by rw [hg, he]; simpa using hl)
  exact ⟨y, ⟨@BraidedCategory.exactPairing_swap _ _ _ _ y x P⟩⟩

end BraidedDualizability.DualLabels
