import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.TripleLines

/-!
# A tunnel drawn

The move of two summands at a tunnel given by a vector on each side of its meridian is drawn by
the two blocks of these vectors.

## Main results

* `Canon.FusionCode.isDrawnOn_strand`: a tunnel entered from the lower left;
* `Canon.FusionCode.isDrawnOn_coStrand`: a tunnel entered from the lower right.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon.FusionCode

open StringNet (Block)
open StringNet.Block (IsDrawnBy isDrawnBy_bendBoth bendBoth)
open DrinfeldCenter (strand coStrand)

universe v u w

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {κ : Type w} {F : κ → C} {u y u' n n' p q r p₂ q₂ r₂ : κ}

/-- The strand through the coupons of a tunnel entered from the lower left is drawn by them. -/
theorem isDrawnOn_strand
    (ψ : 𝟙_ C ⟶ endsObject F [(p₂, true), (q₂, true), (r₂, false), (n, true), (u, false)])
    (φ : 𝟙_ C ⟶ endsObject F [(u', true), (n', false), (r, true), (q, false), (p, false)]) :
    IsDrawnOn [(u, y, u'), (p, q, r)] [(p₂, q₂, r₂), (n, y, n')]
      (tripleObj F (u, y, u') ◁ (ρ_ (tripleObj F (p, q, r))).hom ≫
        strand (F y) (overLeft ψ) (overRight φ) ≫
          tripleObj F (p₂, q₂, r₂) ◁ (ρ_ (tripleObj F (n, y, n'))).inv)
      [⟨[(u', true), (n', false), (r, true), (q, false), (p, false)], φ⟩,
        ⟨[(p₂, true), (q₂, true), (r₂, false), (n, true), (u, false)], ψ⟩] := by
  refine ⟨rfl, rfl, ?_⟩
  have hL := (isDrawnBy_bendBoth (F := F) [] [(u, true)] (triple p₂ q₂ r₂ ++ [(n, true)])
    ψ).padRight [(y, true), (u', false), (p, true), (q, true), (r, false)]
  have hR := (isDrawnBy_bendBoth (F := F) [(u', false)] (triple p q r) [(n', false)] φ).padLeft
    [(p₂, true), (q₂, true), (r₂, false), (n, true), (y, true)]
  refine (IsDrawnBy.comp hL hR).of_heq rfl rfl (heq_of_eq ?_)
  simp only [overLeft, overRight]
  generalize bendBoth (F := F) [] [(u, true)] (triple p₂ q₂ r₂ ++ [(n, true)]) ψ = L
  generalize bendBoth (F := F) [(u', false)] (triple p q r) [(n', false)] φ = M
  simp [strand, lineIso, tripleEnds, tripleIso, tensorHom_def, padLeft, padRight]
  dsimp [endsObject, endObject, signedObject, tripleObj, triple, tensorList, whiskerLeftIso]
  monoidal

/-- The strand through the coupons of a tunnel entered from the lower right is drawn by them. -/
theorem isDrawnOn_coStrand
    (ψ : 𝟙_ C ⟶ endsObject F [(r, true), (q, false), (p, false), (n, true), (u, false)])
    (φ : 𝟙_ C ⟶ endsObject F [(u', true), (n', false), (p₂, true), (q₂, true), (r₂, false)]) :
    IsDrawnOn [(p, q, r), (u, y, u')] [(n, y, n'), (p₂, q₂, r₂)]
      (tripleObj F (p, q, r) ◁ (ρ_ (tripleObj F (u, y, u'))).hom ≫
        coStrand (F y) (underLeft ψ) (underRight φ) ≫
          tripleObj F (n, y, n') ◁ (ρ_ (tripleObj F (p₂, q₂, r₂))).inv)
      [⟨[(u', true), (n', false), (p₂, true), (q₂, true), (r₂, false)], φ⟩,
        ⟨[(r, true), (q, false), (p, false), (n, true), (u, false)], ψ⟩] := by
  refine ⟨rfl, rfl, ?_⟩
  have hL := (isDrawnBy_bendBoth (F := F) (triple p q r) [(u, true)] [(n, true)] ψ).padRight
    [(y, true), (u', false)]
  have hR := (isDrawnBy_bendBoth (F := F) [(u', false)] [] ((n', false) :: triple p₂ q₂ r₂)
    φ).padLeft [(n, true), (y, true)]
  refine (IsDrawnBy.comp hL hR).of_heq rfl rfl (heq_of_eq ?_)
  simp only [underLeft, underRight]
  generalize bendBoth (F := F) (triple p q r) [(u, true)] [(n, true)] ψ = L
  generalize bendBoth (F := F) [(u', false)] [] ((n', false) :: triple p₂ q₂ r₂) φ = M
  simp [coStrand, lineIso, tripleEnds, tripleIso, tensorHom_def, padLeft, padRight]
  dsimp [endsObject, endObject, signedObject, tripleObj, triple, tensorList, whiskerLeftIso]
  monoidal

end Canon.FusionCode
