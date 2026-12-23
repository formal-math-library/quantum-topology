import Canon.TangleGeneral.Higher.Proofs.Birth.AlongKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.AlongStage
import Canon.TangleGeneral.Higher.Proofs.Birth.AlongStar

/-!
# The contraction along the axis stays in the new middle of the part at the births

Where the chords keep the boxes, a family contracted along its axis whose members have the form
near the centred box is a star when the family cut down is, and new in the middle when that is.
So its images stay in the part at the births and in its new middle.  With following marks the
form comes from the data of the members at the shrunk points.

## Main results

* `TangleGeneral.Higher.alongImage_mem_birthPart`: **the part at the births is kept.**
* `TangleGeneral.Higher.alongImage_mem_birthPart_inf_newPart`: **and its new middle.**
* `TangleGeneral.Higher.hasBirthFormNear_alongImage`: the form with following marks.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d)
  (α : TwistAction k (n + 1) (Mark k n)) (hn : 1 ≤ n)
  (J : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L →
    ∀ i, IntSimplex (d.unop i).len L.unop.len)
  (ζ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
  (hζ : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L), ContDiff ℝ ∞ (ζ z))
  (hroom : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    IsAlongRoom p (LabelledSimplex.toPBordSimplex (r.app L z)) (J z) (ζ z))
  (hcut : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    AlongCuts p (LabelledSimplex.toPBordSimplex (r.app L z)) (J z) (ζ z) (alongScale w))
  (hB : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B)
  {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L)
  (hbox : ChordKeepsBox (LabelledSimplex.toPBordSimplex (r.app L z)) (J z) (ζ z) (alongScale w))
  {τ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))
    (fun i ↦ (d.unop i).len) L.unop.len}
  (hI : τ.I = J z)
  (hM : τ.M = (LabelledSimplex.toPBordSimplex (r.app L z)).M ∩ Prod.snd ⁻¹' boxFamily (J z))
  (hform : ∀ s, HasBirthFormNear p Q (simplexMembers (alongImage r α hn J ζ hζ hroom hcut w z) s))
include hB hbox hI hM hform

/-- **The images stay in the part at the births**, with the form and the cut-down family in it. -/
theorem alongImage_mem_birthPart (hτ : τ ∈ (birthPart π p Q B IsStarMember d).obj L) :
    alongImage r α hn J ζ hζ hroom hcut w z ∈ (birthPart π p Q B IsStarMember d).obj L :=
  ⟨⟨hform, hB (K := d) (l := L) _ hform⟩, fun s ↦
    (isStarMember_alongSet_iff hn (hroom z) (fun s ↦ (alongScale_mem w s).1) hbox rfl rfl hI hM
      s).2 (hτ.2 s)⟩

/-- **And in its new middle.** -/
theorem alongImage_mem_birthPart_inf_newPart
    {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
      ((markedTangles π (Mark k n)).obj K).obj L → Prop}
    {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
    (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
      (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
    (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
    (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
    (hτ : τ ∈ (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d).obj L) :
    alongImage r α hn J ζ hζ hroom hcut w z ∈
      (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d).obj L :=
  have hμ := alongImage_mem_birthPart r α hn J ζ hζ hroom hcut hB w z hbox hI hM hform hτ.1
  ⟨hμ, mem_newPart_of_alongSet h hn hBP hall (hroom z) (fun s ↦ (alongScale_mem w s).1) hbox
    rfl rfl hI hM hμ hτ.1 hτ.2⟩

omit hbox hI hM hform hB in
/-- **With following marks the images have the form** where the data of the members at the shrunk
points allow the second derivatives up to those of the profiles at the points. -/
theorem hasBirthFormNear_alongImage {ι : Type*} {A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    {j : ℕ} (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    (hdata : ∀ s : ExtSimplex L.unop.len, ∃ D ψ G sg,
      IsBirthChart (l := 0) p (memberOverPoint (LabelledSimplex.toPBordSimplex (r.app L z)).M s)
        D ψ G sg ∧
      ∀ Y, HoldsAxis p D pointParam (ζ z s.1) (alongScale w s.1) Y →
        (alongPoint p ψ G (ζ z s.1) (alongScale w s.1) (Pi.single p Y, pointParam), s) ∈
          boxFamily (J z) →
        ∀ z₀, (simplexMembers (r.app L z : LabelledSimplex (r := 0) (e := k) (n := n + 1)
            (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len) s).label
            ((0 : ℕ → ℝ), ψ (Pi.single p (ζ z s.1 + alongScale w s.1 • (Y - ζ z s.1)),
              pointParam)) = some z₀ →
          ∀ a ∈ uIcc 0
              (deriv (deriv (axisRestriction (fun y ↦ G (y, pointParam)) p)) Y),
            HasAxisValueAt p (IsPairClass A j) z₀.1.1.2
              (sheetVelocity ψ (Pi.single p (ζ z s.1 + alongScale w s.1 • (Y - ζ z s.1)),
                pointParam))
              (fun y ↦ G (y, pointParam)) (ζ z s.1 + alongScale w s.1 • (Y - ζ z s.1)) a)
    (s : ExtSimplex L.unop.len) :
    HasBirthFormNear p (IsPairClass A j)
      (simplexMembers (alongImage r (markTwistAction k n) hn J ζ hζ hroom hcut w z) s) := by
  obtain ⟨D, ψ, G, sg, g, hd⟩ := hdata s
  exact hasBirthFormNear_alongLabelled g hn (hroom z) (hζ z) (contDiff_alongScale w).1
    (fun s ↦ (alongScale_mem w s).1) (contDiff_alongScale w).2 (fun s ↦ (alongScale_mem w s).2)
    (alongScale_eq_one_or_alongFactor_eq_zero w) (hcut w z) hπ hd

end TangleGeneral.Higher
