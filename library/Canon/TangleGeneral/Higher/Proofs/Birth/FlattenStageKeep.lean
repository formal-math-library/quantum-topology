import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenSqueezedStage
import Canon.TangleGeneral.Higher.Proofs.Birth.StepClass

/-!
# The flattening after the squeeze keeps the part at the births

The flattened images of families about star folds whose members have charts with data in the
class of births of finitely many slope classes are formed and stars, so they are in the part at the
births over every class which holds all formed tangles.

## Main results

* `TangleGeneral.Higher.flattenedImage_mem_birthPart`: the part is kept.
-/

open CategoryTheory Opposite HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Local (Sub)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n j : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {ι : Type*}
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {B : Sub (markedTangles π (Mark k n))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}

/-- **Flattened images are in the part at the births** over a class of all formed tangles. -/
theorem flattenedImage_mem_birthPart (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    (r : (Z : SSet) ⟶
      (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))).obj d)
    (hfold : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
      Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))))
    (hn : 0 < n)
    (hcharts : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
      HasMemberCharts (LabelledSimplex.toPBordSimplex (r.app L z)) p)
    (hform : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
      ∃ dom φ F sh, IsBirthChart (l := 0) p
          (memberOverPoint (LabelledSimplex.toPBordSimplex (r.app L z)).M s) dom φ F sh ∧
        HasMemberAxisData p (IsPairClass g j) (simplexMembers
          (r.app L z : LabelledSimplex (r := 0) (e := k) (n := n + 1)
            (pathStart (markProj π (Mark k n))) _ _) s) dom φ F)
    (Λ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
    (hΛ : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L), ContDiff ℝ ∞ (Λ z))
    (h0 : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) y, 0 ≤ Λ z y)
    (e : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ)
    (hR : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
      IsShiftRoom (hfold z).some (e z) (Λ z))
    (hB : memberwiseSub (HasBirthFormNear p (IsPairClass g j)) (fun g _ h ↦ h.restrict g) ≤ B)
    {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L) :
    flattenedImage r hfold hn hcharts Λ hΛ h0 e hR (markTwistAction k n) w z ∈
      (birthPart π p (IsPairClass g j) B IsStarMember d).obj L := by
  have hf : ∀ s, HasBirthFormNear p (IsPairClass g j) (simplexMembers
      (flattenedImage r hfold hn hcharts Λ hΛ h0 e hR (markTwistAction k n) w z) s) := fun s ↦
    hasBirthFormNear_flattenSqueezed _ (hfold z).some hn (hcharts z) _ _ _ hπ s (hform z s)
  exact ⟨⟨hf, hB _ hf⟩,
    fun s ↦ isStarMember_flattenSqueezed _ (hfold z).some hn (hcharts z) _ _ _ s⟩

end TangleGeneral.Higher
