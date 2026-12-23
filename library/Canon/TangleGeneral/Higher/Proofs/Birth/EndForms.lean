import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossKeep

/-!
# The members of the contraction have the form on their boxes

When the members of a first map have the form on their boxes, so have those of the contraction
across the axis at all times, in particular at their ends, where the families are squeezed again.

## Main results

* `TangleGeneral.Higher.hasBirthForm_acrossStage`: the contraction.
-/

open CategoryTheory Opposite HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  (S : SimplexData (Z : SSet))
  (r : (Z : SSet) ⟶
    (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))).obj d)

/-- **The members of the contraction across the axis have the form on their boxes.** -/
theorem hasBirthForm_acrossStage
    {Q : CobordismGeneral.CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hn : 1 ≤ n)
    (J : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L →
      ∀ i, IntSimplex (d.unop i).len L.unop.len)
    (hJ : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L),
      J ((Z : SSet).map f z) = fun i ↦ (J z i).spatial f.unop.toOrderHom)
    (hroom : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
      IsAcrossRoom p (LabelledSimplex.toPBordSimplex (r.app L z)) (J z))
    (hcut : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
      HasAcrossCuts p (LabelledSimplex.toPBordSimplex (r.app L z)) (acrossScale w) (J z))
    (hmiss : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
      MissesVertical p (r.app L z : LabelledSimplex (r := 0) (e := k) (n := n + 1)
        (pathStart (markProj π (Mark k n))) _ _) (acrossScale w) (J z))
    (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
      acrossImage r hn J hroom hcut hmiss w z ∈ Z.obj L)
    (hform : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
      HasBirthForm p Q (simplexMembers (r.app L z : LabelledSimplex (r := 0)
        (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len) s))
    {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)
    (s : ExtSimplex L.unop.len) :
    HasBirthForm p Q (simplexMembers
      ((S.toSimplex ((acrossStage S r hn J hJ hroom hcut hmiss hmem).deform w D)).1 :
        LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len)
          L.unop.len) s) := by
  rw [toSimplex_acrossStage]
  exact hasBirthForm_acrossFamily hn _ _ _ _ _ hπ
    (exists_memberChart_of_hasBirthForm _ (hform _ s))

end TangleGeneral.Higher
