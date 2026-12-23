import Canon.TangleGeneral.Higher.Proofs.Cover.Shear.Decorated
import Canon.TangleGeneral.Higher.Proofs.Cover.Shear.ShiftConditions
import Canon.TangleGeneral.Higher.Proofs.Meets.Local

/-!
# The allowed shifts of the simplices of a meet

Let the matrices of a meet of slope classes be those of a second family times one transvection.
On the simplices of tangles in the meet the shifts along the axis of the transvection which bring
the points into the classes of the second family satisfy the hypotheses of the extension theorem,
so choosing such shifts is a weak equivalence in each degree.  Selections of intervals keep
what is allowed, so the chosen shifts form a diagram over the meet.

## Main definitions

* `TangleGeneral.Higher.shearShifts`: the allowed shifts of the simplices of a meet.
* `TangleGeneral.Higher.shearShiftsDiagram`: the allowed shifts over the diagram of the meet.
-/

open CategoryTheory Simplicial Opposite HigherBord
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ} {X : Type} [TopologicalSpace X]
  {g g' : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {v : Finset ℕ} {c b : Fin (k + n)} {r : ℝ}

/-- **The allowed shifts** of the simplices of a meet, along the axis of the transvection. -/
def shearShifts (π : C(X, Plane k (n + 1))) (hg : ∀ i, g i = g' i * (1 + Matrix.single c b r))
    (hcb : c ≠ b) (d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ) :
    AllowedFunctions ((markedSub (slopeMeet k n g j v) π).toDiagram.obj d)
      (Fin (k + (n + 1)) → ℝ) ℝ where
  Allows L x s u := IsShearAllowed g' j v c (x.1 : LabelledSimplex (r := 0)
    (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len) s u
  map_allows _ _ f _ _ _ _ h := IsShearAllowed.comp_map f.unop.toOrderHom h
  congr _ _ _ _ _ h hu := hu.congr h
  combination _ _ s _ _ _ hu hu' h₀ h₁ h h' :=
    IsShearAllowed.combination (hu s) (hu' s) h₀ h₁ h h'
  eventually _ x _ _ hu h := h.eventually (i₀ := j + 1)
    (fun hv _ _ _ hG ↦ slopeCondition_le_filtrationCondition
      (slopeCondition_of_slopeMeet hG hv.choose_spec))
    (isMarkedFamily_iff.2 ⟨isTangFamily_simplexMembers _, x.2⟩) hu
  exists_allows _ x s :=
    exists_isShearAllowed (i₀ := j + 1)
      (fun hv _ _ _ hG ↦ slopeCondition_le_filtrationCondition
        (slopeCondition_of_slopeMeet hG hv.choose_spec))
      hcb (γ := fun w ↦ r * Real.exp (w.2.2 b.castSucc / 2) / Real.exp (w.2.2 c.castSucc / 2))
      (fun h i hi ↦ isShearGood_of_mul r (hg i ▸ slopeCondition_of_slopeMeet h hi))
      (isMarkedFamily_iff.2 ⟨isTangFamily_simplexMembers _, x.2⟩) s
  allows_extension _ _ _ _ _ _ _ hu hs hb :=
    IsShearAllowed.of_isFaceExtension hu hs fun i hi ↦ hb i hi

/-- **The allowed shifts over the diagram of the meet**: selections of intervals keep them. -/
def shearShiftsDiagram (π : C(X, Plane k (n + 1)))
    (hg : ∀ i, g i = g' i * (1 + Matrix.single c b r)) (hcb : c ≠ b) :
    AllowedDiagram (markedSub (slopeMeet k n g j v) π).toDiagram (Fin (k + (n + 1)) → ℝ) ℝ where
  allowed := shearShifts π hg hcb
  keep _ _ a _ _ _ _ h := IsShearAllowed.reindex (fun i ↦ (a.unop i).toOrderHom) h

end TangleGeneral.Higher
