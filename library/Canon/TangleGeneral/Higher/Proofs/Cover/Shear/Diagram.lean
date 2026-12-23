import Canon.TangleGeneral.Higher.Proofs.Cover.Shear.AllowedInstance
import Canon.TangleGeneral.Higher.Proofs.Cover.Shear.MovedClasses
import Canon.TangleGeneral.Higher.Proofs.Cover.Shear.TwistBinding
import Canon.TangleGeneral.Higher.Proofs.Classes.FrameGenerators
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Meets of slope classes twisted onto sheared ones

Let the matrices of two meets of slope classes differ by one transvection.  The simplices of the
first with an allowed shift are pushed by it to those of the second, with the inverse shift, and
this is a bijection natural in simplices and selections of intervals.  Forgetting the shifts is
local, and on the step before no shift is needed.  So the first meet is twisted onto the second
under the step.

## Main definitions

* `TangleGeneral.Higher.shearPush`: the pushed pairs.

## Main results

* `TangleGeneral.Higher.nonempty_twistOver_shear`: **meets twisted by shears.**
* `TangleGeneral.Higher.nonempty_twistOver_transvection`: by each transvection.
-/

open CategoryTheory Simplicial Opposite HigherBord
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart baseMap)
open TangleGeneral.Local (Sub)
open Matrix (TransvectionStruct)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ} {g g' : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {v : Finset ℕ}
  {c b : Fin (k + n)} {r r' : ℝ}

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  (hg : ∀ i, g i = g' i * (1 + Matrix.single c b r))
  (hg' : ∀ i, g' i = g i * (1 + Matrix.single c b r')) (hcb : c ≠ b)

include hg' in
/-- **A simplex with an allowed shift, pushed**: the pushed simplex with the inverse shift. -/
def shearPush ⦃K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ⦄ ⦃L : SimplexCategoryᵒᵖ⦄
    (z : ((shearShiftsDiagram (j := j) (v := v) π hg hcb).allowed K).decorated.obj L) :
    ((shearShiftsDiagram (j := j) (v := v) π hg' hcb).allowed K).decorated.obj L :=
  let σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
    (fun i ↦ (K.unop i).len) L.unop.len := z.1.1.1
  have h : IsShift σ.I c.castSucc z.1.2 ∧ _ :=
    (isShift_iff_isShearAllowed (g := g') (j := j) (v := v)).1 z.2
  ⟨(⟨h.1.shiftLabelled (markTwistAction k n), h.1.mem_slopeMeet_shiftLabelled_iff.2 h.2⟩,
      shiftBack c.castSucc z.1.2),
    (isShift_iff_isShearAllowed (σ := h.1.shiftLabelled (markTwistAction k n))).2
      ⟨h.1.isShift_shiftBack, fun s ↦ (h.1.forall_isShearAllowed_shiftBack_iff.2 z.1.1.2 s).good⟩⟩

/-- Pushing back undoes pushing. -/
theorem shearPush_shearPush ⦃K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ⦄ ⦃L : SimplexCategoryᵒᵖ⦄
    (z : ((shearShiftsDiagram (j := j) (v := v) π hg hcb).allowed K).decorated.obj L) :
    shearPush hg' hg hcb (shearPush hg hg' hcb z) = z := by
  have h := (isShift_iff_isShearAllowed (g := g') (j := j) (v := v)).1 z.2
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) h.1.shiftBack_shiftBack)
  exact h.1.shiftLabelled_shiftBack (markTwistAction k n) _ rfl

/-- Pushing is bijective. -/
theorem bijective_shearPush ⦃K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ⦄
    ⦃L : SimplexCategoryᵒᵖ⦄ :
    Function.Bijective (shearPush (j := j) (v := v) (π := π) hg hg' hcb (K := K) (L := L)) :=
  Function.bijective_iff_has_inverse.2 ⟨fun z ↦ shearPush hg' hg hcb z,
    fun z ↦ shearPush_shearPush hg hg' hcb z, fun z ↦ shearPush_shearPush hg' hg hcb z⟩

/-- Pushing commutes with the simplicial operators. -/
theorem shearPush_map ⦃K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ⦄ ⦃L L' : SimplexCategoryᵒᵖ⦄
    (φ : L ⟶ L') (z : ((shearShiftsDiagram (j := j) (v := v) π hg hcb).allowed K).decorated.obj L) :
    shearPush hg hg' hcb
        (((shearShiftsDiagram (j := j) (v := v) π hg hcb).allowed K).decorated.map φ z) =
      ((shearShiftsDiagram (j := j) (v := v) π hg' hcb).allowed K).decorated.map φ
        (shearPush hg hg' hcb z) := by
  have h := (isShift_iff_isShearAllowed (g := g') (j := j) (v := v)).1 z.2
  exact Subtype.ext (Prod.ext
    (Subtype.ext (h.1.shiftLabelled_spatial (markTwistAction k n) φ.unop.toOrderHom _).symm) rfl)

/-- Pushing commutes with selections of intervals. -/
theorem shearPush_select ⦃K K' : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ⦄ (a : K ⟶ K')
    ⦃L : SimplexCategoryᵒᵖ⦄
    (z : ((shearShiftsDiagram (j := j) (v := v) π hg hcb).decorated.obj K).obj L) :
    shearPush hg hg' hcb
        (((shearShiftsDiagram (j := j) (v := v) π hg hcb).decorated.map a).app L z) =
      ((shearShiftsDiagram (j := j) (v := v) π hg' hcb).decorated.map a).app L
        (shearPush hg hg' hcb z) := by
  have h := (isShift_iff_isShearAllowed (g := g') (j := j) (v := v)).1 z.2
  exact Subtype.ext (Prod.ext (Subtype.ext
    (h.1.shiftLabelled_reindex (markTwistAction k n) (fun i ↦ (a.unop i).toOrderHom) _).symm) rfl)

/-- A simplex of the step before is pushed to itself. -/
theorem shearPush_zero ⦃K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ⦄ ⦃L : SimplexCategoryᵒᵖ⦄
    (z : ((shearShiftsDiagram (j := j) (v := v) π hg hcb).allowed K).decorated.obj L)
    (hz : z.1.2 = 0) : (shearPush hg hg' hcb z).1.1.1 = z.1.1.1 :=
  ((isShift_iff_isShearAllowed (g := g') (j := j) (v := v)).1 z.2).1.shiftLabelled_eq_self
    (markTwistAction k n) hz

include hg hg' hcb in
/-- **A meet of slope classes twisted onto the sheared one**, under the step before. -/
theorem nonempty_twistOver_shear :
    Nonempty (TwistOver (markedSub (slopeMeet k n g j v) π)
      (markedSub_le_joinMeet (G₀ := filtrationCondition k n j)
        (Gs := fun i ↦ slopeCondition k n (g' i) j) π (fun _ ↦ rfl) {v})) :=
  ⟨(shearShiftsDiagram π hg hcb).twistOver (shearShiftsDiagram π hg' hcb)
    (markedSub_mono slopeMeet_of_filtrationCondition) _
    (fun _ _ x s ↦ isShearAllowed_zero x.2 s) (shearPush hg hg' hcb) (shearPush_map hg hg' hcb)
    (shearPush_select hg hg' hcb) (bijective_shearPush hg hg' hcb)
    fun _ _ _ ↦ shearPush_zero hg hg' hcb _ rfl⟩

/-- **A meet of slope classes is twisted onto that of its matrices times a transvection**, under
the step before. -/
theorem nonempty_twistOver_transvection (g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (v : Finset ℕ) (t : TransvectionStruct (Fin (k + n)) ℝ) :
    Nonempty (TwistOver (markedSub (slopeMeet k n g j v) (baseMap 0 k (n + 1)))
      (markedSub_le_joinMeet (G₀ := filtrationCondition k n j)
        (Gs := fun i ↦ slopeCondition k n (g i * t.toMatrix) j) (baseMap 0 k (n + 1))
        (fun _ ↦ rfl) {v})) :=
  nonempty_twistOver_shear (g' := fun i ↦ g i * t.toMatrix) (c := t.i) (b := t.j) (r := -t.c)
    (r' := t.c) (fun i ↦ by
      show g i = g i * Matrix.transvection t.i t.j t.c * Matrix.transvection t.i t.j (-t.c)
      rw [Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ t.hij, add_neg_cancel,
        Matrix.transvection_zero, Matrix.mul_one])
    (fun _ ↦ rfl) t.hij

end TangleGeneral.Higher
