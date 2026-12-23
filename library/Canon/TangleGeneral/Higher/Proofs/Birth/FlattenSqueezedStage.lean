import Canon.TangleGeneral.Generation.Proofs.Pair.DataDeform
import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenSqueezed
import Canon.TangleGeneral.Higher.Proofs.Birth.InnerSqueeze

/-!
# The flattening after the squeeze

When a first map of a part of the marked tangles reaches families about star folds with charts of
their members and room for natural shifts, flattening these onto their squeezed boxes by natural
magnifications about the profiles less the shifts, used more and more, deforms any data of the part
from the end of the squeeze after that map and moves the profiles straight.

## Main definitions

* `TangleGeneral.Higher.flattenSqueezedStage`: the deformation.

## Main results

* `TangleGeneral.Higher.toSimplex_flattenSqueezedStage`: its values are the flattened families.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open TangleGeneral.Generation (vertexRamp)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous (Plane markProj)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 1)} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}
  (S : SimplexData (Z : SSet))
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d)
  (hfold : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))))
  (hn : 0 < n)
  (hcharts : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    HasMemberCharts (LabelledSimplex.toPBordSimplex (r.app L z)) p)
  (Λ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ)
  (hΛ : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L), ContDiff ℝ ∞ (Λ z))
  (h0 : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) y, 0 ≤ Λ z y)
  (e : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ)
  (hR : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L), IsShiftRoom (hfold z).some (e z) (Λ z))
  (α : TwistAction k (n + 1) V)

/-- The image of a family flattened with the times at the vertices. -/
def flattenedImage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (Z : SSet).obj L) :
    LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))
      (fun i ↦ (d.unop i).len) L.unop.len :=
  flattenSqueezed (r.app L z : LabelledSimplex (r := 0) (e := k) (n := n + 1)
      (pathStart (markProj π V)) _ _) (hfold z).some hn (hcharts z)
    (Λ := fun y ↦ vertexRamp w y * Λ z y)
    ((Generation.contDiff_vertexRamp w).mul (hΛ z))
    (fun y ↦ mul_nonneg (Generation.vertexRamp_mem w y).1 (h0 z y))
    ((hR z).mono fun s ↦ mul_le_of_le_one_left (h0 z s.1) (Generation.vertexRamp_mem w s.1).2) α

variable (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    Λ ((Z : SSet).map f z) s.1 = Λ z (ExtSimplex.map f.unop.toOrderHom s).1)
  (hnatE : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len), ∀ X ∈ (hfold ((Z : SSet).map f z)).some.toProfile.foldSet s,
    e ((Z : SSet).map f z) (X, s.1) = e z (X, (ExtSimplex.map f.unop.toOrderHom s).1))

include hnat hnatE in
/-- The flattened images commute with maps of vertices. -/
theorem flattenedImage_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L) :
    flattenedImage r hfold hn hcharts Λ hΛ h0 e hR α (w ∘ f.unop.toOrderHom) ((Z : SSet).map f z) =
      (flattenedImage r hfold hn hcharts Λ hΛ h0 e hR α w z).spatial f.unop.toOrderHom := by
  let σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))
    (fun i ↦ (d.unop i).len) L.unop.len := r.app L z
  let σ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))
    (fun i ↦ (d.unop i).len) L'.unop.len := r.app L' ((Z : SSet).map f z)
  have hσ : σ' = σ.spatial f.unop.toOrderHom := ConcreteCategory.congr_hom (r.naturality f) z
  exact flattenSqueezed_spatial σ (hfold z).some hn (hcharts z)
    ((Generation.contDiff_vertexRamp w).mul (hΛ z))
    (fun y ↦ mul_nonneg (Generation.vertexRamp_mem w y).1 (h0 z y))
    ((hR z).mono fun s ↦ mul_le_of_le_one_left (h0 z s.1) (Generation.vertexRamp_mem w s.1).2) α
    f.unop.toOrderHom hσ
    (hfold ((Z : SSet).map f z)).some (hcharts ((Z : SSet).map f z))
    (Λ' := fun y ↦ vertexRamp (w ∘ f.unop.toOrderHom) y * Λ ((Z : SSet).map f z) y)
    ((Generation.contDiff_vertexRamp _).mul (hΛ _))
    (fun y ↦ mul_nonneg (Generation.vertexRamp_mem _ y).1 (h0 _ y))
    ((hR ((Z : SSet).map f z)).mono fun s ↦ mul_le_of_le_one_left (h0 _ s.1)
      (Generation.vertexRamp_mem _ s.1).2)
    (fun s ↦ by simp only [Generation.vertexRamp_comp, hnat f z s]; rfl) (hnatE f z)

variable (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
  flattenedImage r hfold hn hcharts Λ hΛ h0 e hR α w z ∈ Z.obj L)

include hnat hnatE in
/-- **The flattening of the data** after the first map. -/
def flattenSqueezedStage : S.Stage where
  deform w D := S.choose (⟨_, hmem w (S.toSimplex D)⟩ : (Z : SSet).obj _)
  congr := fun w _ _ h ↦ (S.toSimplex_choose _).trans
    ((Subtype.ext (congrArg (flattenedImage r hfold hn hcharts Λ hΛ h0 e hR α w) h)).trans
      (S.toSimplex_choose _).symm)
  natural := fun f w D ↦ (S.toSimplex_choose _).trans
    ((Subtype.ext ((congrArg (flattenedImage r hfold hn hcharts Λ hΛ h0 e hR α _)
      (S.toSimplex_comap f D)).trans
        (flattenedImage_map r hfold hn hcharts Λ hΛ h0 e hR α hnat hnatE f w (S.toSimplex D)))).trans
      (congrArg ((Z : SSet).map f) (S.toSimplex_choose _)).symm)

/-- **Its values are the flattened images.** -/
theorem toSimplex_flattenSqueezedStage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (D : S.Data L) :
    (S.toSimplex ((flattenSqueezedStage S r hfold hn hcharts Λ hΛ h0 e hR α hnat hnatE hmem).deform w D)).1 =
      flattenedImage r hfold hn hcharts Λ hΛ h0 e hR α w (S.toSimplex D) :=
  congrArg Subtype.val (S.toSimplex_choose _)

end TangleGeneral.Higher
