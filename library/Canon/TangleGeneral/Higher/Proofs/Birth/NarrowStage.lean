import Canon.TangleGeneral.Generation.Proofs.Pair.DataDeform
import Canon.TangleGeneral.Higher.Proofs.Birth.LegSetting
import Canon.TangleGeneral.Higher.Proofs.Birth.NarrowKeep

/-!
# Narrowing the rows as a deformation

When centres, gaps and rates allow narrowing the rows of the families to which a first map takes
the simplices of a part, and centres and rates are natural, narrowing with the times at the
vertices deforms any data of the part from the first map.  It keeps the new points, as it
keeps the fold.

## Main definitions

* `TangleGeneral.Higher.NarrowChoice r p`: natural centres and rates with gaps which allow it.
* `TangleGeneral.Higher.NarrowChoice.stage`: the deformation.

## Main results

* `TangleGeneral.Higher.NarrowChoice.toSimplex_stage_zero`: it starts at the first map.
* `TangleGeneral.Higher.NarrowChoice.isPoint_image_iff`, `unmarked_image_iff`: the new points.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Generation (vertexRamp)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d).Subcomplex}

/-- **Natural centres and rates, with gaps, which allow narrowing** the rows of the families to
which a map takes the simplices of a part. -/
structure NarrowChoice
    (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d)
    (p : Fin (n + 1)) where
  /-- The centres. -/
  centre : ∀ {L}, (Z : SSet).obj L → ExtSimplex L.unop.len → Fin (k + (n + 1)) → ℝ
  /-- The rate at the end. -/
  rate : ∀ {L}, (Z : SSet).obj L → ExtSimplex L.unop.len → ℝ
  /-- The gap. -/
  gap : ∀ {L}, (Z : SSet).obj L → ExtSimplex L.unop.len → ℝ
  isSmooth_centre : ∀ {L} (z : (Z : SSet).obj L) i, ExtSimplex.IsSmooth fun s ↦ centre z s i
  isSmooth_rate : ∀ {L} (z : (Z : SSet).obj L), ExtSimplex.IsSmooth (rate z)
  isNarrowing : ∀ {L} (z : (Z : SSet).obj L),
    IsNarrowing p (reachedFamily r z).toPBordSimplex (centre z) (gap z) (rate z)
  natural : ∀ {L L'} (f : L ⟶ L') (z : (Z : SSet).obj L) (s : ExtSimplex L'.unop.len),
    centre ((Z : SSet).map f z) s = centre z (ExtSimplex.map f.unop.toOrderHom s) ∧
      rate ((Z : SSet).map f z) s = rate z (ExtSimplex.map f.unop.toOrderHom s)

namespace NarrowChoice

variable {r : (Z : SSet) ⟶
    (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))).obj d}
  {p : Fin (n + 1)} (C : NarrowChoice r p)

/-- The rate at times at the vertices. -/
def rateAt {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L)
    (s : ExtSimplex L.unop.len) : ℝ :=
  1 - vertexRamp w s.1 * (1 - C.rate z s)

/-- It is smooth. -/
theorem isSmooth_rateAt {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (Z : SSet).obj L) : ExtSimplex.IsSmooth (C.rateAt w z) := by
  obtain ⟨G, hG, he⟩ := C.isSmooth_rate z
  exact ⟨fun y ↦ 1 - vertexRamp w y * (1 - G y),
    contDiff_const.sub ((Generation.contDiff_vertexRamp w).mul (contDiff_const.sub hG)),
    fun s ↦ by simp [rateAt, he]⟩

/-- It allows narrowing. -/
theorem isNarrowing_rateAt {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ)
    (z : (Z : SSet).obj L) :
    IsNarrowing p (reachedFamily r z).toPBordSimplex (C.centre z) (C.gap z) (C.rateAt w z) :=
  have hle : ∀ s, C.rate z s ≤ C.rateAt w z s ∧ C.rateAt w z s ≤ 1 := fun s ↦ by
    obtain ⟨h₀, h₁⟩ := Generation.vertexRamp_mem w s.1
    have := ((C.isNarrowing z).rate_mem s).2
    simp only [rateAt]
    constructor <;> nlinarith
  (C.isNarrowing z).mono (fun s ↦ (hle s).1) fun s ↦ (hle s).2

/-- **The narrowed image** at times at the vertices. -/
def image {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L) :
    LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V))
      (fun i ↦ (d.unop i).len) L.unop.len :=
  (C.isNarrowing_rateAt w z).narrowed (C.isSmooth_centre z) (C.isSmooth_rateAt w z)

/-- At the times zero it is the image. -/
theorem image_zero {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L) :
    C.image (fun _ ↦ 0) z = reachedFamily r z :=
  IsNarrowing.narrowed_of_forall_eq_one _ _ _ fun s ↦ by simp [rateAt]

/-- **Narrowed images commute with maps of vertices.** -/
theorem image_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (w : Fin (L.unop.len + 1) → ℝ)
    (z : (Z : SSet).obj L) :
    C.image (w ∘ f.unop.toOrderHom) ((Z : SSet).map f z) =
      (C.image w z).spatial f.unop.toOrderHom := by
  have hσ : reachedFamily r ((Z : SSet).map f z) =
      (reachedFamily r z).spatial f.unop.toOrderHom :=
    ConcreteCategory.congr_hom (r.naturality f) z
  have hc : C.centre ((Z : SSet).map f z) = C.centre z ∘ ExtSimplex.map f.unop.toOrderHom :=
    funext fun s ↦ (C.natural f z s).1
  have hR : C.rateAt (w ∘ f.unop.toOrderHom) ((Z : SSet).map f z) =
      C.rateAt w z ∘ ExtSimplex.map f.unop.toOrderHom := funext fun s ↦ by
    simp only [rateAt, Function.comp_apply, (C.natural f z s).2, Generation.vertexRamp_comp]
    rfl
  have h' : IsNarrowing p ((reachedFamily r z).spatial f.unop.toOrderHom).toPBordSimplex
      (C.centre z ∘ ExtSimplex.map f.unop.toOrderHom) (C.gap ((Z : SSet).map f z))
      (C.rateAt w z ∘ ExtSimplex.map f.unop.toOrderHom) := by
    rw [← hσ, ← hc, ← hR]
    exact C.isNarrowing_rateAt _ _
  exact (IsNarrowing.narrowed_congr (σ := (reachedFamily r z).spatial f.unop.toOrderHom) h'
    (fun i ↦ (C.isSmooth_centre z i).comp_map f.unop.toOrderHom)
    ((C.isSmooth_rateAt w z).comp_map f.unop.toOrderHom) hσ (C.isNarrowing_rateAt _ _)
    (C.isSmooth_centre _) (C.isSmooth_rateAt _ _) hc hR).trans
    ((C.isNarrowing_rateAt w z).narrowed_spatial (C.isSmooth_centre z) (C.isSmooth_rateAt w z)
      f.unop.toOrderHom h').symm

variable (S : SimplexData (Z : SSet))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    C.image w z ∈ Z.obj L)

/-- **The deformation** from the first map narrowing the rows with the times. -/
def stage : S.Stage where
  deform w D := S.choose (⟨_, hmem w (S.toSimplex D)⟩ : (Z : SSet).obj _)
  congr := fun w _ _ h ↦ (S.toSimplex_choose _).trans
    ((Subtype.ext (congrArg (C.image w) h)).trans (S.toSimplex_choose _).symm)
  natural := fun f w D ↦ (S.toSimplex_choose _).trans
    ((Subtype.ext ((congrArg (C.image _) (S.toSimplex_comap f D)).trans
      (C.image_map f w (S.toSimplex D)))).trans
      (congrArg ((Z : SSet).map f) (S.toSimplex_choose _)).symm)

/-- **Its values are the narrowed images.** -/
theorem toSimplex_stage {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) :
    (S.toSimplex ((C.stage S hmem).deform w D)).1 = C.image w (S.toSimplex D) :=
  congrArg Subtype.val (S.toSimplex_choose _)

/-- **It starts at the first map.** -/
theorem toSimplex_stage_zero {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    (S.toSimplex ((C.stage S hmem).deform (fun _ ↦ 0) D)).1 =
      reachedFamily r (S.toSimplex D) :=
  (C.toSimplex_stage S hmem _ D).trans (C.image_zero _)

variable {G₀ : MarkCondition k (n + 1) V} {L : SimplexCategoryᵒᵖ}
  (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L) (hn : 0 < n)

include hn in
/-- The narrowed boxes hold the horizontal points. -/
theorem mem_boxFamily_of_isPoint {y : Fin (k + (n + 1)) → ℝ} {s : ExtSimplex L.unop.len}
    (hp : (horizontalMarking (pathStart (markProj π V))).IsPoint (r.app L z) y s) :
    (y, s) ∈ boxFamily ((C.isNarrowing_rateAt w z).intervals (C.isSmooth_centre z)
      (C.isSmooth_rateAt w z)) :=
  (C.isNarrowing_rateAt w z).mem_boxFamily_of_isFoldTangent _ _ hn
    (x := ((0 : Fin 0 → ℝ), y, s)) hp.1 fun v hv u hu ↦ by simp [hp.2 v hv, hp.2 u hu]

include hn in
/-- **It keeps the new points.** -/
theorem isPoint_image_iff (y : Fin (k + (n + 1)) → ℝ) (s : ExtSimplex L.unop.len) :
    (newMarking π G₀).IsPoint (K := d) (L := L) (C.image w z) y s ↔
      (newMarking π G₀).IsPoint (K := d) (L := L) (r.app L z) y s :=
  isPoint_cutDown_iff (r.app L z) _
    ((C.isNarrowing_rateAt w z).boxFamily_subset (C.isSmooth_centre z) (C.isSmooth_rateAt w z))
    ((C.isNarrowing_rateAt w z).cut_submersive (C.isSmooth_centre z) (C.isSmooth_rateAt w z))
    (fun _ _ hp ↦ C.mem_boxFamily_of_isPoint w z hn hp) y s

include hn in
/-- **It keeps the tangles without new points** and makes no others so. -/
theorem unmarked_image_iff :
    (newMarking π G₀).unmarked.Mem (K := d) (l := L) (C.image w z) ↔
      (newMarking π G₀).unmarked.Mem (K := d) (l := L) (r.app L z) :=
  forall₂_congr fun y s ↦ not_congr (C.isPoint_image_iff w z hn y s)

end NarrowChoice

end TangleGeneral.Higher
