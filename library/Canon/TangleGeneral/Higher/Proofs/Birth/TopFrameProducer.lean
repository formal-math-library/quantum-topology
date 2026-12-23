import Canon.TangleGeneral.Higher.Proofs.Birth.FrameProducer
import Canon.TangleGeneral.Higher.Proofs.Birth.TopFrameData

/-!
# The frames of the straight move at the top axis

Natural data at the inflections of a natural family which restrict to top births allowed by the
slopes give a choice of frames over the points of the fold there, as below the top: it starts at
the end of the contraction along the axis about the inflections.

## Main definitions

* `TangleGeneral.Higher.FrameChoice.ofTopFrameData`: **the choice at the top.**

## Main results

* `TangleGeneral.Higher.FrameChoice.ofTopFrameData_join`: **what joins it to the move of the
  marks.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k j : ℕ} {p : Fin (j + 1 + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (j + 1 + 1))}
  {d : (Fin (k + (j + 1 + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := j + 1 + 1)
    (pathStart (markProj π (Mark k (j + 1))))).obj d).Subcomplex}
  {ι : Type} [Fintype ι] (S : SimplexData (Z : SSet))
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := j + 1 + 1)
    (pathStart (markProj π (Mark k (j + 1))))).obj d)
  (b : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → C(ExtSimplex L.unop.len, Mark k (j + 1)))
  (hb : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    b ((Z : SSet).map f z) s = b z (ExtSimplex.map f.unop.toOrderHom s))
  (I : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ∀ a, IntSimplex (d.unop a).len L.unop.len)
  (hI : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L),
    I ((Z : SSet).map f z) = fun a ↦ (I z a).spatial f.unop.toOrderHom)
  (α : TwistAction k (j + 1 + 1) (Mark k (j + 1)))

variable {ax : Fin (k + (j + 1))} {A : ι → Matrix (Fin (k + (j + 1))) (Fin (k + (j + 1))) ℝ}
  {D : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ExtSimplex L.unop.len → BirthPoint k (j + 1)}
  {g : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {μ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ExtSimplex L.unop.len → ℝ}
  (h : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    IsTopFrameData ax A p (r.app L z) (b z) (D z) (g z) (μ z))
  (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    D ((Z : SSet).map f z) s = D z (ExtSimplex.map f.unop.toOrderHom s) ∧
      (∀ Y, g ((Z : SSet).map f z) (Y, s.1) =
        g z (Y, (ExtSimplex.map f.unop.toOrderHom s).1)) ∧
      μ ((Z : SSet).map f z) s = μ z (ExtSimplex.map f.unop.toOrderHom s))
  (hax : (ax : ℕ) + 1 = k + (j + 1))

variable
  (hplaced : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    let F := topInflectionFrame ax A (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)
    IsPlanePlaced F.centre F.plane (F.timedHeight ax w) (I z))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    frameGraph ((h z).isStraightFrame) (hplaced w z) α (markedFamily r b z)
      (inflectionSource (Nat.le_add_left 1 j) (h z).hasMemberCharts (h z).exists_inflection)
      (inflectionSource_mem (Nat.le_add_left 1 j) (h z).hasMemberCharts (h z).exists_inflection)
      ((h z).isSource hax) ∈ Z.obj L)

include hb hI hnat hmem in
/-- **The choice of the magnified frames of data at the inflections.** -/
def FrameChoice.ofTopFrameData :
    FrameChoice S ax fun E ↦ topBirthSlopeAt ax (D (S.toSimplex E)) A :=
  FrameChoice.ofInflection S r (Nat.le_add_left 1 j) (fun z ↦ (h z).hasMemberCharts)
    (fun z ↦ (h z).exists_inflection) b hb I hI α
    (fun z ↦
      topInflectionFrame ax A (LabelledSimplex.toPBordSimplex (r.app _ z)) (D z) (g z) (μ z))
    (fun z ↦ (h z).isStraightFrame)
    (fun {L L'} f z s ↦ by
      have hσ : r.app L' ((Z : SSet).map f z) =
          (r.app L z : LabelledSimplex _ _ _).spatial f.unop.toOrderHom :=
        ConcreteCategory.congr_hom (r.naturality f) _
      exact topInflectionFrame_fixed_map ax A (by rw [hσ]; rfl) (fun t ↦ by rw [hσ]; rfl)
        (hnat f z s).1 (hnat f z s).2.1 (hnat f z s).2.2)
    (fun z ↦ (h z).isSource hax) hplaced hmem

/-- **What joins it to the move of the marks**: where `ζ` are inflections and the profiles are the
values along the fold over the span, the frames start at the end of the contraction along the axis
about them, with the points of the fold there. -/
theorem FrameChoice.ofTopFrameData_join {L : SimplexCategoryᵒᵖ} (E : S.Data L)
    {J : ∀ a, IntSimplex (d.unop a).len L.unop.len} {ζ : (Fin (L.unop.len + 1) → ℝ) → ℝ}
    (hζ : ∀ s : ExtSimplex L.unop.len,
      IsFoldInflection (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E))) s (ζ s.1))
    (hprof : ∀ s : ExtSimplex L.unop.len,
      ∀ Y ∈ Ioo ((J (axisDir k (j + 1))).a 0 s) ((J (axisDir k (j + 1))).b (Fin.last _) s),
        Y ∈ foldSet (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E))) s ∧
          g (S.toSimplex E) (Y, s.1) =
            foldValue (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E))) (Y, s)) :
    let C := FrameChoice.ofTopFrameData S r b hb I hI α h hnat hax hplaced hmem
    IsAlongEnd p (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E))) ζ (C.frame E).centre
        (C.frame E).plane ((C.frame E).timedHeight ax fun _ ↦ 0) J ∧
      ∀ s : ExtSimplex L.unop.len, C.point E s = euclid 0 _ ((0 : Fin 0 → ℝ),
        foldPoint (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E))) (ζ s.1, s)) :=
  ⟨(h _).isAlongEnd hax hζ hprof,
    fun s ↦ inflectionSource_eq (Nat.le_add_left 1 j) (h _).hasMemberCharts (h _).exists_inflection
      (hζ s)⟩

end TangleGeneral.Higher
