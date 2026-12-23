import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.FrameWalls
import Canon.TangleGeneral.Higher.Proofs.Birth.TopFrameProducer

/-!
# Walls out of straight starts at the top axis

Natural data at the inflections which restrict to top births, over natural intervals about the
inflections, give natural straight starts as below the top, with the slope without time of the
first row.  So the intervals on the way to their walls are natural, the straight move over the
walls is placed, and walls out are a move of the intervals of the frames at the top.

## Main definitions

* `TangleGeneral.Higher.StraightStarts.ofTopFrameData`: the starts of data at the top.

## Main results

* `TangleGeneral.Higher.IsTopFrameData.isStraightStart`: such data give straight starts.
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open CobordismLow.Sites (IsStraightFold)
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k j : ℕ} {Y : Type} [TopologicalSpace Y] {π : C(Y, Plane k (j + 1 + 1))}
  {p : Fin (j + 1 + 1)} {ι : Type} [Fintype ι] {ax : Fin (k + (j + 1))}
  {A : ι → Matrix (Fin (k + (j + 1))) (Fin (k + (j + 1))) ℝ}

/-- **Data at the inflections at the top give straight starts**, where the profiles are the values
along the fold over the span. -/
theorem IsTopFrameData.isStraightStart {l : ℕ} {K K' : Fin (k + (j + 1 + 1)) → ℕ}
    {σ : LabelledSimplex (r := 0) (e := k) (n := j + 1 + 1)
      (pathStart (markProj π (Mark k (j + 1)))) K l}
    {b : ExtSimplex l → Mark k (j + 1)} {D : ExtSimplex l → BirthPoint k (j + 1)}
    {g : ℝ × (Fin (l + 1) → ℝ) → ℝ} {μ : ExtSimplex l → ℝ}
    (h : IsTopFrameData ax A p σ b D g μ) (hax : (ax : ℕ) + 1 = k + (j + 1))
    {J : ∀ a, IntSimplex (K' a) l} {ζ : (Fin (l + 1) → ℝ) → ℝ}
    (hζ : ∀ s : ExtSimplex l, IsFoldInflection σ.toPBordSimplex s (ζ s.1))
    (hprof : ∀ s : ExtSimplex l,
      ∀ X ∈ Ioo ((J (axisDir k (j + 1))).a 0 s) ((J (axisDir k (j + 1))).b (Fin.last _) s),
        X ∈ foldSet σ.toPBordSimplex s ∧ g (X, s.1) = foldValue σ.toPBordSimplex (X, s))
    (hc : ∀ s : ExtSimplex l,
      ζ s.1 ∈ Ioo ((J (axisDir k (j + 1))).a 0 s) ((J (axisDir k (j + 1))).b (Fin.last _) s))
    (hm : ∀ s, HasAlongMargins p σ.toPBordSimplex J ζ s)
    (hbox : ChordKeepsBox σ.toPBordSimplex J ζ fun _ ↦ 0)
    (hrows : ∀ (s : ExtSimplex l) a, a < axisDir k (j + 1) →
      (J a).a 0 s ≤ (σ.toPBordSimplex.I a).a 0 s ∧
        (σ.toPBordSimplex.I a).b (Fin.last _) s ≤ (J a).b (Fin.last _) s)
    (hfold : ∃ t₁ t₂, IsStraightFold (lastTwoIntervals J) (fun z ↦ g (z.1, z.2.1)) t₁ t₂) :
    IsStraightStart p ax σ.toPBordSimplex J ζ
      (topInflectionFrame ax A σ.toPBordSimplex D g μ) where
  alongEnd := h.isAlongEnd hax hζ hprof
  centre_mem := hc
  margins := hm
  inflection := hζ
  descends s := let ⟨x₀, hx, hd⟩ := h.inflected s.1; ⟨x₀, hx, hd.le⟩
  chord_box := hbox
  rows := hrows
  fold := hfold
  model_eq := rfl

variable {d : (Fin (k + (j + 1 + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := j + 1 + 1)
    (pathStart (markProj π (Mark k (j + 1))))).obj d).Subcomplex}
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := j + 1 + 1)
    (pathStart (markProj π (Mark k (j + 1))))).obj d)
  {b : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → C(ExtSimplex L.unop.len, Mark k (j + 1))}
  {D : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ExtSimplex L.unop.len → BirthPoint k (j + 1)}
  {g : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {μ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ExtSimplex L.unop.len → ℝ}
  (h : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    IsTopFrameData ax A p (r.app L z) (b z) (D z) (g z) (μ z))
  (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    D ((Z : SSet).map f z) s = D z (ExtSimplex.map f.unop.toOrderHom s) ∧
      (∀ X, g ((Z : SSet).map f z) (X, s.1) =
        g z (X, (ExtSimplex.map f.unop.toOrderHom s).1)) ∧
      μ ((Z : SSet).map f z) s = μ z (ExtSimplex.map f.unop.toOrderHom s))
  (J : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ∀ a, IntSimplex (d.unop a).len L.unop.len)
  (hJ : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L),
    J ((Z : SSet).map f z) = fun a ↦ (J z a).spatial f.unop.toOrderHom)
  {a₀ : ι} (hA : A a₀ = 1)

include h hnat hJ hA in
/-- **The starts of natural data at the top** over natural intervals. -/
def StraightStarts.ofTopFrameData :
    StraightStarts (SimplexData.self (Z : SSet)) d a₀ fun z ↦ topBirthSlopeAt ax (D z) A where
  frame z := topInflectionFrame ax A (LabelledSimplex.toPBordSimplex (r.app _ z)) (D z) (g z) (μ z)
  intervals z := J z
  isStraightFrame z := (h z).isStraightFrame
  reads z t a c ha hc x := (h z).slope_lift hA t a c ha hc x
  continuous z a c :=
    (contDiff_topBirthSlopeAt (h z).isSmoothFamily (h z).restriction a₀ a c).continuous.comp
      continuous_subtype_val
  congr := by
    intro L z z' e
    obtain rfl : z = z' := e
    exact ⟨rfl, fun _ ↦ ⟨rfl, rfl⟩⟩
  natural {L L'} f z := by
    refine ⟨hJ f z, fun s ↦ ⟨?_, ?_⟩⟩
    · have hσ : r.app L' ((Z : SSet).map f z) =
          (r.app L z : LabelledSimplex _ _ _).spatial f.unop.toOrderHom :=
        ConcreteCategory.congr_hom (r.naturality f) _
      exact topInflectionFrame_fixed_map ax A (σ := LabelledSimplex.toPBordSimplex (r.app L z))
        (σ' := LabelledSimplex.toPBordSimplex (r.app L' ((Z : SSet).map f z)))
        (by rw [hσ]; rfl) (fun t ↦ by rw [hσ]; rfl) (hnat f z s).1 (hnat f z s).2.1
        (hnat f z s).2.2
    · rw [topBirthSlopeAt, topBirthSlopeAt, simplexPoint_val, simplexPoint_val]
      exact congrArg (fun P : BirthPoint k (j + 1) ↦ P.topSlopeAt ax A a₀) (hnat f z s).1

end TangleGeneral.Higher

end
