import Canon.TangleGeneral.Higher.Proofs.Birth.LegDualStart
import Canon.TangleGeneral.Higher.Proofs.Meets.DualTailIn

/-!
# The targets of walls in after the zoom of a leg at a meet

The shift and the sizes of the normalising zoom with the weights of data at inflections depend on
the data and the frame at the parameter alone, not on walls.  With the frames of a meet and slots
they are natural zooms with intervals to move in to, over the numbers of which walls are chosen.

## Main definitions

* `TangleGeneral.Higher.legInTargets`: **the targets.**

## Main results

* `TangleGeneral.Higher.IsFrameData.contDiff_legZoom`, `legZoom_map`: the zoom is smooth, natural.
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Zoom

variable {k n i l m : ℕ} {p : Fin (n + 1)} {ι : Type} [Fintype ι] {ax : Fin (k + n)}
  {hi : i + 1 ≤ n}
  {A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {K : Fin (k + (n + 1)) → ℕ}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l}
  {b : C(ExtSimplex l, Mark k n)} {D : ExtSimplex l → BirthPoint k n}
  {g : ℝ × (Fin (l + 1) → ℝ) → ℝ} {μ : ExtSimplex l → ℝ}

/-- The shift and the sizes of the zoom of data are smooth. -/
theorem IsFrameData.contDiff_legZoom (h : IsFrameData ax hi A p σ b D g μ) (hn : 1 ≤ n)
    (hax : (ax : ℕ) + 1 = k + n) {a₀ : ι} (hA : A a₀ = 1) :
    let F := inflectionFrame ax hi A σ.toPBordSimplex D g μ
    ContDiff ℝ ∞ (F.normalisingShift ax) ∧ ContDiff ℝ ∞ (F.weightedNormalSize (dataWeights D)) :=
  (h.isStraightFrame hn).contDiff_normalisingShift_size (h.endAxis_ne_zero hn hax hA)
    (fun u ↦ (h.endNumbers_spec hn u).1) h.contDiff_dataWeights

variable
  {σ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K m}
  {D' : ExtSimplex m → BirthPoint k n} {g' : ℝ × (Fin (m + 1) → ℝ) → ℝ} {μ' : ExtSimplex m → ℝ}
  {f : Fin (m + 1) → Fin (l + 1)}

omit [Fintype ι] in
/-- They commute with maps of vertices where the data do. -/
theorem legZoom_map [Fintype ι] (hσ : σ' = σ.spatial f) {s : ExtSimplex m}
    (hD : D' s = D (ExtSimplex.map f s))
    (hg : ∀ Y, g' (Y, s.1) = g (Y, (ExtSimplex.map f s).1))
    (hμ : μ' s = μ (ExtSimplex.map f s)) :
    let F := inflectionFrame ax hi A σ.toPBordSimplex D g μ
    let F' := inflectionFrame ax hi A σ'.toPBordSimplex D' g' μ'
    F'.normalisingShift ax s.1 = F.normalisingShift ax (ExtSimplex.map f s).1 ∧
      F'.weightedNormalSize (dataWeights D') s.1 =
        F.weightedNormalSize (dataWeights D) (ExtSimplex.map f s).1 := by
  subst hσ
  intro F F'
  have hF : F'.fixed s.1 = F.fixed (ExtSimplex.map f s).1 :=
    inflectionFrame_fixed_map ax hi A rfl (fun _ ↦ rfl) hD hg hμ
  have ht : dataWeights D' s.1 = dataWeights D (ExtSimplex.map f s).1 := by
    simp only [dataWeights, TangleGeneral.Generation.OpenCurve.simplexPoint_val, hD]
  refine ⟨?_, ?_⟩
  · show (F'.fixed s.1).normalisingShift ax 0 =
      (F.fixed (ExtSimplex.map f s).1).normalisingShift ax 0
    rw [hF]
  · show (F'.fixed s.1).weightedNormalSize (fun _ ↦ dataWeights D' s.1) 0 =
      (F.fixed (ExtSimplex.map f s).1).weightedNormalSize
        (fun _ ↦ dataWeights D (ExtSimplex.map f s).1) 0
    rw [hF, ht]

end Zoom

variable {k m i : ℕ} {p : Fin (m + 1 + 1)} {ι : Type} [Fintype ι]
  {g₀ : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} (hone : ∃ a, g₀ a = 1)
  {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (m + 1 + 1))}
  {Z : ((Labelled (r := 0) (e := k) (n := m + 1 + 1)
    (pathStart (markProj π (Mark k (m + 1))))).obj d).Subcomplex}
  (S : SimplexData (Z : SSet))
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := m + 1 + 1)
    (pathStart (markProj π (Mark k (m + 1))))).obj d)
  {ax : Fin (k + (m + 1))} {hi : i + 1 ≤ m + 1}
  {A : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {q : Fin (m + 1 + 1)}
  {b : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → C(ExtSimplex L.unop.len, Mark k (m + 1))}
  {D : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L →
    ExtSimplex L.unop.len → BirthPoint k (m + 1)}
  {g : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {μ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ExtSimplex L.unop.len → ℝ}
  (h : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    IsFrameData ax hi A q (r.app L z) (b z) (D z) (g z) (μ z))
  (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    D ((Z : SSet).map f z) s = D z (ExtSimplex.map f.unop.toOrderHom s) ∧
      (∀ Y, g ((Z : SSet).map f z) (Y, s.1) =
        g z (Y, (ExtSimplex.map f.unop.toOrderHom s).1)) ∧
      μ ((Z : SSet).map f z) s = μ z (ExtSimplex.map f.unop.toOrderHom s))
  (hax : (ax : ℕ) + 1 = k + (m + 1)) {a₀ : ι} (hA : A a₀ = 1)
  (u : ∀ {L}, S.Data L → (meetFrameSet p g₀ : SSet.{0}).obj L)
  (hu : ∀ {L} {E E' : S.Data L}, S.toSimplex E = S.toSimplex E' → u E = u E')
  (hun : ∀ {L L'} (f : L ⟶ L') (E : S.Data L),
    u (S.comap f E) = (meetFrameSet p g₀ : SSet.{0}).map f (u E))
  (slot : ∀ {L}, S.Data L → (d.unop ⟶ HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))))
  (hslot : ∀ {L} {E E' : S.Data L}, S.toSimplex E = S.toSimplex E' → slot E = slot E')
  (hslot' : ∀ {L L'} (f : L ⟶ L') (E : S.Data L), slot (S.comap f E) = slot E)

omit [Fintype ι] in
include hnat in
/-- The zoom of the data is natural in the simplices. -/
theorem legZoom_natural [Fintype ι] {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') {z : (Z : SSet).obj L}
    {z' : (Z : SSet).obj L'} (e : z' = (Z : SSet).map f z) (s : ExtSimplex L'.unop.len) :
    let F := inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)
    let F' := inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app L' z')) (D z') (g z')
      (μ z')
    F'.normalisingShift ax s.1 =
        F.normalisingShift ax (ExtSimplex.map f.unop.toOrderHom s).1 ∧
      F'.weightedNormalSize (dataWeights (D z')) s.1 =
        F.weightedNormalSize (dataWeights (D z)) (ExtSimplex.map f.unop.toOrderHom s).1 := by
  subst e
  have hσ : r.app L' ((Z : SSet).map f z) =
      (r.app L z : LabelledSimplex _ _ _).spatial f.unop.toOrderHom :=
    ConcreteCategory.congr_hom (r.naturality f) z
  exact legZoom_map hσ (hnat f z s).1 (hnat f z s).2.1 (hnat f z s).2.2

omit [Fintype ι] in
include hnat in
/-- So are the weights of the frames. -/
theorem legFrameWeight_natural [Fintype ι] {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    {z : (Z : SSet).obj L} {z' : (Z : SSet).obj L'} (e : z' = (Z : SSet).map f z)
    (s : ExtSimplex L'.unop.len) :
    (inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app L' z')) (D z') (g z')
        (μ z')).weight s.1 =
      (inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z)
        (μ z)).weight (ExtSimplex.map f.unop.toOrderHom s).1 := by
  subst e
  have hσ : r.app L' ((Z : SSet).map f z) =
      (r.app L z : LabelledSimplex _ _ _).spatial f.unop.toOrderHom :=
    ConcreteCategory.congr_hom (r.naturality f) z
  exact congrArg (fun F ↦ F.weight 0) (inflectionFrame_fixed_map ax hi A
    (σ' := LabelledSimplex.toPBordSimplex (r.app L' ((Z : SSet).map f z)))
    (σ := LabelledSimplex.toPBordSimplex (r.app L z)) (by rw [hσ]; rfl) (fun t ↦ by rw [hσ]; rfl)
    (hnat f z s).1 (hnat f z s).2.1 (hnat f z s).2.2)

/-- **The targets of walls in after the zoom of the leg**: its shift and sizes with the intervals of
the starts of the slots at the frames of the meet. -/
def legInTargets : InTargets (n := m + 1) S d :=
  meetInTargets hone u hu hun slot hslot hslot'
    (fun {L} E ↦ (inflectionFrame ax hi A
      (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E))) (D (S.toSimplex E))
      (g (S.toSimplex E)) (μ (S.toSimplex E))).normalisingShift ax)
    (fun {L} E ↦ (inflectionFrame ax hi A
      (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E))) (D (S.toSimplex E))
      (g (S.toSimplex E)) (μ (S.toSimplex E))).weightedNormalSize (dataWeights (D (S.toSimplex E))))
    (fun E ↦ ((h (S.toSimplex E)).contDiff_legZoom (Nat.le_add_left 1 m) hax hA).1)
    (fun E ↦ ((h (S.toSimplex E)).contDiff_legZoom (Nat.le_add_left 1 m) hax hA).2)
    (fun E w a ↦ (h (S.toSimplex E)).legSize_pos (Nat.le_add_left 1 m) w a)
    (fun {L} _ _ e s ↦
      ⟨congrArg (fun z : (Z : SSet).obj L ↦ (inflectionFrame ax hi A
          (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)).normalisingShift ax
            s.1) e,
        congrArg (fun z : (Z : SSet).obj L ↦ (inflectionFrame ax hi A
          (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)).weightedNormalSize
            (dataWeights (D z)) s.1) e⟩)
    fun f E s ↦ legZoom_natural r hnat f (S.toSimplex_comap f E) s

end TangleGeneral.Higher
