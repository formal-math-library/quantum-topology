import Canon.TangleGeneral.Higher.Proofs.Birth.BirthLegDual
import Canon.TangleGeneral.Higher.Proofs.Birth.LegDualStart

open CategoryTheory Opposite Set Matrix HigherBord HigherTangle
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous
open scoped ContDiff

/-!
# Where the moves of framings at a birth leg begin

Ends of moves of framings at the normalised end of the straight move of data begin where the
normalising zoom of its graphs stops, and the factors of the rows of the weights of data are smooth
and positive, as the move from the straight move to that of framings asks.

## Main results

* `TangleGeneral.Higher.IsFrameData.rowWeightFactor_spec`: the factors are smooth and positive.
* `TangleGeneral.Higher.FrameChoice.legDualEnds_start`: **they begin where the zoom stops.**
-/

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- **The factors of the rows of the weights of data** are smooth and positive. -/
theorem IsFrameData.rowWeightFactor_spec {k n i l : ℕ} {ι : Type} {ax : Fin (k + n)}
    {hi : i + 1 ≤ n} {A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {p : Fin (n + 1)}
    {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))} {K : Fin (k + (n + 1)) → ℕ}
    {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l}
    {b : C(ExtSimplex l, Mark k n)} {D : ExtSimplex l → BirthPoint k n}
    {g : ℝ × (Fin (l + 1) → ℝ) → ℝ} {μ : ExtSimplex l → ℝ}
    (h : IsFrameData ax hi A p σ b D g μ) :
    ContDiff ℝ ∞ (fun u ↦ rowWeightFactor hi (dataWeights D u)) ∧
      ∀ u c, 0 < rowWeightFactor hi (dataWeights D u) c := by
  refine ⟨contDiff_pi.2 fun c ↦ ?_, fun u c ↦ Real.exp_pos _⟩
  exact ((contDiff_pi.1 h.contDiff_dataWeights _).div_const 2).exp

namespace FrameChoice

variable {k n i : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {p : Fin (n + 1)} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  {ι : Type} [Fintype ι] (S : SimplexData (Z : SSet))
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d)
  (hn : 1 ≤ n)
  (b : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → C(ExtSimplex L.unop.len, Mark k n))
  (hb : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    b ((Z : SSet).map f z) s = b z (ExtSimplex.map f.unop.toOrderHom s))
  (I : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ∀ a, IntSimplex (d.unop a).len L.unop.len)
  (hI : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L),
    I ((Z : SSet).map f z) = fun a ↦ (I z a).spatial f.unop.toOrderHom)
  {ax : Fin (k + n)} {hi : i + 1 ≤ n} {A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {D : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ExtSimplex L.unop.len → BirthPoint k n}
  {g : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {μ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ExtSimplex L.unop.len → ℝ}
  (h : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    IsFrameData ax hi A p (r.app L z) (b z) (D z) (g z) (μ z))
  (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    D ((Z : SSet).map f z) s = D z (ExtSimplex.map f.unop.toOrderHom s) ∧
      (∀ Y, g ((Z : SSet).map f z) (Y, s.1) =
        g z (Y, (ExtSimplex.map f.unop.toOrderHom s).1)) ∧
      μ ((Z : SSet).map f z) s = μ z (ExtSimplex.map f.unop.toOrderHom s))
  (hax : (ax : ℕ) + 1 = k + n)
  (hplaced : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    let F := inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)
    IsPlanePlaced F.centre F.plane (F.timedHeight ax w) (I z))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet).obj L),
    frameGraph ((h z).isStraightFrame hn) (hplaced w z) (markTwistAction k n) (markedFamily r b z)
      (inflectionSource hn (h z).hasMemberCharts (h z).exists_inflection)
      (inflectionSource_mem hn (h z).hasMemberCharts (h z).exists_inflection)
      ((h z).isSource hn hax) ∈ Z.obj L)
  {a₀ : ι} (hA : A a₀ = 1)

/-- **The ends of moves at the leg begin where the zoom stops.** -/
theorem legDualEnds_start {L : SimplexCategoryᵒᵖ} (E : S.Data L) (s : ExtSimplex L.unop.len)
    (M : (Fin (L.unop.len + 1) → ℝ) → ℝ) (endProfile : ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ)
    (endFraming : (Fin (L.unop.len + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (i + 1)) ℝ)
    (endProduct : (Fin (L.unop.len + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (endScale endFactor : (Fin (L.unop.len + 1) → ℝ) → ℝ) :
    let F := (FrameChoice.ofFrameData S r hn b hb I hI (markTwistAction k n) h hnat hax hplaced
      hmem).frame E
    let G := FrameChoice.inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA
    let a := G.size (fun _ ↦ 1) E
    let q := G.shift (fun _ ↦ 1) E
    let z := S.toSimplex E
    let B := legDualEnds ax hi A (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z) M
      endProfile endFraming endProduct endScale endFactor
    B.centre s.1 = zoomedCentre q a F.centre s.1 ∧
      B.plane s.1 = zoomedPlane a F.plane s.1 ∧
      B.startRows s.1 = F.startRows a (fun u ↦ rowWeightFactor hi (dataWeights (D z) u)) s.1 ∧
      B.startProduct s.1 = F.startProduct a s.1 ∧
      ∀ Y, B.startProfile (Y, s.1) =
        (F.model (q s.1 ax.castSucc + a s.1 ax.castSucc * Y, s.1) -
          q s.1 (Fin.last (k + n))) / a s.1 (Fin.last (k + n)) := by
  refine normalisedEnds_start hi
    (FrameChoice.ofFrameData S r hn b hb I hI (markTwistAction k n) h hnat hax hplaced hmem)
    (fun E u ↦ (ofFrameData_end S r h hn hax hA E u).1)
    (fun E u ↦ (ofFrameData_end S r h hn hax hA E u).2.1)
    (fun E u ↦ (ofFrameData_end S r h hn hax hA E u).2.2) _
    (fun E ↦ inflectionBase (r.app _ (S.toSimplex E)))
    (fun E ↦ contDiff_inflectionBase hn (h (S.toSimplex E)).hasMemberCharts
      (h (S.toSimplex E)).exists_inflection)
    (fun E x ↦ inflectionSource_eq_euclidVectorL hn (h (S.toSimplex E)).hasMemberCharts
      (h (S.toSimplex E)).exists_inflection x) E
    (dataWeights (D (S.toSimplex E))) s ?_ M endProfile endFraming endProduct endScale endFactor
  change halfWeightFactor (D (S.toSimplex E) (toSimplex s.1)).mark.2.2 = _
  rw [toSimplex_val, dataWeights, simplexPoint_val]

end FrameChoice

end TangleGeneral.Higher

end
