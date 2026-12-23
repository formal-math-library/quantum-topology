import Canon.TangleGeneral.Slices.Proofs.LabelledZero.ToColoured

/-!
# Moving points in one cell as a labelled configuration

Finitely many smoothly moving points which stay apart in the open cube are a configuration in the
cell with one interval in each direction, labelled by colours moving with them.  It commutes with
maps of vertices and with maps of labels.

## Main definitions

* `TangleGeneral.DimensionOne.cellPoints p col`: the configuration.

## Main results

* `TangleGeneral.DimensionOne.mem_cellPoints_M`, `cellPoints_label`: its points and labels.
* `TangleGeneral.DimensionOne.cellPoints_spatial`: naturality in the parameters.
-/

open CategoryTheory Simplicial InfinityCat HigherBord HigherTangle
open TangleGeneral.DimensionZero (ExtCurve ColouredSpread ofColouredSpread curvePoint)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k l m : ℕ} {ι : Type} [Fintype ι] {P : Type} [TopologicalSpace P]

/-- The cell with one interval in each direction. -/
abbrev unitShape (k : ℕ) : Fin (k + 0) → SimplexCategory :=
  fun _ ↦ ⦋1⦌

/-- **Moving points in the open cube which stay apart.** -/
structure CubePoints (k l : ℕ) (ι : Type) where
  /-- The points. -/
  curve : ι → ExtCurve (k + 0) l
  /-- They are in the open cube. -/
  abs_lt : ∀ j s i, |(curve j).toFun s i| < 1
  /-- They stay apart. -/
  injective : ∀ s, Function.Injective fun j ↦ (curve j).toFun s

/-- The points over a map of vertices. -/
def CubePoints.spatial (p : CubePoints k l ι) (f : Fin (m + 1) → Fin (l + 1)) :
    CubePoints k m ι where
  curve j := (p.curve j).spatial f
  abs_lt j _ := p.abs_lt j _
  injective _ := p.injective _

open Classical in
/-- The points with their colours, in the one cell. -/
def cubeColoured (p : CubePoints k l ι) (col : ι → C(ExtSimplex l, P)) :
    ColouredSpread P (unitShape k) l where
  points := Finset.univ.image fun j ↦ (col j, p.curve j, fun _ ↦ ⟨0, Nat.one_pos⟩)
  eq_of_toFun_eq a ha b hb s h := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    rw [p.injective s h]
  lt_of_cell_lt a ha b hb i h s := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
    exact absurd h (lt_irrefl _)

/-- A point with its colour is in the coloured configuration, and there is no other. -/
theorem mem_cubeColoured {p : CubePoints k l ι} {col : ι → C(ExtSimplex l, P)}
    {x : C(ExtSimplex l, P) × (ExtCurve (k + 0) l × DeltaN.Cell (unitShape k))} :
    x ∈ (cubeColoured p col).points ↔ ∃ j, (col j, p.curve j, fun _ ↦ ⟨0, Nat.one_pos⟩) = x := by
  classical
  simp [cubeColoured]

variable {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))))}

/-- The standard intervals fit the points. -/
theorem fits_cubeColoured (p : CubePoints k l ι) (col : ι → C(ExtSimplex l, P)) :
    (cubeColoured p col).uncolour.Fits fun _ ↦ standardIntervals 1 l := by
  intro b hb i s
  obtain ⟨u, hu⟩ := ColouredSpread.mem_uncolour.1 hb
  obtain ⟨j, e⟩ := mem_cubeColoured.1 hu
  obtain ⟨-, rfl⟩ := Prod.ext_iff.1 e
  have := abs_lt.1 (p.abs_lt j s i)
  constructor <;> simp [standardIntervals] <;> linarith

/-- **The configuration of moving points in one cell.** -/
def cellPoints (p : CubePoints k l ι) (col : ι → C(ExtSimplex l, P)) :
    Labels.LabelledSimplex a (fun _ ↦ 1) l :=
  ofColouredSpread a (K := unitShape k) (fun _ ↦ standardIntervals 1 l) (cubeColoured p col)
    (fits_cubeColoured p col)

/-- **Its points are the moving points.** -/
theorem mem_cellPoints_M (p : CubePoints k l ι) (col : ι → C(ExtSimplex l, P))
    (x : Total 0 (k + 0) l) :
    x ∈ (cellPoints (a := a) p col).M ↔ ∃ j, x.2.1 = (p.curve j).toFun x.2.2 := by
  classical
  change (∃ q ∈ ((cubeColoured p col).uncolour.points.image Prod.fst), x.2.1 = q.toFun x.2.2) ↔ _
  simp only [Finset.mem_image, ColouredSpread.mem_uncolour, mem_cubeColoured]
  constructor
  · rintro ⟨_, ⟨b, ⟨u, j, e⟩, rfl⟩, hx⟩
    exact ⟨j, by rw [hx, ← congrArg (fun y ↦ y.2.1) e]⟩
  · rintro ⟨j, hx⟩
    exact ⟨_, ⟨_, ⟨_, j, rfl⟩, rfl⟩, hx⟩

/-- **The label of a point is its colour.** -/
theorem cellPoints_label (p : CubePoints k l ι) (col : ι → C(ExtSimplex l, P)) {j : ι}
    (q : Labels.points (cellPoints (a := a) p col).M)
    (hq : (fun i ↦ q.1.1 (Sum.inr i)) = (p.curve j).toFun q.1.2) :
    (cellPoints (a := a) p col).label q = col j q.1.2 :=
  DimensionZero.curveColour_eq _ _ _ (mem_cubeColoured.2 ⟨j, rfl⟩) q hq

/-- **The configuration commutes with maps of vertices.** -/
theorem cellPoints_spatial (p : CubePoints k l ι) (col : ι → C(ExtSimplex l, P))
    (f : Fin (m + 1) → Fin (l + 1)) :
    (cellPoints (a := a) p col).spatial f = cellPoints (p.spatial f)
      fun j ↦ (col j).comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩ := by
  refine Labels.LabelledSimplex.ext_label (PBordSimplex.ext rfl (Set.ext fun x ↦ ?_))
    fun q hq hq' ↦ ?_
  · change (x.1, x.2.1, ExtSimplex.map f x.2.2) ∈ (cellPoints (a := a) p col).M ↔ _
    rw [mem_cellPoints_M, mem_cellPoints_M]
    rfl
  · obtain ⟨j, e⟩ := (mem_cellPoints_M (a := a) _ _ _).1 hq'
    exact (cellPoints_label p col ⟨(q.1, ExtSimplex.map f q.2), hq⟩ e).trans
      (cellPoints_label _ _ ⟨q, hq'⟩ e).symm

/-- Configurations with the same points, and equal colours along them, are equal. -/
theorem cellPoints_congr {κ : Type} [Fintype κ] {p : CubePoints k l ι}
    {col : ι → C(ExtSimplex l, P)} {p' : CubePoints k l κ} {col' : κ → C(ExtSimplex l, P)}
    (h : ∀ j, ∃ i, (p.curve i).toFun = (p'.curve j).toFun ∧ col i = col' j)
    (h' : ∀ i, ∃ j, (p.curve i).toFun = (p'.curve j).toFun) :
    cellPoints (a := a) p col = cellPoints p' col' := by
  refine Labels.LabelledSimplex.ext_label (PBordSimplex.ext rfl (Set.ext fun x ↦ ?_))
    fun q hq hq' ↦ ?_
  · rw [mem_cellPoints_M, mem_cellPoints_M]
    constructor
    · rintro ⟨i, hx⟩
      obtain ⟨j, e⟩ := h' i
      exact ⟨j, e ▸ hx⟩
    · rintro ⟨j, hx⟩
      obtain ⟨i, e, -⟩ := h j
      exact ⟨i, e ▸ hx⟩
  · obtain ⟨j, e⟩ := (mem_cellPoints_M (a := a) _ _ _).1 hq'
    obtain ⟨i, ei, ec⟩ := h j
    exact (cellPoints_label p col ⟨q, hq⟩ (e.trans (congrFun ei q.2).symm)).trans
      ((congrArg (fun c : C(ExtSimplex l, P) ↦ c q.2) ec).trans
        (cellPoints_label p' col' ⟨q, hq'⟩ e).symm)

end TangleGeneral.DimensionOne
