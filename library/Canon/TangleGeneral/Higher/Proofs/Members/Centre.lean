import Canon.TangleGeneral.Higher.Proofs.Members.Points
import Canon.TangleGeneral.Higher.Proofs.Members.CellMap

/-!
# The centre of a cap is a new point

Whatever the mark, an orthonormal frame of the plane of a bowl has a chart at the origin, in
which the height is critical.  So the values of the cell of caps lie in the step without critical
points exactly on the boundary of the cell.

## Main results

* `TangleGeneral.Higher.Member.bowlTangle_reindex_constMark_notMem`: the origin is new.
* `TangleGeneral.Higher.capMap_mem_zero_iff`: the old values are those on the boundary.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Filter HigherCat HigherBord
  HigherTangle CobordismGeneral Canon.Bordism
open TangleGeneral.Continuous
open TangleGeneral.Generation (cellWith IsOnBoundary)
open TangleGeneral.Labels (baseMap)
open scoped ContDiff Topology unitInterval

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

namespace Member

variable {d d' : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  {dir : (Fin (L.unop.len + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
  (hdir : ContDiff ℝ ∞ dir)
  (turn : C(ExtSimplex L.unop.len × I, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)))
  (hinj : ∀ q, Function.Injective (turn q))
  (h0 : ∀ s : ExtSimplex L.unop.len, turn (s, 0) = (horizontalIncl k n).comp (dir s.1))
  (h1 : ∀ s : ExtSimplex L.unop.len, turn (s, 1) = lastFrame k n)
  (hkk : ∀ i, (d.unop i).len ≤ 1)

/-- **Where the selected intervals keep the origin a bowl has a new point**, whatever the mark. -/
theorem bowlTangle_reindex_constMark_notMem (g : d ⟶ d') (v : Mark k n)
    (s : ExtSimplex L.unop.len)
    (hbox : ((0 : Fin (k + (n + 1)) → ℝ), s) ∈ boxFamily fun i ↦
      (standardIntervals (d.unop i).len L.unop.len).reindex (g.unop i).toOrderHom) :
    ¬ (markedSub (filtrationCondition k n 0) (baseMap 0 k (n + 1))).Mem
      (((constMark k (n + 1) v).app d').app L
        ((bowlTangle hdir turn hinj h0 h1 hkk).reindex fun j ↦ (g.unop j).toOrderHom)) := by
  rw [bowlTangle, Higher.Sheet.tangle_reindex]
  exact tangle_constMark_notMem_of_data _ v _ s
    ((slope_bowl_eq_zero_iff hdir turn hinj h0 h1 0 s).2 rfl)
    (point_bowl_zero hdir turn hinj h0 h1 s.1) hbox
    fun _ _ _ _ _ _ _ _ ↦ CriticalData.not_isInFiltration_zero _

end Member

variable (v : Mark k n) {K : (Fin (k + n + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (z : ((cellWith (k + n) (smoothFrameSet k n : SSet.{0})).obj K).obj L)

/-- **The values of the cell without critical points are those on its boundary.** -/
theorem capMap_mem_zero_iff :
    (markedSub (filtrationCondition k n 0) (baseMap 0 k (n + 1))).Mem
      (((capMap v).app K).app L z) ↔
      IsOnBoundary (cellIndex (k + n + 1) (k + n + 1)) z.1.down := by
  refine ⟨fun h ↦ ?_, capMap_mem_of_isOnBoundary v z⟩
  by_contra hb
  rw [IsOnBoundary, mem_representableBoundaryPresheaf_iff, not_exists] at hb
  refine Member.bowlTangle_reindex_constMark_notMem (k := k) (n := n)
    (d := op (cellIndex (k + n + 1) (k + n + 1))) (contDiff_frameDir z.2) _
    (injective_frameTurn _) (frameTurn_zero _) (frameTurn_one _) (fun i ↦ (capLengths_eq i).le)
    z.1.down.op v (ExtSimplex.vertex 0) (fun i ↦ ?_) h
  obtain ⟨a, ha⟩ := not_not.1 (hb i) 0
  obtain ⟨b, hb'⟩ := not_not.1 (hb i) (Fin.last _)
  have h₀ : (z.1.down i).toOrderHom 0 = 0 :=
    le_antisymm (ha ▸ (z.1.down i).toOrderHom.monotone (Fin.zero_le a)) (Fin.zero_le _)
  have h₁ : (z.1.down i).toOrderHom (Fin.last _) = Fin.last _ :=
    le_antisymm (Fin.le_last _) (hb' ▸ (z.1.down i).toOrderHom.monotone (Fin.le_last b))
  show (standardIntervals (capLengths k n i) L.unop.len).a ((z.1.down i).toOrderHom 0)
      (ExtSimplex.vertex 0) < 0 ∧
    0 < (standardIntervals (capLengths k n i) L.unop.len).b
      ((z.1.down i).toOrderHom (Fin.last _)) (ExtSimplex.vertex 0)
  rw [h₀, h₁]
  simp [standardIntervals, capLengths_eq]

end TangleGeneral.Higher
