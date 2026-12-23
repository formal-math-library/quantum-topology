import Canon.Ptolemy.Signs
import Canon.Lemmas.Ptolemy.SignsExistence
import Canon.Manifold.Orientation.LocalSign.Sanity
import Canon.Lemmas.Ptolemy.SixteenCellGluing

/-!
# Tests for the signs of ordered tetrahedra

The sixteen tetrahedra of the boundary of the cross polytope, embedded off their vertices in
space, have as signs the negatives of the products of their four signs, and no others: a
tetrahedron laid linearly has the sign of the determinant, and neighbours are opposite.  The
opposite orientation negates them, an ordered triangulation of a manifold with collapsed boundary
has exactly one tuple of signs, and a gluing that is not ordered or not embedded has none.
-/

noncomputable section

namespace Ptolemy.SignsSanity

open scoped Manifold
open Topology SixteenCell

/-- The sign of a cell: minus the product of its four signs. -/
def cellSign (t : Cell) : ℤ := -∏ i, if t i then 1 else -1

/-- The coordinates multiplied by the last three signs of a cell. -/
def scale (t : Cell) : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := WithLp.toLp 2 fun i : Fin 3 => sgn (t i.succ) * v i
  map_add' v w := by ext i; simp [mul_add]
  map_smul' r v := by ext i; simp; ring
  invFun v := WithLp.toLp 2 fun i : Fin 3 => sgn (t i.succ) * v i
  left_inv v := by ext i; cases h : t i.succ <;> simp [sgn, h]
  right_inv v := by ext i; cases h : t i.succ <;> simp [sgn, h]

theorem det_scale (t : Cell) :
    LinearMap.det (scale t).toLinearMap = sgn (t 1) * sgn (t 2) * sgn (t 3) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [scale, LinearMap.toMatrix_apply]

theorem cellSign_flip : ∀ t i, cellSign (SixteenCell.flip i t) = -cellSign t := by decide

/-- Near the barycentre a cell with negative first sign is laid linearly. -/
theorem tetrahedronMap_chart {t : Cell} (h0 : t 0 = false) :
    tetrahedronMap (gluing fun _ => 1) (chart fun _ => 1) t
      =ᶠ[𝓝 (WithLp.toLp 2 fun _ : Fin 3 => (1 / 4 : ℝ))] scale t := by
  have hc : Continuous simplexPoint := by
    unfold simplexPoint
    fun_prop
  have hmem : ∀ᶠ y in 𝓝 (WithLp.toLp 2 fun _ : Fin 3 => (1 / 4 : ℝ)),
      ∀ i, simplexPoint y i ∈ Set.Ioo (0 : ℝ) 1 := by
    refine Filter.eventually_all.2 fun i =>
      ((continuous_apply i).comp hc).continuousAt.eventually_mem (Ioo_mem_nhds ?_ ?_) <;>
    refine Fin.cases ?_ (fun j => ?_) i <;> norm_num [simplexPoint]
  filter_upwards [hmem] with y hy
  have hs : simplexPoint y ∈ stdSimplex ℝ (Fin 4) :=
    ⟨fun i => (hy i).1.le, by simp [simplexPoint, Fin.sum_univ_succ]⟩
  rw [tetrahedronMap, dif_pos ⟨hs, fun i => (hy i).2.ne⟩, chart_mk _ h0 rfl]
  rfl

/-- The signs of the sixteen cells. -/
theorem hasSigns_sixteenCell :
    HasSigns (Manifold.Orientation.euclidean 3) (gluing fun _ => 1) (chart fun _ => 1) cellSign := by
  obtain ⟨ε, hε, -⟩ := existsUnique_hasSigns (Manifold.Orientation.euclidean 3)
    gluing_one_isOrdered (isEmbedding_chart fun _ => 1)
  have key : ∀ t, t 0 = false → ε t = cellSign t := by
    intro t h0
    have h := (hε.sign t).congr (tetrahedronMap_chart h0)
    rw [Manifold.LocalSignSanity.linear_hasLocalSign_iff, det_scale] at h
    revert h
    simp only [cellSign, Fin.prod_univ_four, h0]
    cases t 1 <;> cases t 2 <;> cases t 3 <;> norm_num [sgn]
  convert hε using 1
  funext t
  cases h0 : t 0
  · exact (key t h0).symm
  · have h := hε.partner_eq_neg (isEmbedding_chart _).injective gluing_one_isOrdered (t, 0)
    change ε (SixteenCell.flip 0 t) * (-1) ^ (0 : ℕ) = -(ε t * (-1) ^ (0 : ℕ)) at h
    rw [key (SixteenCell.flip 0 t) (by simp [SixteenCell.flip, h0]),
      cellSign_flip t 0] at h
    linarith

/-- The signs are these and no others. -/
theorem hasSigns_sixteenCell_iff (ε : Cell → ℤ) :
    HasSigns (Manifold.Orientation.euclidean 3) (gluing fun _ => 1) (chart fun _ => 1) ε ↔
      ε = cellSign :=
  ⟨fun h => (existsUnique_hasSigns _ gluing_one_isOrdered (isEmbedding_chart _)).unique h
    hasSigns_sixteenCell, fun h => h ▸ hasSigns_sixteenCell⟩

/-- A cell with its vertices `1, 2, 3` at `-e₁, e₂, e₃` is negative and one at `e₁, e₂, e₃`
positive, both with `0` at `-e₀`. -/
theorem cellSign_values :
    cellSign ![false, true, true, true] = 1 ∧ cellSign ![false, false, true, true] = -1 ∧
      cellSign ![true, true, true, true] = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Signs that are not the signs are refused, even if only one of them is wrong. -/
theorem not_hasSigns_wrong :
    ¬ HasSigns (Manifold.Orientation.euclidean 3) (gluing fun _ => 1) (chart fun _ => 1)
      (Function.update cellSign (fun _ => true) 1) := by
  intro h
  have e := congrFun ((hasSigns_sixteenCell_iff _).1 h) fun _ => true
  simp [cellSign] at e

/-- The opposite orientation negates the signs. -/
theorem hasSigns_neg :
    HasSigns (-Manifold.Orientation.euclidean 3) (gluing fun _ => 1) (chart fun _ => 1)
      (-cellSign) :=
  hasSigns_sixteenCell.neg_orientation

/-- The signs are `1` and `-1`, and two glued faces have opposite induced signs. -/
theorem hasSigns_adjacent {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {τ : Type}
    {g : TetrahedralGluing τ} {ι : C(↥(g.idealVerticesᶜ), M)} {ε : τ → ℤ}
    (h : HasSigns o g ι ε) (f : τ × Fin 4) :
    (ε f.1 = 1 ∨ ε f.1 = -1) ∧
      ε (g.partner f).1 * (-1) ^ ((g.partner f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)) :=
  ⟨h.eq_one_or_neg_one _, h.partner_eq_neg h.isEmbedding.injective h.isOrdered f⟩

/-- A triangulation by an ordered gluing of a manifold with collapsed boundary has exactly one
tuple of signs. -/
theorem existsUnique_triangulation {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) 1 N]
    (o : Manifold.Orientation (𝓡∂ 3) N) {τ : Type} (g : TetrahedralGluing τ) (hord : g.IsOrdered)
    (h : g.space ≃ₜ BoundaryCollapse N)
    (hcone : BoundaryCollapse.conePoints N ⊆ h '' g.idealVertices) :
    ∃! ε, HasSigns o g (g.complementMap h hcone) ε :=
  existsUnique_hasSigns_complementMap o g hord h hcone

/-- The labels `1` and `2` of one cell exchanged. -/
def twist : Cell → Equiv.Perm (Fin 4) :=
  fun t => if t = fun _ => true then Equiv.swap 1 2 else 1

/-- With two labels of one cell exchanged the gluing is not ordered and has no signs. -/
theorem not_hasSigns_twisted (ε : Cell → ℤ) :
    ¬ HasSigns (Manifold.Orientation.euclidean 3) (gluing twist) (chart twist) ε := fun h =>
  absurd (h.isOrdered (fun _ => true, 0) 1 2 (by decide) (by decide) (by decide)) (by decide)

/-- Two tetrahedra glued along their corresponding faces by the identity of the vertex labels. -/
def twoTetrahedra : TetrahedralGluing (Fin 2) where
  partner f := (f.1.rev, f.2)
  vertexMap _ := 1
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self _ := rfl
  vertexMap_partner _ := by simp

/-- Both tetrahedra laid onto space by their coordinates at the labels `1, 2, 3`. -/
def folded : C(↥(twoTetrahedra.idealVerticesᶜ), EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun z => Quot.lift (fun x => WithLp.toLp 2 fun i : Fin 3 => (x.2 : Fin 4 → ℝ) i.succ)
      (fun _ _ ⟨_, _, _, hc⟩ => congrArg (WithLp.toLp 2)
        (funext fun i => (hc i.succ).symm)) z.1,
    (continuous_quot_lift _ (continuous_sigma fun _ =>
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
        (continuous_apply i.succ).comp continuous_subtype_val))).comp continuous_subtype_val⟩

/-- A map that is not an embedding has no signs, though each tetrahedron alone is positive. -/
theorem not_hasSigns_folded (ε : Fin 2 → ℤ) :
    ¬ HasSigns (Manifold.Orientation.euclidean 3) twoTetrahedra folded ε := fun h => by
  have e : folded (twoTetrahedra.centre 0) = folded (twoTetrahedra.centre 1) := rfl
  have h' := TetrahedralGluing.eq_of_mk_eq_of_interior
    (p := ⟨(0 : Fin 2), TetrahedralGluing.simplexCentre⟩)
    (fun _ => show (1 : ℝ) / 4 ≠ 0 by norm_num)
    (congrArg Subtype.val (h.isEmbedding.injective e))
  exact absurd (congrArg Sigma.fst h') (show (0 : Fin 2) ≠ 1 by decide)

end Ptolemy.SignsSanity

end
