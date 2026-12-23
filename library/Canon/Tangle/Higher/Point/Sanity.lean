import Canon.Tangle.Higher.Point
import Canon.Lemmas.Tangle.Higher.PointBoundary
import Canon.Lemmas.Tangle.Higher.PointIntervals
import Canon.Lemmas.Tangle.Higher.EmptyFibre

/-!
# Tests for the framed point

The tests check `HigherTangle.Tang.point` against the framed point of Lurie and the origin of
`ℝ^k` of Ayala and Francis.  Its manifold is `0 × 0 × (-3, -1)^n`, a single point of `ℝ^r × ℝ^e`
spread out over an open cube; in each delooping direction the point lies strictly between the two
intervals; its framing is constant at the coordinate plane `ℝ^r × ℝ^e × 0`, which is normal to it.
Every face of the point in a delooping direction is an empty tangle, so that its classifying map
sends the boundary of the cell to the empty tangles, while the point itself is not empty.
The intervals of the point are a choice, and a harmless one: the framed point over any other
intervals around the origin is joined to it by an edge of the space of tangles of its level.
The framed point of dimension zero, a configuration of one point, is not in the connected
component of the empty tangles: no simplex has it as one vertex and an empty tangle as another.
-/

namespace HigherTangle

namespace Tang

namespace PointSanity

open CategoryTheory Opposite Simplicial HigherBord

/-- The manifold of the framed point is `0 × 0 × (-3, -1)^n`, over every parameter. -/
theorem point_M (r e n : ℕ) :
    (Tang.point r e n).M = {x | x.1 = 0 ∧ (∀ b : Fin e, x.2.1 (Fin.castAdd n b) = 0) ∧
      ∀ j : Fin n, -3 < x.2.1 (Fin.natAdd e j) ∧ x.2.1 (Fin.natAdd e j) < -1} := by
  ext x
  refine (TangSimplex.mem_point_M_iff x).trans ⟨?_, ?_⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun j => ?_⟩
    have h := h3 (Fin.natAdd e j)
    simp only [HigherCat.cellIndex, Fin.val_natAdd, Nat.not_lt.2 (Nat.le_add_right e j),
      if_false, SimplexCategory.len_mk, Nat.cast_zero] at h
    exact ⟨h.1, by linarith [h.2]⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i => ?_⟩
    induction i using Fin.addCases with
    | left b =>
      rw [h2 b]
      simp [HigherCat.cellIndex]
    | right j =>
      simp only [HigherCat.cellIndex, Fin.val_natAdd, Nat.not_lt.2 (Nat.le_add_right e j),
        if_false, SimplexCategory.len_mk, Nat.cast_zero]
      exact ⟨(h3 j).1, by linarith [(h3 j).2]⟩

/-- The manifold of the framed point is not empty. -/
theorem point_M_nonempty (r e n : ℕ) : (Tang.point r e n).M.Nonempty :=
  Tang.point_M_nonempty r e n

/-- The intervals of the framed point are the intervals `[4j - 3, 4j - 1]`. -/
theorem point_I (r e n : ℕ) (i : Fin (e + n))
    (j : Fin ((HigherCat.cellIndex (e + n) e i).len + 1)) (s : ExtSimplex 0) :
    ((Tang.point r e n).I i).a j s = 4 * ((j : ℕ) : ℝ) - 3 ∧
      ((Tang.point r e n).I i).b j s = 4 * ((j : ℕ) : ℝ) - 1 :=
  ⟨rfl, rfl⟩

/-- In each of the first `e` directions the framed point, whose coordinate is `0`, lies strictly
between the first and the last interval. -/
theorem point_between (r e n : ℕ) (i : Fin (e + n)) (hi : (i : ℕ) < e) (s : ExtSimplex 0) :
    ((Tang.point r e n).I i).b 0 s < 0 ∧ 0 < ((Tang.point r e n).I i).a (Fin.last _) s := by
  constructor
  · change 4 * (((0 : Fin ((HigherCat.cellIndex (e + n) e i).len + 1)) : ℕ) : ℝ) - 1 < 0
    simp
  · change (0 : ℝ) < 4 * ((HigherCat.cellIndex (e + n) e i).len : ℝ) - 3
    simp [HigherCat.cellIndex, hi]
    norm_num

/-- The framing of the framed point is constant: at every time its plane consists of the vectors
whose last `n` coordinates vanish. -/
theorem mem_framing_point_iff (r e n : ℕ) (s : ExtSimplex 0)
    (x : fibre (Tang.point r e n).M s) (t : unitInterval)
    (u : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) :
    u ∈ (((Tang.point r e n).framing s).toFun x t).toSubmodule ↔
      ∀ j : Fin n, u (Sum.inr (Fin.natAdd e j)) = 0 := by
  change u ∈ (basePlane r e n).starProjection.range ↔ _
  rw [Submodule.range_starProjection]
  rfl

/-- A structure map that, in one of the first `e` directions, selects only one of the two
intervals sends the framed point to a tangle with the empty manifold. -/
theorem map_point_M (r : ℕ) {e n : ℕ} {K : Fin (e + n) → SimplexCategory}
    (g : K ⟶ HigherCat.cellIndex (e + n) e) (i : Fin (e + n)) (hi : (i : ℕ) < e)
    (hg : ¬ Function.Surjective (g i).toOrderHom) :
    (((Tang r e n).map g.op).app (op ⦋0⦌) (Tang.point r e n)).M = ∅ :=
  TangSimplex.point_reindex_M (fun i => (g i).toOrderHom) i hi
    (by simp [HigherCat.cellIndex, hi]) hg

/-- The classifying map of the framed point sends the boundary of the `e`-cell to the empty
tangles, through the classifying map of its intervals. -/
theorem cellBoundary_point (r e n : ℕ) :
    HigherCat.representableBoundaryι (HigherCat.cellIndex (e + n) e) ≫
        HigherCat.representable.desc (Tang.point r e n) =
      (HigherCat.representableBoundaryι (HigherCat.cellIndex (e + n) e) ≫
          HigherCat.representable.desc (Tang.pointIntervals e n)) ≫
        Tang.empty r e n :=
  Tang.cellBoundary_point r e n

/-- The choice of the intervals of the framed point is harmless.  Let `J` be other intervals at
the level of the framed point, with `0` strictly between the two intervals in each of the first
`e` directions.  The space of tangles of this level has an edge from the framed point to the
framed point over `J`: the tangle with the intervals `J` whose manifold is the part of the plane
`0 × 0 × ℝ^n` in the box spanned by `J`, with the constant framing at the base plane. -/
theorem exists_edge_point (r : ℕ) {e n : ℕ}
    (J : ∀ i : Fin (e + n), IntSimplex (HigherCat.cellIndex (e + n) e i).len 0)
    (hJ : ∀ i : Fin (e + n), (i : ℕ) < e →
      ∀ s, (J i).b 0 s < 0 ∧ 0 < (J i).a (Fin.last _) s) :
    ∃ (σ : ((Tang r e n).obj (op (HigherCat.cellIndex (e + n) e))) _⦋1⦌)
      (τ : TangSimplex r e n (fun i => (HigherCat.cellIndex (e + n) e i).len) 0),
      ((Tang r e n).obj (op (HigherCat.cellIndex (e + n) e))).δ 1 σ = Tang.point r e n ∧
        ((Tang r e n).obj (op (HigherCat.cellIndex (e + n) e))).δ 0 σ = τ ∧
        τ.I = J ∧
        τ.M = {x | x.1 = 0 ∧ (∀ b : Fin e, x.2.1 (Fin.castAdd n b) = 0) ∧ x.2 ∈ boxFamily J} ∧
        ∀ s x t, (τ.framing s).toFun x t = basePoint r e n := by
  obtain ⟨σ, h1, h0⟩ := Tang.exists_edge_point_pointOver r e n J hJ
  exact ⟨σ, _, h1, h0, rfl, rfl, fun _ _ _ => rfl⟩

/-- The framed point is not an empty tangle. -/
theorem point_notMem_range_empty (r e n : ℕ) :
    Tang.point r e n ∉ Set.range (((Tang.empty r e n).app _).app _) := by
  rintro ⟨I, hI⟩
  have h := Tang.point_M_nonempty r e n
  rw [← hI] at h
  exact h.ne_empty rfl

/-- The framed point of `ℝ^r × ℝ^e`, a configuration of one point, is not in the connected
component of the empty tangles of the space of tangles of its level: no simplex of that space
has the framed point as one vertex and an empty tangle as another.  In Remark 3.13 of Ayala and
Francis the two lie in the summands `r = 1` and `r = 0` of `∐_{r ≥ 0} Conf_r(ℝ^k)`. -/
theorem map_notMem_range_empty_of_map_eq_point (r e : ℕ) (L : SimplexCategoryᵒᵖ)
    (σ : ((Tang r e 0).obj (op (HigherCat.cellIndex (e + 0) e))).obj L) (φ ψ : L ⟶ op ⦋0⦌)
    (hφ : ((Tang r e 0).obj (op (HigherCat.cellIndex (e + 0) e))).map φ σ = Tang.point r e 0) :
    ((Tang r e 0).obj (op (HigherCat.cellIndex (e + 0) e))).map ψ σ ∉
      Set.range (((Tang.empty r e 0).app _).app _) := by
  rintro ⟨I, hI⟩
  have hσ : σ.M = ∅ :=
    TangSimplex.M_eq_empty_of_spatial_M_eq_empty _ σ (congrArg (fun τ => τ.M) hI).symm
  obtain ⟨x, hx⟩ := Tang.point_M_nonempty r e 0
  rw [← hφ] at hx
  have hmem : Total.map φ.unop.toOrderHom x ∈ σ.M := hx
  rw [hσ] at hmem
  exact hmem

end PointSanity

end Tang

end HigherTangle
