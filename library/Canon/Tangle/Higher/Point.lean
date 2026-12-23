import Canon.Tangle.Higher.Empty
import Canon.HigherCat.Cell
import Canon.Lemmas.Tangle.Higher.Point

/-!
# The framed point

The generating tangle is a single point of `ℝ^r × ℝ^e`, spread out along the remaining `n`
directions to the plane `0 × 0 × ℝ^n`, with the constant framing: its normal plane is the base
plane `ℝ^r × ℝ^e × 0` itself.  In the `(e+n)`-uple simplicial space of framed tangles it is a
point of the level `(1, …, 1, 0, …, 0)` with `e` ones, that is, an `e`-morphism; for `e = 0` it
is an object, the framed point of `ℝ^r`.

## Main definitions

* `HigherTangle.standardIntervals k l`: the constant intervals `[4j - 3, 4j - 1]`, with `0`
  between the first two of them.
* `HigherTangle.TangSimplex.point r e n k l`: the constant family of framed points.
* `HigherTangle.Tang.point r e n`: the framed point as a vertex of the level
  `(1, …, 1, 0, …, 0)`, and `HigherTangle.Tang.pointIntervals e n`, its intervals.
-/

open CategoryTheory Simplicial Opposite

namespace HigherTangle

open HigherBord

/-- The standard intervals, constant over the extended simplex: the intervals `[4j - 3, 4j - 1]`,
that is `[-3, -1]`, `[1, 3]`, `[5, 7]`, …, so that `0` lies between the first two of them. -/
noncomputable def standardIntervals (k l : ℕ) : IntSimplex k l where
  a j _ := 4 * ((j : ℕ) : ℝ) - 3
  b j _ := 4 * ((j : ℕ) : ℝ) - 1
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt _ _ := by linarith
  a_mono _ _ h _ := by
    gcongr
    exact h
  b_mono _ _ h _ := by
    gcongr
    exact h

/-- No standard interval contains `0`. -/
theorem not_zero_mem_standardIntervals {k l : ℕ} (j : Fin (k + 1)) (s : ExtSimplex l) :
    ¬ ((standardIntervals k l).a j s ≤ 0 ∧ 0 ≤ (standardIntervals k l).b j s) := by
  rintro ⟨h1, h2⟩
  simp only [standardIntervals] at h1 h2
  rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
  · rw [h0, Nat.cast_zero, mul_zero] at h1 h2
    linarith
  · have h3 : (1 : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h0
    linarith

/-- The base plane `ℝ^r × ℝ^e × 0` as a point of the Grassmannian of `(r + e)`-planes of
`ℝ^r × ℝ^(e+n)`: the orthogonal projection onto it. -/
noncomputable def basePoint (r e n : ℕ) :
    RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) :=
  ⟨(basePlane r e n).starProjection, isStarProjection_starProjection, by
    rw [Submodule.range_starProjection]
    exact finrank_basePlane⟩

/-- The constant family of framed points at the level `k`, over the extended `l`-simplex.  Its
intervals are the standard intervals in every box direction, its manifold is the part of the
plane `0 × 0 × ℝ^n` of `ℝ^r × ℝ^e × ℝ^n` in the box that they span, in every fibre, and its
framing is the constant homotopy at the base plane, which is the normal plane at every point. -/
noncomputable def TangSimplex.point (r e n : ℕ) (k : Fin (e + n) → ℕ) (l : ℕ) :
    TangSimplex r e n k l where
  I _ := standardIntervals _ l
  M := {x | x.1 = 0 ∧ (∀ b : Fin e, x.2.1 (Fin.castAdd n b) = 0) ∧
    x.2 ∈ boxFamily (k := k) fun _ => standardIntervals _ l}
  subset_box _ hx := hx.2.2
  isBounded := pointSet_isBounded _
  isClosed := pointSet_isClosed _
  proper := pointSet_proper _
  submersion := pointSet_submersion _
  cut_submersive := pointSet_cut_submersive _ fun _ _ j s => not_zero_mem_standardIntervals j s
  framing s := Framing.ofEuclidean (exists_isLocalEquation_fibre_pointSet _ s)
    (fun _ _ => basePoint r e n) continuous_const
    (fun x => (Submodule.range_starProjection _).trans
      ((congrArg Submodule.orthogonal (tangentSpace_fibre_pointSet _ s x.1 x.2)).trans
        orthogonal_ker_fibrePointMap).symm)
    fun _ => Submodule.range_starProjection _
  continuous_framing := continuous_const

/-- The framed point of `ℝ^r × ℝ^e`, as a vertex of the level `(1, …, 1, 0, …, 0)`, with `e`
ones, of the space of framed `n`-dimensional tangles in `ℝ^r × ℝ^e × ℝ^n`: the tangle
`0 × 0 × (-3, -1)^n`, a point of `ℝ^r × ℝ^e` spread out over an open cube in the remaining `n`
directions, with the intervals `[-3, -1] ≤ [1, 3]` in each of the first `e` directions and
`[-3, -1]` in each of the last `n`, framed by the constant homotopy.  For `r = 0` this is the
origin of `ℝ^e` as an `e`-morphism of the higher category of framed tangles; for `e = 0` it is
the framed point of `ℝ^r` as an object.

See more: ayala-francis-cobordism-hypothesis p.22
See more: lurie-classification-tft-cobordism-hypothesis p.106
Convention: the point sits at the origin of the first r + e coordinates, between the intervals from -3 to -1 and from 1 to 3 in each of the e delooping directions, over the open cube from -3 to -1 in the last n coordinates; its framing is the constant homotopy at the base plane. -/
noncomputable def Tang.point (r e n : ℕ) :
    ((Tang r e n).obj (op (HigherCat.cellIndex (e + n) e))) _⦋0⦌ :=
  TangSimplex.point r e n _ 0

/-- The intervals of the framed point: a vertex of the level `(1, …, 1, 0, …, 0)` of the space of
families of intervals. -/
noncomputable def Tang.pointIntervals (e n : ℕ) :
    ((IntN (e + n)).obj (op (HigherCat.cellIndex (e + n) e))) _⦋0⦌ :=
  fun _ => standardIntervals _ 0

end HigherTangle
