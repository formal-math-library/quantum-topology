import Canon.Tangle.Higher.TangSimplex
import Canon.Lemmas.Tangle.Higher.Configuration
import Canon.Lemmas.Tangle.Higher.TiltedLine
import Canon.Lemmas.Tangle.Higher.Moving
import Canon.Lemmas.Tangle.Higher.FramedCup
import Canon.Lemmas.Tangle.Higher.Stabilize
import Canon.Lemmas.Tangle.Higher.EmptyFibre

/-!
# Tests for the simplices of the spaces of framed tangles

The tests check `HigherTangle.TangSimplex` against the framed tangles of Lurie and of Ayala and
Francis.  The fibres of a simplex of framed `n`-dimensional tangles in `ℝ^r × ℝ^e × ℝ^n` are
`n`-dimensional submanifolds; their framings start at the normal planes, end at the coordinate
plane `ℝ^r × ℝ^e × 0` and depend continuously on the point and the parameter.  The open cube
`0 × 0 × (-3, 3)^n`, a point of `ℝ^r × ℝ^e` spread out in the remaining directions, is the
manifold of a framed tangle, and so are the parallel sheets over any finite configuration of
points of `ℝ^r × (-1, 1)^e`; an open subset of the ambient space is not, unless `r + e = 0`.
In the first `e` directions a tangle misses the intervals, so with a single interval there it is
empty: points are cells of dimension `e`.
A framing need not be constant in time: the line `x = c y` of the plane is a framed curve, its
framing starts at the normal line, spanned by `(1, -c)`, and for `c ≠ 0` it turns this line to
the base line.  A straight line has more than one framing, so that the framing is a datum of the
tangle.  The cup, an arc of a parabola, is a framed curve whose Gauss map is not constant:
its normal line at the point `(v, t)` is spanned by `(4 v, -1)`.  The tangles of dimension zero
are the finite configurations of points: their fibres are finite, their framings are unique, and
with no box direction they are exactly the finite subsets of `ℝ^r`; points do not appear or
disappear along a simplex of them.  The families need not be constant over the simplex: every
family can be set in motion along a vector of `ℝ^r`, with its framing; a point that moves from
the origin to another point is a `1`-simplex of configurations, and a tilted line that is pushed
to the side is a `1`-simplex of framed curves.  Every smooth bounded family of configurations of
`m` distinct points of `ℝ^r` over the extended simplex is a simplex of framed tangles of
dimension zero.  A simplex of framed tangles in `ℝ^r × ℝ^e × ℝ^n`
gives one in `ℝ^(r+1) × ℝ^e × ℝ^n`, with the new direction added to the planes of its framing;
its image under a rectilinear map of `ℝ^r` is a simplex of framed tangles, and finitely many
simplices with the same intervals and disjoint manifolds have exactly one union.
-/

namespace HigherTangle

namespace TangSimplex

namespace Sanity

open HigherBord Module

open scoped ContDiff

variable {r e n l : ℕ} {k : Fin (e + n) → ℕ}

/-! ### The fibres and their framings -/

/-- The tangent spaces of the fibres of a simplex of framed `n`-dimensional tangles have
dimension `n`. -/
theorem finrank_tangentSpace_fibre (σ : TangSimplex r e n k l) (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) (hv : v ∈ fibre σ.M s) :
    finrank ℝ (tangentSpace (fibre σ.M s) v) = n := by
  have h := Submodule.finrank_add_finrank_orthogonal (tangentSpace (fibre σ.M s) v)
  rw [← (σ.framing s).map_zero_eq ⟨v, hv⟩] at h
  have hc : finrank ℝ ((σ.framing s).toFun ⟨v, hv⟩ 0).toSubmodule = r + e :=
    ((σ.framing s).toFun ⟨v, hv⟩ 0).2.2
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) = r + (e + n) := by simp
  omega

/-- Every fibre of a simplex of framed `n`-dimensional tangles is a submanifold of dimension
`n` of the Euclidean space `ℝ^(r+e+n)`. -/
theorem isSubmanifold_fibre (σ : TangSimplex r e n k l) (s : ExtSimplex l) :
    IsSubmanifold n (fibre σ.M s) := fun v hv =>
  let ⟨F, hF⟩ := (σ.framing s).exists_isLocalEquation v hv
  ⟨r + e, F, by simp; omega, hF⟩

/-- At time `0` the plane of the framing is normal to the fibre. -/
theorem inner_framing_zero (σ : TangSimplex r e n k l) (s : ExtSimplex l) (x : fibre σ.M s)
    {u w : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))}
    (hu : u ∈ ((σ.framing s).toFun x 0).toSubmodule)
    (hw : w ∈ tangentSpace (fibre σ.M s) (x : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))) :
    inner ℝ u w = 0 := by
  rw [(σ.framing s).map_zero_eq x] at hu
  exact Submodule.inner_left_of_mem_orthogonal hw hu

/-- At time `1` the plane of the framing consists of the vectors whose last `n` coordinates
vanish: it is the coordinate plane `ℝ^r × ℝ^e × 0`. -/
theorem mem_framing_one_iff (σ : TangSimplex r e n k l) (s : ExtSimplex l) (x : fibre σ.M s)
    (u : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) :
    u ∈ ((σ.framing s).toFun x 1).toSubmodule ↔ ∀ j : Fin n, u (Sum.inr (Fin.natAdd e j)) = 0 := by
  rw [(σ.framing s).map_one x]
  rfl

/-- At a fixed time the planes of the framings depend continuously on the point of the fibre and
on the parameter together. -/
theorem continuous_framing_time (σ : TangSimplex r e n k l) (t : unitInterval) :
    Continuous fun p : {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l //
      q.1 ∈ fibre σ.M q.2} => (σ.framing p.1.2).toFun ⟨p.1.1, p.2⟩ t :=
  σ.continuous_framing.comp (continuous_id.prodMk continuous_const)

/-- Along a continuous path of parameters, the planes of the framings at a point that lies in all
the fibres over the path, at a fixed time, form a continuous path in the Grassmannian: the
framings do not jump. -/
theorem continuous_framing_path (σ : TangSimplex r e n k l)
    (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) (c : ℝ → ExtSimplex l) (hc : Continuous c)
    (hv : ∀ τ, v ∈ fibre σ.M (c τ)) (t : unitInterval) :
    Continuous fun τ => (σ.framing (c τ)).toFun ⟨v, hv τ⟩ t :=
  σ.continuous_framing.comp
    ((Continuous.subtype_mk (continuous_const.prodMk hc) hv).prodMk continuous_const)

/-- The same along a path on which the time moves as well: if a point `v τ` of the fibre over
`c τ`, the parameter `c τ` and the time `u τ` depend continuously on `τ`, so does the plane of the
framing at `v τ` and the time `u τ`. -/
theorem continuous_framing_path_time (σ : TangSimplex r e n k l)
    (v : ℝ → EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) (hv : Continuous v) (c : ℝ → ExtSimplex l)
    (hc : Continuous c) (u : ℝ → unitInterval) (hu : Continuous u)
    (hm : ∀ τ, v τ ∈ fibre σ.M (c τ)) :
    Continuous fun τ => (σ.framing (c τ)).toFun ⟨v τ, hm τ⟩ (u τ) :=
  σ.continuous_framing.comp ((Continuous.subtype_mk (hv.prodMk hc) hm).prodMk hu)

/-! ### An example: a point spread out to an open cube -/

/-- The open cube `0 × 0 × (-3, 3)^n` of `ℝ^r × ℝ^e × ℝ^n` is the manifold, in every fibre, of
a simplex of framed tangles with two intervals in each direction. -/
theorem exists_fibre_eq_cube (r e n l : ℕ) :
    ∃ σ : TangSimplex r e n (fun _ => 1) l, ∀ s : ExtSimplex l, fibre σ.M s =
      {v | (∀ i, v (Sum.inl i) = 0) ∧ (∀ b : Fin e, v (Sum.inr (Fin.castAdd n b)) = 0) ∧
        ∀ j : Fin n, -3 < v (Sum.inr (Fin.natAdd e j)) ∧ v (Sum.inr (Fin.natAdd e j)) < 3} := by
  refine ⟨TangSimplex.point r e n _ l, fun s => Set.ext fun v => ?_⟩
  rw [TangSimplex.mem_fibre_point_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun j => ?_⟩
    have := h3 (Fin.natAdd e j)
    norm_num at this
    exact this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i => ?_⟩
    induction i using Fin.addCases with
    | left b => rw [h2 b]; norm_num
    | right j =>
      have := h3 j
      norm_num
      exact this

/-- There are simplices of framed tangles with a non-empty manifold, for all `r`, `e`, `n`. -/
theorem exists_nonempty (r e n l : ℕ) :
    ∃ σ : TangSimplex r e n (fun _ => 1) l, σ.M.Nonempty := by
  obtain ⟨σ, hσ⟩ := exists_fibre_eq_cube r e n l
  have h0 : (0 : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) ∈ fibre σ.M (ExtSimplex.vertex 0) := by
    rw [hσ]
    refine ⟨fun _ => rfl, fun _ => rfl, fun _ => ?_⟩
    simp
  exact ⟨σ, _, h0⟩

/-! ### The first directions deloop -/

/-- A manifold of dimension `n` cannot be cut in the first `e` directions: it misses the intervals
there. -/
theorem not_mem_interval (σ : TangSimplex r e n k l) (i : Fin (e + n)) (hi : (i : ℕ) < e)
    (j : Fin (k i + 1)) {x : Total r (e + n) l} (hx : x ∈ σ.M) :
    ¬ ((σ.I i).a j x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).b j x.2.2) :=
  σ.toPBordSimplex.not_mem_interval i (by omega) j hx

/-- With a single interval in one of the first `e` directions there is only the empty tangle. -/
theorem eq_empty_of_single_interval (σ : TangSimplex r e n k l) (i : Fin (e + n))
    (hi : (i : ℕ) < e) (hk : k i = 0) : σ.M = ∅ :=
  σ.M_eq_empty i hi hk

/-- Example. In `ℝ^r × ℝ^1`, the tangles of dimension zero with a single interval in the direction
of `ℝ^1` are empty, and with two intervals the origin, between them, is one: points are arrows from
the empty tangle to itself. -/
theorem eq_empty_and_exists_fibre_eq_origin (r l : ℕ) :
    (∀ σ : TangSimplex r 1 0 (fun _ => 0) l, σ.M = ∅) ∧
      ∃ σ : TangSimplex r 1 0 (fun _ => 1) l, ∀ s, fibre σ.M s = {0} := by
  refine ⟨fun σ => eq_empty_of_single_interval σ 0 Nat.one_pos rfl, ?_⟩
  obtain ⟨σ, hσ⟩ := exists_fibre_eq_cube r 1 0 l
  refine ⟨σ, fun s => (hσ s).trans (Set.ext fun v => ⟨fun h => ?_, ?_⟩)⟩
  · ext (i | i)
    · exact h.1 i
    · exact h.2.1 i
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ => rfl, fun j => j.elim0⟩

/-! ### Examples: parallel sheets over a configuration of points -/

/-- For every finite set `A` of points of `ℝ^r × (-1, 1)^e`, the parallel sheets `A × (-3, 3)^n`
of `ℝ^r × ℝ^e × ℝ^n` are the manifold, in every fibre, of a simplex of framed tangles with two
intervals in each direction. -/
theorem exists_fibre_eq_sheets (A : Set ((Fin r → ℝ) × (Fin e → ℝ))) (hA : A.Finite)
    (hA1 : ∀ p ∈ A, ∀ b, |p.2 b| < 1) (n l : ℕ) :
    ∃ σ : TangSimplex r e n (fun _ => 1) l, ∀ s : ExtSimplex l, fibre σ.M s =
      {v | (fun a => v (Sum.inl a), fun b => v (Sum.inr (Fin.castAdd n b))) ∈ A ∧
        ∀ j : Fin n, -3 < v (Sum.inr (Fin.natAdd e j)) ∧ v (Sum.inr (Fin.natAdd e j)) < 3} := by
  refine ⟨TangSimplex.sheets A hA hA1 n _ l, fun s => Set.ext fun v => ?_⟩
  rw [TangSimplex.mem_fibre_sheets_iff]
  constructor
  · rintro ⟨h1, h3⟩
    refine ⟨h1, fun j => ?_⟩
    have := h3 (Fin.natAdd e j)
    norm_num at this
    exact this
  · rintro ⟨h1, h3⟩
    refine ⟨h1, fun i => ?_⟩
    induction i using Fin.addCases with
    | left b =>
      have hb := abs_lt.1 (hA1 _ h1 b)
      norm_num
      constructor <;> linarith
    | right j =>
      have := h3 j
      norm_num
      exact this

/-! ### An example whose framing turns: a tilted line -/

/-- The planes of a framing at the times `0` and `1` agree at a point exactly when the normal
plane of the fibre at this point is the coordinate plane `ℝ^r × ℝ^e × 0`. -/
theorem framing_zero_eq_one_iff (σ : TangSimplex r e n k l) (s : ExtSimplex l) (x : fibre σ.M s) :
    (σ.framing s).toFun x 0 = (σ.framing s).toFun x 1 ↔
      (tangentSpace (fibre σ.M s) (x : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))ᗮ =
        basePlane r e n := by
  constructor
  · intro h
    rw [← (σ.framing s).map_zero_eq x, h, (σ.framing s).map_one x]
  · intro h
    have h1 : ((σ.framing s).toFun x 0).toSubmodule = ((σ.framing s).toFun x 1).toSubmodule :=
      ((σ.framing s).map_zero_eq x).trans (h.trans ((σ.framing s).map_one x).symm)
    exact Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff
      ((σ.framing s).toFun x 0).2.1 ((σ.framing s).toFun x 1).2.1).mpr h1)

/-- For every real number `c`, the part of the line `x = c y` of the plane `ℝ^1 × ℝ^1` with
`-3 < y < 3` is the manifold, in every fibre, of a simplex of framed curves with two
intervals. -/
theorem exists_fibre_eq_line (c : ℝ) (l : ℕ) :
    ∃ σ : TangSimplex 1 0 1 (fun _ => 1) l, ∀ s : ExtSimplex l, fibre σ.M s =
      {v | v (Sum.inl 0) = c * v (Sum.inr 0) ∧ -3 < v (Sum.inr 0) ∧ v (Sum.inr 0) < 3} := by
  refine ⟨TangSimplex.tilted c _ l, fun s => Set.ext fun v => ?_⟩
  rw [TangSimplex.mem_fibre_tilted_iff]
  constructor
  · rintro ⟨h1, h3⟩
    have := h3 0
    norm_num at this
    exact ⟨h1, this⟩
  · rintro ⟨h1, h3⟩
    refine ⟨h1, fun i => ?_⟩
    obtain rfl : i = 0 := Fin.ext (by simp)
    norm_num
    exact h3

/-- The framing of a simplex of framed curves with a fibre on the line `x = c y` starts, at
every point of this fibre, at the normal line of the line: the line spanned by `(1, -c)`. -/
theorem framing_zero_of_fibre_eq_line {k : Fin (0 + 1) → ℕ} (σ : TangSimplex 1 0 1 k l)
    (s : ExtSimplex l) (c : ℝ)
    (hσ : fibre σ.M s =
      {v | v (Sum.inl 0) = c * v (Sum.inr 0) ∧ -3 < v (Sum.inr 0) ∧ v (Sum.inr 0) < 3})
    (x : fibre σ.M s) :
    ((σ.framing s).toFun x 0).toSubmodule =
      ℝ ∙ (EuclideanSpace.single (Sum.inl 0) 1 - c • EuclideanSpace.single (Sum.inr 0) 1 :
        EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) :=
  TangSimplex.toSubmodule_framing_zero_of_fibre_eq_line σ s c hσ x

/-- The framing of a simplex of framed curves with a fibre on a tilted line `x = c y`, `c ≠ 0`,
is not constant in time at any point of this fibre: it turns the normal line to the base
line. -/
theorem framing_zero_ne_one_of_fibre_eq_line {k : Fin (0 + 1) → ℕ} (σ : TangSimplex 1 0 1 k l)
    (s : ExtSimplex l) {c : ℝ} (hc : c ≠ 0)
    (hσ : fibre σ.M s =
      {v | v (Sum.inl 0) = c * v (Sum.inr 0) ∧ -3 < v (Sum.inr 0) ∧ v (Sum.inr 0) < 3})
    (x : fibre σ.M s) : (σ.framing s).toFun x 0 ≠ (σ.framing s).toFun x 1 :=
  TangSimplex.framing_zero_ne_one_of_fibre_eq_line σ s hc hσ x

/-- There is a simplex of framed curves, with non-empty fibres, whose framing is not constant in
time at any point: framed tangles are not only the flat ones. -/
theorem exists_framing_zero_ne_one (l : ℕ) :
    ∃ σ : TangSimplex 1 0 1 (fun _ => 1) l, ∀ s : ExtSimplex l, (fibre σ.M s).Nonempty ∧
      ∀ x : fibre σ.M s, (σ.framing s).toFun x 0 ≠ (σ.framing s).toFun x 1 := by
  obtain ⟨σ, hσ⟩ := exists_fibre_eq_line 1 l
  refine ⟨σ, fun s => ⟨⟨0, ?_⟩, framing_zero_ne_one_of_fibre_eq_line σ s one_ne_zero (hσ s)⟩⟩
  rw [hσ s]
  refine ⟨by simp, ?_, ?_⟩ <;> simp

/-- The framing is a datum of the tangle and not a property of its manifold: two different simplices
of framed curves have the same intervals and the same manifold, a straight line.  One framing keeps
the normal line in its place, the other tilts it and turns it back. -/
theorem exists_ne_of_toPBordSimplex_eq (l : ℕ) :
    ∃ σ τ : TangSimplex 1 0 1 (fun _ => 1) l, σ.toPBordSimplex = τ.toPBordSimplex ∧ σ ≠ τ := by
  have hc : Continuous fun t : unitInterval => (t : ℝ) * (1 - t) := by fun_prop
  have h0 : (tiltLine 0).toSubmodule = basePlane 1 0 1 := by
    rw [toSubmodule_tiltLine, (span_tiltNormal_eq_basePlane_iff 0).2 rfl]
  let σ : TangSimplex 1 0 1 (fun _ => 1) l := TangSimplex.tilted 0 _ l
  let τ : TangSimplex 1 0 1 (fun _ => 1) l :=
    { σ with
      framing := fun s => Framing.ofEuclidean (exists_isLocalEquation_fibre_tiltSet 0 s)
        (fun _ t => tiltLine (t * (1 - t))) (continuous_tiltLine.comp (hc.comp continuous_snd))
        (fun x => by
          refine Eq.trans ?_ (orthogonal_tangentSpace_fibre_tiltSet 0 s x.1 x.2).symm
          simp [toSubmodule_tiltLine])
        fun x => by simp [h0]
      continuous_framing := continuous_tiltLine.comp (hc.comp continuous_snd) }
  refine ⟨σ, τ, rfl, fun h => ?_⟩
  have hσ : ∀ s (x : fibre σ.M s),
      ((σ.framing s).toFun x ⟨1 / 2, by norm_num, by norm_num⟩).toSubmodule = basePlane 1 0 1 :=
    fun s x => by
      change (tiltLine ((1 - 1 / 2) * 0)).toSubmodule = _
      rw [mul_zero, h0]
  rw [h] at hσ
  have hm : (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) ∈ fibre τ.M (ExtSimplex.vertex 0) := by
    refine (TangSimplex.mem_fibre_tilted_iff 0 _ _).2 ?_
    norm_num
  have h1 := hσ _ ⟨0, hm⟩
  change (tiltLine (1 / 2 * (1 - 1 / 2))).toSubmodule = _ at h1
  rw [toSubmodule_tiltLine, span_tiltNormal_eq_basePlane_iff] at h1
  norm_num at h1

/-! ### A curved example: the cup -/

/-- The cup.  The arc `t = 1/2 + 2 v^2`, `t < 1` of a parabola in the plane `ℝ^1 × ℝ^1`, with
the coordinates `(v, t)`, is the manifold of a framed curve with the two intervals
`[0, 1/4] ≤ [3/4, 1]`: a curve that is not a line, with no point over the first interval and two
arcs over the second. -/
theorem exists_fibre_eq_cup :
    ∃ σ : TangSimplex 1 0 1 (fun _ => 1) 0,
      (∀ s, fibre σ.M s =
        {v | v (Sum.inr 0) = 1 / 2 + 2 * v (Sum.inl 0) ^ 2 ∧ v (Sum.inr 0) < 1}) ∧
      ∀ s, (σ.I 0).a 0 s = 0 ∧ (σ.I 0).b 0 s = 1 / 4 ∧ (σ.I 0).a 1 s = 3 / 4 ∧
        (σ.I 0).b 1 s = 1 :=
  ⟨TangSimplex.cup, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

/-- A framing of the cup.  Some framed curve on the cup has, at the point `(v, t)` and the time
`τ`, the line spanned by `((1 - τ) 4 v + τ, -(1 - τ))` as the plane of its framing: the normal
line of the parabola, spanned by `(4 v, -1)`, is turned to the base line, spanned by `(1, 0)`. -/
theorem exists_cup_framing :
    ∃ σ : TangSimplex 1 0 1 (fun _ => 1) 0,
      (∀ s, fibre σ.M s =
        {v | v (Sum.inr 0) = 1 / 2 + 2 * v (Sum.inl 0) ^ 2 ∧ v (Sum.inr 0) < 1}) ∧
      ∀ (s : ExtSimplex 0) (x : fibre σ.M s) (τ : unitInterval),
        ((σ.framing s).toFun x τ).toSubmodule =
          ℝ ∙ (((1 - (τ : ℝ)) * (4 * (x : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) (Sum.inl 0)) +
            (τ : ℝ)) • EuclideanSpace.single (Sum.inl 0) 1 -
              (1 - (τ : ℝ)) • EuclideanSpace.single (Sum.inr 0) 1 :
                EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) :=
  ⟨TangSimplex.cup, fun _ => rfl, fun s x τ => TangSimplex.toSubmodule_cup_framing s x τ⟩

/-- The framing of a simplex of framed curves with a fibre on the cup starts, at every point
`(v, t)` of this fibre, at the normal line of the parabola: the line spanned by `(4 v, -1)`. -/
theorem framing_zero_of_fibre_eq_cup {k : Fin (0 + 1) → ℕ} (σ : TangSimplex 1 0 1 k l)
    (s : ExtSimplex l)
    (hσ : fibre σ.M s =
      {v | v (Sum.inr 0) = 1 / 2 + 2 * v (Sum.inl 0) ^ 2 ∧ v (Sum.inr 0) < 1})
    (x : fibre σ.M s) :
    ((σ.framing s).toFun x 0).toSubmodule =
      ℝ ∙ ((4 * (x : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) (Sum.inl 0)) •
        EuclideanSpace.single (Sum.inl 0) 1 - EuclideanSpace.single (Sum.inr 0) 1 :
          EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) :=
  TangSimplex.toSubmodule_framing_zero_of_fibre_eq_cup σ s hσ x

/-- The Gauss map of the cup is not constant, and a framing of the cup is not constant in time.
For a simplex of framed curves with a fibre on the cup, the planes of the framing at the time
`0` at two points of this fibre with different first coordinates are different, and at no point
of the fibre is the plane at the time `0` the plane at the time `1`. -/
theorem framing_zero_ne_of_fibre_eq_cup {k : Fin (0 + 1) → ℕ} (σ : TangSimplex 1 0 1 k l)
    (s : ExtSimplex l)
    (hσ : fibre σ.M s =
      {v | v (Sum.inr 0) = 1 / 2 + 2 * v (Sum.inl 0) ^ 2 ∧ v (Sum.inr 0) < 1})
    (x y : fibre σ.M s) :
    ((x : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) (Sum.inl 0) ≠
        (y : EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) (Sum.inl 0) →
      (σ.framing s).toFun x 0 ≠ (σ.framing s).toFun y 0) ∧
    (σ.framing s).toFun x 0 ≠ (σ.framing s).toFun x 1 := by
  have hx := TangSimplex.toSubmodule_framing_zero_of_fibre_eq_cup σ s hσ x
  have hy := TangSimplex.toSubmodule_framing_zero_of_fibre_eq_cup σ s hσ y
  constructor
  · intro hne h
    rw [h, hy] at hx
    exact hne (span_planeCupNormal_injective hx.symm)
  · intro h
    rw [h, (σ.framing s).map_one x] at hx
    exact span_planeCupNormal_ne_basePlane _ hx.symm

/-- A framed curve whose Gauss map is not constant: the framing of some framed curve starts at
different lines at two of its points. -/
theorem exists_framing_zero_ne :
    ∃ (σ : TangSimplex 1 0 1 (fun _ => 1) 0) (s : ExtSimplex 0) (x y : fibre σ.M s),
      (σ.framing s).toFun x 0 ≠ (σ.framing s).toFun y 0 := by
  obtain ⟨σ, hσ, -⟩ := exists_fibre_eq_cup
  have hx : (WithLp.toLp 2 (Sum.elim (fun _ => 0) fun _ => 1 / 2) :
      EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) ∈ fibre σ.M (ExtSimplex.vertex 0) := by
    rw [hσ]
    refine ⟨?_, ?_⟩ <;> norm_num
  have hy : (WithLp.toLp 2 (Sum.elim (fun _ => 1 / 4) fun _ => 5 / 8) :
      EuclideanSpace ℝ (Fin 1 ⊕ Fin (0 + 1))) ∈ fibre σ.M (ExtSimplex.vertex 0) := by
    rw [hσ]
    refine ⟨?_, ?_⟩ <;> norm_num
  refine ⟨σ, ExtSimplex.vertex 0, ⟨_, hx⟩, ⟨_, hy⟩,
    (framing_zero_ne_of_fibre_eq_cup σ _ (hσ _) ⟨_, hx⟩ ⟨_, hy⟩).1 ?_⟩
  norm_num

/-! ### Tangles of dimension zero: configurations of points -/

/-- The fibres of a simplex of framed tangles of dimension zero are finite sets of points. -/
theorem finite_fibre {k : Fin (e + 0) → ℕ} (σ : TangSimplex r e 0 k l) (s : ExtSimplex l) :
    (fibre σ.M s).Finite :=
  TangSimplex.finite_fibre σ s

/-- A simplex of framed tangles of dimension zero is determined by its intervals and its
manifold: a manifold of dimension zero has only one framing. -/
theorem eq_of_I_eq_of_M_eq {k : Fin (e + 0) → ℕ} {σ τ : TangSimplex r e 0 k l}
    (hI : σ.I = τ.I) (hM : σ.M = τ.M) : σ = τ :=
  TangSimplex.eq_of_toPBordSimplex_eq (PBordSimplex.ext hI hM)

/-- Points do not appear or disappear along a simplex of framed tangles of dimension zero: the
fibre over one parameter is not empty exactly when the fibre over any other parameter is.  The
parameters with a non-empty fibre form an open set, since the family is submersive over the
simplex, and a closed one, since it is proper over the boxes and no point meets an interval. -/
theorem fibre_nonempty_iff {k : Fin (e + 0) → ℕ} (σ : TangSimplex r e 0 k l)
    (s s' : ExtSimplex l) : (fibre σ.M s).Nonempty ↔ (fibre σ.M s').Nonempty := by
  have key : ∀ s s' : ExtSimplex l, (fibre σ.M s).Nonempty → (fibre σ.M s').Nonempty := by
    rintro s s' ⟨v, hv⟩
    by_contra h'
    have hM := σ.M_eq_empty_of_fibre_eq_empty s' (Set.not_nonempty_iff_eq_empty.1 h')
    have hmem : ((fun i => v (Sum.inl i), fun j => v (Sum.inr j), s) :
        Total r (e + 0) l) ∈ σ.M := hv
    rw [hM] at hmem
    exact hmem
  exact ⟨key s s', key s' s⟩

/-- With no box direction, the framed tangles of dimension zero in `ℝ^r` are the finite subsets
of `ℝ^r`: a set of points is the fibre, over every parameter, of a simplex of such tangles
exactly when it is finite. -/
theorem exists_fibre_eq_iff_finite (F : Set (EuclideanSpace ℝ (Fin r ⊕ Fin (0 + 0))))
    (k : Fin (0 + 0) → ℕ) (l : ℕ) :
    (∃ σ : TangSimplex r 0 0 k l, ∀ s : ExtSimplex l, fibre σ.M s = F) ↔ F.Finite :=
  TangSimplex.exists_fibre_eq_iff_finite F k l

/-! ### Families that are not constant -/

/-- Every family can be set in motion.  For a simplex `σ` of framed tangles, a vector `a` of
`ℝ^r` and a vertex `i`, some simplex with the same intervals has as its fibre over `s` the fibre
of `σ` translated by `φ(s i) • a`, where `φ` is the smooth step function that vanishes on
`(-∞, 0]` and equals `1` on `[1, ∞)`, and its framing is the framing of `σ` carried along. -/
theorem exists_moving (σ : TangSimplex r e n k l) (a : Fin r → ℝ) (i : Fin (l + 1)) :
    ∃ τ : TangSimplex r e n k l, τ.I = σ.I ∧
      ∀ (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))),
        (v ∈ fibre τ.M s ↔
          v - WithLp.toLp 2 (Sum.elim (Real.smoothTransition (s.1 i) • a) 0) ∈ fibre σ.M s) ∧
        ∀ (hv : v ∈ fibre τ.M s)
          (hv' : v - WithLp.toLp 2 (Sum.elim (Real.smoothTransition (s.1 i) • a) 0) ∈
            fibre σ.M s) (t : unitInterval),
          (τ.framing s).toFun ⟨v, hv⟩ t = (σ.framing s).toFun ⟨_, hv'⟩ t := by
  refine ⟨σ.moving a i, rfl, fun s v => ?_⟩
  have h0 : v + -inlVec (e + n) (stepPath a i s.1) =
      v - WithLp.toLp 2 (Sum.elim (Real.smoothTransition (s.1 i) • a) 0) :=
    (sub_eq_add_neg v _).symm
  have h1 : v ∈ fibre (σ.moving a i).M s ↔ v + -inlVec (e + n) (stepPath a i s.1) ∈ fibre σ.M s :=
    Set.ext_iff.1 (TangSimplex.fibre_translateAlong _ _ _ σ s) v
  refine ⟨?_, fun hv hv' t => ?_⟩
  · rw [h1, h0]
  · exact σ.framing_congr_point s h0 _ hv' t

/-- A moving point.  For every vector `a` of `ℝ^r`, the point `φ(s 1) • a` is the fibre over `s`
of a `1`-simplex of framed tangles of dimension zero in `ℝ^r`: a path of configurations from the
origin, its fibre over the vertex `0`, to the point `a`, its fibre over the vertex `1`.  For
`a ≠ 0` this family is not constant. -/
theorem exists_fibre_eq_moving_point (a : Fin r → ℝ) (k : Fin (0 + 0) → ℕ) :
    ∃ σ : TangSimplex r 0 0 k 1,
      (∀ s : ExtSimplex 1, fibre σ.M s =
        {WithLp.toLp 2 (Sum.elim (Real.smoothTransition (s.1 1) • a) 0)}) ∧
      fibre σ.M (ExtSimplex.vertex 0) = {0} ∧
      fibre σ.M (ExtSimplex.vertex 1) = {WithLp.toLp 2 (Sum.elim a 0)} := by
  obtain ⟨σ₀, hσ₀⟩ := (TangSimplex.exists_fibre_eq_iff_finite
    ({0} : Set (EuclideanSpace ℝ (Fin r ⊕ Fin (0 + 0)))) k 1).2 (Set.finite_singleton 0)
  obtain ⟨τ, -, hτ⟩ := exists_moving σ₀ a 1
  have key : ∀ s : ExtSimplex 1, fibre τ.M s =
      {WithLp.toLp 2 (Sum.elim (Real.smoothTransition (s.1 1) • a) 0)} := by
    intro s
    ext v
    rw [(hτ s v).1, hσ₀, Set.mem_singleton_iff, Set.mem_singleton_iff, sub_eq_zero]
  refine ⟨τ, key, ?_, ?_⟩
  · rw [key]
    have h : (ExtSimplex.vertex (0 : Fin 2)).1 1 = 0 := by simp [ExtSimplex.vertex]
    rw [h, Real.smoothTransition.zero, zero_smul]
    congr 1
    ext i
    rcases i with i | j <;> simp
  · rw [key]
    have h : (ExtSimplex.vertex (1 : Fin 2)).1 1 = 1 := by simp [ExtSimplex.vertex]
    rw [h, Real.smoothTransition.one, one_smul]

/-- A moving curve.  The part with `-3 < y < 3` of the line `x = c y + φ(s 1)` of the plane, the
tilted line `x = c y` pushed to the side by one unit along the extended `1`-simplex, is the fibre
over `s` of a `1`-simplex of framed curves with two intervals. -/
theorem exists_fibre_eq_moving_line (c : ℝ) :
    ∃ σ : TangSimplex 1 0 1 (fun _ => 1) 1, ∀ s : ExtSimplex 1, fibre σ.M s =
      {v | v (Sum.inl 0) = c * v (Sum.inr 0) + Real.smoothTransition (s.1 1) ∧
        -3 < v (Sum.inr 0) ∧ v (Sum.inr 0) < 3} := by
  obtain ⟨σ, hσ⟩ := exists_fibre_eq_line c 1
  obtain ⟨τ, -, hτ⟩ := exists_moving σ (fun _ => 1) 1
  refine ⟨τ, fun s => Set.ext fun v => ?_⟩
  rw [(hτ s v).1, hσ]
  simp only [Set.mem_ofPred_eq, PiLp.sub_apply, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
    smul_eq_mul, mul_one, Pi.zero_apply, sub_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, h2, h3⟩

/-- Smooth simplices of configurations.  Let `γ j`, for `j < m`, be smooth maps from `ℝ^(l+1)` to
`ℝ^r` that are bounded on the extended simplex and have pairwise different values at each of its
points.  Then the configurations `{γ 0 s, …, γ (m - 1) s}` are the fibres of an `l`-simplex of
framed tangles of dimension zero in `ℝ^r`: a smooth singular simplex of the space of
configurations of `m` points of `ℝ^r` is a simplex of framed tangles. -/
theorem exists_fibre_eq_range {m : ℕ} (k : Fin (0 + 0) → ℕ)
    (γ : Fin m → (Fin (l + 1) → ℝ) → Fin r → ℝ) (hγ : ∀ j, ContDiff ℝ ∞ (γ j))
    (hb : ∀ j, ∃ C, ∀ s : ExtSimplex l, ‖γ j s.1‖ ≤ C)
    (hne : ∀ i j, i ≠ j → ∀ s : ExtSimplex l, γ i s.1 ≠ γ j s.1) :
    ∃ σ : TangSimplex r 0 0 k l, ∀ s : ExtSimplex l,
      fibre σ.M s = Set.range fun j =>
        (WithLp.toLp 2 (Sum.elim (γ j s.1) 0) : EuclideanSpace ℝ (Fin r ⊕ Fin (0 + 0))) :=
  TangSimplex.exists_fibre_eq_range k γ hγ hb hne

/-! ### One more coordinate, rectilinear images and unions -/

/-- One more ambient coordinate.  A simplex of framed tangles in `ℝ^r × ℝ^e × ℝ^n` gives one in
`ℝ^(r+1) × ℝ^e × ℝ^n` through the linear inclusion of `ℝ^r` in `ℝ^(r+1)`: some simplex with the
same intervals has as its manifold the given one, placed in the hyperplane where the last
coordinate of `ℝ^(r+1)` vanishes, and as its framing the given one with the new coordinate
direction added to every plane. -/
theorem exists_stabilize (σ : TangSimplex r e n k l) :
    ∃ τ : TangSimplex (r + 1) e n k l, τ.I = σ.I ∧
      (∀ x : Total (r + 1) (e + n) l, x ∈ τ.M ↔
        ((fun i => x.1 i.castSucc, x.2) : Total r (e + n) l) ∈ σ.M ∧ x.1 (Fin.last r) = 0) ∧
      ∀ (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin (r + 1) ⊕ Fin (e + n)))
        (hv : v ∈ fibre τ.M s)
        (hv' : (WithLp.toLp 2 (Sum.elim (fun i => v (Sum.inl i.castSucc))
          fun j => v (Sum.inr j)) : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) ∈ fibre σ.M s)
        (t : unitInterval) (w : EuclideanSpace ℝ (Fin (r + 1) ⊕ Fin (e + n))),
        w ∈ ((τ.framing s).toFun ⟨v, hv⟩ t).toSubmodule ↔
          (WithLp.toLp 2 (Sum.elim (fun i => w (Sum.inl i.castSucc)) fun j => w (Sum.inr j)) :
            EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) ∈
              ((σ.framing s).toFun ⟨_, hv'⟩ t).toSubmodule :=
  ⟨σ.stabilize, rfl, fun _ => Iff.rfl, fun s v hv hv' t w =>
    TangSimplex.mem_stabilize_framing_iff σ s v hv hv' t w⟩

/-- Rectilinear images.  The image of a simplex of framed tangles under the rectilinear map
`x ↦ c • x + a` of `ℝ^r`, with `c > 0`, is a simplex of framed tangles: some simplex with the
same intervals has as its manifold the image of the given one, and a vector `u` lies in a plane
of its framing at a point `v` exactly when the vector with its `ℝ^r` components multiplied by `c`
lies in the plane of the given framing at the point that is carried to `v`, at the same time. -/
theorem exists_rect (c : ℝ) (hc : 0 < c) (a : Fin r → ℝ) (σ : TangSimplex r e n k l) :
    ∃ τ : TangSimplex r e n k l, τ.I = σ.I ∧
      (∀ x : Total r (e + n) l, x ∈ τ.M ↔ (c⁻¹ • (x.1 - a), x.2) ∈ σ.M) ∧
      ∀ (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) (hv : v ∈ fibre τ.M s)
        (hv' : (WithLp.toLp 2 (Sum.elim (fun i => c⁻¹ * (v (Sum.inl i) - a i))
          fun j => v (Sum.inr j)) : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) ∈ fibre σ.M s)
        (t : unitInterval) (u : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))),
        u ∈ ((τ.framing s).toFun ⟨v, hv⟩ t).toSubmodule ↔
          (WithLp.toLp 2 (Sum.elim (fun i => c * u (Sum.inl i)) fun j => u (Sum.inr j)) :
            EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) ∈
              ((σ.framing s).toFun ⟨_, hv'⟩ t).toSubmodule := by
  refine ⟨(σ.scale c hc.ne').translate a, rfl, fun _ => Iff.rfl, fun s v hv hv' t u => ?_⟩
  have h0 : (scaleV r (e + n) c hc.ne').symm (v + -inlVec (e + n) a) =
      WithLp.toLp 2 (Sum.elim (fun i => c⁻¹ * (v (Sum.inl i) - a i)) fun j => v (Sum.inr j)) := by
    ext i
    rcases i with i | j
    · simp [inlVec, sub_eq_add_neg, mul_add]
    · simp [inlVec]
  have hv₁ : v + -inlVec (e + n) a ∈ fibre (TangSimplex.scale c hc.ne' σ).M s :=
    (fibre_translate a _ s).subset hv
  have hv₂ : (scaleV r (e + n) c hc.ne').symm (v + -inlVec (e + n) a) ∈ fibre σ.M s := hv₁
  have h1 := TangSimplex.mem_scale_framing_iff c hc.ne' σ s _ hv₁ t u
  rw [σ.framing_congr_point s h0 hv₂ hv' t] at h1
  exact h1

/-- Unions.  A finite family of simplices of framed tangles with the same intervals and pairwise
disjoint manifolds, such as the rectilinear images of tangles in the unit disk under a
configuration of disjoint little disks, has exactly one union: a simplex with these intervals
whose manifold is the union of the manifolds of the family and whose framing restricts to the
framing of each member. -/
theorem existsUnique_iUnion {m : ℕ} (I : ∀ i : Fin (e + n), IntSimplex (k i) l)
    (σ : Fin m → TangSimplex r e n k l) (hI : ∀ j, (σ j).I = I)
    (hd : ∀ i j, i ≠ j → Disjoint (σ i).M (σ j).M) :
    ∃! ρ : TangSimplex r e n k l, ρ.I = I ∧ ρ.M = ⋃ j, (σ j).M ∧
      ∀ (j : Fin m) (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))
        (hv : v ∈ fibre (σ j).M s) (hv' : v ∈ fibre ρ.M s) (t : unitInterval),
        (ρ.framing s).toFun ⟨v, hv'⟩ t = ((σ j).framing s).toFun ⟨v, hv⟩ t :=
  TangSimplex.existsUnique_iUnion I σ hI hd

/-! ### Sets that are not framed tangles -/

/-- In positive codimension no fibre of a simplex of framed tangles is the whole ambient space:
a tangle has dimension `n`. -/
theorem fibre_ne_univ (h : 0 < r + e) (σ : TangSimplex r e n k l) (s : ExtSimplex l) :
    fibre σ.M s ≠ Set.univ := by
  intro hU
  have h0 : (0 : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) ∈ fibre σ.M s := hU ▸ Set.mem_univ _
  have h1 := finrank_tangentSpace_fibre σ s 0 h0
  rw [tangentSpace_eq_top_of_mem_nhds (hU ▸ Filter.univ_mem), finrank_top] at h1
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) = r + (e + n) := by simp
  omega

end Sanity

end TangSimplex

end HigherTangle
