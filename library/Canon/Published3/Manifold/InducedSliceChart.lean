/-
The chart of a subset of a smooth manifold that a boundary slice chart induces.
-/
import Canon.Published2.Submanifold.BoundarySliceChart

/-!
# Induced charts

A boundary slice chart of a smooth manifold `M` of dimension `n`, in which the first `c` coordinates
vanish on the subset `S` and the next one is not negative, carries `S` onto a piece of a half-space
of codimension `c`. The coordinates of the points of `S` from the number `c` on are a chart of `S`
with values in the half-space of dimension `k = n - c`. These charts make an embedded submanifold
with boundary a manifold with boundary.

## Main definition

* `Published3.inducedChart`: the induced chart of `S`.
-/

open Published2.Submanifold Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The last `k` coordinates of a point of `ℝⁿ`, those from the number `c = n - k` on. -/
def lastCoordinates {c : ℕ} (hk : c + k = n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i => x ⟨c + i, by omega⟩

/-- The point of `ℝⁿ` with the given last `k` coordinates, the others being zero. -/
def ofLastCoordinates {c : ℕ} (hk : c + k = n) (y : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => if h : c ≤ i then y ⟨i - c, by omega⟩ else 0

section

variable {c : ℕ} (hk : c + k = n)

/-- The last coordinates depend continuously on the point. -/
theorem continuous_lastCoordinates :
    Continuous (lastCoordinates hk) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
    (continuous_apply _).comp (PiLp.continuous_ofLp 2 _))

/-- The point depends continuously on its last coordinates. -/
theorem continuous_ofLastCoordinates :
    Continuous (ofLastCoordinates hk) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  by_cases h : c ≤ i
  · simp only [h, dif_pos]
    exact (continuous_apply _).comp (PiLp.continuous_ofLp 2 _)
  · simp only [h, dif_neg, not_false_iff]
    exact continuous_const

/-- The point with given last coordinates has these last coordinates. -/
theorem lastCoordinates_ofLastCoordinates (y : EuclideanSpace ℝ (Fin k)) :
    lastCoordinates hk (ofLastCoordinates hk y) = y := by
  ext i
  have h : c ≤ c + (i : ℕ) := Nat.le_add_right _ _
  have e : (⟨c + i - c, by omega⟩ : Fin k) = i := Fin.ext (Nat.add_sub_cancel_left _ _)
  exact (dif_pos h).trans (congrArg y e)

/-- A point whose first coordinates vanish is determined by the last ones. -/
theorem ofLastCoordinates_lastCoordinates {x : EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i : Fin n, (i : ℕ) < c → x i = 0) :
    ofLastCoordinates hk (lastCoordinates hk x) = x := by
  ext i
  by_cases h : c ≤ i
  · have e : (⟨c + (i - c), by omega⟩ : Fin n) = i := Fin.ext (Nat.add_sub_cancel' h)
    exact (dif_pos h).trans (congrArg x e)
  · exact (dif_neg h).trans (hx i (not_le.1 h)).symm

end

variable [NeZero k] {c : Fin n} {S : Set M} {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- The points that a boundary slice chart carries to the half-slice belong to the subset. -/
theorem symm_ofLastCoordinates_mem (h : IsBoundarySliceChart φ S c (Iio c)) (hk : (c : ℕ) + k = n)
    {y : EuclideanHalfSpace k} (hy : ofLastCoordinates hk y.1 ∈ φ.target) :
    φ.symm (ofLastCoordinates hk y.1) ∈ S := by
  have h0 : 0 ≤ ofLastCoordinates hk y.1 c := by
    have e : (⟨c - c, by omega⟩ : Fin k) = 0 := Fin.ext (Nat.sub_self _)
    exact y.2.trans_eq ((dif_pos le_rfl).trans (congrArg y.1 e)).symm
  rw [h.mem_iff _ (φ.map_target hy), φ.right_inv hy]
  exact ⟨h0, fun i hi => dif_neg (not_le.2 hi)⟩

/-- The last coordinates of a point of the subset belong to the half-space, and they determine its
image in the slice chart. -/
theorem ofLastCoordinates_symm (h : IsBoundarySliceChart φ S c (Iio c)) (hk : (c : ℕ) + k = n)
    {p : M} (hp : p ∈ φ.source) (hS : p ∈ S) :
    ofLastCoordinates hk ((𝓡∂ k).symm (lastCoordinates hk (φ p))).1 = φ p := by
  have hm := (h.mem_iff p hp).1 hS
  have e : ((𝓡∂ k).symm (lastCoordinates hk (φ p))).1 = lastCoordinates hk (φ p) := by
    refine (𝓡∂ k).right_inv ?_
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hm.1
  rw [e, ofLastCoordinates_lastCoordinates hk fun i hi => hm.2 i hi]

open Classical in
/-- The chart of `S` that a boundary slice chart `φ` for `S` **induces**, if the first `c = n - k`
coordinates vanish on `S` and the next one is not negative: it is defined on the points of `S` in
the domain of `φ`, and it sends such a point to its last `k` coordinates in `φ`, a point of the
half-space of dimension `k`.

Original citation: Lee, Introduction to Smooth Manifolds.
See more: Robbin and Salamon, Introduction to Differential Topology, Definition 1.3.5; Friedl, Algebraic
topology I-VI, Lemma 6.25
Convention: the half-space is Mathlib's, whose points have a first coordinate that is not negative; the point `p₀` of `S` is the value of the inverse outside its domain. -/
def inducedChart (h : IsBoundarySliceChart φ S c (Iio c)) (hk : (c : ℕ) + k = n) (p₀ : S) :
    OpenPartialHomeomorph S (EuclideanHalfSpace k) where
  toFun p := (𝓡∂ k).symm (lastCoordinates hk (φ p))
  invFun y := if hy : ofLastCoordinates hk y.1 ∈ φ.target then
    ⟨φ.symm (ofLastCoordinates hk y.1), symm_ofLastCoordinates_mem h hk hy⟩ else p₀
  source := {p | (p : M) ∈ φ.source}
  target := {y | ofLastCoordinates hk y.1 ∈ φ.target}
  map_source' p hp := by
    change ofLastCoordinates hk _ ∈ φ.target
    rw [ofLastCoordinates_symm h hk hp p.2]
    exact φ.map_source hp
  map_target' y hy := by
    have hy' : ofLastCoordinates hk y.1 ∈ φ.target := hy
    rw [dif_pos hy']
    exact φ.map_target hy'
  left_inv' p hp := by
    have e := ofLastCoordinates_symm h hk hp p.2
    have hy : ofLastCoordinates hk ((𝓡∂ k).symm (lastCoordinates hk (φ p))).1 ∈ φ.target := by
      rw [e]
      exact φ.map_source hp
    refine Subtype.ext ?_
    rw [dif_pos hy]
    change φ.symm (ofLastCoordinates hk _) = p
    rw [e, φ.left_inv hp]
  right_inv' y hy := by
    have hy' : ofLastCoordinates hk y.1 ∈ φ.target := hy
    rw [dif_pos hy']
    change (𝓡∂ k).symm (lastCoordinates hk (φ (φ.symm _))) = y
    rw [φ.right_inv hy', lastCoordinates_ofLastCoordinates]
    exact (𝓡∂ k).left_inv y
  open_source := φ.open_source.preimage continuous_subtype_val
  open_target := φ.open_target.preimage
    ((continuous_ofLastCoordinates hk).comp continuous_subtype_val)
  continuousOn_toFun := (𝓡∂ k).continuous_symm.comp_continuousOn
    ((continuous_lastCoordinates hk).comp_continuousOn
      (φ.continuousOn.comp continuous_subtype_val.continuousOn fun _ hp => hp))
  continuousOn_invFun := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    have hc : ContinuousOn (fun y : EuclideanHalfSpace k => φ.symm (ofLastCoordinates hk y.1))
        {y | ofLastCoordinates hk y.1 ∈ φ.target} :=
      φ.continuousOn_symm.comp
        ((continuous_ofLastCoordinates hk).comp continuous_subtype_val).continuousOn fun y hy => hy
    refine hc.congr fun y hy => ?_
    have hy' : ofLastCoordinates hk y.1 ∈ φ.target := hy
    change ((if hy : ofLastCoordinates hk y.1 ∈ φ.target then _ else p₀ : S) : M) = _
    rw [dif_pos hy']

end Published3
