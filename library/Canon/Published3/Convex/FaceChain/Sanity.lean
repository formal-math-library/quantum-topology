/-
Tests of centres of polytopes and of weights on chains.
-/
import Canon.Published2.OrderComplex
import Canon.Published3.Convex.FaceChain
import Canon.Published3.Convex.PolytopalComplex.Sanity
import Canon.Triangulation.Basic

/-!
# Tests of chains of faces

The centre of a simplex is the mean of its vertices.  The weights on the chains of a finite
partially ordered set are the points of its order complex.
-/

namespace Published3.FaceChainSanity

open Published2.OrderComplex (orderComplex)
open Set

/-! ### Centres -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Value: the centre of a point. -/
theorem centre_singleton (a : E) : polytopeCentre {a} = a := by
  rw [polytopeCentre, extremePoints_singleton, finsum_mem_singleton, ncard_singleton]
  simp

/-- The extreme points of a simplex are its vertices. -/
theorem extremePoints_simplex [FiniteDimensional ℝ E] {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) :
    (convexHull ℝ (s : Set E)).extremePoints ℝ = s := by
  refine extremePoints_convexHull_subset.antisymm fun v hv => ?_
  have h := PolytopalComplexSanity.isExposed_simplex hs (singleton_subset_iff.2 hv)
  rw [convexHull_singleton] at h
  exact isExtreme_singleton.1 h.isExtreme

/-- Value: the centre of a simplex is its centroid. -/
theorem centre_simplex [FiniteDimensional ℝ E] {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) :
    polytopeCentre (convexHull ℝ (s : Set E)) = (s.card : ℝ)⁻¹ • ∑ v ∈ s, v := by
  rw [polytopeCentre, extremePoints_simplex hs, ncard_coe_finset, finsum_mem_coe_finset]

/-- Value: the centre of a segment is its midpoint. -/
theorem centre_segment [FiniteDimensional ℝ E] (a b : E) :
    polytopeCentre (segment ℝ a b) = midpoint ℝ a b := by
  classical
  rcases eq_or_ne a b with rfl | hab
  · rw [segment_same, centre_singleton, midpoint_self]
  · have h := (affineIndependent_of_ne ℝ hab).range
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
      singleton_union, ← Finset.coe_pair] at h
    have := centre_simplex (s := {a, b}) h
    rw [Finset.coe_pair, convexHull_pair] at this
    rw [this, Finset.card_pair hab, Finset.sum_pair hab, midpoint_eq_smul_add, invOf_eq_inv]
    norm_num

/-- The centre of a polytope lies in it. -/
theorem centre_mem {s : Finset E} (hs : s.Nonempty) :
    polytopeCentre (convexHull ℝ (s : Set E)) ∈ convexHull ℝ (s : Set E) :=
  Polytope.centre_mem hs

/-! ### Weights -/

/-- The weights on chains are the points of the order complex. -/
theorem chainWeights_eq {Q : Type*} [PartialOrder Q] [Fintype Q] :
    chainWeights Q = (orderComplex Q).stdRealization := by
  classical
  ext w
  rw [mem_chainWeights_iff]
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨h0, hc, h1⟩
    refine ⟨Finset.univ.filter (w · ≠ 0), ⟨?_, fun x hx y hy _ => ?_⟩, ⟨h0, h1⟩, fun x hx => ?_⟩
    · exact Finset.nonempty_of_sum_ne_zero
        (((Finset.sum_filter_ne_zero _).trans h1).trans_ne one_ne_zero)
    · exact hc x y (by simpa using hx) (by simpa using hy)
    · simpa using hx
  · rintro ⟨s, hs, hw, hzero⟩
    have hmem : ∀ x, w x ≠ 0 → x ∈ s := fun x hx => by_contra fun h => hx (hzero x h)
    exact ⟨hw.1, fun x y hx hy => hs.2.total (hmem x hx) (hmem y hy), hw.2⟩

/-- In a finite set with a total order all weights are allowed. -/
theorem chainWeights_linearOrder {Q : Type*} [LinearOrder Q] [Fintype Q] :
    chainWeights Q = stdSimplex ℝ Q := by
  ext w
  rw [mem_chainWeights_iff]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun x y _ _ => le_total x y, h.2⟩⟩

/-- Two elements that are not comparable do not both have weights. -/
theorem eq_zero_or_eq_zero {Q : Type*} [PartialOrder Q] {w : Q → ℝ} (hw : w ∈ chainWeights Q)
    {x y : Q} (h : ¬(x ≤ y ∨ y ≤ x)) : w x = 0 ∨ w y = 0 := by
  by_contra! h0
  exact h (hw.2.2.1.total h0.1 h0.2)

/-- The weight `1` on a single element. -/
theorem single_mem {Q : Type*} [PartialOrder Q] [DecidableEq Q] (x : Q) :
    (Pi.single x 1 : Q → ℝ) ∈ chainWeights Q := by
  have hx : (Pi.single x 1 : Q → ℝ).support = {x} := Pi.support_single_of_ne one_ne_zero
  refine ⟨fun y => ?_, hx ▸ finite_singleton x, hx ▸ subsingleton_singleton.isChain, ?_⟩
  · exact (Pi.single_nonneg.2 (zero_le_one' ℝ) : (0 : Q → ℝ) ≤ Pi.single x 1) y
  · rw [finsum_eq_single _ x fun y hy => Pi.single_eq_of_ne hy _, Pi.single_eq_same]

/-! ### Points -/

/-- Value: the weight `1` on a polytope gives its centre. -/
theorem chainPoint_single {A : Set (Set E)} [DecidableEq A] (F : A) :
    chainPoint (Pi.single F 1 : A → ℝ) = polytopeCentre (F : Set E) := by
  rw [chainPoint, finsum_eq_single _ F fun G hG => by simp [Pi.single_eq_of_ne hG]]
  simp

/-- The point depends linearly on the weights. -/
theorem chainPoint_add_smul {A : Set (Set E)} [Finite A] (w w' : A → ℝ) (a b : ℝ) :
    chainPoint (a • w + b • w') = a • (chainPoint w : E) + b • chainPoint w' := by
  have := Fintype.ofFinite A
  simp only [chainPoint, finsum_eq_sum_of_fintype, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun F _ => by
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, add_smul, smul_assoc, smul_assoc]

end Published3.FaceChainSanity
