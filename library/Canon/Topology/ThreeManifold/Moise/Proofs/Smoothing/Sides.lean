import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Weights

/-!
# Vertices on the two sides of a plane

Signs of the vertices, no simplex having both, are sided for vertex maps when the map of each
vertex of sign zero gives the first coordinate at every vertex near it the sign of that vertex.
The signed height of a point then has the sign of that coordinate at the point.

## Main definitions

* `Manifold3.Weights.height`: the weights at the positive vertices less those at the negative ones.
* `Manifold3.VertexMaps.IsSided`

## Main results

* `Manifold3.VertexMaps.IsSided.sign_linearMapAt`
-/

noncomputable section

open Set Filter Topology

namespace Manifold3

/-- When the nonzero values all have one sign, a combination with nonnegative coefficients has the
sign of any other such combination with the same coefficients and signs. -/
theorem sign_sum_eq {ι : Type*} {s : Finset ι} {w a b : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hab : ∀ i ∈ s, SignType.sign (a i) = SignType.sign (b i))
    (hb : (∀ i ∈ s, 0 ≤ b i) ∨ ∀ i ∈ s, b i ≤ 0) :
    SignType.sign (∑ i ∈ s, w i * a i) = SignType.sign (∑ i ∈ s, w i * b i) := by
  by_cases hz : ∀ i ∈ s, w i = 0 ∨ b i = 0
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero] <;> intro i hi
    · rcases hz i hi with h | h <;> simp [h]
    · rcases hz i hi with h | h
      · simp [h]
      · rw [show a i = 0 from sign_eq_zero_iff.1 ((hab i hi).trans (by rw [h, sign_zero])),
          mul_zero]
  push Not at hz
  obtain ⟨j, hj, hwj, hbj⟩ := hz
  have hwj' : 0 < w j := (hw j hj).lt_of_ne' hwj
  rcases hb with hb | hb
  · have ha : ∀ i ∈ s, 0 ≤ a i := fun i hi => not_lt.1 fun hlt => (hb i hi).not_gt
      (sign_eq_neg_one_iff.1 ((hab i hi).symm.trans (sign_neg hlt)))
    have haj : 0 < a j := sign_eq_one_iff.1 ((hab j hj).trans (sign_pos ((hb j hj).lt_of_ne' hbj)))
    rw [sign_pos (Finset.sum_pos' (fun i hi => mul_nonneg (hw i hi) (ha i hi))
        ⟨j, hj, mul_pos hwj' haj⟩),
      sign_pos (Finset.sum_pos' (fun i hi => mul_nonneg (hw i hi) (hb i hi))
        ⟨j, hj, mul_pos hwj' ((hb j hj).lt_of_ne' hbj)⟩)]
  · have ha : ∀ i ∈ s, a i ≤ 0 := fun i hi => not_lt.1 fun hlt => (hb i hi).not_gt
      (sign_eq_one_iff.1 ((hab i hi).symm.trans (sign_pos hlt)))
    have haj : a j < 0 :=
      sign_eq_neg_one_iff.1 ((hab j hj).trans (sign_neg ((hb j hj).lt_of_ne hbj)))
    rw [sign_neg (Finset.sum_neg' (fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i hi) (ha i hi))
        ⟨j, hj, mul_neg_of_pos_of_neg hwj' haj⟩),
      sign_neg (Finset.sum_neg' (fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i hi) (hb i hi))
        ⟨j, hj, mul_neg_of_pos_of_neg hwj' ((hb j hj).lt_of_ne hbj)⟩)]

variable {M : Type*} [TopologicalSpace M] {V : Type*} {W : Weights M V} {side : V → SignType}

namespace Weights

/-- The weights of a point at the positive vertices less those at the negative ones. -/
def height (W : Weights M V) (side : V → SignType) (p : M) : ℝ :=
  ∑ u ∈ W.carrier p, W.weight u p * (side u : ℝ)

theorem height_eq {s : Finset V} (side : V → SignType) {p : M} (hp : W.carrier p ⊆ s) :
    W.height side p = ∑ u ∈ s, W.weight u p * (side u : ℝ) :=
  Finset.sum_subset hp fun u _ hu => by rw [weight_eq_zero hu, zero_mul]

/-- The height is continuous. -/
theorem continuous_height (side : V → SignType) : Continuous (W.height side) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨v, hv⟩ := W.carrier_nonempty p
  have h : Continuous fun q => ∑ u ∈ W.nbr v, W.weight u q * (side u : ℝ) :=
    continuous_finsetSum _ fun u _ => (W.continuous_weight u).mul continuous_const
  refine h.continuousAt.congr ?_
  filter_upwards [(isOpen_openStar {v}).mem_nhds (Finset.singleton_subset_iff.2 hv)] with q hq
  exact (height_eq side (subset_nbr (W.carrier_mem q) (Finset.singleton_subset_iff.1 hq))).symm

end Weights

namespace VertexMaps

/-- Signs of the vertices sided for vertex maps: no simplex has both signs, and on a simplex with
a vertex of sign zero the first coordinate of the map of that vertex has at each vertex its
sign. -/
structure IsSided (P : VertexMaps W) (side : V → SignType) : Prop where
  /-- A simplex lies on one side. -/
  nonneg_or_nonpos : ∀ s ∈ W.faces, (∀ u ∈ s, 0 ≤ side u) ∨ ∀ u ∈ s, side u ≤ 0
  /-- The map of a vertex of sign zero gives the signs by its first coordinate. -/
  sign_coord : ∀ s ∈ W.faces, ∀ v ∈ s, side v = 0 → ∀ u ∈ s,
    SignType.sign (P.pos v u 0) = side u

variable {P : VertexMaps W} (hP : P.IsSided side)
include hP

theorem IsSided.cast_nonneg_or_nonpos {s : Finset V} (hs : s ∈ W.faces) :
    (∀ u ∈ s, 0 ≤ (side u : ℝ)) ∨ ∀ u ∈ s, (side u : ℝ) ≤ 0 :=
  (hP.nonneg_or_nonpos s hs).imp
    (fun h u hu => by have := h u hu; revert this; cases side u <;> simp)
    fun h u hu => by have := h u hu; revert this; cases side u <;> simp

/-- The height vanishes where all the vertices of the carrier have sign zero, and only there. -/
theorem IsSided.height_eq_zero_iff {p : M} :
    W.height side p = 0 ↔ ∀ u ∈ W.carrier p, side u = 0 := by
  refine ⟨fun h u hu => ?_, fun h => Finset.sum_eq_zero fun u hu => by simp [h u hu]⟩
  by_contra hne
  have hwu := W.mem_carrier.1 hu
  have hu' : (side u : ℝ) ≠ 0 := by cases hs : side u <;> simp_all
  rcases hP.cast_nonneg_or_nonpos (W.carrier_mem p) with hs | hs
  · refine absurd h (ne_of_gt (Finset.sum_pos' (fun k hk => mul_nonneg (W.weight_nonneg k p)
      (hs k hk)) ⟨u, hu, mul_pos hwu ((hs u hu).lt_of_ne' hu')⟩))
  · refine absurd h (ne_of_lt (Finset.sum_neg' (fun k hk => mul_nonpos_of_nonneg_of_nonpos
      (W.weight_nonneg k p) (hs k hk)) ⟨u, hu, mul_neg_of_pos_of_neg hwu ((hs u hu).lt_of_ne hu')⟩))

/-- Near a vertex of sign zero the first coordinate of its map has the sign of the height. -/
theorem IsSided.sign_linearMapAt {v : V} (hv : side v = 0) {p : M} (hp : p ∈ W.openStar {v}) :
    SignType.sign (W.linearMapAt (P.pos v) v p 0) = SignType.sign (W.height side p) := by
  rw [Weights.linearMapAt_eq_carrier _ hp]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  refine sign_sum_eq (fun u _ => W.weight_nonneg u p) (fun u hu => ?_)
    (hP.cast_nonneg_or_nonpos (W.carrier_mem p))
  rw [hP.sign_coord _ (W.carrier_mem p) v (Finset.singleton_subset_iff.1 hp) hv u hu]
  cases side u <;> simp

end VertexMaps

end Manifold3
