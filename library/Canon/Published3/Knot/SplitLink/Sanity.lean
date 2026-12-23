/-
Tests for split links as subsets of a three-manifold.
-/
import Canon.Published3.Knot.SplitLink
import Canon.Lemmas.Links3.Manifold3.SphereSides
import Canon.Knot.SplitLink.Sanity
import Canon.Lemmas.Knot.SplitIsotopy
import Canon.Knot.Standard
import Canon.Lemmas.Links3.Knot.SeparatedPoints

/-!
# Tests for split links as subsets

* A subset of `ℝ³` with points inside and outside a round sphere that it does not meet is split.
* A link of `ℝ³` that an isotopy and a ball split (`Knot.Link.IsSplitLink`) is split by a sphere;
  the trivial link with two components is an example.
* Homeomorphisms preserve split links.
* Knots, and all other path connected sets, are not split, nor is the Hopf link.
* A link is split exactly if a sphere separates two of its points.
-/

noncomputable section

namespace Published3.SplitLinkSanity

open Metric Set Topology
open scoped Manifold

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- Homeomorphisms preserve split links. -/
theorem isSplitLink_image (e : M ≃ₜ N) {L : Set M} (h : IsSplitLink L) : IsSplitLink (e '' L) := by
  obtain ⟨c, hc, hL, x, hx, y, hy, hxy⟩ := h
  have hr : (range fun s => e (c (s, 0))) = e '' range fun s => c (s, 0) := range_comp e _
  refine ⟨fun q => e (c q), e.isOpenEmbedding.comp hc, ?_, e x, mem_image_of_mem e hx, e y,
    mem_image_of_mem e hy, fun h => hxy ?_⟩
  · rw [hr]
    exact disjoint_image_of_injective e.injective hL
  · obtain ⟨γ, hγ⟩ := h
    refine ⟨((γ.map e.symm.continuous).cast (e.symm_apply_apply x).symm
      (e.symm_apply_apply y).symm), fun t => ?_⟩
    have h1 := hγ t
    rw [hr] at h1
    exact fun h2 => h1 ⟨_, h2, e.apply_symm_apply _⟩

/-- A path connected set, such as a knot, is not split. -/
theorem not_isSplitLink_of_isPathConnected {L : Set M} (hL : IsPathConnected L) :
    ¬ IsSplitLink L := by
  rintro ⟨c, hc, hLc, x, hx, y, hy, hxy⟩
  exact hxy ((hL.joinedIn x hx y hy).mono hLc.subset_compl_right)

/-- The circle of the plane is not split. -/
theorem not_isSplitLink_unknot : ¬ IsSplitLink Knot.unknot.carrier := by
  refine not_isSplitLink_of_isPathConnected ?_
  have h : Knot.unknot.carrier = range (Knot.unknot 0) := by
    ext x
    simp [Knot.Link.carrier, Unique.exists_iff]
  rw [h]
  exact isPathConnected_range (Knot.unknot.contDiff 0).continuous

/-- A subset of `ℝ³` with points inside and outside a round sphere that it does not meet is
split. -/
theorem isSplitLink_of_sphere {L : Set (EuclideanSpace ℝ (Fin 3))} (p : EuclideanSpace ℝ (Fin 3))
    {r : ℝ} (hr : 0 < r) (hL : Disjoint L (sphere p r)) {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ L) (hy : y ∈ L) (hxp : dist x p < r) (hyp : r < dist y p) : IsSplitLink L := by
  refine ⟨Manifold3.roundCollar p r, Manifold3.isOpenEmbedding_roundCollar p hr, ?_, x, hx, y, hy,
    ?_⟩
  · rwa [Manifold3.range_roundCollar p hr]
  · rw [Manifold3.range_roundCollar p hr]
    rintro ⟨γ, hγ⟩
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge
      (f := fun t => dist (γ t) p) (c := r) (by fun_prop)
      ⟨0, by simpa using hxp.le⟩ ⟨1, by simpa using hyp.le⟩
    exact hγ t ht

/-- A link that an isotopy and a ball split is split by a sphere. -/
theorem isSplitLink_carrier {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsSplitLink) : IsSplitLink L.carrier := by
  obtain ⟨L', p, r, S, hiso, ⟨i, hi⟩, ⟨j, hj⟩, h1, h2⟩ := h
  obtain ⟨φ, hφ⟩ := hiso.exists_homeomorph_image_carrier
  have h3 : IsSplitLink L'.carrier := by
    refine isSplitLink_of_sphere p (dist_nonneg.trans_lt (h1 i hi 0)) ?_
      (mem_iUnion.mpr ⟨i, 0, rfl⟩) (mem_iUnion.mpr ⟨j, 0, rfl⟩) (h1 i hi 0) (h2 j hj 0)
    rw [Set.disjoint_left]
    intro x hx hxp
    obtain ⟨k, t, rfl⟩ := mem_iUnion.mp hx
    by_cases hk : k ∈ S
    · exact (h1 k hk t).ne hxp
    · exact (h2 k hk t).ne' hxp
  rw [← hφ] at h3
  have h4 := isSplitLink_image φ.symm h3
  rwa [← image_comp, φ.symm_comp_self, image_id] at h4

/-- The trivial link with two components is split. -/
theorem isSplitLink_unlink : IsSplitLink (Knot.unlink 2).carrier :=
  isSplitLink_carrier (Knot.SplitLinkSanity.isSplitLink_unlink 2 le_rfl)

/-- The Hopf link is not split: no sphere has its two circles on different sides. -/
theorem not_isSplitLink_hopfLink : ¬ IsSplitLink Knot.hopfLink.carrier := by
  rintro ⟨c, hc, hL, x, hx, y, hy, hxy⟩
  obtain ⟨f, hf, hstay, hf'⟩ := Manifold3.exists_ball_of_not_joinedIn hc
    (Set.disjoint_left.mp hL hx) (Set.disjoint_left.mp hL hy) hxy
  obtain ⟨i, s, rfl⟩ := mem_iUnion.mp hx
  obtain ⟨j, t, rfl⟩ := mem_iUnion.mp hy
  -- a component with a point in the ball lies in the ball
  have hjoin : ∀ k u v, Knot.hopfLink k u ∈ range f → Knot.hopfLink k v ∈ range f := fun k u v =>
    hstay _ _ (((isPathConnected_range (Knot.hopfLink.contDiff k).continuous).joinedIn _ ⟨u, rfl⟩ _
      ⟨v, rfl⟩).mono ((subset_iUnion (fun k => range (Knot.hopfLink k)) k).trans
        hL.subset_compl_right))
  have key : ∀ i j s t, Knot.hopfLink i s ∈ range f → Knot.hopfLink j t ∉ range f → False := by
    intro i j s t hi hj
    have hd : Disjoint (range f) (range (Knot.hopfLink j)) := by
      rw [Set.disjoint_right]
      rintro _ ⟨u, rfl⟩ h
      exact hj (hjoin j u t h)
    have hr : range (Knot.hopfLink i) ⊆ range f := by
      rintro _ ⟨u, rfl⟩
      exact hjoin i s u hi
    have hij : i ≠ j := by
      rintro rfl
      exact hj (hjoin i s t hi)
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 1 ∧ j = 0 ∨ i = 0 ∧ j = 1 := by omega
    · exact Manifold3.not_range_subset_of_winding (Knot.hopfLink.contDiff 1).continuous
        (Knot.hopfLink.periodic 1) Knot.SplitLinkSanity.continuous_circleFunction
        Knot.SplitLinkSanity.mem_range_hopfLink_of_circleFunction_eq_zero
        Knot.SplitLinkSanity.circleFunction_hopfLink_one hf hd hr
    · refine Manifold3.not_range_subset_of_winding (Knot.hopfLink.contDiff 0).continuous
        (Knot.hopfLink.periodic 0) (g := fun p => Knot.SplitLinkSanity.circleFunction
          !₂[1 - p 0, p 2, -p 1]) (r := -1)
        (Knot.SplitLinkSanity.continuous_circleFunction.comp (by fun_prop)) (fun p hp => ?_)
        (fun t => ?_) hf hd hr
      · obtain ⟨u, hu⟩ := Knot.SplitLinkSanity.mem_range_hopfLink_of_circleFunction_eq_zero _ hp
        rw [Knot.hopfLink_apply, Knot.hopfCurve_zero] at hu
        have h0 := congrArg (fun q => q 0) hu
        have h1 := congrArg (fun q => q 1) hu
        have h2 := congrArg (fun q => q 2) hu
        simp [Knot.unknotCurve] at h0 h1 h2
        refine ⟨Real.pi - u, ?_⟩
        rw [Knot.hopfLink_apply, Knot.hopfCurve_one]
        ext k
        fin_cases k
        · simp [Knot.xzCircle, h0]
        · simp [Knot.xzCircle, h2]
        · simp [Knot.xzCircle, h1]
      · rw [Knot.hopfLink_apply, Knot.hopfCurve_zero, Complex.exp_mul_I]
        have h1 : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
        apply Complex.ext
        · simp [Knot.SplitLinkSanity.circleFunction, Knot.unknotCurve, Real.sqrt_sq h1,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        · simp [Knot.SplitLinkSanity.circleFunction, Knot.unknotCurve,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rcases hf' with h | h
  · exact key i j s t h.1 h.2
  · exact key j i t s h.1 h.2

/-- A link is split exactly if a sphere in its complement separates two of its points. -/
theorem isSplitLink_iff_exists_areSeparated (L : Set M) :
    IsSplitLink L ↔ ∃ x ∈ L, ∃ y ∈ L, Published2.SplittingSphere.AreSeparated L {x} {y} :=
  isSplitLink_iff_areSeparated L

end Published3.SplitLinkSanity

end
