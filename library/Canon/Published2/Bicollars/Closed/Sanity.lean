/-
Tests for closed bicollars.
-/
import Canon.Manifold3.TwoSided
import Canon.Published2.Bicollars.Closed
import Canon.Topology.ThreeManifold.TwoSided
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.ProjIcc

/-!
# Tests for closed bicollars

* The zero level of a product `ℝ × Y` has a closed bicollar relative to `ℝ × B'` for each subset
  `B'` of `Y`; for `Y = [0, 1]` and its ends `B'` this is an arc across a strip, relative to the
  edges.
* The end of a half-line has none: its neighbourhoods lie on one side.
* A closed bicollar of `S` is a neighbourhood of `S`.
* A subset with a closed bicollar is two-sided in the sense of `ContinuousMap.IsTwoSided`.
* A compact subset of a Hausdorff space has a closed bicollar relative to `B` exactly if it is
  two-sided relative to `B` in the sense of `Manifold3.IsTwoSidedRel`.
-/

namespace Published2.ClosedBicollarSanity

open Set Topology Bicollars
open scoped NNReal

variable {X : Type*} [TopologicalSpace X] {B S : Set X} {c : S × Icc (-1 : ℝ) 1 → X}

/-- The zero level of a product has a closed bicollar relative to each vertical subset. -/
theorem isClosedBicollar_product {Y : Type*} [TopologicalSpace Y] (B' : Set Y) :
    IsClosedBicollar (univ ×ˢ B') ({0} ×ˢ univ : Set (ℝ × Y)) fun p => (p.2, p.1.1.2) := by
  have h1 : (-1 : ℝ) ≤ 1 := by norm_num
  refine ⟨⟨Function.LeftInverse.isEmbedding
    (f := fun q : ℝ × Y => (⟨(0, q.2), rfl, mem_univ _⟩, projIcc (-1) 1 h1 q.1)) (fun p => ?_) ?_ ?_,
      ?_⟩, ?_, fun p t ht => Prod.ext (ht.trans p.2.1.symm) rfl, by simp⟩
  · exact Prod.ext (Subtype.ext (Prod.ext p.1.2.1.symm rfl)) (projIcc_val h1 p.2)
  · exact Continuous.prodMk (by fun_prop) (continuous_projIcc.comp continuous_fst)
  · fun_prop
  · convert isClosed_Icc.preimage (continuous_fst (X := ℝ) (Y := Y)) using 1
    exact Subset.antisymm (range_subset_iff.2 fun p => p.2.2)
      fun q hq => ⟨(⟨(0, q.2), rfl, trivial⟩, ⟨q.1, hq⟩), rfl⟩
  · convert (isOpen_lt continuous_abs continuous_const).preimage (continuous_fst (X := ℝ) (Y := Y))
      using 1
    exact Subset.antisymm (image_subset_iff.2 fun p hp => hp) fun q hq =>
      ⟨(⟨(0, q.2), rfl, trivial⟩, ⟨q.1, (abs_lt.1 hq).1.le, (abs_lt.1 hq).2.le⟩), hq, rfl⟩

/-- The end of a half-line has no closed bicollar. -/
theorem not_isClosedBicollar_end (B : Set ℝ≥0) (c : ({0} : Set ℝ≥0) × Icc (-1 : ℝ) 1 → ℝ≥0) :
    ¬ IsClosedBicollar B {0} c := by
  intro h
  have h1 : (-1 : ℝ) ≤ 1 := by norm_num
  let f : ℝ → ℝ≥0 := fun t => c (⟨0, rfl⟩, projIcc (-1) 1 h1 t)
  have h2 : Continuous f :=
    h.isClosedEmbedding.continuous.comp (continuous_const.prodMk continuous_projIcc)
  have h3 : InjOn f (Icc (-1) 1) := fun s hs t ht hst => by
    have h4 := congrArg (fun p => (p.2 : ℝ)) (h.isClosedEmbedding.injective hst)
    simpa [projIcc_of_mem h1 hs, projIcc_of_mem h1 ht] using h4
  have h5 : f 0 = 0 := h.apply_zero _ _ (by simp [projIcc_of_mem h1 (show (0 : ℝ) ∈ Icc (-1) 1 by simp)])
  rcases h2.continuousOn.strictMonoOn_of_injOn_Icc' h1 h3 with h6 | h6
  · exact not_lt_zero (h5 ▸ h6 (left_mem_Icc.2 h1) (show (0 : ℝ) ∈ Icc (-1) 1 by simp) (by norm_num))
  · exact not_lt_zero (h5 ▸ h6 (show (0 : ℝ) ∈ Icc (-1) 1 by simp) (right_mem_Icc.2 h1) (by norm_num))

/-- A closed bicollar of `S` is a neighbourhood of `S`. -/
theorem range_mem_nhdsSet (h : IsClosedBicollar B S c) : range c ∈ 𝓝ˢ S :=
  Filter.mem_of_superset (h.isOpen_image.mem_nhdsSet.2 fun x hx =>
    ⟨(⟨x, hx⟩, ⟨0, by simp⟩), by simp, h.apply_zero _ _ rfl⟩) (image_subset_range _ _)

/-- A subset with a closed bicollar is closed and has an open bicollar. -/
theorem isTwoSided (h : IsClosedBicollar B S c) :
    ContinuousMap.IsTwoSided (⟨Subtype.val, continuous_subtype_val⟩ : C(S, X)) := by
  have h1 : IsClosed S := by
    convert h.isClosedEmbedding.isClosedMap {p | (p.2 : ℝ) = 0}
      (isClosed_eq (by fun_prop) continuous_const)
    exact Subset.antisymm (fun x hx => ⟨(⟨x, hx⟩, ⟨0, by simp⟩), rfl, h.apply_zero _ _ rfl⟩)
      fun _ ⟨p, hp, hx⟩ => mem_of_eq_of_mem (hx.symm.trans (h.apply_zero p.1 p.2 hp)) p.1.2
  have h2 : ∀ t : ℝ, |(Homeomorph.unitBall t : ℝ)| < 1 := fun t =>
    mem_ball_zero_iff.1 (Homeomorph.unitBall t).2
  have h3 := (IsEmbedding.subtypeVal.comp (Homeomorph.unitBall (E := ℝ)).isEmbedding).codRestrict
    (Icc (-1) 1) fun t => ⟨(abs_lt.1 (h2 t)).1.le, (abs_lt.1 (h2 t)).2.le⟩
  have h4 := h.isClosedEmbedding.isEmbedding.comp (IsEmbedding.id.prodMap h3)
  refine ⟨h1.isClosedEmbedding_subtypeVal, ⟨⟨⟨_, h4.continuous⟩, ⟨h4, ?_⟩, fun x =>
    h.apply_zero x _ Homeomorph.coe_unitBall_apply_zero⟩⟩⟩
  convert h.isOpen_image
  refine Subset.antisymm (range_subset_iff.2 fun p => ⟨_, h2 p.2, rfl⟩)
    (image_subset_iff.2 fun p hp => ?_)
  obtain ⟨t, ht⟩ := Homeomorph.unitBall.surjective ⟨(p.2 : ℝ), mem_ball_zero_iff.2 hp⟩
  have h5 : (Homeomorph.unitBall t : ℝ) = p.2 := congrArg Subtype.val ht
  exact ⟨(p.1, t), congrArg c (Prod.ext rfl (Subtype.ext h5))⟩

/-- For compact subsets of Hausdorff spaces, closed bicollars are the two-sided neighbourhoods of
the library, up to shrinking. -/
theorem exists_isClosedBicollar_iff [T2Space X] (hS : IsCompact S) :
    (∃ c, IsClosedBicollar B S c) ↔ Manifold3.IsTwoSidedRel B S := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  refine ⟨fun ⟨c, h⟩ => ⟨c, h.isClosedEmbedding.isEmbedding, h.apply_zero, range_mem_nhdsSet h, ?_⟩,
    fun ⟨h, h1, h2, h3, h4⟩ => ?_⟩
  · exact Subset.antisymm (fun _ ⟨p, hp, hx⟩ => ⟨⟨p, hx⟩, hx ▸ (h.mem_iff _ _).2 hp⟩)
      fun _ ⟨⟨p, hp⟩, hx⟩ => ⟨p, (h.mem_iff _ _).1 (hp ▸ hx), hp⟩
  · have : CompactSpace S := isCompact_iff_compactSpace.1 hS
    obtain ⟨U, hU, hSU, hUh⟩ := mem_nhdsSet_iff_exists.1 h3
    obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma (isCompact_univ (X := S))
      (isCompact_singleton (x := (⟨0, h0⟩ : Icc (-1 : ℝ) 1))) (hU.preimage h1.continuous)
      fun p hp => hSU (mem_of_eq_of_mem (h2 p.1 p.2 (congrArg Subtype.val hp.2)) p.1.2)
    obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv _ (h0v rfl)
    obtain ⟨δ, hδ, hδε⟩ := exists_between (lt_min hε one_pos)
    obtain ⟨hδε, hδ1⟩ := lt_min_iff.1 hδε
    have h5 : ∀ t : Icc (-1 : ℝ) 1, |δ * t| ≤ δ := fun t => by
      rw [abs_mul, abs_of_pos hδ]
      exact mul_le_of_le_one_right hδ.le (abs_le.2 t.2)
    let w : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1 := fun t => ⟨δ * t, abs_le.1 ((h5 t).trans hδ1.le)⟩
    have hw : Continuous w := by fun_prop
    refine ⟨fun p => h (p.1, w p.2), Continuous.isClosedEmbedding (by fun_prop) fun p q hpq => ?_, ?_,
      fun x t ht => h2 x _ (by simp [w, ht]), fun x t => ⟨fun hB => ?_, fun hB => ?_⟩⟩
    · obtain ⟨h6, h7⟩ := Prod.ext_iff.1 (h1.injective hpq)
      exact Prod.ext h6 (Subtype.ext (mul_left_cancel₀ hδ.ne' (congrArg Subtype.val h7)))
    · obtain ⟨V, hV, hVh⟩ := h1.isInducing.isOpen_iff.1
        (isOpen_lt (f := fun p : S × Icc (-1 : ℝ) 1 => |(p.2 : ℝ)|) (g := fun _ => δ) (by fun_prop)
          continuous_const)
      convert hV.inter hU
      refine Subset.antisymm (image_subset_iff.2 fun p hp => ⟨hVh.symm.subset ?_,
        huv ⟨hu trivial, hεv ?_⟩⟩) fun x ⟨hx, hxU⟩ => ?_
      · exact (abs_mul δ _).trans_lt (by rw [abs_of_pos hδ]; exact mul_lt_of_lt_one_right hδ hp)
      · exact (by simpa [w, Subtype.dist_eq] using (h5 p.2).trans_lt hδε)
      · obtain ⟨p, rfl⟩ := hUh hxU
        have h6 : |(p.2 : ℝ) / δ| < 1 := by
          rw [abs_div, abs_of_pos hδ, div_lt_one hδ]
          exact hVh.subset hx
        exact ⟨(p.1, ⟨p.2 / δ, abs_le.1 h6.le⟩), h6,
          congrArg h (Prod.ext rfl (Subtype.ext (mul_div_cancel₀ _ hδ.ne')))⟩
    · obtain ⟨p, hp, hpx⟩ := h4.symm.subset ⟨mem_range_self _, hB⟩
      exact mem_of_eq_of_mem (congrArg (fun q => (q.1 : X)) (h1.injective hpx)).symm hp
    · exact (h4.subset ⟨(x, w t), hB, rfl⟩).2

end Published2.ClosedBicollarSanity
