/-
Every mapping class of a connected surface has a representative fixing a given point.
-/
import Canon.Lemmas.Surface.Homogeneous
import Canon.Surface.NielsenThurstonTypes.Proofs.SmallTypes.StageOrientation

/-!
# A representative fixing a point

On a connected surface any point is carried to any other by a homeomorphism isotopic to the
identity: inside an embedded plane the push of the centre to a point of the open unit disc runs
through the pushes to the points of the radius.  So every mapping class has a representative
fixing a given point.

## Main results

* `Surface.exists_isotopicThrough_map_eq`: pushing one point to another by an isotopy.
* `Surface.exists_mk_eq_apply_eq_self`: a representative fixing a given point.
-/

open Set Filter Topology
open scoped Manifold unitInterval

noncomputable section

namespace Surface

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- Inside an embedded plane the centre is pushed to any point of the open unit disc by an
isotopy. -/
theorem exists_isotopicThrough_push {ι : EuclideanSpace ℝ (Fin 2) → M} (hι : IsOpenEmbedding ι)
    {b : EuclideanSpace ℝ (Fin 2)} (hb : ‖b‖ < 1) :
    ∃ h : M ≃ₜ M, h (ι 0) = ι b ∧ Homeomorph.IsotopicThrough ⊤ h 1 := by
  have hlt : ∀ t : I, ‖((1 - (t : ℝ)) • b)‖ < 1 := fun t => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 t.2.2)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg b) (by linarith [t.2.1])) hb
  let a : I → EuclideanSpace ℝ (Fin 2) := fun t => (1 - (t : ℝ)) • b
  have hfix : ∀ t (x : EuclideanSpace ℝ (Fin 2)),
      x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      pushHomeomorph (a t) (hlt t) x = x := by
    intro t x hx
    rw [mem_closedBall_zero_iff, not_le] at hx
    rw [pushHomeomorph_apply, pushMap_of_one_le_norm _ hx.le]
  let k : I → M ≃ₜ M := fun t => transplantHomeomorph hι (pushHomeomorph (a t) (hlt t))
    (isCompact_closedBall 0 1) (hfix t)
  have hK : IsClosed (ι '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ((isCompact_closedBall _ _).image hι.continuous).isClosed
  have hc : Continuous fun q : I × M => k q.1 q.2 := by
    refine continuous_iff_continuousAt.2 ?_
    rintro ⟨t, m⟩
    by_cases hm : m ∈ range ι
    · obtain ⟨x, rfl⟩ := hm
      refine ((IsOpenEmbedding.id.prodMap hι).continuousAt_iff (x := (t, x))).1 ?_
      refine ((hι.continuous.comp (?_ : Continuous fun q : I × EuclideanSpace ℝ (Fin 2) =>
        pushMap (a q.1) q.2)).congr fun q => ?_).continuousAt
      · simp only [pushMap, a]
        fun_prop
      · exact (transplantHomeomorph_apply hι _ _ (hfix q.1) q.2).symm
    · have hev : ∀ᶠ q : I × M in 𝓝 (t, m), q.2 ∉ ι '' Metric.closedBall 0 1 :=
        continuous_snd.continuousAt.preimage_mem_nhds
          (hK.isOpen_compl.mem_nhds fun h => hm (image_subset_range _ _ h))
      refine continuous_snd.continuousAt.congr ?_
      filter_upwards [hev] with q hq
      exact (transplantHomeomorph_of_notMem hι _ _ (hfix q.1) hq).symm
  have hcoe : ∀ t x, k t (ι x) = ι (pushMap (a t) x) := fun t x =>
    transplantHomeomorph_apply hι _ _ (hfix t) x
  refine ⟨k 0, ?_, Homeomorph.isotopicThrough_iff.2 ⟨⟨fun q => k q.1 q.2, hc⟩, fun x => rfl,
    fun x => ?_, fun t => ⟨k t, Subgroup.mem_top _, fun x => rfl⟩⟩⟩
  · rw [hcoe, pushMap_zero]
    simp [a]
  · change k 1 x = x
    by_cases hx : x ∈ range ι
    · obtain ⟨y, rfl⟩ := hx
      rw [hcoe]
      simp [a, pushMap]
    · exact transplantHomeomorph_of_notMem hι _ _ (hfix 1) fun h => hx (image_subset_range _ _ h)

/-- On a connected surface any point is carried to any other by a homeomorphism isotopic to the
identity. -/
theorem exists_isotopicThrough_map_eq [ConnectedSpace M] (hM : ∀ x : M, IsPlanarAt x) (x y : M) :
    ∃ h : M ≃ₜ M, h x = y ∧ Homeomorph.IsotopicThrough ⊤ h 1 := by
  refine isPreconnected_univ.induction₂
    (fun u v : M => ∃ h : M ≃ₜ M, h u = v ∧ Homeomorph.IsotopicThrough ⊤ h 1)
    (fun u _ => mem_nhdsWithin_of_mem_nhds ?_) (fun u v w _ _ _ h₁ h₂ => ?_)
    (fun u v _ _ h₁ => ?_) (mem_univ x) (mem_univ y)
  · obtain ⟨e, he, he0⟩ := (hM u).exists_isOpenEmbedding
    refine mem_of_superset ((he.isOpenMap _ Metric.isOpen_ball).mem_nhds
      ⟨0, Metric.mem_ball_self one_pos, he0⟩) ?_
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨h, h1, h2⟩ := exists_isotopicThrough_push he (mem_ball_zero_iff.1 hb)
    exact ⟨h, he0 ▸ h1, h2⟩
  · obtain ⟨a, rfl, ha⟩ := h₁
    obtain ⟨b, rfl, hb⟩ := h₂
    exact ⟨b * a, rfl, hb.mul_one ha⟩
  · obtain ⟨a, rfl, ha⟩ := h₁
    exact ⟨a⁻¹, a.symm_apply_apply u, ha.inv_one⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S}

/-- Every mapping class of a connected Hausdorff surface has a representative fixing a given
point. -/
theorem exists_mk_eq_apply_eq_self [T2Space S] [ConnectedSpace S]
    (f : HomeoMod o (∅ : Set S)) (x : S) :
    ∃ φ : homeoGroup o (∅ : Set S),
      (QuotientGroup.mk φ : HomeoMod o (∅ : Set S)) = f ∧ φ.1 x = x := by
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective f
  obtain ⟨h, hx, hh⟩ := exists_isotopicThrough_map_eq
    (fun y : S => ⟨chartAt (EuclideanSpace ℝ (Fin 2)) y, mem_chart_source _ y⟩) (φ.1 x) x
  have hiso : Homeomorph.IsotopicThrough ⊤ φ.1 (h * φ.1) := by
    simpa using hh.symm.mul (Homeomorph.IsotopicThrough.refl (Subgroup.mem_top φ.1))
  obtain ⟨hmem, hclass⟩ := exists_mem_homeoGroup_of_isotopic φ hiso
  exact ⟨⟨h * φ.1, hmem⟩, hclass, hx⟩

end Surface

end
