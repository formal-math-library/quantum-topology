import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscChart
import Canon.Other.Proofs.Lemmas.Topology.PlaneLifts

/-!
# A meridian disc as a flat plane

An open disc embedded smoothly as a closed subset of an open set of space, read on the plane, is
flat: every compact set meets it inside the middle level of a product neighbourhood. So its lifts
to the universal covering each have two sides.
-/

noncomputable section

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon.DiscLifts

variable {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} {d : openUnitDisc → U}

/-- A map of the open disc read on the plane. -/
def planeMap (hd : Continuous d) : C(EuclideanSpace ℝ (Fin 2), U) :=
  ⟨d ∘ DiscChart.squeeze, hd.comp DiscChart.contMDiff_squeeze.continuous⟩

/-- A closed embedding of the disc is one of the plane. -/
theorem isClosedEmbedding_planeMap (hd : IsClosedEmbedding d) :
    IsClosedEmbedding (planeMap hd.continuous) :=
  hd.comp ⟨DiscChart.isEmbedding_squeeze.1, by
    rw [DiscChart.isEmbedding_squeeze.2.range_eq]
    exact isClosed_univ⟩

/-- The range of the map of the plane is that of the disc. -/
theorem range_planeMap (hd : Continuous d) : range (planeMap hd) = range d :=
  DiscChart.isEmbedding_squeeze.2.range_comp d

/-- A smooth closed embedded disc is flat. -/
theorem isFlat_planeMap (hd : ContMDiff (𝓡 2) (𝓡 3) ∞ d)
    (himm : ∀ x, Function.Injective (mfderiv (𝓡 2) (𝓡 3) d x)) (hemb : IsClosedEmbedding d) :
    PlaneLifts.IsFlat (planeMap hd.continuous) := by
  intro K hK
  have hf := isClosedEmbedding_planeMap hemb
  set f := planeMap hd.continuous
  obtain ⟨r, hr⟩ := (hf.isCompact_preimage hK).isBounded.subset_closedBall 0
  set k : ℝ := max r 0 + 1
  have hk : 0 < k := by positivity
  have hfs : ContDiff ℝ ∞ fun x => (f x : EuclideanSpace ℝ (Fin 3)) :=
    (contMDiff_subtype_val.comp (hd.comp DiscChart.contMDiff_squeeze)).contDiff
  obtain ⟨φ, hφ, hφ0⟩ := DiscThickening.exists_isPositiveEmbedding
    (f := fun x => (f (k • x) : EuclideanSpace ℝ (Fin 3))) (U := U)
    (hfs.comp (contDiff_const_smul k))
    (fun a _ b _ h => smul_right_injective _ hk.ne' (hf.injective (Subtype.ext h)))
    (fun w _ => by
      have h : HasFDerivAt (fun x => (f (k • x) : EuclideanSpace ℝ (Fin 3)))
          ((fderiv ℝ (fun x => (f x : EuclideanSpace ℝ (Fin 3))) (k • w)).comp
            (k • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) w :=
        (hfs.differentiable (by simp) _).hasFDerivAt.comp w ((hasFDerivAt_id w).const_smul k)
      rw [h.fderiv]
      exact (DiscChart.injective_fderiv_disc hd himm _).comp fun a b h =>
        smul_right_injective _ hk.ne' (by simpa using h))
    fun w _ => (f _).2
  obtain ⟨β, hβeq⟩ : ∃ β, OpenPartialHomeomorph.univUnitBall (E := EuclideanSpace ℝ (Fin 2)) = β :=
    ⟨_, rfl⟩
  have hβ : Continuous fun y : EuclideanSpace ℝ (Fin 2) => β y :=
    hβeq ▸ (OpenPartialHomeomorph.contDiff_univUnitBall (n := 0)).continuous
  set c : ℝ := (max r 0 + 1 / 2) / k
  have hc : closedBall (0 : EuclideanSpace ℝ (Fin 2)) c ⊆ β.target := by
    rw [← hβeq, OpenPartialHomeomorph.univUnitBall_target]
    exact closedBall_subset_ball ((div_lt_one hk).2 (by simp only [k]; linarith))
  refine ⟨φ ∘ DiscThickening.splitting.symm, ⟨fun y => k • β y, hβ.const_smul k⟩,
    β.symm '' closedBall 0 c,
    hφ.1.comp DiscThickening.splitting.symm.toHomeomorph.isOpenEmbedding,
    (isCompact_closedBall _ _).image_of_continuousOn (β.continuousOn_symm.mono hc),
    fun y => Subtype.ext ?_, fun x hx => ?_⟩
  · refine (hφ0 _ (by simp [DiscThickening.splitting])).trans ?_
    simp only [ContinuousMap.coe_mk]
    congr 3
    rw [hβeq]
    exact congrArg β (by ext i; fin_cases i <;> simp [DiscThickening.splitting])
  · have hxk : ‖k⁻¹ • x‖ < c := by
      have : ‖x‖ ≤ max r 0 := (mem_closedBall_zero_iff.1 (hr hx)).trans (le_max_left _ _)
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hk, inv_mul_eq_div]
      exact div_lt_div_of_pos_right (by linarith) hk
    have ht : k⁻¹ • x ∈ β.target := hc (mem_closedBall_zero_iff.2 hxk.le)
    have hval : β (β.symm (k⁻¹ • x)) = k⁻¹ • x := β.right_inv ht
    have hsub : (fun y => β y) ⁻¹' ball 0 c ⊆ β.symm '' closedBall 0 c := by
      intro y (hy : β y ∈ ball 0 c)
      refine ⟨β y, ball_subset_closedBall hy, β.left_inv ?_⟩
      rw [← hβeq, OpenPartialHomeomorph.univUnitBall_source]
      exact mem_univ y
    have hmem : β.symm (k⁻¹ • x) ∈ (fun y => β y) ⁻¹' ball 0 c := by
      rw [mem_preimage, hval]
      exact mem_ball_zero_iff.2 hxk
    refine ⟨β.symm (k⁻¹ • x), interior_maximal hsub (isOpen_ball.preimage hβ) hmem, ?_⟩
    rw [ContinuousMap.coe_mk]
    show k • β (β.symm (k⁻¹ • x)) = x
    rw [hval, smul_smul, mul_inv_cancel₀ hk.ne', one_smul]

end Canon.DiscLifts
