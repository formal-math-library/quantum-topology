import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsClass

/-!
# The round pants as a decorated cobordism

The round pants with their arcs and coupon are a decorated cobordism of weight zero from
`Ŝ_k ⊔ Ŝ_l` to `Ŝ_(k+l)`; they are connected and their bands are parallel to the plane.

## Main definitions

* `Canon.RoundPants.cobordism k l r`.
-/

noncomputable section

open CategoryTheory Set Metric Module Function Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

/-- The pants are connected: every point joins horizontally to the large sphere. -/
theorem isPreconnected_region : IsPreconnected region := by
  have hS : IsPreconnected (sphere (0 : EuclideanSpace ℝ (Fin 3)) 4) :=
    isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 4
  refine isPreconnected_of_forall (planePoint 0 4) fun v hv ↦ ?_
  obtain ⟨hn, hl, hr⟩ := mem_region.1 hv
  set w : ℝ := Real.sqrt (16 - v 0 ^ 2 - v 2 ^ 2) with hw
  have hN : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := fun u ↦ by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hv1 : v 1 ^ 2 ≤ 16 - v 0 ^ 2 - v 2 ^ 2 := by nlinarith [hN v, norm_nonneg v]
  have hw2 : w ^ 2 = 16 - v 0 ^ 2 - v 2 ^ 2 := Real.sq_sqrt (by nlinarith)
  have habs : |v 1| ≤ w := Real.abs_le_sqrt hv1
  set c : ℝ := if 0 ≤ v 1 then w else -w with hc
  have hbetween : ∀ u ∈ uIcc (v 1) c, v 1 ^ 2 ≤ u ^ 2 ∧ u ^ 2 ≤ w ^ 2 := fun u hu ↦ by
    rcases le_or_gt 0 (v 1) with h | h
    · rw [hc, if_pos h, uIcc_of_le (by linarith [(abs_le.1 habs).2])] at hu
      exact ⟨by nlinarith [hu.1], by nlinarith [hu.1, hu.2]⟩
    · rw [hc, if_neg (not_le.2 h), uIcc_of_ge (by linarith [(abs_le.1 habs).1])] at hu
      exact ⟨by nlinarith [hu.2], by nlinarith [hu.1, hu.2]⟩
  let p : ℝ → EuclideanSpace ℝ (Fin 3) := fun u ↦ !₂[v 0, u, v 2]
  have hpv : p (v 1) = v := by ext j; fin_cases j <;> simp [p]
  have hpc : p c ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 4 := by
    have h : ‖p c‖ ^ 2 = 4 ^ 2 := by
      rw [hN]
      simp [p, hc]
      linarith
    exact mem_sphere_zero_iff_norm.2
      ((sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 h)
  have hsub : sphere (0 : EuclideanSpace ℝ (Fin 3)) 4 ⊆ region := fun u hu ↦ by
    rw [mem_sphere_zero_iff_norm] at hu
    have h1 := norm_le_insert' u leftCentre
    have h2 := norm_le_insert' u rightCentre
    exact mem_region.2 ⟨hu.le, by linarith [norm_leftCentre], by linarith [norm_rightCentre]⟩
  refine ⟨sphere 0 4 ∪ p '' uIcc (v 1) c, union_subset hsub ?_, Or.inl ?_,
    Or.inr ⟨v 1, left_mem_uIcc, hpv⟩, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨hu1, hu2⟩ := hbetween u hu
    have el := norm_sq_sub_leftCentre v
    have er := norm_sq_sub_rightCentre v
    have el' := norm_sq_sub_leftCentre (p u)
    have er' := norm_sq_sub_rightCentre (p u)
    have e' := hN (p u)
    simp [p] at el' er' e'
    refine mem_region.2 ⟨?_, ?_, ?_⟩
    · refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
      linarith
    · refine hl.trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_)
      linarith
    · refine hr.trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_)
      linarith
  · rw [mem_sphere_zero_iff_norm]
    have h : ‖planePoint 0 4‖ ^ 2 = 4 ^ 2 := by rw [norm_sq_planePoint]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 h
  · refine IsPreconnected.union (p c) hpc ⟨c, right_mem_uIcc, rfl⟩ hS
      (isPreconnected_uIcc.image _ (Continuous.continuousOn ?_))
    show Continuous fun u : ℝ ↦ (!₂[v 0, u, v 2] : EuclideanSpace ℝ (Fin 3))
    fun_prop

variable (k l : ℤ) (r : ℕ) [r.AtLeastTwo]

/-- The round pants with their graph, of weight zero. -/
@[reducible]
def cobordism : DecoratedCobordism (source k l r) (target k l r) where
  bordism := bordism
  weight := 0
  graph := graph k l r
  endEquiv := endEquiv k l r
  isMarkedEnd := isMarkedEnd_endEquiv k l r
  image_inter_boundary := image_inter_boundary k l r
  omega := omega k l r
  omega_inFace := omega_inFace k l r
  omega_outFace := omega_outFace k l r
  omega_meridian := omega_meridian k l r
  admissible x _ := by
    refine Or.inl ⟨Sum.inr ⟨0, List.length_pos_of_mem ((mem_slots k l).2 one_ne_zero :
      (0 : Fin 6) ∈ slots k l)⟩, ?_, ?_⟩
    · have h := UnrolledWeightModule.projective_highestWeightModule_of_mul (r := r) 0
      rw [Int.cast_zero, zero_mul] at h
      exact h
    · have : PreconnectedSpace domain.Space := Subtype.preconnectedSpace isPreconnected_region
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      trivial

/-- The bands are parallel to the plane, to the left of the arcs. -/
theorem band_planar (e : (graph k l r).Strand) (t : ℝ) (ht : t ∈ (graph k l r).domain e) :
    ∃ a : ℝ, 0 < a ∧
      differential (collarModel 2) (𝓡 3) domain.val ((graph k l r).curve e t) 
        ((graph k l r).band e t).2 =
        a • planeFraming
          (differential (collarModel 2) (𝓡 3) domain.val ((graph k l r).curve e t)
            ((graph k l r).velocity e t)) := by
  rcases e with e | e
  · exact e.elim0
  refine ⟨bandScale (slot k l e) t, bandScale_pos _ ht, ?_⟩
  refine (differential_val_band (offset_mem k l) ht).trans ?_
  exact congrArg (fun v ↦ bandScale (slot k l e) t • planeFraming v)
    (differential_val_velocity (offset_mem k l) ht).symm

end Canon.RoundPants
