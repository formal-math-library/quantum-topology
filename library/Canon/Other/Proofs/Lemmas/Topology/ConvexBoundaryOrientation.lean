import Canon.Other.Proofs.Lemmas.Manifold.LocalDegree
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Orientation read on the boundary of a convex body

An injective map of a compact convex body whose boundary values can be slid inside the boundary
to those of an affine automorphism has at interior points the class of the linear part of that
automorphism: the small spheres grow radially to the boundary.
-/

noncomputable section

open Filter Topology Metric Set Bornology

namespace Canon

variable {n : ℕ}

/-- The class at an interior point `c` of an injective map of a compact convex body that on the
boundary is a slide away from the affine automorphism `z ↦ A z + a` is the class of `A`. -/
theorem hasLocalClass_linearSphereClass_of_segment {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex ℝ K) (hKc : IsCompact K) {c : EuclideanSpace ℝ (Fin n)} (hc : c ∈ interior K)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContinuousOn f K)
    (hfi : InjOn f K) (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n)) (hfc : f c ∈ interior K) (hAc : A c + a ∈ interior K)
    (hseg : ∀ z ∈ frontier K, segment ℝ (f z) (A z + a) ⊆ frontier K) :
    HasLocalClass f c (linearSphereClass A) := by
  set s : Set (EuclideanSpace ℝ (Fin n)) := (fun v => c + v) ⁻¹' K with hs
  have hs₀ : s ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      (by simpa using mem_interior_iff_mem_nhds.1 hc)
  have hsc : Convex ℝ s := hK.translate_preimage_left c |> fun h => by
    simpa [hs, add_comm] using h
  have hsb : IsVonNBounded ℝ s :=
    NormedSpace.isVonNBounded_iff ℝ |>.2 (((Homeomorph.addLeft c).isCompact_preimage).2
      hKc).isBounded
  let S := sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let ρ : S → ℝ := fun u => (gauge s (u : EuclideanSpace ℝ (Fin n)))⁻¹
  have hgpos : ∀ u : S, 0 < gauge s (u : EuclideanSpace ℝ (Fin n)) := fun u =>
    (gauge_pos (absorbent_nhds_zero hs₀) hsb).2 (ne_of_mem_sphere u.2 one_ne_zero)
  have hρ : ∀ u, 0 < ρ u := fun u => inv_pos.2 (hgpos u)
  have hρc : Continuous ρ :=
    ((continuous_gauge hsc hs₀).comp continuous_subtype_val).inv₀ fun u => (hgpos u).ne'
  let b : S → EuclideanSpace ℝ (Fin n) := fun u => c + ρ u • (u : EuclideanSpace ℝ (Fin n))
  have hbc : Continuous b := continuous_const.add (hρc.smul continuous_subtype_val)
  have hb : ∀ u, b u ∈ frontier K := fun u => by
    have h : ρ u • (u : EuclideanSpace ℝ (Fin n)) ∈ frontier s := by
      refine (gauge_eq_one_iff_mem_frontier hsc hs₀).1 ?_
      rw [gauge_smul_of_nonneg (hρ u).le, smul_eq_mul]
      exact inv_mul_cancel₀ (hgpos u).ne'
    rw [hs, show (fun v => c + v) = Homeomorph.addLeft c from rfl,
      ← (Homeomorph.addLeft c).preimage_frontier] at h
    exact h
  have hbK : ∀ u, b u ∈ K := fun u => hKc.isClosed.frontier_subset (hb u)
  obtain ⟨R, hR, hRK⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hc)
  obtain ⟨G, hG⟩ := exists_sphereMap (hf.mono hRK) (hfi.mono hRK) ⟨hR, le_rfl⟩
  refine (hasLocalClass_of_injOn hR (hf.mono hRK) (hfi.mono hRK) hG).of_homotopic ?_
  have hcK : c ∈ K := interior_subset hc
  have hne : ∀ {x y}, x ∈ frontier K → y ∈ interior K → x - y ≠ 0 := fun hx hy h =>
    hx.2 (sub_eq_zero.1 h ▸ hy)
  let F₁ : C(S, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0}) :=
    ⟨fun u => ⟨f (b u) - f c, hne (hseg _ (hb u) (left_mem_segment ℝ _ _)) hfc⟩,
      ((hf.comp_continuous hbc hbK).sub continuous_const).subtype_mk _⟩
  let F₂ : C(S, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0}) :=
    ⟨fun u => ⟨A (b u) + a - f c, hne (hseg _ (hb u) (right_mem_segment ℝ _ _)) hfc⟩,
      (((A.continuous.comp hbc).add continuous_const).sub continuous_const).subtype_mk _⟩
  let F₃ : C(S, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0}) :=
    ⟨fun u => ⟨A (b u) + a - (A c + a), hne (hseg _ (hb u) (right_mem_segment ℝ _ _)) hAc⟩,
      (((A.continuous.comp hbc).add continuous_const).sub continuous_const).subtype_mk _⟩
  -- grow the sphere to the boundary
  have h₁ : G.Homotopic F₁ := by
    let P : ℝ → S → EuclideanSpace ℝ (Fin n) := fun t u =>
      c + ((1 - t) * R + t * ρ u) • (u : EuclideanSpace ℝ (Fin n))
    have hP : ∀ (t : unitInterval) u, P t u ∈ K := fun t u => by
      have := hK (hRK (add_smul_mem_closedBall (p := c) u hR.le le_rfl)) (hbK u)
        (show (0 : ℝ) ≤ 1 - t by linarith [t.2.2]) t.2.1 (sub_add_cancel _ _)
      convert this using 1
      simp only [P, b, smul_add, smul_smul, add_smul, sub_smul, one_smul]
      abel
    refine homotopic_of_family (fun t u => f (P t u) - f c) ?_ (fun t u h => ?_)
      (fun u => by simp [P, hG]) (fun u => by simp [P, F₁, b])
    · exact (hf.comp_continuous (f := fun x : unitInterval × S => P x.1 x.2)
        (by fun_prop) fun x => hP x.1 x.2).sub continuous_const
    · refine add_smul_ne u ?_ c (hfi (hP t u) hcK (sub_eq_zero.1 h))
      rcases eq_or_lt_of_le t.2.1 with ht | ht
      · simp [← ht, hR]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [t.2.2]) hR.le)
          (mul_pos ht (hρ u))
  -- slide along the boundary
  have h₂ : F₁.Homotopic F₂ := by
    refine homotopic_of_family (fun t u => (1 - t) • f (b u) + t • (A (b u) + a) - f c) ?_
      (fun t u => hne (hseg _ (hb u) ⟨1 - t, t, by linarith [t.2.2], t.2.1, sub_add_cancel _ _,
        rfl⟩) hfc) (fun u => by simp [F₁]) (fun u => by simp [F₂])
    have h₀ : Continuous fun x : unitInterval × S => f (b x.2) :=
      (hf.comp_continuous hbc hbK).comp continuous_snd
    have hA' : Continuous fun x : unitInterval × S => A (b x.2) + a := by fun_prop
    exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul h₀).add
      ((continuous_subtype_val.comp continuous_fst).smul hA')).sub continuous_const
  -- move the centre inside
  have h₃ : F₂.Homotopic F₃ := by
    refine homotopic_of_family
      (fun t u => A (b u) + a - ((1 - t) • f c + t • (A c + a))) (by fun_prop)
      (fun t u => hne (hseg _ (hb u) (right_mem_segment ℝ _ _))
        (hK.interior hfc hAc (by linarith [t.2.2]) t.2.1 (sub_add_cancel _ _)))
      (fun u => by simp [F₂]) (fun u => by simp [F₃])
  have h₄ : F₃.Homotopic (linearSphereClass A) := by
    refine homotopic_of_family (fun t u => ((1 - t) * ρ u + t) • A u) (by fun_prop)
      (fun t u h => ?_) (fun u => ?_) (fun u => by simp [linearSphereClass])
    · refine ne_of_mem_sphere u.2 one_ne_zero (A.injective ?_)
      rw [map_zero]
      refine (smul_eq_zero.1 h).resolve_left (ne_of_gt ?_)
      rcases eq_or_lt_of_le t.2.1 with ht | ht
      · simp [← ht, hρ u]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [t.2.2]) (hρ u).le) ht
    · simp [F₃, b, map_add, map_smul]
  exact h₁.trans (h₂.trans (h₃.trans h₄))

/-- An orientation preserving injective map of a compact convex body whose boundary values slide
to those of an affine automorphism makes the linear part of that automorphism positive. -/
theorem det_pos_of_segment {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex ℝ K) (hKc : IsCompact K) {c : EuclideanSpace ℝ (Fin n)} (hc : c ∈ interior K)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContinuousOn f K)
    (hfi : InjOn f K) (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n)) (hfc : f c ∈ interior K) (hAc : A c + a ∈ interior K)
    (hseg : ∀ z ∈ frontier K, segment ℝ (f z) (A z + a) ⊆ frontier K)
    (ho : IsOrientationPreservingAt f c) :
    0 < (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det :=
  (linearSphereClass_homotopic_iff A).1
    ((hasLocalClass_linearSphereClass_of_segment hK hKc hc hf hfi A a hfc hAc hseg).homotopic ho)

end Canon

end
