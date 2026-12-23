import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundarySide
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.CuspHalves
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.SignedStateSum
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.Existence
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.MonotoneArc
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.ZeroPiece
import Canon.Other.Proofs.Lemmas.Skein.Reduced.ShrunkArc

/-!
# The quantum trace kills the bad arcs

A bad arc is isotopic to rising half circles of arbitrarily small radius about its marked point,
transverse to the edges. Such a circle is cut into arcs in the corners at this point, and every
state that agrees with its signs gives one of them value zero.

## Main results

* `Canon.IdealTriangulation.IsQuantumTrace.apply_cornerArc_eq_zero`
* `Canon.IdealTriangulation.IsQuantumTrace.apply_badArc_eq_zero`
-/

noncomputable section

open Set Filter Function MulOpposite
open scoped Manifold Topology TensorProduct

namespace Canon

namespace Skein.IsCornerChart

variable {S : MarkedSurface} {p : S.carrier} {ψ : EuclideanHalfSpace 2 → S.carrier}

/-- The rising half circles of small radius lie in a given neighbourhood of the marked point. -/
lemma eventually_shrunkArc_mem (hψ : IsCornerChart S p ψ) {N : Set S.carrier} (hN : N ∈ 𝓝 p)
    (ε ε' : ℤˣ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i : Fin 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (((hψ.shrunkArc r ε ε').arc i t).proj.1 : S.carrier) ∈ N := by
  have hpre : ψ ⁻¹' N ∈ 𝓝 (halfPlanePoint 0 : EuclideanHalfSpace 2) :=
    hψ.chart.2.1.continuous.continuousAt.preimage_mem_nhds (hψ.origin.symm ▸ hN)
  obtain ⟨U, hU, hsub⟩ := (mem_nhds_subtype _ _ _).1 hpre
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hU
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr i t ht
  rw [(hψ.shrunkArc_apply (ε := ε) (ε' := ε') hr.1 ht i).1]
  refine hsub (hball ?_)
  have hsin : 0 ≤ r * Real.sin (Real.pi * t) := mul_nonneg hr.1.le
    (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
      (by nlinarith [ht.2, Real.pi_pos]))
  rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two,
    planeCoords_zero hsin, planeCoords_one hsin]
  refine lt_of_le_of_lt (le_of_eq ?_) hr.2
  have h0 : ∀ j : Fin 2, (halfPlanePoint 0 : EuclideanHalfSpace 2).1 j = 0 := fun j => by
    fin_cases j <;> simp [halfPlanePoint]
  simp only [h0, Real.dist_eq, sub_zero, sq_abs]
  rw [show (r * Real.sin (Real.pi * t)) ^ 2 + (r * Real.cos (Real.pi * t)) ^ 2 = r ^ 2 by
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * t)]
  exact Real.sqrt_sq hr.1.le

end Skein.IsCornerChart

namespace IdealTriangulation.IsQuantumTrace

open Skein BasedQuantumTorus

variable {S : MarkedSurface} {T : IdealTriangulation S} {R : Type*} [CommRing R] {ω : Rˣ}
  {f : StatedSkeinAlgebra S.puncturedOrientation ω⁻¹ →ₐ[R] (T.gluing.balancedAlgebra ω)ᵐᵒᵖ}

/-- A quantum trace is zero on a corner arc with sign `-` on the edge after its marked point and
`+` on the edge before it. -/
theorem apply_cornerArc_eq_zero (hf : T.IsQuantumTrace ω f) {p : S.carrier}
    {α : StatedTangle S.punctured} (h : IsCornerArc S p (-1) 1 α) :
    f (StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ α) = 0 := by
  classical
  obtain ⟨G, Tp, π, g, hpiece, hG, hcorner, hsum⟩ := hf
  obtain ⟨ψ, hψ, hiso⟩ := h.exists_isIsotopic_cornerArc
  obtain ⟨b, -, -, hbands⟩ := hG.exists_bands
  obtain ⟨δ, hδ, hdeep, hglue, hbdry⟩ := hG.exists_cusp_halves
  obtain ⟨F₁, k₁, -, hb₁, hev₁⟩ :=
    T.exists_boundary_side_start hψ.mem hψ.chart hψ.origin hψ.isolated
  obtain ⟨F₀, k₀, -, hb₀, hev₀⟩ :=
    T.exists_boundary_side_stop hψ.mem hψ.chart hψ.origin hψ.isolated
  -- a small half circle with an inverse image
  obtain ⟨r, hr, ⟨⟨hN, hs₁⟩, hs₀⟩, hadm⟩ := hψ.exists_isAdmissible_shrunkArc b (-1) 1
    (((hψ.eventually_shrunkArc_mem
      ((T.isOpen_cuspNhd δ p).mem_nhds (T.mem_cuspNhd hδ.1 hψ.mem)) (-1) 1).and
        (hev₁ (1 / 2) one_half_pos)).and (hev₀ (1 / 2) one_half_pos))
  set γ := hψ.shrunkArc r (-1) 1
  obtain ⟨β, hβ⟩ := (hbands γ.toTangle).1 hadm
  rw [StatedSkeinAlgebra.mk_congr (hiso.trans _ _ _ (hψ.isIsotopic_cornerArc_shrunkArc r (-1) 1))]
  refine unop_injective (Subtype.ext (injective_gluingMapPi (u' := ω)
    (L' := fun k => (Tp k).gluing.skewAdjacency) hG.2.1 ?_))
  refine (hsum γ β hβ).trans ((Finset.sum_eq_zero fun s hs => ?_).trans (map_zero _).symm)
  set i₀ : Fin γ.numArcs := (0 : Fin 1)
  have hall : ∀ w ∈ γ.support, ∃ t ∈ Icc (0 : ℝ) 1, γ.arc i₀ t = w := by
    rintro w (hw | hw)
    · obtain ⟨i, -⟩ := mem_iUnion.1 hw
      exact i.elim0
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hw
      obtain rfl : i = i₀ := Subsingleton.elim (α := Fin 1) _ _
      exact ⟨t, ht, rfl⟩
  have hinj : InjOn (fun t => (γ.arc i₀ t).proj.1) (Icc 0 1) := hψ.injOn_proj_shrunkArc hr i₀
  have hvert : ∀ t ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), (γ.arc i₀ t).vector = (0, c) := fun t ht =>
    ⟨1, one_pos, (hψ.shrunkArc_apply hr ht i₀).2.2⟩
  have hnear : ∀ {y : S.punctured}, y ∈ (fun t => (γ.arc i₀ t).proj.1) '' Icc 0 1 →
      (y : S.carrier) ∈ T.cuspNhd δ p := by
    rintro _ ⟨t, ht, rfl⟩
    exact hN i₀ t ht
  have hend : ∀ t ∈ Icc (0 : ℝ) 1, ((γ.arc i₀ t).proj.1 : S.carrier) =
      ψ (planeCoords (r * Real.sin (Real.pi * t)) (r * Real.cos (Real.pi * t))) := fun t ht =>
    (hψ.shrunkArc_apply hr ht i₀).1
  have hzero : ∃ k, unop (g k (StatedSkeinAlgebra.mk (G.piece k).puncturedOrientation ω⁻¹
      ⟨β k, s k⟩)) = 0 := by
    obtain ⟨k, j, hj⟩ := hβ.exists_zero_arc (α := γ) (σ := s) hpiece (Tp := Tp) hall hinj
      (fun k f z hz x e hx => hdeep p k f z hz x e (hnear hx))
      (fun k f m s' hs' x k' f' m' t ht x' e e' he hx hne =>
        hglue p k f m s' hs' x k' f' m' t ht x' e e' he (hnear hx) hne)
      (fun k f m s' hs' x e he => by
        obtain ⟨t, ht, htδ, et⟩ := hs₀
        rw [hbdry p k f m s' hs' x F₀ k₀ t ht hb₀ e
          (he ▸ hnear ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩) ?_]
        · linarith
        · rw [et, he, hend 0 (left_mem_Icc.2 zero_le_one)]
          simp [planeCoords])
      (fun k f m s' hs' x e he => by
        obtain ⟨t, ht, htδ, et⟩ := hs₁
        rw [hbdry p k f m s' hs' x F₁ k₁ t ht hb₁ e
          (he ▸ hnear ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩) ?_]
        · linarith
        · rw [et, he, hend 1 (right_mem_Icc.2 zero_le_one)]
          simp [planeCoords])
      rfl rfl (Finset.mem_filter.1 hs).2
    obtain ⟨hloop, hinjk, hvertk, r', hr', hsep⟩ :=
      hβ.exists_stack (α := γ) hall hinj hvert (hψ.strictAntiOn_height_shrunkArc hr i₀) k
    exact ⟨k, IdealTriangulation.value_eq_zero_of_zero_arc (hpiece k) (Tp k) ω (g k) (hcorner k)
      ⟨β k, s k⟩ hloop hinjk hvertk r' hr' hsep hj⟩
  obtain ⟨k, hk⟩ := hzero
  exact MultilinearMap.map_coord_zero _ k hk

/-- A quantum trace is zero on every bad arc. -/
theorem apply_badArc_eq_zero (hf : T.IsQuantumTrace ω f) {α : StatedTangle S.punctured}
    (h : IsBadArc S α) : f (StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ α) = 0 := by
  obtain ⟨p, hp⟩ := h.1
  exact hf.apply_cornerArc_eq_zero hp

end IdealTriangulation.IsQuantumTrace

end Canon
