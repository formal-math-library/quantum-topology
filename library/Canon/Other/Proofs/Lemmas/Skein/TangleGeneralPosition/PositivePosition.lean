import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Precedes
import Canon.Other.Proofs.Lemmas.Manifold.EdgeChart
import Canon.Other.Proofs.Lemmas.Manifold.EdgeVelocity
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.EndSlide
import Canon.Other.Proofs.Skein.Stated.Simple

/-!
# Ends in positive position

On a surface whose boundary circles all have marked points every stated tangle is isotopic to one
whose ends lie at distinct points and are ordered along every boundary edge as their heights.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {S : MarkedSurface} {ψ : EuclideanHalfSpace 2 → S.punctured}

lemma IsPositiveHalfPlaneChart.isPositiveBoundaryVector
    (hψ : IsPositiveHalfPlaneChart S.puncturedOrientation ψ) {p : EuclideanHalfSpace 2}
    (hp : p.1 0 = 0) {c : ℝ} (hc : c < 0) :
    S.IsPositiveBoundaryVector (ψ p).1 (c • differential (𝓡∂ 2) (𝓡∂ 2)
      (fun q => (ψ q).1) p (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) := by
  set φ : EuclideanHalfSpace 2 → S.carrier := fun q => (ψ q).1
  have hb : (𝓡∂ 2).IsBoundaryPoint (φ p) :=
    ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1 (hψ.isBoundaryPoint hp)
  have hφ : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ p :=
    ((contMDiff_subtype_val (n := ∞)).comp hψ.2.1).mdifferentiableAt (by simp)
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    differential (𝓡∂ 2) (𝓡∂ 2) φ p
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₁ : D e₁ 0 = 0 := mfderiv_apply_zero_of_isBoundaryPoint hφ
    ((isBoundaryPoint_halfPlane p).2 hp) hb e₁ (by simp [e₁])
  have he₀ : 0 ≤ D e₀ 0 := by
    have hD := hφ.hasMFDerivAt.2
    set g := writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) p φ
    have hg := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt _ hD
    have hmin : IsLocalMinOn ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ∘ g) (range (𝓡∂ 2))
        (extChartAt (𝓡∂ 2) p p) := Eventually.of_forall fun v => by
      show g (extChartAt (𝓡∂ 2) p p) 0 ≤ g v 0
      have h0 : g (extChartAt (𝓡∂ 2) p p) = extChartAt (𝓡∂ 2) (φ p) (φ p) := by
        simp only [g, writtenInExtChartAt, comp_apply]
        rw [(extChartAt (𝓡∂ 2) p).left_inv (mem_extChartAt_source p)]
      rw [h0, extChartAt_zero_of_isBoundaryPoint hb]
      exact (chartAt (EuclideanHalfSpace 2) (φ p) (φ ((extChartAt (𝓡∂ 2) p).symm v))).2
    have hconv : segment ℝ (extChartAt (𝓡∂ 2) p p) (extChartAt (𝓡∂ 2) p p + e₀) ⊆
        range (𝓡∂ 2) := by
      refine (𝓡∂ 2).convex_range.segment_subset (mem_range_self _) ?_
      rw [range_modelWithCornersEuclideanHalfSpace]
      show 0 ≤ (extChartAt (𝓡∂ 2) p p + e₀) 0
      have := (chartAt (EuclideanHalfSpace 2) p p).2
      simp [e₀]
      linarith [this]
    exact hmin.hasFDerivWithinAt_nonneg hg (mem_posTangentConeAt_of_segment_subset hconv)
  obtain ⟨f, hf, hfo, hfv⟩ : IsPositiveFrame (S.orientation.orient (φ p))
      fun j => ![D e₀, D e₁] (Fin.cast finrank_euclideanSpace_fin j) := by
    obtain ⟨hd, hiff⟩ := S.orientation.isOrientationPreserving_restrict S.punctured (ψ p)
    refine (congrArg (IsPositiveFrame _) (funext fun j => ?_)).mp ((hiff _).1 (hψ.2.2 p))
    have e := mfderiv_comp p ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hψ.2.1.mdifferentiableAt (x := p) (by simp))
    refine (DFunLike.congr_fun e _).symm.trans ?_
    have hk : ∀ k : Fin 2, D (EuclideanSpace.single k (1 : ℝ)) = ![D e₀, D e₁] k := fun k => by
      fin_cases k <;> rfl
    exact hk (Fin.cast finrank_euclideanSpace_fin j)
  rw [apply_planeFrame, he₁, zero_mul, sub_zero] at hfv
  refine ⟨hb, ?_, f, hf, hfo, ?_⟩
  · show (c • D e₁) 0 = 0
    simp [he₁]
  · rw [apply_planeFrame]
    show 0 < f planeFrameBasis * ((c • D e₁) 0 * e₀ 1 - e₀ 0 * (c • D e₁) 1)
    simp only [PiLp.smul_apply, smul_eq_mul, he₁, e₀, PiLp.single_apply, if_true,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, if_false, mul_zero, one_mul, zero_sub]
    have h0 : 0 < D e₀ 0 := lt_of_le_of_ne he₀ fun h => by simp [← h] at hfv
    have h1 : 0 < f planeFrameBasis * D e₁ 1 := pos_of_mul_pos_left (by linarith) h0.le
    nlinarith

/-- Along the edge of a positive half plane chart the order is against the second coordinate. -/
theorem IsPositiveHalfPlaneChart.boundaryPrecedes
    (hψ : IsPositiveHalfPlaneChart S.puncturedOrientation ψ) {a b : ℝ} (hab : b < a) :
    S.BoundaryPrecedes (ψ (edgePoint a)).1 (ψ (edgePoint b)).1 := by
  set c : ℝ → ℝ := fun u => a + (3 * u - 1) * (b - a)
  have hc : ∀ u, HasDerivAt c (3 * (b - a)) u := fun u => by
    simpa [c] using
      ((((hasDerivAt_id' u).const_mul 3).sub_const 1).mul_const (b - a)).const_add a
  set μ : ℝ → EuclideanHalfSpace 2 := fun u => edgePoint (c u) with hμ
  have hφ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun q => (ψ q).1 :=
    (contMDiff_subtype_val (n := ∞)).comp hψ.2.1
  have hv : (fun u => (𝓡∂ 2) (μ u)) =
      fun u => c u • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    funext u
    show (μ u).1 = _
    rw [hμ, edgePoint_val]
    ext i
    fin_cases i <;> simp
  have hcs : ContDiff ℝ ∞ c :=
    contDiff_const.add (((contDiff_const.mul contDiff_id).sub contDiff_const).mul contDiff_const)
  have hμs : ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ μ := by
    have : μ = (𝓡∂ 2).symm ∘ fun u => (𝓡∂ 2) (μ u) :=
      funext fun u => ((𝓡∂ 2).left_inv _).symm
    rw [this]
    refine (ModelWithCorners.contMDiffOn_symm (I := 𝓡∂ 2) (n := ∞)).comp_contMDiff ?_
      fun u => mem_range_self _
    rw [hv]
    exact (hcs.smul contDiff_const).contMDiff
  refine ⟨fun u => (ψ (μ u)).1, 1 / 3, 2 / 3, (hφ.comp hμs).contMDiffOn, by norm_num, by norm_num,
    by norm_num, by norm_num [hμ, c], by norm_num [hμ, c], fun u _ => ⟨(ψ (μ u)).2, ?_⟩⟩
  have hμd : mfderiv 𝓘(ℝ) (𝓡∂ 2) μ u (1 : ℝ) =
      (3 * (b - a)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    have h1 := hasDerivAt_extChartAt_curve (hμs.mdifferentiableAt (by simp) (x := u))
    have h2 : (fun w => extChartAt (𝓡∂ 2) (μ u) (μ w)) =
        fun w => c w • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := hv
    rw [h2] at h1
    exact h1.unique ((hc u).smul_const _)
  have e := mfderiv_comp u (hφ.mdifferentiableAt (by simp))
    (hμs.mdifferentiableAt (x := u) (by simp))
  refine (congrArg (S.IsPositiveBoundaryVector _) ?_).mp
    (hψ.isPositiveBoundaryVector (p := μ u) (by simp [hμ, edgePoint_val])
      (c := 3 * (b - a)) (by linarith))
  refine Eq.trans ?_ (DFunLike.congr_fun e (1 : ℝ)).symm
  show _ = mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun q => (ψ q).1) (μ u) (mfderiv 𝓘(ℝ) (𝓡∂ 2) μ u (1 : ℝ))
  rw [hμd]
  exact (map_smul _ _ _).symm

/-- A point that comes before another lies on its boundary edge. -/
lemma sameBoundaryEdge_of_boundaryPrecedes {x y : S.punctured} (h : S.BoundaryPrecedes x.1 y.1) :
    SameBoundaryEdge x y := by
  obtain ⟨γ, s, t, hsm, hs, hst, ht, hx, hy, hγ⟩ := h
  have hI : Icc s t ⊆ Ioo (0 : ℝ) 1 := fun u hu => ⟨hs.trans_le hu.1, hu.2.trans_lt ht⟩
  have hA : IsPreconnected ((Subtype.val : S.punctured → S.carrier) ⁻¹' (γ '' Icc s t)) := by
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    refine (congrArg IsPreconnected ?_).mpr
      (isPreconnected_Icc.image _ (hsm.continuousOn.mono hI))
    refine image_preimage_eq_of_subset ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨⟨γ u, (hγ u (hI hu)).1⟩, rfl⟩
  refine hA.subset_connectedComponentIn ⟨s, left_mem_Icc.2 hst.le, hx⟩ ?_
    ⟨t, right_mem_Icc.2 hst.le, hy⟩
  rintro z ⟨u, hu, hz⟩
  refine ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.2 ?_
  rw [← hz]
  exact (hγ u (hI hu)).2.1

/-- Every stated tangle is isotopic to one with ends at distinct points which, on each edge of a
circle with a marked point, are ordered as their heights. -/
theorem exists_isotopic_ordered_ends (α : StatedTangle S.punctured) :
    ∃ β, α.IsIsotopic β ∧ Injective (fun p : β.End => (β.endPoint p).proj.1) ∧
      ∀ p q : β.End, S.BoundaryPrecedes (β.endPoint p).proj.1.1 (β.endPoint q).proj.1.1 →
        (∃ b ∈ S.marked, b ∈ connectedComponentIn S.boundary (β.endPoint p).proj.1.1) →
          (β.endPoint p).height < (β.endPoint q).height := by
  classical
  let edge : S.punctured → Set S.punctured :=
    connectedComponentIn ((𝓡∂ 2).boundary S.punctured)
  have hex : ∀ x : S.punctured, (𝓡∂ 2).IsBoundaryPoint x → ∃ ψ,
      IsPositiveHalfPlaneChart S.puncturedOrientation ψ ∧ ψ (edgePoint 0) ∈ edge x := fun x hx => by
    obtain ⟨ψ, hψ, hψx, -⟩ :=
      exists_isPositiveHalfPlaneChart (o := S.puncturedOrientation) hx univ_mem
    refine ⟨ψ, hψ, ?_⟩
    rw [show edgePoint 0 = halfPlanePoint 0 from Subtype.ext (by
      rw [edgePoint_val, val_halfPlanePoint (by simp)]; simp), hψx]
    exact mem_connectedComponentIn hx
  let τ : S.punctured × ℝ → S.punctured := fun z =>
    if h : ∃ ψ, IsPositiveHalfPlaneChart S.puncturedOrientation ψ ∧ ψ (edgePoint 0) ∈ edge z.1
    then h.choose (edgePoint (-z.2)) else z.1
  have hτ : ∀ z : S.punctured × ℝ, (𝓡∂ 2).IsBoundaryPoint z.1 → ∃ ψ,
      IsPositiveHalfPlaneChart S.puncturedOrientation ψ ∧ ψ (edgePoint 0) ∈ edge z.1 ∧
        ∀ w : S.punctured × ℝ, edge w.1 = edge z.1 → τ w = ψ (edgePoint (-w.2)) := fun z hz => by
    refine ⟨_, (hex z.1 hz).choose_spec.1, (hex z.1 hz).choose_spec.2, fun w hw => ?_⟩
    have hch : ∀ (E : Set S.punctured)
        (h : ∃ ψ, IsPositiveHalfPlaneChart S.puncturedOrientation ψ ∧ ψ (edgePoint 0) ∈ E),
        E = edge z.1 → h.choose = (hex z.1 hz).choose := fun E h e => by
      subst e
      rfl
    have h : ∃ ψ, IsPositiveHalfPlaneChart S.puncturedOrientation ψ ∧
        ψ (edgePoint 0) ∈ edge w.1 := hw.symm ▸ hex z.1 hz
    simp only [τ]
    rw [dif_pos h, hch _ h hw]
  have hsame : ∀ z : S.punctured × ℝ, (𝓡∂ 2).IsBoundaryPoint z.1 →
      SameBoundaryEdge z.1 (τ z) := fun z hz => by
    obtain ⟨ψ, hψ, hψ0, hτψ⟩ := hτ z hz
    rw [hτψ z rfl]
    exact SameBoundaryEdge.trans hψ0
      (hψ.sameBoundaryEdge (by simp [edgePoint_val]) (by simp [edgePoint_val]))
  obtain ⟨β, hαβ, hβ⟩ := exists_endPoints_eq S.puncturedOrientation α τ hsame fun z hz => by
    obtain ⟨ψ, -, -, hτψ⟩ := hτ z hz
    rw [hτψ (τ z, z.2) (connectedComponentIn_eq (hsame z hz)).symm, hτψ z rfl]
  have key : ∀ p q : β.End,
      SameBoundaryEdge (β.endPoint p).proj.1 (β.endPoint q).proj.1 →
      ∃ ψ, IsPositiveHalfPlaneChart S.puncturedOrientation ψ ∧
        (β.endPoint p).proj.1 = ψ (edgePoint (-(β.endPoint p).height)) ∧
        (β.endPoint q).proj.1 = ψ (edgePoint (-(β.endPoint q).height)) := fun p q h => by
    obtain ⟨ψ, hψ, -, hτψ⟩ := hτ (β.endPoint p).proj (β.isTangleBand.end_boundary p.1 p.2)
    exact ⟨ψ, hψ, (hβ _ ⟨p, rfl⟩).symm.trans (hτψ _ rfl),
      (hβ _ ⟨q, rfl⟩).symm.trans (hτψ _ (connectedComponentIn_eq h).symm)⟩
  refine ⟨β, hαβ, fun p q e => by_contra fun hne => ?_, fun p q hpq hx => ?_⟩
  swap
  · obtain ⟨ψ, hψ, ep, eq⟩ := key p q (sameBoundaryEdge_of_boundaryPrecedes hpq)
    rcases lt_trichotomy (β.endPoint p).height (β.endPoint q).height with h | h | h
    · exact h
    · refine absurd ?_ (MarkedSurface.not_boundaryPrecedes_self hx)
      rwa [eq, ← h, ← ep] at hpq
    · refine absurd ?_ (MarkedSurface.not_boundaryPrecedes_symm hx hpq)
      have := hψ.boundaryPrecedes (neg_lt_neg h)
      rwa [← eq, ← ep] at this
  · have hs : SameBoundaryEdge (β.endPoint p).proj.1 (β.endPoint q).proj.1 := by
      rw [show (β.endPoint q).proj.1 = (β.endPoint p).proj.1 from e.symm]
      exact mem_connectedComponentIn (β.isTangleBand.end_boundary p.1 p.2)
    obtain ⟨ψ, hψ, ep, eq⟩ := key p q hs
    have := congrArg (fun v => v.1 1) (hψ.1.injective (ep.symm.trans (e.trans eq)))
    refine β.isTangleBand.heights_ne p q hne hs ?_
    show (β.endPoint p).height = (β.endPoint q).height
    simpa [edgePoint_val] using this

/-- Every stated tangle is isotopic to one with ends at distinct points in positive order. -/
theorem exists_isotopic_positive_ends
    (hb : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x)
    (α : StatedTangle S.punctured) :
    ∃ β, α.IsIsotopic β ∧ β.toTangle.IsPositivelyOrdered ∧
      Injective fun p : β.End => (β.endPoint p).proj.1 := by
  obtain ⟨β, hαβ, hinj, hβ⟩ := exists_isotopic_ordered_ends α
  exact ⟨β, hαβ, fun p q hpq => hβ p q hpq (hb _
    (ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1
      (β.isTangleBand.end_boundary p.1 p.2))), hinj⟩

end Canon.Skein

end
