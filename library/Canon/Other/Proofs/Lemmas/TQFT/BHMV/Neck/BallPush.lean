import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.BallSpan
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Transport
import Canon.Other.Proofs.Lemmas.TQFT.Collar.SeamPush

/-!
# Compact sets carried off a capping ball

In the ball followed by a bordism from the sphere a compact set that misses the centre of the ball
is carried into the bordism by a diffeomorphism that is the identity near the boundary: first
along the radii of the ball into the collar of its sphere, then along the seam.

## Main results

* `Canon.Neck.exists_diffeomorph_off_ball`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Neck

open Canon.Manifold
open SphereCurves (sphere₂)

/-- The squared radius of the ball chart along a ray. -/
theorem sq_norm_val_ballChart_polarMap (y : UnitSphere 2) (t : ℝ) :
    ‖BallArc.domain.val (ballChart (polarMap (y, t)))‖ ^ 2 =
      Real.exp t ^ 2 / (1 + Real.exp t ^ 2) := by
  rw [val_ballChart, OpenPartialHomeomorph.univUnitBall_apply, norm_smul, norm_polarMap,
    Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, Real.sq_sqrt (by positivity),
    inv_mul_eq_div]

/-- A point of the ball outside the radius `exp (-1 / 8)` lies on the collar. -/
theorem mem_range_ball_collar {w : BallArc.domain.Space}
    (hw : Real.exp (-1 / 8) < ‖BallArc.domain.val w‖) : w ∈ range BallArc.domain.collar := by
  set v := BallArc.domain.val w
  have hv : v ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hw)
  have hlog : -1 / 8 < Real.log ‖v‖ :=
    (Real.lt_log_iff_exp_lt (norm_pos_iff.2 hv)).2 hw
  obtain ⟨⟨y, s⟩, hs⟩ := RadialCollar.mem_range_collarMap (c := 0) (σ := -1) one_pos (by norm_num)
    hv (by rw [sub_zero, RadialCollar.profileAt, div_one]; linarith)
  have hs0 : 0 ≤ s := by
    refine (RadialCollar.radius_le_iff one_pos (by norm_num : (-1 : ℝ) < 0)).1 ?_
    have h := RadialCollar.norm_collarMap_sub (c := 0) (σ := -1) one_pos (y, s)
    rw [hs, sub_zero] at h
    exact h.symm.trans_le (mem_closedBall_zero_iff.1 (BallArc.domain.val_mem w))
  refine ⟨(y, halfLineMk s), BallArc.domain.val_injective ?_⟩
  rw [BallArc.val_collar, RadialCollar.halfCollar, Prod.map_apply, id, halfLineCoord_mk,
    max_eq_left hs0]
  exact hs

variable {P : ClosedOrientedManifold 2} (X : Bordism sphere₂ P)

/-- The centre of the ball in the capped bordism. -/
def ballCentre : (BallArc.bordism.comp X).carrier :=
  (BallArc.bordism.gluing X).inl (ballChart 0)

/-- A compact set that misses the centre of the capping ball is carried into the bordism by an
orientation preserving diffeomorphism fixed near the boundary. -/
theorem exists_diffeomorph_off_ball {K : Set (BallArc.bordism.comp X).carrier} (hK : IsCompact K)
    (h0 : ballCentre X ∉ K) :
    ∃ Φ : (BallArc.bordism.comp X).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
        (BallArc.bordism.comp X).carrier,
      IsOrientationPreserving (BallArc.bordism.comp X).orientation
        (BallArc.bordism.comp X).orientation Φ ∧
      (∀ z ∈ (collarModel 2).boundary (BallArc.bordism.comp X).carrier, Φ =ᶠ[𝓝 z] id) ∧
      Φ '' K ⊆ (BallArc.bordism.gluing X).inr '' (BallArc.bordism.gluing X).away₂ := by
  set G := BallArc.bordism.gluing X
  set o := (BallArc.bordism.comp X).orientation
  have : Nonempty sphere₂.carrier := ⟨RadialCollar.direction 0⟩
  have : Nonempty (UnitSphere 2) := ⟨RadialCollar.direction 0⟩
  have : CompactSpace (UnitSphere 2) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  let ψ : UnitSphere 2 × ℝ → (BallArc.bordism.comp X).carrier :=
    fun p => G.inl (ballChart (polarMap p))
  have hin : ∀ x, (collarModel 2).IsInteriorPoint (ballChart x) := fun x =>
    ((isLocalDiffeomorph_ballChart x).isInteriorPoint_iff (by simp)).1
      BoundarylessManifold.isInteriorPoint
  have hψl : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) ∞ ψ := fun p =>
    ((isLocalDiffeomorph_polarMap p).comp _ _ (isLocalDiffeomorph_ballChart _)).comp _ _
      (LinkedBordism.isLocalDiffeomorphAt_inl BallArc.bordism X (hin _))
  have hψi : Injective ψ := fun p q e =>
    polarMap_injective (injective_ballChart (G.inl_injective e))
  -- the part in the ball stays away from the centre
  have hcpt : IsCompact (G.inl ⁻¹' K) := (hK.isClosed.preimage G.continuous_inl).isCompact
  obtain ⟨ε, hε, hεS⟩ : ∃ ε > 0, ∀ w ∈ G.inl ⁻¹' K, ε ≤ ‖BallArc.domain.val w‖ := by
    have hne : ∀ w ∈ G.inl ⁻¹' K, (0 : ℝ) < ‖BallArc.domain.val w‖ := fun w hw =>
      norm_pos_iff.2 fun e => h0 (by
        have e' : w = ballChart 0 := BallArc.domain.val_injective (by
          rw [e, val_ballChart, OpenPartialHomeomorph.univUnitBall_apply_zero])
        show G.inl (ballChart 0) ∈ K
        exact e' ▸ hw)
    obtain ⟨ε, hε, h⟩ := hcpt.exists_forall_le'
      (BallArc.domain.continuous_val.norm.continuousOn) hne
    exact ⟨ε, hε, h⟩
  set T := Real.log 3
  set m := min (Real.log ε) (T - 1)
  obtain ⟨h, hh, hh', hfix, hval⟩ := exists_increasing_fixed_outside 0 ![m] ![T]
    (Subsingleton.strictMono (α := Fin 1) _) (Subsingleton.strictMono (α := Fin 1) _)
    (l := m - 1) (r := T + 1)
    (fun i => ⟨by fin_cases i; simp, by
        fin_cases i; simp; linarith [min_le_right (Real.log ε) (T - 1)]⟩)
    (fun i => ⟨by fin_cases i; simp; linarith [min_le_right (Real.log ε) (T - 1)],
      by fin_cases i; simp⟩)
  obtain ⟨Φ₁, hΦ₁ψ, hΦ₁C, hΦ₁o⟩ := exists_diffeomorph_slide (hψl.isOpenEmbedding hψi)
    hψl.contMDiff (fun p => ((hψl p).mfderivToContinuousLinearEquiv (by simp)).bijective)
    hh hh' hfix o
  have hsub : Φ₁ '' K ∩ range G.inl ⊆ range G.seam := by
    rintro _ ⟨⟨k, hk, rfl⟩, w, hw⟩
    suffices hcol : w ∈ range BallArc.domain.collar by
      obtain ⟨⟨y, t⟩, rfl⟩ := hcol
      exact ⟨_, (G.inl_collar₁ y t).symm.trans hw⟩
    by_cases hs : k ∈ range ψ
    · obtain ⟨⟨y, t⟩, rfl⟩ := hs
      rw [hΦ₁ψ] at hw
      obtain rfl := G.inl_injective hw
      -- the time is at least `T`
      have hεle : ε ≤ Real.exp t := by
        have h1 : ε ^ 2 ≤ Real.exp t ^ 2 / (1 + Real.exp t ^ 2) := by
          rw [← sq_norm_val_ballChart_polarMap y t]
          exact pow_le_pow_left₀ hε.le (hεS _ hk) 2
        exact (sq_le_sq₀ hε.le (Real.exp_pos _).le).1
          (h1.trans (div_le_self (by positivity) (by linarith [sq_nonneg (Real.exp t)])))
      have hT : T ≤ h t := (hval 0).symm.trans_le ((strictMono_of_deriv_pos hh').monotone
        ((min_le_left _ _).trans ((Real.log_le_iff_le_exp hε).2 hεle)))
      refine mem_range_ball_collar (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_)
      rw [sq_norm_val_ballChart_polarMap, ← Real.exp_nat_mul, lt_div_iff₀ (by positivity)]
      have h3 : (3 : ℝ) ≤ Real.exp (h t) := (Real.exp_log (by norm_num)).symm.trans_le
        (Real.exp_le_exp.2 hT)
      have h4 : Real.exp (((2 : ℕ) : ℝ) * (-1 / 8)) < 9 / 10 := by
        rw [show ((2 : ℕ) : ℝ) * (-1 / 8) = -(1 / 4) by norm_num, Real.exp_neg,
          inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
        nlinarith [Real.add_one_le_exp (1 / 4 : ℝ)]
      nlinarith [mul_lt_mul_of_pos_right h4 (by positivity : (0 : ℝ) < 1 + Real.exp (h t) ^ 2)]
    · have hfixk : Φ₁ k = k := hΦ₁C k fun ⟨p, _, hp⟩ => hs ⟨p, hp⟩
      rw [hfixk] at hw
      subst hw
      by_cases hwi : (collarModel 2).IsInteriorPoint w
      · obtain ⟨x, rfl⟩ := interior_ball_subset_range hwi
        have hx : x ≠ 0 := fun e => h0 (by subst e; exact hk)
        exact absurd ⟨(RadialCollar.direction x, Real.log ‖x‖),
          congrArg (fun z => G.inl (ballChart z)) (polarMap_log x hx)⟩ hs
      · have hb : w ∈ (collarModel 2).boundary BallArc.bordism.carrier :=
          ((collarModel 2).isBoundaryPoint_iff_not_isInteriorPoint w).2 hwi
        rw [BallArc.bordism.boundary_eq] at hb
        rcases hb with ⟨p, -, hp⟩ | ⟨p, -, hp⟩
        · exact isEmptyElim p.1
        · exact ⟨p, hp⟩
  obtain ⟨Φ₂, hΦ₂o, hΦ₂b, hΦ₂K⟩ :=
    BallArc.bordism.exists_diffeomorph_off_first X (hK.image Φ₁.continuous) hsub
  refine ⟨Φ₁.trans Φ₂, fun z => ?_, fun z hz => ?_, (image_comp Φ₂ Φ₁ K).trans_subset hΦ₂K⟩
  · show PreservesOrientation (differential _ _ (Φ₂ ∘ Φ₁) z).toLinearMap _ _
    erw [differential_comp (Φ₂.mdifferentiable (by simp) _) (Φ₁.mdifferentiable (by simp) _)]
    exact PreservesOrientation.comp (hΦ₁o z) (hΦ₂o _)
  · have hz' : z ∉ ψ '' (univ ×ˢ Icc (m - 1) (T + 1)) := fun ⟨p, _, hp⟩ => by
      have hb : (collarModel 2).IsBoundaryPoint z := hz
      rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, ← hp] at hb
      exact hb (((hψl p).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint)
    filter_upwards [((isCompact_univ.prod (isCompact_Icc (a := m - 1) (b := T + 1))).image
      hψl.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds hz', hΦ₂b z hz] with x hx hx₂
    show Φ₂ (Φ₁ x) = x
    rw [hΦ₁C x hx]
    exact hx₂

end Canon.Neck

end
