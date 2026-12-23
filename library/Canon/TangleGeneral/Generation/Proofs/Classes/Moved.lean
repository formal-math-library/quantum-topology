import Canon.Lemmas.Bordism.Higher.TangentPreimage
import Canon.TangleGeneral.Generation.Proofs.BoxmoveFamily
import Canon.TangleGeneral.Generation.Proofs.Classes.Jets

/-!
# Horizontal points of moved families of curves

A move of the box coordinates multiplies the velocity of a member by positive factors, one in each
direction, and the derivatives of the height at a horizontal point by the positive factor of the
height.  So it keeps horizontal points, minima and maxima, when the label is multiplied by the
same factors.

## Main results

* `TangleGeneral.Generation.BoxMove.isHorizontal_pullback_iff`,
  `TangleGeneral.Generation.BoxMove.isMinimum_pullback_iff`,
  `TangleGeneral.Generation.BoxMove.isMaximum_pullback_iff`: invariance under moves.
-/

open Set Filter HigherBord
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation.BoxMove

variable {r n d k l : ℕ}

/-- The factors by which a move multiplies vectors at a point. -/
def factor (φ : BoxMove d l) (x : Total r d l) (i : Fin d) : ℝ :=
  deriv (φ.toFun i x.2.2) (x.2.1 i)

/-- The vertical space of a moved family is the preimage of that of the family under the
stretch. -/
theorem mem_verticalSpace_pullback_iff {kk : Fin d → ℕ} (φ : BoxMove d l)
    (σ : PBordSimplex r n d kk l) {x : Total r d l} (hx : φ.pullback x ∈ σ.M)
    (u : (Fin r → ℝ) × (Fin d → ℝ)) :
    u ∈ verticalSpace (φ.pullback ⁻¹' σ.M) x ↔
      (u.1, φ.factor x * u.2) ∈ verticalSpace σ.M (φ.pullback x) := by
  obtain ⟨Ψ, hΨs, hΨ, himg, hD⟩ := φ.exists_ambient r
  obtain ⟨D, hD⟩ := hD x
  have hmem : Ψ x.toAmbient ∈ Total.toAmbient '' σ.M := by
    rw [hΨ]
    exact mem_image_of_mem _ hx
  obtain ⟨-, c, F, -, hF, -⟩ := σ.submersion _ hx
  rw [← hΨ] at hF
  have htr : LinearMap.range (fderiv ℝ Ψ x.toAmbient : Ambient r d l →ₗ[ℝ] Ambient r d l) ⊔
      tangentSpace (Total.toAmbient '' σ.M) (Ψ x.toAmbient) = ⊤ := by
    refine eq_top_iff.2 fun y _ => Submodule.mem_sup_left ⟨(y.1,
      fun i => (y.2.1 i - D i y.2.2) / deriv (φ.toFun i x.2.2) (x.2.1 i), y.2.2), ?_⟩
    rw [ContinuousLinearMap.coe_coe, hD]
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    simp [mul_div_cancel₀ _ (φ.deriv_pos i x.2.2 (x.2.1 i)).ne']
  rw [verticalSpace, verticalSpace, Submodule.mem_comap, Submodule.mem_comap, himg,
    tangentSpace_preimage_of_transverse hΨs hmem hF htr, Submodule.mem_comap, hΨ,
    ContinuousLinearMap.coe_coe, hD]
  simp only [LinearMap.prodMap_apply, LinearMap.id_apply, LinearMap.inl_apply, map_zero, add_zero]
  exact Iff.rfl

variable (φ : BoxMove (k + 1) l) {kk : Fin (k + 1) → ℕ} (σ : PBordSimplex 0 1 (k + 1) kk l)
  {x : Total 0 (k + 1) l}

/-- A move keeps horizontal points. -/
theorem isHorizontal_pullback_iff (hx : φ.pullback x ∈ σ.M) :
    IsHorizontal (φ.pullback ⁻¹' σ.M) x ↔ IsHorizontal σ.M (φ.pullback x) := by
  have hne : ∀ i, φ.factor x i ≠ 0 := fun i => (φ.deriv_pos i _ _).ne'
  constructor
  · intro h u hu
    have h2 := h (u.1, fun i => u.2 i / φ.factor x i)
      ((φ.mem_verticalSpace_pullback_iff σ hx _).2 ?_)
    · exact (div_eq_zero_iff.1 h2).resolve_right (hne _)
    · convert hu using 1
      refine Prod.ext rfl (funext fun i => ?_)
      simp [mul_div_cancel₀ _ (hne i)]
  · intro h u hu
    have h2 : φ.factor x (Fin.last k) * u.2 (Fin.last k) = 0 :=
      h _ ((φ.mem_verticalSpace_pullback_iff σ hx u).1 hu)
    exact (mul_eq_zero.1 h2).resolve_left (hne _)

/-- The image of a parameter of a member of a moved family. -/
def mapCurve (x : Total 0 (k + 1) l) (c : ℝ → Fin (k + 1) → ℝ) : ℝ → Fin (k + 1) → ℝ :=
  fun t i => φ.toFun i x.2.2 (c t i)

/-- A move is smooth in each coordinate. -/
theorem contDiff_toFun (i : Fin (k + 1)) (s : ExtSimplex l) : ContDiff ℝ ∞ (φ.toFun i s) := by
  obtain ⟨G, hG, hGφ⟩ := φ.smooth i
  rw [← funext (hGφ s)]
  exact hG.comp (contDiff_const.prodMk contDiff_id)

/-- The velocity of the image of a parameter. -/
theorem deriv_mapCurve {c : ℝ → Fin (k + 1) → ℝ} (hc : DifferentiableAt ℝ c 0)
    (hc0 : c 0 = x.2.1) : deriv (φ.mapCurve x c) 0 = φ.factor x * deriv c 0 := by
  refine HasDerivAt.deriv (hasDerivAt_pi.2 fun i => ?_)
  have h := (φ.hasDerivAt i x.2.2 (c 0 i)).comp (0 : ℝ) (hasDerivAt_pi.1 hc.hasDerivAt i)
  rw [hc0] at h
  exact h

/-- The image of a parameter of a member of a moved family is a parameter of the family. -/
theorem isCurveAt_mapCurve {M : Set (Total 0 (k + 1) l)} {c : ℝ → Fin (k + 1) → ℝ}
    (hc : IsCurveAt (φ.pullback ⁻¹' M) x c) : IsCurveAt M (φ.pullback x) (φ.mapCurve x c) := by
  refine ⟨contDiffAt_pi.2 fun i => (φ.contDiff_toFun i x.2.2).contDiffAt.comp (0 : ℝ)
    (contDiffAt_pi.1 hc.contDiffAt i), ?_, fun h => hc.deriv_ne_zero (funext fun i => ?_),
    hc.eventually_mem⟩
  · exact funext fun i => congrArg (fun v : Fin (k + 1) → ℝ => φ.toFun i x.2.2 (v i)) hc.apply_zero
  · rw [φ.deriv_mapCurve (hc.contDiffAt.differentiableAt (by simp)) hc.apply_zero] at h
    exact (mul_eq_zero.1 (congrFun h i)).resolve_left (φ.deriv_pos i _ _).ne'

/-- Every parameter of a member of the family is the image of one of the moved family. -/
theorem exists_mapCurve_eq {M : Set (Total 0 (k + 1) l)} {c : ℝ → Fin (k + 1) → ℝ}
    (hc : IsCurveAt M (φ.pullback x) c) :
    ∃ c', IsCurveAt (φ.pullback ⁻¹' M) x c' ∧ φ.mapCurve x c' = c := by
  choose H hH hHφ using φ.exists_inverse
  have hHφ' : ∀ i u, φ.toFun i x.2.2 (H i (x.2.2.1, u)) = u := fun i u => by
    conv_lhs => rw [← φ.toFun_inv i x.2.2 u, hHφ]
    exact φ.toFun_inv i x.2.2 u
  have hmap : φ.mapCurve x (fun t i => H i (x.2.2.1, c t i)) = c :=
    funext fun t => funext fun i => hHφ' i _
  have hd : ContDiffAt ℝ ∞ (fun t i => H i (x.2.2.1, c t i)) 0 := contDiffAt_pi.2 fun i =>
    (hH i).contDiffAt.comp (0 : ℝ) (contDiffAt_const.prodMk (contDiffAt_pi.1 hc.contDiffAt i))
  have h0 : (fun i => H i (x.2.2.1, c 0 i)) = x.2.1 := funext fun i => by
    rw [congrFun hc.apply_zero i]
    exact hHφ i x.2.2 _
  refine ⟨_, ⟨hd, h0, fun h => hc.deriv_ne_zero ?_, hc.eventually_mem.mono fun t ht => ?_⟩, hmap⟩
  · have he := φ.deriv_mapCurve (x := x) (hd.differentiableAt (by simp)) h0
    rw [hmap, h, mul_zero] at he
    exact he
  · change ((x.1, φ.mapCurve x (fun t i => H i (x.2.2.1, c t i)) t, x.2.2) : Total 0 (k + 1) l) ∈ M
    rwa [hmap]

/-- The derivatives of the height along the image of a parameter at a horizontal point. -/
theorem heightDeriv_mapCurve {M : Set (Total 0 (k + 1) l)} {c : ℝ → Fin (k + 1) → ℝ}
    (h : IsHorizontal M x) (hc : IsCurveAt M x c) :
    heightDeriv (φ.mapCurve x c) 2 = φ.factor x (Fin.last k) * heightDeriv c 2 ∧
      (heightDeriv c 2 = 0 →
        heightDeriv (φ.mapCurve x c) 3 = φ.factor x (Fin.last k) * heightDeriv c 3) := by
  have hg := fun m : ℕ => ((φ.contDiff_toFun (Fin.last k) x.2.2).of_le
    (m := m) (by exact_mod_cast le_top)).contDiffAt (x := c 0 (Fin.last k))
  have hf := fun m : ℕ => (contDiffAt_pi.1 hc.contDiffAt (Fin.last k)).of_le
    (m := m) (by exact_mod_cast le_top)
  have h1 := h.deriv_height hc
  refine ⟨?_, fun h2 => ?_⟩
  · change iteratedDeriv 2 (φ.toFun (Fin.last k) x.2.2 ∘ fun t => c t (Fin.last k)) 0 = _
    rw [iteratedDeriv_comp_two (hg 2) (hf 2), h1, hc.apply_zero]
    change _ + φ.factor x (Fin.last k) * heightDeriv c 2 = _
    ring
  · change iteratedDeriv 3 (φ.toFun (Fin.last k) x.2.2 ∘ fun t => c t (Fin.last k)) 0 = _
    rw [iteratedDeriv_comp_three (hg 3) (hf 3), h1, hc.apply_zero]
    change _ + φ.factor x (Fin.last k) * heightDeriv c 3 = _
    ring

/-- The label multiplied by the factors pairs with a velocity as the label with its image. -/
theorem factor_mul_dotProduct (w v : Fin (k + 1) → ℝ) :
    (φ.factor x * w) ⬝ᵥ v = w ⬝ᵥ (φ.factor x * v) :=
  Finset.sum_congr rfl fun i _ => by simp only [Pi.mul_apply]; ring

/-- A move keeps minima. -/
theorem isMinimum_pullback_iff (hx : φ.pullback x ∈ σ.M) :
    IsMinimum (φ.pullback ⁻¹' σ.M) x ↔ IsMinimum σ.M (φ.pullback x) := by
  have hp : 0 < φ.factor x (Fin.last k) := φ.deriv_pos _ _ _
  constructor
  · rintro ⟨hh, c, hc, h2⟩
    refine ⟨(φ.isHorizontal_pullback_iff σ hx).1 hh, _, φ.isCurveAt_mapCurve hc, ?_⟩
    rw [(φ.heightDeriv_mapCurve hh hc).1]
    exact mul_pos hp h2
  · rintro ⟨hh, c, hc, h2⟩
    obtain ⟨c', hc', rfl⟩ := φ.exists_mapCurve_eq hc
    have hh' := (φ.isHorizontal_pullback_iff σ hx).2 hh
    rw [(φ.heightDeriv_mapCurve hh' hc').1] at h2
    exact ⟨hh', c', hc', (pos_iff_pos_of_mul_pos h2).1 hp⟩

/-- A move keeps labelled maxima, the label multiplied by its factors. -/
theorem isMaximum_pullback_iff (hx : φ.pullback x ∈ σ.M) (w : Fin (k + 1) → ℝ) :
    IsMaximum (φ.pullback ⁻¹' σ.M) x (φ.factor x * w) ↔ IsMaximum σ.M (φ.pullback x) w := by
  have hp : 0 < φ.factor x (Fin.last k) := φ.deriv_pos _ _ _
  have hd : ∀ c, IsCurveAt (φ.pullback ⁻¹' σ.M) x c →
      w ⬝ᵥ deriv (φ.mapCurve x c) 0 = (φ.factor x * w) ⬝ᵥ deriv c 0 := fun c hc => by
    rw [φ.deriv_mapCurve (hc.contDiffAt.differentiableAt (by simp)) hc.apply_zero,
      φ.factor_mul_dotProduct]
  constructor
  · rintro ⟨hh, c, hc, h2, hw⟩
    refine ⟨(φ.isHorizontal_pullback_iff σ hx).1 hh, _, φ.isCurveAt_mapCurve hc, ?_, ?_⟩
    · rw [(φ.heightDeriv_mapCurve hh hc).1]
      exact mul_neg_of_pos_of_neg hp h2
    · rwa [hd c hc]
  · rintro ⟨hh, c, hc, h2, hw⟩
    obtain ⟨c', hc', rfl⟩ := φ.exists_mapCurve_eq hc
    have hh' := (φ.isHorizontal_pullback_iff σ hx).2 hh
    rw [(φ.heightDeriv_mapCurve hh' hc').1] at h2
    rw [hd c' hc'] at hw
    exact ⟨hh', c', hc', (pos_iff_neg_of_mul_neg h2).1 hp, hw⟩

end TangleGeneral.Generation.BoxMove
