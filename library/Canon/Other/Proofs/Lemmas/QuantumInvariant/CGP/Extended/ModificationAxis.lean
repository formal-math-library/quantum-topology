import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Chart
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.CoreDegree
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationMeridian

/-!
# A copy of space round the new strand of a modification

Inside the chart of the box of a modification there is a copy of space about the short left arc
that meets the modification in its axis alone, and the class of the modification takes a value
outside the integers on its circle.

## Main results

* `Canon.ColouredTriple.IsModificationWith.exists_axisChart`
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff

namespace Canon.ColouredTriple

open UnrolledWeightModule ModifiedStrand

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The shear that stands the short left arc upright through the origin. -/
private def upright (y : E3) : E3 := !₂[shortLeft (2 + y 2) + y 0, y 1, 2 + y 2]

private lemma injective_upright : Injective upright := fun a b h => by
  have h0 := congrArg (fun z : E3 => z 0) h
  have h1 := congrArg (fun z : E3 => z 1) h
  have h2 := congrArg (fun z : E3 => z 2) h
  simp [upright] at h0 h1 h2
  ext i
  fin_cases i
  · simp only [h2] at h0
    simpa using h0
  · exact h1
  · exact h2

private lemma isLocalDiffeomorphAt_upright (y : E3) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ upright y := by
  have hsl : ContDiff ℝ ∞ shortLeft :=
    contDiff_const.add (contDiff_const.mul (contDiff_bulge.comp (by fun_prop)))
  let e : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ :=
    { toFun := upright
      invFun := fun z => !₂[z 0 - shortLeft (z 2), z 1, z 2 - 2]
      left_inv := fun z => by ext i; fin_cases i <;> simp [upright]
      right_inv := fun z => by ext i; fin_cases i <;> simp [upright]
      contMDiff_toFun := ContDiff.contMDiff (contDiff_euclidean.2 fun i => by
        fin_cases i <;> simp [upright] <;> fun_prop)
      contMDiff_invFun := ContDiff.contMDiff (contDiff_euclidean.2 fun i => by
        fin_cases i <;> simp <;> fun_prop) }
  exact e.isLocalDiffeomorph y

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r}
  {φ : E3 → X.manifold.carrier} {P W : UnrolledWeightModule r} {α : ℂ}
  {f : CouponColour (UnrolledWeightModule r) [(P, true)]
    [(highestWeightModule r α, true), (W, true)]}
  {g : CouponColour (UnrolledWeightModule r) [(highestWeightModule r α, true), (W, true)]
    [(P, true)]}
  {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (𝓡 3) X.manifold.carrier}
  {ω' : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

/-- **A copy of space round the new strand.** -/
theorem IsModificationWith.exists_axisChart (h : X.IsModificationWith φ f g G ω') :
    ∃ (ψ : E3 → X.manifold.carrier) (μ : C(Circle, ↥G.imageᶜ)),
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ ∧ Injective ψ ∧ range ψ ⊆ range φ ∧
      (∀ x, ψ x ∈ G.image ↔ x 0 = 0 ∧ x 1 = 0) ∧
      (∀ w : Circle, (μ w : X.manifold.carrier) = ψ !₂[(w : ℂ).re, (w : ℂ).im, 0]) ∧
      ω' (loopHomologyClass μ) ∉ integralDegrees := by
  set δ : ℝ := √2 / 16 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 / 8 := by
    have : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [hδ]; linarith
  set b := OpenPartialHomeomorph.univBall (0 : E3) δ
  have hb : ∀ x, b x = (δ * (√(1 + ‖x‖ ^ 2))⁻¹) • x := fun x => by
    simp only [b, OpenPartialHomeomorph.univBall, dif_pos hδ0]
    show δ • ((√(1 + ‖x‖ ^ 2))⁻¹ • x) +ᵥ (0 : E3) = _
    simp [smul_smul]
  have hk : ∀ x : E3, 0 < δ * (√(1 + ‖x‖ ^ 2))⁻¹ := fun x => by positivity
  have hsrc : ∀ x, x ∈ b.source := fun x => by simp [b]
  have hsmall : ∀ x i, |b x i| < 1 / 8 := fun x i => by
    have := b.map_source (hsrc x)
    rw [OpenPartialHomeomorph.univBall_target _ hδ0, mem_ball_zero_iff] at this
    exact ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (b x) i)).trans_lt
      (this.trans hδ1)
  have hstrip : ∀ x, upright (b x) ∈ shortStrip := fun x => by
    obtain ⟨a0, a0'⟩ := abs_lt.1 (hsmall x 0)
    obtain ⟨a2, a2'⟩ := abs_lt.1 (hsmall x 2)
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp [upright] <;>
      linarith [shortGap (2 + b x 2), hsmall x 1]
  set ψ : E3 → X.manifold.carrier := boxCoordinates φ ∘ upright ∘ b
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ψ := fun x =>
    IsLocalDiffeomorphAt.comp (𝓡 3) X.manifold.carrier
      (IsLocalDiffeomorphAt.comp (𝓡 3) E3 (isLocalDiffeomorphAt_univBall hδ0 x)
        (isLocalDiffeomorphAt_upright _))
      (h.isModificationBox.isLocalDiffeomorph_coordinates _)
  have hinj : Injective ψ := h.isModificationBox.injective_coordinates.comp
    (injective_upright.comp fun x y e => b.injOn (hsrc x) (hsrc y) e)
  have hiff : ∀ x, ψ x ∈ G.image ↔ x 0 = 0 ∧ x 1 = 0 := fun x => by
    rw [show ψ x = boxCoordinates φ (upright (b x)) from rfl, h.mem_image_strip_iff (hstrip x)]
    simp [upright, hb, (hk x).ne', and_comm]
  have hμ : ∀ w : Circle, ψ !₂[(w : ℂ).re, (w : ℂ).im, 0] ∉ G.image := fun w hw => by
    obtain ⟨h0, h1⟩ := (hiff _).1 hw
    simp at h0 h1
    exact Circle.coe_ne_zero w (Complex.ext h0 h1)
  let μ : C(Circle, ↥G.imageᶜ) := ⟨fun w => ⟨_, hμ w⟩, by
    refine Continuous.subtype_mk (hloc.contMDiff.continuous.comp ?_) _
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)⟩
  refine ⟨ψ, μ, hloc, hinj, ?_, hiff, fun w => rfl, notMem_integralDegrees.2 fun m e => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  have hval := h.omega_shortLoop (γ := μ) fun w => by
    have hn : ‖(!₂[(w : ℂ).re, (w : ℂ).im, 0] : E3)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
      have := Complex.sq_norm (w : ℂ)
      rw [Circle.norm_coe, Complex.normSq_apply] at this
      simp [Real.norm_eq_abs, sq_abs]
      nlinarith
    show ψ _ = _
    refine congrArg (boxCoordinates φ) ?_
    have e2 : δ * (√(1 + 1))⁻¹ = 1 / 16 := by
      rw [hδ, show (1 + 1 : ℝ) = 2 by norm_num]
      field_simp
    ext i
    simp only [Function.comp_apply, upright, hb, hn, e2]
    fin_cases i <;> simp [shortLeft_two] <;> ring
  rw [hval] at e
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq).1 e)
  refine h.ne_int (m - 2 * k + 1 - r) ?_
  push_cast
  rw [zsmul_eq_mul] at hk
  linear_combination hk

end Canon.ColouredTriple

end
