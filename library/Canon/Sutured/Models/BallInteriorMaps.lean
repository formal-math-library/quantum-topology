import Canon.Sutured.Models.BallHalves

/-!
# Maps of the ball given in coordinates

A self-map of the closed 3-ball that is the restriction of a map of space is smooth at a point
that it sends inside, and keeps positive frames where the differential of that map of space has
positive determinant.

## Main definitions

* `Sutured.Test.KeepsPositive`: a linear map of space keeps the orientation.
-/

open scoped Manifold ContDiff
open Module Set Manifold

noncomputable section

namespace Sutured.Test

/-- The linear map carries positive triples to positive triples. -/
def KeepsPositive (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ x : Fin 3 → EuclideanSpace ℝ (Fin 3),
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det x →
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i => L (x i)

theorem det_triple (x : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det x =
      x 0 0 * x 1 1 * x 2 2 - x 0 0 * x 2 1 * x 1 2 - x 1 0 * x 0 1 * x 2 2 +
        x 1 0 * x 2 1 * x 0 2 + x 2 0 * x 0 1 * x 1 2 - x 2 0 * x 1 1 * x 0 2 := by
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr]

theorem KeepsPositive.comp {L L' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (h : KeepsPositive L) (h' : KeepsPositive L') : KeepsPositive (L.comp L') :=
  fun x hx => h _ (h' x hx)

theorem KeepsPositive.fderiv_comp {F G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 3)} (hF : DifferentiableAt ℝ F u)
    (hG : DifferentiableAt ℝ G (F u)) (h : KeepsPositive (fderiv ℝ G (F u)))
    (h' : KeepsPositive (fderiv ℝ F u)) : KeepsPositive (fderiv ℝ (G ∘ F) u) := by
  rw [_root_.fderiv_comp u hG hF]
  exact h.comp h'

/-- A map that scales the first two coordinates and whose last coordinate has an upper triangular
differential keeps the orientation. -/
theorem keepsPositive_of_lower {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {a b k p q : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (h0 : ∀ v, L v 0 = a * v 0)
    (h1 : ∀ v, L v 1 = b * v 1) (h2 : ∀ v, L v 2 = p * v 0 + q * v 1 + k * v 2) :
    KeepsPositive L := fun x hx => by
  rw [det_triple] at hx ⊢
  simp only [h0, h1, h2]
  exact (mul_pos (mul_pos (mul_pos ha hb) hk) hx).trans_eq (by ring)

/-- A map whose differential only adds multiples of the last coordinate keeps the orientation. -/
theorem keepsPositive_of_upper {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {a k p q : ℝ} (ha : 0 < a) (hk : 0 < k) (h0 : ∀ v, L v 0 = a * v 0 + p * v 2)
    (h1 : ∀ v, L v 1 = a * v 1 + q * v 2) (h2 : ∀ v, L v 2 = k * v 2) :
    KeepsPositive L := fun x hx => by
  rw [det_triple] at hx ⊢
  simp only [h0, h1, h2]
  exact (mul_pos (mul_pos (mul_pos ha ha) hk) hx).trans_eq (by ring)

/-- A multiple of the identity that depends on the height keeps the orientation when it and the
derivative of the height grow positively. -/
theorem keepsPositive_fderiv_smul {f : ℝ → ℝ} {f' : ℝ} {u : EuclideanSpace ℝ (Fin 3)}
    (hf : HasDerivAt f f' (u 2)) (h0 : 0 < f (u 2)) (h : 0 < f (u 2) + f' * u 2) :
    KeepsPositive (fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) => f (v 2) • v) u) := by
  have hd := (hf.comp_hasFDerivAt u
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt).smul
      (hasFDerivAt_id u)
  rw [show fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) => f (v 2) • v) u = _ from hd.fderiv]
  refine keepsPositive_of_upper (a := f (u 2)) (k := f (u 2) + f' * u 2) (p := f' * u 0)
    (q := f' * u 1) h0 h (fun v => ?_) (fun v => ?_) fun v => ?_ <;>
  · simp
    ring

/-- A map that scales the first two coordinates and is affine with positive slope along each
vertical line keeps the orientation. -/
theorem keepsPositive_fderiv_fibrewise {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 3)} {a b k : ℝ} (hF : DifferentiableAt ℝ F u) (ha : 0 < a)
    (hb : 0 < b) (hk : 0 < k) (h0 : ∀ v, F v 0 = a * v 0) (h1 : ∀ v, F v 1 = b * v 1)
    (h2 : ∀ τ : ℝ, F (u + τ • EuclideanSpace.single 2 1) 2 = F u 2 + τ * k) :
    KeepsPositive (fderiv ℝ F u) := by
  set L := fderiv ℝ F u
  have hcomp : ∀ (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)),
      HasDerivAt (fun τ : ℝ => F (u + τ • v) i) (L v i) 0 := by
    intro i v
    have hl : HasDerivAt (fun τ : ℝ => u + τ • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
    exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hF.hasFDerivAt) hl)
  have key : ∀ (c : ℝ) (i : Fin 3), (∀ v, F v i = c * v i) → ∀ v, L v i = c * v i := fun c i h v =>
    (hcomp i v).unique ((((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (u i)).const_mul c
      |>.congr_of_eventuallyEq (.of_forall fun τ => by simp [h]) |>.congr_deriv (by simp))
  have hk' : L (EuclideanSpace.single 2 1) 2 = k :=
    (hcomp 2 _).unique ((((hasDerivAt_id (0 : ℝ)).mul_const k).const_add (F u 2))
      |>.congr_of_eventuallyEq (.of_forall fun τ => h2 τ) |>.congr_deriv (by simp))
  refine keepsPositive_of_lower ha hb hk (key a 0 h0) (key b 1 h1)
    (p := L (EuclideanSpace.single 0 1) 2) (q := L (EuclideanSpace.single 1 1) 2) fun v => ?_
  have e : v = v 0 • EuclideanSpace.single 0 (1 : ℝ) + v 1 • EuclideanSpace.single 1 (1 : ℝ) +
      v 2 • EuclideanSpace.single 2 (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [e]
  simp [hk']
  ring

/-- A continuous map of the ball given by a map of space is smooth at a point that it sends
inside. -/
theorem contMDiffAt_of_val {h : ClosedBall 3 → ClosedBall 3}
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hc : Continuous h)
    (hF : ∀ p, (h p).val = F p.val) {p : ClosedBall 3} (hd : ContDiffAt ℝ ∞ F p.val)
    (hp : ‖(h p).val‖ < 1) : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ h p := by
  have hne : (h p).val ≠ ClosedBall.pole 3 := fun e => by
    rw [e, ClosedBall.norm_pole] at hp
    exact lt_irrefl _ hp
  set U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearIsometryEquiv.refl ℝ _
  have hmax : ClosedBall.chart U ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ (ClosedBall 3) :=
    ClosedBall.chart_mem_maximalAtlas U
  have hsrc : h p ∈ (ClosedBall.chart U).source := hne
  rw [ContMDiffAt, contMDiffWithinAt_iff_target_of_mem_maximalAtlas hmax hsrc]
  refine ⟨hc.continuousAt.continuousWithinAt, ?_⟩
  have h1 : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (((fun v => EuclideanGeometry.inversion (ClosedBall.pole 3) (Real.sqrt 2) (U v)) ∘ F) ∘
        ClosedBall.val) p :=
    (ContDiffAt.comp p.val
      (g := fun v => EuclideanGeometry.inversion (ClosedBall.pole 3) (Real.sqrt 2) (U v))
      (f := F)
      (ContDiffAt.inversion contDiffAt_const contDiffAt_const U.contDiff.contDiffAt
        (show U (F p.val) ≠ _ from hF p ▸ hne)) hd).comp_contMDiffAt (ClosedBall.contMDiff_val p)
  refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
  have hopen : IsOpen {z : ClosedBall 3 | (h z).val ≠ ClosedBall.pole 3} :=
    isOpen_ne_fun (ClosedBall.continuous_val.comp hc) continuous_const
  filter_upwards [hopen.mem_nhds hne] with z hz
  simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
    modelWithCornersEuclideanHalfSpace_toFun, ← hF]
  exact ClosedBall.val_chart_apply U (x := h z) hz

/-- Such a map keeps positive frames where its differential in space keeps the orientation. -/
theorem isPositiveFrame_of_val {h : ClosedBall 3 → ClosedBall 3}
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : ∀ p, (h p).val = F p.val) {p : ClosedBall 3} (hd : DifferentiableAt ℝ F p.val)
    (hh : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ h p) (hk : KeepsPositive (fderiv ℝ F p.val))
    {v : Fin 3 → TangentSpace (𝓡∂ 3) p}
    (hv : IsPositiveFrame (ClosedBall.orientation 3) p v) :
    IsPositiveFrame (ClosedBall.orientation 3) (h p)
      fun k => mfderiv (𝓡∂ 3) (𝓡∂ 3) h p (v k) := by
  obtain ⟨b, hb, ho⟩ := hv
  have hpos := (ClosedBall.orientation_eq_iff_det_pos p b).1 ho
  refine exists_basis_orientation_eq (p := h p)
    (fun k => mfderiv (𝓡∂ 3) (𝓡∂ 3) h p (v k)) ?_
  have hval := (ClosedBall.contMDiff_val (n := 3) p).mdifferentiableAt
    (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have e1 := mvfderiv_comp_mfderiv (x := p)
    ((ClosedBall.contMDiff_val (n := 3) (h p)).mdifferentiableAt (by simp))
    (hh.mdifferentiableAt (by simp))
  have e2 : mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (ClosedBall.val ∘ h) p =
      (fderiv ℝ F p.val).comp
        (mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → _) p) := by
    rw [show (ClosedBall.val ∘ h : ClosedBall 3 → _) = F ∘ ClosedBall.val from funext hF,
      mfderiv_comp p hd.mdifferentiableAt hval, mfderiv_eq_fderiv]
    rfl
  have key : ∀ w, mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → _) (h p)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) h p w) =
        fderiv ℝ F p.val (mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → _) p w) :=
    fun w => (congrArg (fun L => L w) e1).symm.trans (congrArg (fun L => L w) e2)
  simp only [key]
  refine hk _ (hpos.trans_eq ?_)
  congr 1
  funext i
  rw [hb]
  rfl

end Sutured.Test
