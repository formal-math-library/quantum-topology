import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Blend
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Profile
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Track
import Canon.Other.Proofs.TQFT.Extended.DiffeoAlong

/-!
# Interpolating profiles

If all convex combinations of two surface profiles are regular and, outside a box, the two have
the same signs, their 2-bordisms are equivalent; if they have the same signs only early, late and
far out in position, and far below and far above do not depend on height, their 2-bordisms are
diffeomorphic along diffeomorphisms of their ends which are the identity far out in time.

## Main results

* `Bord2.SurfaceProfile.isEquivalent_of_interpolation`
* `Bord2.SurfaceProfile.exists_along_of_interpolation`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon.Bord2

open SignedSubmanifold

variable {ε : Type*} [InvolutiveNeg ε] {a : ε}

/-- A plateau: one up to `R` and zero from `R + 2` on, on either side. -/
def plateau (R x : ℝ) : ℝ := smoothPlateau (-R - 2) (R + 2) x

theorem contDiff_plateau (R : ℝ) : ContDiff ℝ ∞ (plateau R) := contDiff_smoothPlateau _ _

theorem plateau_mem_Icc (R x : ℝ) : plateau R x ∈ Icc (0 : ℝ) 1 := smoothPlateau_mem_Icc _ _ _

theorem plateau_eventually_eq_one {R x : ℝ} (h : |x| ≤ R) :
    ∀ᶠ y in 𝓝 x, plateau R y = 1 := by
  rw [abs_le] at h
  filter_upwards [Ioo_mem_nhds (show -R - 1 < x by linarith) (show x < R + 1 by linarith)] with y hy
  exact smoothPlateau_eq_one (by linarith [hy.1]) (by linarith [hy.2])

theorem plateau_eq_zero {R x : ℝ} (h : R + 2 ≤ |x|) : plateau R x = 0 := by
  refine smoothPlateau_eq_zero ?_
  rcases le_abs.1 h with h | h
  · exact Or.inr h
  · exact Or.inl (by linarith)

section Box

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The blend towards `g` of a function with zeros in a strip of positions and with the signs of
`g` outside the strip and on an open set off which the weight is one. -/
def boxBlend (f g w : E → ℝ) (π : E →L[ℝ] ℝ) (R : ℝ) (A : Set E) (hA : IsOpen A)
    (hw : ContDiff ℝ ∞ w) (hwI : ∀ x, w x ∈ Icc (0 : ℝ) 1)
    (hwA : ∀ x, x ∉ A → ∀ᶠ y in 𝓝 x, w y = 1)
    (hsign : ∀ x, x ∈ A ∨ R < |π x| → SignType.sign (f x) = SignType.sign (g x))
    (hB : ∀ x, f x = 0 → |π x| ≤ R)
    (hreg : ∀ c ∈ Icc (0 : ℝ) 1, IsRegularFunction fun x ↦ (1 - c) * f x + c * g x) : Blend E where
  first := f
  second := g
  weight := w
  cutoff x := plateau R (π x)
  agree := A ∪ {x | R < |π x|}
  isOpen_agree := hA.union (isOpen_lt continuous_const π.continuous.abs)
  contDiff_weight := hw
  contDiff_cutoff := (contDiff_plateau R).comp π.contDiff
  weight_mem := hwI
  regular := hreg
  sign_eq x hx := hsign x hx
  weight_eq x hx := by
    have h := hwA x fun h ↦ hx (Or.inl h)
    filter_upwards [h] with y hy
    rw [hy, h.self_of_nhds]
  cutoff_eq_one c hc x hx := by
    refine π.continuous.continuousAt.eventually (plateau_eventually_eq_one ?_)
    by_contra! h
    have hs := hsign x (Or.inr h)
    have hf : f x ≠ 0 := fun h0 ↦ absurd (hB x h0) (not_le.2 h)
    rcases lt_or_gt_of_ne hf with h0 | h0
    · rw [sign_neg h0, eq_comm, sign_eq_neg_one_iff] at hs
      exact (combination_neg hc h0 hs).ne hx
    · rw [sign_pos h0, eq_comm, sign_eq_one_iff] at hs
      exact (combination_pos hc h0 hs).ne' hx

/-- A function equal near a height to a function of the other variables makes that one regular. -/
theorem IsRegularFunction.of_comp_snd {F : ℝ × E → ℝ} {G : E → ℝ} (hF : IsRegularFunction F)
    {U : Set ℝ} (hU : IsOpen U) {s : ℝ} (hs : s ∈ U) (h : ∀ r ∈ U, ∀ x, F (r, x) = G x) :
    IsRegularFunction G := by
  have hG : ContDiff ℝ ∞ G := by
    rw [show G = fun x ↦ F (s, x) from funext fun x ↦ (h s hs x).symm]
    exact hF.contDiff.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨hG, fun x hx h0 ↦ hF.fderiv_ne_zero (s, x) ((h s hs x).trans hx) ?_⟩
  have he : F =ᶠ[𝓝 (s, x)] fun z ↦ G z.2 :=
    (continuous_fst.continuousAt.eventually (hU.mem_nhds hs)).mono fun z hz ↦ h z.1 hz z.2
  have hd : HasFDerivAt (fun z : ℝ × E ↦ G z.2)
      ((fderiv ℝ G x).comp (ContinuousLinearMap.snd ℝ ℝ E)) (s, x) :=
    (hG.differentiable (by simp) x).hasFDerivAt.comp (s, x) hasFDerivAt_snd
  rw [he.fderiv_eq, hd.fderiv, h0, ContinuousLinearMap.zero_comp]

/-- Where a path does not depend on height, its field is that of the path of the other
variables. -/
theorem velocity_comp_snd {d : ℕ} (P : LevelPath (ℝ × E) (d + 2)) (P' : LevelPath E (d + 1))
    (hb : P.basis = lineBasis P'.basis) {u s : ℝ} {x : E}
    (hfn : P.fn =ᶠ[𝓝 (u, (s, x))] fun z ↦ P'.fn (z.1, z.2.2))
    (hc : P.cutoff (s, x) = P'.cutoff x) :
    P.velocity (u, (s, x)) = (0, P'.velocity (u, x)) := by
  set Φ : ℝ × ℝ × E →L[ℝ] ℝ × E := (ContinuousLinearMap.fst ℝ ℝ (ℝ × E)).prod
    ((ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × E)))
  have hd : fderiv ℝ P.fn (u, (s, x)) = (fderiv ℝ P'.fn (u, x)).comp Φ := by
    rw [hfn.fderiv_eq]
    exact ((P'.contDiff_fn.differentiable (by simp) (u, x)).hasFDerivAt.comp (u, (s, x))
      Φ.hasFDerivAt).fderiv
  have h0 : P.partialAt 0 (u, (s, x)) = 0 := by
    simp [LevelPath.partialAt, hd, hb, lineBasis_zero, Φ, ← Prod.zero_eq_mk]
  have hsucc : ∀ i, P.partialAt i.succ (u, (s, x)) = P'.partialAt i (u, x) := fun i ↦ by
    simp [LevelPath.partialAt, hd, hb, lineBasis_succ, Φ]
  have hr : P.rate (u, (s, x)) = P'.rate (u, x) := by simp [LevelPath.rate, hd, Φ]
  have hg : P.gradSq (u, (s, x)) = P'.gradSq (u, x) := by
    simp [LevelPath.gradSq, Fin.sum_univ_succ, h0, hsucc]
  have hw : P.weight (u, (s, x)) = P'.weight (u, x) := by
    simp [LevelPath.weight, hg, hfn.eq_of_nhds]
  simp only [LevelPath.velocity, hr, hc, hw, Fin.sum_univ_succ (n := d + 1), h0, hsucc, zero_smul,
    zero_add]
  ext <;> simp [hb, lineBasis_succ, Prod.fst_sum, Prod.snd_sum]

end Box

/-- The map of surface space given by a map of height, time and position on the line. -/
def surfaceMap (θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : SurfaceAmbient → SurfaceAmbient :=
  lineTag.prodId.prodId.toFun ∘ θ ∘ lineTag.prodId.prodId.invFun

/-- The map of time and space given by a map of time and position on the line. -/
def curveMap (θ : ℝ × ℝ → ℝ × ℝ) : ℝ × BordismAmbient → ℝ × BordismAmbient :=
  lineTag.prodId.toFun ∘ θ ∘ lineTag.prodId.invFun

theorem surfaceMap_apply (θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (q : SurfaceAmbient) :
    surfaceMap θ q = ((θ (q.1, q.2.1, firstCoord q.2.2)).1, (θ (q.1, q.2.1, firstCoord q.2.2)).2.1,
      (θ (q.1, q.2.1, firstCoord q.2.2)).2.2 • firstAxis) := rfl

theorem curveMap_apply (θ : ℝ × ℝ → ℝ × ℝ) (q : ℝ × BordismAmbient) :
    curveMap θ q = ((θ (q.1, firstCoord q.2)).1, (θ (q.1, firstCoord q.2)).2 • firstAxis) := rfl

variable {F F' : ℝ × ℝ × ℝ → ℝ} {G G' : ℝ × ℝ → ℝ}

theorem isSignedMap_surfaceMap (hF : IsRegularFunction F) (hF' : IsRegularFunction F') {θ}
    (h : IsSignedMap θ (zeroSet surfaceBasis hF a) (zeroSet surfaceBasis hF' a)) :
    IsSignedMap (surfaceMap θ) (lineSurface hF a) (lineSurface hF' a) :=
  (isSignedMap_map _ _).comp (h.comp (isSignedMap_map_inv _ _))

theorem isSignedMap_curveMap (hG : IsRegularFunction G) (hG' : IsRegularFunction G') {θ}
    (h : IsSignedMap θ (zeroSet curveBasis hG a) (zeroSet curveBasis hG' a)) :
    IsSignedMap (curveMap θ) (lineCurve hG a) (lineCurve hG' a) :=
  (isSignedMap_map _ _).comp (h.comp (isSignedMap_map_inv _ _))

theorem surfaceMap_surfaceMap (hF : IsRegularFunction F) {θ θ' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : ∀ x, θ' (θ x) = x) :
    LeftInvOn (surfaceMap θ') (surfaceMap θ) (lineSurface hF a).carrier := fun q hq ↦ by
  obtain ⟨-, h2⟩ := (mem_lineSurface hF).1 hq
  simp [surfaceMap_apply, firstCoord_firstAxis, h, h2]

theorem curveMap_curveMap (hG : IsRegularFunction G) {θ θ' : ℝ × ℝ → ℝ × ℝ}
    (h : ∀ x, θ' (θ x) = x) :
    LeftInvOn (curveMap θ') (curveMap θ) (lineCurve hG a).carrier := fun q hq ↦ by
  obtain ⟨-, h2⟩ := (mem_lineCurve hG).1 hq
  simp [curveMap_apply, firstCoord_firstAxis, h, h2]

theorem surfaceMap_eq_self (hF : IsRegularFunction F) {θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {q : SurfaceAmbient} (hq : q ∈ (lineSurface hF a).carrier)
    (h : θ (q.1, q.2.1, firstCoord q.2.2) = (q.1, q.2.1, firstCoord q.2.2)) :
    surfaceMap θ q = q := by
  obtain ⟨-, h2⟩ := (mem_lineSurface hF).1 hq
  simp [surfaceMap_apply, h, h2]

theorem surfaceMap_spec (hF : IsRegularFunction F) (hF' : IsRegularFunction F')
    (θ : ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ) (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ θ.symm)
    (hdet : ∀ x, 0 < LinearMap.det (fderiv ℝ θ x).toLinearMap)
    (hs : ∀ x, SignType.sign (F' (θ x)) = SignType.sign (F x)) :
    IsSignedMap (surfaceMap θ) (lineSurface hF a) (lineSurface hF' a) ∧
      IsSignedMap (surfaceMap θ.symm) (lineSurface hF' a) (lineSurface hF a) ∧
      LeftInvOn (surfaceMap θ.symm) (surfaceMap θ) (lineSurface hF a).carrier ∧
      LeftInvOn (surfaceMap θ) (surfaceMap θ.symm) (lineSurface hF' a).carrier :=
  ⟨isSignedMap_surfaceMap hF hF' (isSignedMap_zeroSet hF hF' a θ hθ hθ' (fun x _ ↦ hdet x) hs),
    isSignedMap_surfaceMap hF' hF (isSignedMap_zeroSet hF' hF a θ.symm hθ' hθ
      (fun x _ ↦ det_fderiv_symm_pos θ hθ hθ' hdet x)
      fun x ↦ by rw [← hs (θ.symm x), θ.apply_symm_apply]),
    surfaceMap_surfaceMap hF θ.symm_apply_apply, surfaceMap_surfaceMap hF' θ.apply_symm_apply⟩

theorem curveMap_spec (hG : IsRegularFunction G) (hG' : IsRegularFunction G')
    (θ : ℝ × ℝ ≃ₜ ℝ × ℝ) (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ θ.symm)
    (hdet : ∀ x, 0 < LinearMap.det (fderiv ℝ θ x).toLinearMap)
    (hs : ∀ x, SignType.sign (G' (θ x)) = SignType.sign (G x)) :
    IsSignedMap (curveMap θ) (lineCurve hG a) (lineCurve hG' a) ∧
      IsSignedMap (curveMap θ.symm) (lineCurve hG' a) (lineCurve hG a) ∧
      LeftInvOn (curveMap θ.symm) (curveMap θ) (lineCurve hG a).carrier ∧
      LeftInvOn (curveMap θ) (curveMap θ.symm) (lineCurve hG' a).carrier :=
  ⟨isSignedMap_curveMap hG hG' (isSignedMap_zeroSet hG hG' a θ hθ hθ' (fun x _ ↦ hdet x) hs),
    isSignedMap_curveMap hG' hG (isSignedMap_zeroSet hG' hG a θ.symm hθ' hθ
      (fun x _ ↦ det_fderiv_symm_pos θ hθ hθ' hdet x)
      fun x ↦ by rw [← hs (θ.symm x), θ.apply_symm_apply]),
    curveMap_curveMap hG θ.symm_apply_apply, curveMap_curveMap hG' θ.apply_symm_apply⟩

variable {p q : ℝ → ℝ} {γ γ' δ δ' : CurveProfile p q} {X Y : BordismPoints ε} {R : ℝ}

/-- The blend of two functions of height, time and position with the same signs far out in time
and in position. -/
def surfaceBlend (F F' : ℝ × ℝ × ℝ → ℝ) (R : ℝ)
    (hsign : ∀ x : ℝ × ℝ × ℝ, R < |x.2.1| ∨ R < |x.2.2| →
      SignType.sign (F x) = SignType.sign (F' x))
    (hB : ∀ x, F x = 0 → |x.2.2| ≤ R)
    (hreg : ∀ c ∈ Icc (0 : ℝ) 1, IsRegularFunction fun x ↦ (1 - c) * F x + c * F' x) :
    Blend (ℝ × ℝ × ℝ) :=
  boxBlend F F' (fun x ↦ plateau R x.2.1)
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) R
    {x | R < |x.2.1|} (isOpen_lt continuous_const continuous_snd.fst.abs)
    ((contDiff_plateau R).comp (contDiff_fst.comp contDiff_snd)) (fun _ ↦ plateau_mem_Icc _ _)
    (fun _ hx ↦ continuous_snd.fst.continuousAt.eventually
      (plateau_eventually_eq_one (not_lt.1 hx))) hsign hB hreg

/-- The blend of two functions of time and position with the same signs far out in both. -/
def planeBlend (g h : ℝ × ℝ → ℝ) (R : ℝ)
    (hsign : ∀ x : ℝ × ℝ, R < |x.1| ∨ R < |x.2| → SignType.sign (g x) = SignType.sign (h x))
    (hB : ∀ x, g x = 0 → |x.2| ≤ R)
    (hreg : ∀ c ∈ Icc (0 : ℝ) 1, IsRegularFunction fun x ↦ (1 - c) * g x + c * h x) :
    Blend (ℝ × ℝ) :=
  boxBlend g h (fun x ↦ plateau R x.1) (ContinuousLinearMap.snd ℝ ℝ ℝ) R
    {x | R < |x.1|} (isOpen_lt continuous_const continuous_fst.abs)
    ((contDiff_plateau R).comp contDiff_fst) (fun _ ↦ plateau_mem_Icc _ _)
    (fun _ hx ↦ continuous_fst.continuousAt.eventually
      (plateau_eventually_eq_one (not_lt.1 hx))) hsign hB hreg

theorem not_mem_Icc_plateau {x : ℝ} (h : x ∉ Icc (-R - 2) (R + 2)) : plateau R x = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  exact smoothPlateau_eq_zero (h.imp le_of_lt le_of_lt)

/-- Over an open set of heights on which both functions are those of curves, the diffeomorphism
of their blend is a diffeomorphism of the plane, the identity far out in time. -/
theorem exists_planeDiffeo {F F' : ℝ × ℝ × ℝ → ℝ} {g h : ℝ × ℝ → ℝ} {hsign hB hreg}
    {U : Set ℝ} (hU : IsOpen U) {s₀ : ℝ} (hs₀ : s₀ ∈ U)
    (hF : ∀ s ∈ U, ∀ x, F (s, x) = g x ∧ F' (s, x) = h x)
    {hc} {θ : ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ}
    (hθ : ∀ c : ℝ → ℝ × ℝ × ℝ, (∀ u, HasDerivAt c
      (((surfaceBlend F F' R hsign hB hreg).path surfaceBasis hc).velocity (u, c u)) u) →
        θ (c 0) = c 1) :
    ∃ θ₂ : ℝ × ℝ ≃ₜ ℝ × ℝ, ContDiff ℝ ∞ θ₂ ∧ ContDiff ℝ ∞ θ₂.symm ∧
      (∀ x, SignType.sign (h (θ₂ x)) = SignType.sign (g x)) ∧
      (∀ x, 0 < LinearMap.det (fderiv ℝ θ₂ x).toLinearMap) ∧
      (∀ x, R + 2 ≤ |x.1| → θ₂ x = x ∧ θ₂.symm x = x) ∧
      ∀ s ∈ U, ∀ x, θ (s, x) = (s, θ₂ x) ∧ θ.symm (s, x) = (s, θ₂.symm x) := by
  have hsign₂ : ∀ x : ℝ × ℝ, R < |x.1| ∨ R < |x.2| →
      SignType.sign (g x) = SignType.sign (h x) := fun x hx ↦ by
    rw [← (hF s₀ hs₀ x).1, ← (hF s₀ hs₀ x).2]
    exact hsign (s₀, x) hx
  have hB₂ : ∀ x, g x = 0 → |x.2| ≤ R := fun x hx ↦ hB (s₀, x) ((hF s₀ hs₀ x).1.trans hx)
  have hreg₂ : ∀ c ∈ Icc (0 : ℝ) 1, IsRegularFunction fun x ↦ (1 - c) * g x + c * h x :=
    fun c hcI ↦ (hreg c hcI).of_comp_snd hU hs₀ fun r hr x ↦ by
      simp [(hF r hr x).1, (hF r hr x).2]
  set D := planeBlend g h R hsign₂ hB₂ hreg₂
  have hK := D.exists_isCompact (K := Icc (-R - 2) (R + 2) ×ˢ Icc (-R - 2) (R + 2))
    (isClosed_Icc.prod isClosed_Icc) (fun x hx ↦ (not_and_or.1 (mt mem_prod.2 hx)).imp
      not_mem_Icc_plateau not_mem_Icc_plateau)
    (isCompact_Icc.prod isCompact_Icc) fun x hx ↦
      ⟨0, by rwa [add_zero], Eventually.of_forall fun k ↦ by simp⟩
  obtain ⟨θ₂, h₁, h₂, h₃, h₄, h₅, hflow, hex⟩ := D.exists_diffeo curveBasis hK fun x hx ↦
    (plateau_eventually_eq_one (not_lt.1 fun h ↦ hx (Or.inl h))).self_of_nhds
  have hlift : ∀ s ∈ U, ∀ x, θ (s, x) = (s, θ₂ x) := fun s hs x ↦ by
    obtain ⟨c, hc0, hcd⟩ := hex x
    have h1 := hθ (fun u ↦ (s, c u)) fun u ↦ by
      refine ((hasDerivAt_const u s).prodMk (hcd u)).congr_deriv (velocity_comp_snd
        ((surfaceBlend F F' R hsign hB hreg).path surfaceBasis hc) (D.path curveBasis hK) rfl
        ?_ rfl).symm
      filter_upwards [continuous_snd.fst.continuousAt.eventually (hU.mem_nhds hs)] with z hz
      show (surfaceBlend F F' R hsign hB hreg).fn z = D.fn (z.1, z.2.2)
      simp [Blend.fn, D, surfaceBlend, planeBlend, boxBlend, (hF z.2.1 hz z.2.2).1,
        (hF z.2.1 hz z.2.2).2]
    simpa [hc0, ← hflow c hcd] using h1
  refine ⟨θ₂, h₁, h₂, h₃, h₄, fun x hx ↦ h₅ x (plateau_eq_zero hx), fun s hs x ↦
    ⟨hlift s hs x, ?_⟩⟩
  rw [θ.symm_apply_eq, hlift s hs, θ₂.apply_symm_apply]

theorem curveMap_eq_self_of_fix {R : ℝ} {θ : ℝ × ℝ → ℝ × ℝ}
    (h : ∀ x, R ≤ |x.1| → θ x = x) {z : ℝ × BordismAmbient} (hR : R ≤ |z.1|)
    (hz : firstCoord z.2 • firstAxis = z.2) : curveMap θ z = z := by
  rw [curveMap_apply, h (z.1, firstCoord z.2) hR, hz]

theorem isShiftAtEnds_curveMap (hG : IsRegularFunction G) {θ : ℝ × ℝ → ℝ × ℝ}
    (h : ∀ x, R ≤ |x.1| → θ x = x) :
    IsShiftAtEnds Prod.fst (1, 0) (curveMap θ) (lineCurve hG a).carrier := fun R' ↦ by
  refine ⟨max R (max R' 0), fun z hz ↦ ?_⟩
  have hR := le_max_left R (max R' 0)
  have hR' := (le_max_left R' 0).trans (le_max_right R (max R' 0))
  have h0 := (le_max_right R' 0).trans (le_max_right R (max R' 0))
  have hline := ((mem_lineCurve hG).1 hz).2
  refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · have hf := curveMap_eq_self_of_fix h (le_abs.2 (Or.inl (by linarith))) hline
    refine ⟨by rw [hf]; linarith, fun b hb ↦ ?_⟩
    rw [hf]
    exact curveMap_eq_self_of_fix h (le_abs.2 (Or.inl (by simp; linarith))) (by simpa using hline)
  · have hf := curveMap_eq_self_of_fix h (le_abs.2 (Or.inr (by linarith))) hline
    refine ⟨by rw [hf]; linarith, fun b hb ↦ ?_⟩
    rw [hf]
    exact curveMap_eq_self_of_fix h (le_abs.2 (Or.inr (by simp; linarith))) (by simpa using hline)

/-- The diffeomorphism of curve bordisms of a diffeomorphism of the plane keeping signs. -/
theorem exists_curveDiffeo (γ δ : CurveProfile p q) (hX : IsLineEnd X p a) (hY : IsLineEnd Y q a)
    (θ : ℝ × ℝ ≃ₜ ℝ × ℝ) (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ θ.symm)
    (hdet : ∀ x, 0 < LinearMap.det (fderiv ℝ θ x).toLinearMap)
    (hs : ∀ x, SignType.sign (δ.fn (θ x)) = SignType.sign (γ.fn x))
    (hfix : ∀ x, R ≤ |x.1| → θ x = x ∧ θ.symm x = x) :
    ∃ φ : (γ.bordism hX hY).Diffeo (δ.bordism hX hY),
      φ.toFun = curveMap θ ∧ φ.invFun = curveMap θ.symm ∧
      ∀ z ∈ (γ.bordism hX hY).toSubmanifold.carrier, R < |z.1| → φ.toFun z = z := by
  obtain ⟨h1, h2, h3, h4⟩ := curveMap_spec (a := a) γ.regular δ.regular θ hθ hθ' hdet hs
  exact ⟨⟨_, _, h1, h2, h3, h4, isShiftAtEnds_curveMap γ.regular fun x hx ↦ (hfix x hx).1,
    isShiftAtEnds_curveMap δ.regular fun x hx ↦ (hfix x hx).2⟩, rfl, rfl, fun z hz hR ↦
      curveMap_eq_self_of_fix (fun x hx ↦ (hfix x hx).1) hR.le ((mem_lineCurve γ.regular).1 hz).2⟩

theorem hasBoundary_surfaceMap (hF : IsRegularFunction F) {θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {φ ψ : ℝ × ℝ → ℝ × ℝ} {R : ℝ} (hφ : ∀ s < -R, ∀ x, θ (s, x) = (s, φ x))
    (hψ : ∀ s, R < s → ∀ x, θ (s, x) = (s, ψ x))
    (hfix : ∀ x, R ≤ |x.2.1| → θ x = x) :
    TwoBordism.HasBoundary (surfaceMap θ) (lineSurface hF a).carrier (curveMap φ) (curveMap ψ) := by
  have hfix' : ∀ z : SurfaceAmbient, R ≤ |z.2.1| → firstCoord z.2.2 • firstAxis = z.2.2 →
      surfaceMap θ z = z := fun z hR hz ↦ by
    simp [surfaceMap_apply, hfix (z.1, z.2.1, firstCoord z.2.2) hR, hz]
  refine ⟨⟨-R, fun z hz ↦ ?_⟩, ⟨R, fun z hz ↦ ?_⟩, ⟨R, fun z hz hR ↦ ?_⟩, fun R' ↦ ?_⟩
  · rw [Prod.map_apply', id, curveMap_apply, surfaceMap_apply, hφ z.1 hz.2]
  · rw [Prod.map_apply', id, curveMap_apply, surfaceMap_apply, hψ z.1 hz.2]
  · rw [hfix' z hR.le ((mem_lineSurface hF).1 hz).2]
  · refine ⟨max R (max R' 0), fun z hz ↦ ?_⟩
    have hR := le_max_left R (max R' 0)
    have hR' := (le_max_left R' 0).trans (le_max_right R (max R' 0))
    have hline := ((mem_lineSurface hF).1 hz).2
    refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
    · have hf := hfix' z (le_abs.2 (Or.inl (by linarith))) hline
      refine ⟨by simp only [hf]; linarith, fun b hb ↦ ?_⟩
      rw [hf]
      exact hfix' _ (le_abs.2 (Or.inl (by simp; linarith))) (by simpa using hline)
    · have hf := hfix' z (le_abs.2 (Or.inr (by linarith))) hline
      refine ⟨by simp only [hf]; linarith, fun b hb ↦ ?_⟩
      rw [hf]
      exact hfix' _ (le_abs.2 (Or.inr (by simp; linarith))) (by simpa using hline)

namespace SurfaceProfile

/-- **Interpolation**: two surface profiles with the same signs outside a box and regular convex
combinations give equivalent 2-bordisms. -/
theorem isEquivalent_of_interpolation (S T : SurfaceProfile γ γ') (hX : IsLineEnd X p a)
    (hY : IsLineEnd Y q a)
    (hsign : ∃ R : ℝ, ∀ x : ℝ × ℝ × ℝ, R < |x.1| ∨ R < |x.2.1| ∨ R < |x.2.2| →
      SignType.sign (S.fn x) = SignType.sign (T.fn x))
    (hreg : ∀ c ∈ Icc (0 : ℝ) 1, IsRegularFunction fun x ↦ (1 - c) * S.fn x + c * T.fn x) :
    (S.bordism hX hY).IsEquivalent (T.bordism hX hY) := by
  obtain ⟨R₀, hR₀⟩ := hsign
  obtain ⟨B, hB⟩ := S.exists_bound
  set R := max R₀ B
  have hR : R₀ ≤ R := le_max_left _ _
  let D : Blend (ℝ × ℝ × ℝ) := boxBlend S.fn T.fn (fun x ↦ plateau R x.1 * plateau R x.2.1)
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) R
    {x | R < |x.1| ∨ R < |x.2.1|}
    ((isOpen_lt continuous_const continuous_fst.abs).union
      (isOpen_lt continuous_const continuous_snd.fst.abs))
    (((contDiff_plateau R).comp contDiff_fst).mul
      ((contDiff_plateau R).comp (contDiff_fst.comp contDiff_snd)))
    (fun x ↦ ⟨mul_nonneg (plateau_mem_Icc _ _).1 (plateau_mem_Icc _ _).1,
      mul_le_one₀ (plateau_mem_Icc _ _).2 (plateau_mem_Icc _ _).1 (plateau_mem_Icc _ _).2⟩)
    (fun x hx ↦ by
      simp only [mem_ofPred_eq, not_or, not_lt] at hx
      filter_upwards [continuous_fst.continuousAt.eventually (plateau_eventually_eq_one hx.1),
        continuous_snd.fst.continuousAt.eventually (plateau_eventually_eq_one hx.2)] with y h1 h2
      simp [h1, h2])
    (fun x hx ↦ hR₀ x (by
      rcases hx with (h | h) | h
      · exact Or.inl (hR.trans_lt h)
      · exact Or.inr (Or.inl (hR.trans_lt h))
      · exact Or.inr (Or.inr (hR.trans_lt h))))
    (fun x hx ↦ (hB x hx).trans (le_max_right _ _)) hreg
  have hK := D.exists_isCompact
    (K := Icc (-R - 2) (R + 2) ×ˢ Icc (-R - 2) (R + 2) ×ˢ Icc (-R - 2) (R + 2))
    (isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc))
    (fun x hx ↦ by
      simp only [mem_prod, not_and_or] at hx
      rcases hx with hx | hx | hx <;> simp [D, boxBlend, not_mem_Icc_plateau hx])
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) fun x hx ↦
      ⟨0, by rwa [add_zero], Eventually.of_forall fun k ↦ by simp⟩
  obtain ⟨θ, hθ, hθ', hs, hdet, hfix, -, -⟩ := D.exists_diffeo surfaceBasis hK fun x hx ↦ by
    simp only [D, boxBlend, mem_union, mem_ofPred_eq, not_or, not_lt] at hx
    simp [D, boxBlend, (plateau_eventually_eq_one hx.1.1).self_of_nhds,
      (plateau_eventually_eq_one hx.1.2).self_of_nhds]
  have hw : ∀ x : ℝ × ℝ × ℝ, R + 2 < |x.1| ∨ R + 2 < |x.2.1| → θ x = x ∧ θ.symm x = x :=
    fun x hx ↦ hfix x (by rcases hx with h | h <;> simp [D, boxBlend, plateau_eq_zero h.le])
  obtain ⟨h1, h2, h3, h4⟩ := surfaceMap_spec S.regular T.regular θ hθ hθ' hdet hs (a := a)
  refine ⟨R + 2, surfaceMap θ, surfaceMap θ.symm, h1, h2, h3, h4, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact surfaceMap_eq_self S.regular hx.1 (hw (x.1, x.2.1, firstCoord x.2.2) hx.2).1
  · exact surfaceMap_eq_self T.regular hx.1 (hw (x.1, x.2.1, firstCoord x.2.2) hx.2).2

/-- **Interpolation along the ends**: two surface profiles which at very negative and very
positive heights are their end curves, have the same signs far out in time and in position and
have regular convex combinations give 2-bordisms diffeomorphic along diffeomorphisms of their
ends which are the identity far out in time. -/
theorem exists_along_of_interpolation (S : SurfaceProfile γ γ') (T : SurfaceProfile δ δ')
    (hX : IsLineEnd X p a) (hY : IsLineEnd Y q a)
    (hends : ∃ R : ℝ, ∀ (s : ℝ) (x : ℝ × ℝ),
      (s < -R → S.fn (s, x) = γ.fn x ∧ T.fn (s, x) = δ.fn x) ∧
      (R < s → S.fn (s, x) = γ'.fn x ∧ T.fn (s, x) = δ'.fn x))
    (hsign : ∃ R : ℝ, ∀ x : ℝ × ℝ × ℝ, R < |x.2.1| ∨ R < |x.2.2| →
      SignType.sign (S.fn x) = SignType.sign (T.fn x))
    (hreg : ∀ c ∈ Icc (0 : ℝ) 1, IsRegularFunction fun x ↦ (1 - c) * S.fn x + c * T.fn x) :
    ∃ (φ : (γ.bordism hX hY).Diffeo (δ.bordism hX hY))
      (ψ : (γ'.bordism hX hY).Diffeo (δ'.bordism hX hY)) (R : ℝ),
      (∀ z ∈ (γ.bordism hX hY).toSubmanifold.carrier, R < |z.1| → φ.toFun z = z) ∧
      (∀ z ∈ (γ'.bordism hX hY).toSubmanifold.carrier, R < |z.1| → ψ.toFun z = z) ∧
      TwoBordism.IsDiffeomorphicAlong φ ψ (S.bordism hX hY) (T.bordism hX hY) := by
  obtain ⟨R₁, hR₁⟩ := hends
  obtain ⟨R₀, hR₀⟩ := hsign
  obtain ⟨B, hB⟩ := S.exists_bound
  set R := max (max R₀ R₁) B
  have hR : R₀ ≤ R ∧ R₁ ≤ R ∧ B ≤ R := ⟨(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  let D := surfaceBlend S.fn T.fn R
    (fun x hx ↦ hR₀ x (hx.imp hR.1.trans_lt hR.1.trans_lt))
    (fun x hx ↦ (hB x hx).trans hR.2.2) hreg
  have hlow : ∀ s ∈ Iio (-R), ∀ x, S.fn (s, x) = γ.fn x ∧ T.fn (s, x) = δ.fn x := fun s hs x ↦
    (hR₁ s x).1 (lt_of_lt_of_le hs (neg_le_neg hR.2.1))
  have hhigh : ∀ s ∈ Ioi R, ∀ x, S.fn (s, x) = γ'.fn x ∧ T.fn (s, x) = δ'.fn x := fun s hs x ↦
    (hR₁ s x).2 (lt_of_le_of_lt hR.2.1 hs)
  have hK := D.exists_isCompact
    (K := univ ×ˢ Icc (-R - 2) (R + 2) ×ˢ Icc (-R - 2) (R + 2))
    (isClosed_univ.prod (isClosed_Icc.prod isClosed_Icc))
    (fun x hx ↦ (not_and_or.1 (mt mem_prod.2 fun h ↦ hx ⟨trivial, h⟩)).imp
      not_mem_Icc_plateau not_mem_Icc_plateau)
    (C := Icc (-(|R| + 1)) (|R| + 1) ×ˢ Icc (-R - 2) (R + 2) ×ˢ Icc (-R - 2) (R + 2))
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) fun x hx ↦ by
      have habs := le_abs_self R
      have habs' := neg_abs_le R
      by_cases hin : |x.1| ≤ |R| + 1
      · exact ⟨0, ⟨by simpa using abs_le.1 hin, by simpa using hx.2⟩,
          Eventually.of_forall fun k ↦ by simp⟩
      rw [not_le, lt_abs] at hin
      rcases hin with hin | hin
      · refine ⟨(|R| + 1 - x.1, 0), ⟨?_, by simpa using hx.2⟩, ?_⟩
        · exact ⟨by simp; linarith, by simp⟩
        filter_upwards [(continuous_fst.tendsto (0 : ℝ × ℝ × ℝ)).eventually
          (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos)] with k hk
        obtain ⟨k₁, k₂⟩ := k
        have ea := hhigh (|R| + 1 + k₁) (show R < _ by linarith [hk.1]) (x.2 + k₂)
        have eb := hhigh (x.1 + k₁) (show R < _ by linarith [hk.1]) (x.2 + k₂)
        have e : x + (k₁, k₂) + (|R| + 1 - x.1, 0) = (|R| + 1 + k₁, x.2 + k₂) :=
          Prod.ext (by simp; ring) (by simp)
        have e' : x + (k₁, k₂) = (x.1 + k₁, x.2 + k₂) := rfl
        rw [e, e']; simp only [D, surfaceBlend, boxBlend, ea, eb]; simp
      · refine ⟨(-(|R| + 1) - x.1, 0), ⟨?_, by simpa using hx.2⟩, ?_⟩
        · exact ⟨by simp, by simp; linarith⟩
        filter_upwards [(continuous_fst.tendsto (0 : ℝ × ℝ × ℝ)).eventually
          (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos)] with k hk
        obtain ⟨k₁, k₂⟩ := k
        have ea := hlow (-(|R| + 1) + k₁) (show _ < -R by linarith [hk.2]) (x.2 + k₂)
        have eb := hlow (x.1 + k₁) (show _ < -R by linarith [hk.2]) (x.2 + k₂)
        have e : x + (k₁, k₂) + (-(|R| + 1) - x.1, 0) = (-(|R| + 1) + k₁, x.2 + k₂) :=
          Prod.ext (by simp; ring) (by simp)
        have e' : x + (k₁, k₂) = (x.1 + k₁, x.2 + k₂) := rfl
        rw [e, e']; simp only [D, surfaceBlend, boxBlend, ea, eb]; simp
  obtain ⟨θ, hθ, hθ', hs, hdet, hfix, hflow, -⟩ := D.exists_diffeo surfaceBasis hK fun x hx ↦
    (plateau_eventually_eq_one (not_lt.1 fun h ↦ hx (Or.inl h))).self_of_nhds
  obtain ⟨θ₀, a₁, a₂, a₃, a₄, a₅, a₆⟩ :=
    exists_planeDiffeo isOpen_Iio (show -R - 1 ∈ Iio (-R) from sub_one_lt (-R)) hlow hflow
  obtain ⟨θ₁, b₁, b₂, b₃, b₄, b₅, b₆⟩ :=
    exists_planeDiffeo isOpen_Ioi (show R + 1 ∈ Ioi R from lt_add_one R) hhigh hflow
  obtain ⟨φ, hφ, hφ', hφR⟩ := exists_curveDiffeo γ δ hX hY θ₀ a₁ a₂ a₄ a₃ a₅
  obtain ⟨ψ, hψ, hψ', hψR⟩ := exists_curveDiffeo γ' δ' hX hY θ₁ b₁ b₂ b₄ b₃ b₅
  obtain ⟨h1, h2, h3, h4⟩ := surfaceMap_spec S.regular T.regular θ hθ hθ' hdet hs (a := a)
  have hlt : R ≤ R + 2 := by linarith
  refine ⟨φ, ψ, R + 2, hφR, hψR, surfaceMap θ, surfaceMap θ.symm, h1, h2, h3, h4, ?_, ?_⟩
  · rw [hφ, hψ]
    exact hasBoundary_surfaceMap S.regular (R := R + 2)
      (fun s hs x ↦ (a₆ s (show s < -R by linarith) x).1)
      (fun s hs x ↦ (b₆ s (hlt.trans_lt hs) x).1) fun x hx ↦ (hfix x (plateau_eq_zero hx)).1
  · rw [hφ', hψ']
    exact hasBoundary_surfaceMap T.regular (R := R + 2)
      (fun s hs x ↦ (a₆ s (show s < -R by linarith) x).2)
      (fun s hs x ↦ (b₆ s (hlt.trans_lt hs) x).2) fun x hx ↦ (hfix x (plateau_eq_zero hx)).2

end SurfaceProfile

end Canon.Bord2
