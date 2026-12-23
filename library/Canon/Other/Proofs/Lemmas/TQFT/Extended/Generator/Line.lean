import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.ZeroCylinder
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SignedGlue
import Canon.Other.Proofs.TQFT.Extended.HorizontalComp
import Canon.Other.Proofs.TQFT.Extended.Sum

/-!
# Signed zero sets on one line of positions

Points, curves and surfaces whose positions lie on the first axis of `ℓ²` are given by regular
functions of the position, of time and position, and of height, time and position. Agreement,
cylinders, translation and shears of these are read off from the functions.

## Main definitions

* `Bord2.linePoints hp hc a`, `Bord2.lineCurve hG a`, `Bord2.lineSurface hG a`.
-/

open Set Filter Topology Module
open scoped ContDiff

noncomputable section

namespace Canon.Bord2

/-- The first axis of `ℓ²` as a line of positions. -/
def lineTag : SignedSubmanifold.Retractable ℝ BordismAmbient where
  toFun y := y • firstAxis
  invFun := firstCoord
  source := univ
  target := univ
  isOpen_source := isOpen_univ
  isOpen_target := isOpen_univ
  contDiffOn_toFun := (contDiff_id.smul contDiff_const).contDiffOn
  contDiffOn_invFun := firstCoord.contDiff.contDiffOn
  map_source _ _ := trivial
  left_inv y _ := firstCoord_smul y

/-- The unit vector of the line of positions, as a basis. -/
def positionBasis : Basis (Fin 1) ℝ ℝ := Basis.singleton (Fin 1) ℝ

/-- The basis of time and position. -/
abbrev curveBasis : Basis (Fin 2) ℝ (ℝ × ℝ) := lineBasis positionBasis

/-- The basis of height, time and position. -/
abbrev surfaceBasis : Basis (Fin 3) ℝ (ℝ × ℝ × ℝ) := lineBasis curveBasis

theorem univ_subset_prodId {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] (T : SignedSubmanifold.Retractable V V')
    (hT : T.source = univ) : T.prodId.source = univ := by
  rw [show T.prodId.source = univ ×ˢ T.source from rfl, hT, univ_prod_univ]

theorem lineTag_prodId_source : lineTag.prodId.source = univ := univ_subset_prodId _ rfl

theorem lineTag_prodId_prodId_source : lineTag.prodId.prodId.source = univ :=
  univ_subset_prodId _ lineTag_prodId_source

variable {ε : Type*} [InvolutiveNeg ε] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} {b : Basis (Fin (d + 1)) ℝ E}

/-- The points of the zero set of a function of position, on the first axis. -/
def linePoints {p : ℝ → ℝ} (hp : IsRegularFunction p) (hc : IsCompact {y | p y = 0}) (a : ε) :
    BordismPoints ε where
  toSubmanifold := (zeroSet positionBasis hp a).map lineTag (subset_univ _)
  isCompact := hc.image (continuous_id.smul continuous_const)

/-- The curve of the zero set of a function of time and position. -/
def lineCurve {G : ℝ × ℝ → ℝ} (hG : IsRegularFunction G) (a : ε) :
    SignedSubmanifold ε 1 (ℝ × BordismAmbient) :=
  (zeroSet curveBasis hG a).map lineTag.prodId (lineTag_prodId_source.symm ▸ subset_univ _)

/-- The surface of the zero set of a function of height, time and position. -/
def lineSurface {G : ℝ × ℝ × ℝ → ℝ} (hG : IsRegularFunction G) (a : ε) :
    SignedSubmanifold ε 2 SurfaceAmbient :=
  (zeroSet surfaceBasis hG a).map lineTag.prodId.prodId
    (lineTag_prodId_prodId_source.symm ▸ subset_univ _)

variable {p : ℝ → ℝ} {G H : ℝ × ℝ → ℝ} {F F' : ℝ × ℝ × ℝ → ℝ} {a : ε}

theorem mem_lineCurve (hG : IsRegularFunction G) {q : ℝ × BordismAmbient} :
    q ∈ (lineCurve hG a).carrier ↔
      G (q.1, firstCoord q.2) = 0 ∧ firstCoord q.2 • firstAxis = q.2 := by
  rw [lineCurve, lineTag.prodId.mem_map_iff]
  refine ⟨fun h ↦ ⟨h.2, congrArg Prod.snd h.1⟩, fun h ↦ ⟨Prod.ext rfl h.2, h.1⟩⟩

theorem mem_lineSurface (hF : IsRegularFunction F) {q : SurfaceAmbient} :
    q ∈ (lineSurface hF a).carrier ↔
      F (q.1, q.2.1, firstCoord q.2.2) = 0 ∧ firstCoord q.2.2 • firstAxis = q.2.2 := by
  rw [lineSurface, lineTag.prodId.prodId.mem_map_iff]
  refine ⟨fun h ↦ ⟨h.2, congrArg (fun x : SurfaceAmbient ↦ x.2.2) h.1⟩,
    fun h ↦ ⟨Prod.ext rfl (Prod.ext rfl h.2), h.1⟩⟩

/-- Functions with the same signs over a set of times give curves agreeing there. -/
theorem agreeOn_lineCurve (hG : IsRegularFunction G) (hH : IsRegularFunction H) (a : ε) {U : Set ℝ}
    (hU : IsOpen U)
    (h : ∀ t ∈ U, ∀ y, SignType.sign (G (t, y)) = SignType.sign (H (t, y))) :
    SignedSubmanifold.AgreeOn (U ×ˢ univ) (lineCurve hG a) (lineCurve hH a) :=
  (lineTag.prodId.agreeOn_map _ _ (agreeOn_zeroSet hG hH a (hU.prod isOpen_univ)
    fun q hq ↦ h q.1 hq.1 q.2)).mono fun _ hq ↦ ⟨hq.1, trivial⟩

/-- Functions with the same signs over an open set of the plane give surfaces agreeing there. -/
theorem agreeOn_lineSurface (hF : IsRegularFunction F) (hF' : IsRegularFunction F') (a : ε)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (h : ∀ x ∈ U, ∀ y, SignType.sign (F (x.1, x.2, y)) = SignType.sign (F' (x.1, x.2, y))) :
    SignedSubmanifold.AgreeOn (heightTime ⁻¹' U) (lineSurface hF a) (lineSurface hF' a) :=
  (lineTag.prodId.prodId.agreeOn_map _ _ (agreeOn_zeroSet hF hF' a
    (U := (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1)) ⁻¹' U)
    (hU.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    fun q hq ↦ h (q.1, q.2.1) hq q.2.2)).mono fun _ hq ↦ hq

/-- The cylinder on points of the line is the curve of the same function. -/
theorem lineCurve_comp_snd (hp : IsRegularFunction p) (hc : IsCompact {y | p y = 0}) (a : ε) :
    lineCurve hp.comp_snd a = (linePoints hp hc a).toSubmanifold.cylinder := by
  rw [lineCurve, linePoints, lineTag.map_cylinder (subset_univ _)]
  simp only [← zeroSet_comp_snd hp a]

/-- The cylinder on a curve of the line is the surface of the same function. -/
theorem lineSurface_comp_snd (hG : IsRegularFunction G) (a : ε) :
    lineSurface hG.comp_snd a = (lineCurve hG a).cylinder := by
  rw [lineSurface, lineCurve, lineTag.prodId.map_cylinder]
  simp only [← zeroSet_comp_snd hG a]

/-- A translate of a zero set is the zero set of the translated function. -/
theorem zeroSet_translate {K K' : ℝ × E → ℝ} (hK : IsRegularFunction K)
    (hK' : IsRegularFunction K') (c : ℝ)
    (h : ∀ q, SignType.sign (K' (q.1 + c, q.2)) = SignType.sign (K q)) (a : ε) :
    zeroSet (lineBasis b) hK' a = (zeroSet (lineBasis b) hK a).translate c := by
  set θ : ℝ × E ≃ₜ ℝ × E := (Homeomorph.addRight c).prodCongr (Homeomorph.refl E)
  have hθ : ContDiff ℝ ∞ θ := (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hθ' : ContDiff ℝ ∞ θ.symm := (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hd : ∀ q, 0 < LinearMap.det (fderiv ℝ θ q).toLinearMap := fun q ↦ by
    have h' : HasFDerivAt θ (ContinuousLinearMap.id ℝ (ℝ × E)) q := by
      have he : (θ : ℝ × E → ℝ × E) = fun x ↦ x + (c, 0) := funext fun x ↦ by
        simp [θ, Prod.ext_iff]
      rw [he]
      exact (hasFDerivAt_id q).add_const _
    rw [h'.fderiv]
    exact zero_lt_one.trans_eq LinearMap.det_id.symm
  refine SignedSubmanifold.eq_of_agreeOn_univ (SignedSubmanifold.agreeOn_of_isSignedMap
    (isSignedMap_zeroSet hK hK' a θ hθ hθ' (fun q _ ↦ hd q) h)
    (SignedSubmanifold.isSignedMap_map (lineTranslation E c) (subset_univ _)) isOpen_univ
    (fun q _ hq ↦ ⟨θ.symm q, ?_, θ.apply_symm_apply q, Eventually.of_forall fun _ ↦ rfl⟩)
    fun q _ hq ↦ ⟨θ.symm q, ?_, θ.apply_symm_apply q, Eventually.of_forall fun _ ↦ rfl⟩)
  · have := h (θ.symm q)
    rw [show ((θ.symm q).1 + c, (θ.symm q).2) = θ (θ.symm q) from rfl, θ.apply_symm_apply,
      show K' q = 0 from hq, sign_zero] at this
    exact sign_eq_zero_iff.1 this.symm
  · obtain ⟨x, hx, rfl⟩ := hq
    rw [show (lineTranslation E c).toFun x = θ x from rfl, θ.symm_apply_apply]
    exact hx

/-- A translate in height of a surface of the line is the surface of the translated function. -/
theorem lineSurface_translate (hF : IsRegularFunction F) (hF' : IsRegularFunction F') (c : ℝ)
    (h : ∀ q, SignType.sign (F' (q.1 + c, q.2)) = SignType.sign (F q)) (a : ε) :
    lineSurface hF' a = (lineSurface hF a).translate c := by
  rw [lineSurface, lineSurface, lineTag.prodId.map_translate c
    (lineTag_prodId_prodId_source.symm ▸ subset_univ _)
    (lineTag_prodId_prodId_source.symm ▸ subset_univ _)]
  simp only [zeroSet_translate hF hF' c h a]

/-- A translate in time of a curve of the line is the curve of the translated function. -/
theorem lineCurve_translate (hG : IsRegularFunction G) (hH : IsRegularFunction H) (c : ℝ)
    (h : ∀ q, SignType.sign (H (q.1 + c, q.2)) = SignType.sign (G q)) (a : ε) :
    lineCurve hH a = (lineCurve hG a).translate c := by
  rw [lineCurve, lineCurve, lineTag.map_translate c
    (lineTag_prodId_source.symm ▸ subset_univ _) (lineTag_prodId_source.symm ▸ subset_univ _)]
  simp only [zeroSet_translate hG hH c h a]

/-- A shear in time of a surface of the line is the surface of the sheared function. -/
theorem lineSurface_shear (hF : IsRegularFunction F) (hF' : IsRegularFunction F') {ℓ : ℝ → ℝ}
    (hℓ : ContDiff ℝ ∞ ℓ)
    (h : ∀ s t y, SignType.sign (F' (s, t + ℓ s, y)) = SignType.sign (F (s, t, y))) (a : ε) :
    lineSurface hF' a = (lineSurface hF a).shear ℓ hℓ := by
  set θ : ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ := planeProd ℝ (timeShearPlane ℓ hℓ)
  have hθ : ContDiff ℝ ∞ θ := contDiff_planeProd (contDiff_timeShearPlane hℓ)
  have hθ' : ContDiff ℝ ∞ θ.symm := contDiff_planeProd_symm (contDiff_timeShearPlane_symm hℓ)
  have hd : ∀ q, 0 < LinearMap.det (fderiv ℝ θ q).toLinearMap := fun q ↦ by
    have hP : HasFDerivAt (timeShearPlane ℓ hℓ) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ + (fderiv ℝ ℓ q.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)))
        (q.1, q.2.1) :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add
        ((hℓ.differentiable (by simp) q.1).hasFDerivAt.comp (q.1, q.2.1) hasFDerivAt_fst))
    have e₀ : surfaceBasis 0 = (1, 0, 0) := by rw [lineBasis_zero]; rfl
    have e₁ : surfaceBasis 1 = (0, 1, 0) := by
      rw [show (1 : Fin 3) = Fin.succ (0 : Fin 2) from rfl, lineBasis_succ, lineBasis_zero]
    have e₂ : surfaceBasis 2 = (0, 0, 1) := by
      rw [show (2 : Fin 3) = Fin.succ (Fin.succ (0 : Fin 1)) from rfl, lineBasis_succ,
        lineBasis_succ]
      simp [positionBasis]
    rw [← LinearMap.det_toMatrix surfaceBasis, Matrix.det_fin_three]
    simp only [LinearMap.toMatrix_apply, e₀, e₁, e₂, ContinuousLinearMap.coe_coe, θ,
      fderiv_planeProd (contDiff_timeShearPlane hℓ), hP.fderiv]
    simp [lineBasis_repr, positionBasis]
    show (0 : ℝ) < (Basis.singleton (Fin 1) ℝ).repr 1 0
    simp
  have hz : zeroSet surfaceBasis hF' a = (zeroSet surfaceBasis hF a).transport θ hθ hθ' := by
    have hs : ∀ q, SignType.sign (F' (θ q)) = SignType.sign (F q) := fun q ↦ by
      simpa [θ, planeProd_apply, timeShearPlane] using h q.1 q.2.1 q.2.2
    refine SignedSubmanifold.eq_of_agreeOn_univ (SignedSubmanifold.agreeOn_of_isSignedMap
      (isSignedMap_zeroSet hF hF' a θ hθ hθ' (fun q _ ↦ hd q) hs)
      (SignedSubmanifold.isSignedMap_map
        (SignedSubmanifold.Retractable.ofHomeomorph θ hθ hθ') (subset_univ _)) isOpen_univ
      (fun q _ hq ↦ ⟨θ.symm q, ?_, θ.apply_symm_apply q, Eventually.of_forall fun _ ↦ rfl⟩)
      fun q _ hq ↦ ⟨θ.symm q, (SignedSubmanifold.mem_transport θ hθ hθ' _ q).1 hq,
        θ.apply_symm_apply q, Eventually.of_forall fun _ ↦ rfl⟩)
    have := hs (θ.symm q)
    rw [θ.apply_symm_apply, show F' q = 0 from hq, sign_zero] at this
    exact sign_eq_zero_iff.1 this.symm
  rw [lineSurface, lineSurface, SignedSubmanifold.shear,
    lineTag.map_transport_planeProd (contDiff_timeShearPlane hℓ)
      (contDiff_timeShearPlane_symm hℓ) (lineTag_prodId_prodId_source.symm ▸ subset_univ _)
      (lineTag_prodId_prodId_source.symm ▸ subset_univ _)]
  simp only [hz]
  rfl

end Canon.Bord2
