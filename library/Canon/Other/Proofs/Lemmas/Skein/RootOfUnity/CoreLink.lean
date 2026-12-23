import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingFramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeUnique
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgeryFirstHomology
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnimodularSurgery
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SurgeryCores

/-!
# The framed link of surgery cores

The cores of the tubes in space of surgery cores form a framed link, framed by the first fields
of the tubes. The circle of the disc of a tube at one point of the core links its own component
once, in one of the two senses, and no other.

## Main results

* `Canon.Skein.SurgeryCores.coreLink`
* `Canon.Skein.SurgeryCores.angleHom_meridian_eq_single`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff unitInterval

namespace Canon.Skein.SurgeryCores

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} (S : SurgeryCores o)

/-- The tube in space seen from the cover, its core run once in unit time. -/
def coverTube (i : Fin S.n) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  S.T i (SolidTorus.cover (2 * Real.pi * p.1, p.2))

lemma coverTube_apply (i : Fin S.n) (t : ℝ) (z : ℂ) :
    S.coverTube i (t, z) = S.T i (Circle.exp (2 * Real.pi * t), z) :=
  rfl

lemma contDiff_coverTube (i : Fin S.n) : ContDiff ℝ ∞ (S.coverTube i) :=
  contMDiff_iff_contDiff.1 ((S.isLocalDiffeomorph_T i).contMDiff.comp
    (SolidTorus.contMDiff_cover.comp
      ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contMDiff))

lemma periodic_coverTube (i : Fin S.n) (t : ℝ) (z : ℂ) :
    S.coverTube i (t + 1, z) = S.coverTube i (t, z) := by
  rw [coverTube_apply, coverTube_apply, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi,
    mul_one]

lemma coverTube_eq (i j : Fin S.n) (p q : ℝ × ℂ) (h : S.coverTube i p = S.coverTube j q) :
    i = j ∧ p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k := by
  obtain rfl : i = j := by_contra fun hij =>
    Set.disjoint_left.1 (S.disjoint_T hij) ⟨_, rfl⟩
        (show S.coverTube i p ∈ range (S.T j) from ⟨_, h.symm⟩)
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (S.injective_T i h)
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h₁.symm
  exact ⟨rfl, h₂, k, mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)⟩

lemma bijective_fderiv_coverTube (i : Fin S.n) (p : ℝ × ℂ) :
    Bijective (fderiv ℝ (S.coverTube i) p) := by
  let f : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ)
      (Units.mk0 (2 * Real.pi) Real.two_pi_pos.ne')).prodCongr
      (ContinuousLinearEquiv.refl ℝ ℂ)
  have hs := (S.isLocalDiffeomorph_T i).contMDiff.comp SolidTorus.contMDiff_cover
  have hb : ∀ q, Bijective (fderiv ℝ (S.T i ∘ SolidTorus.cover) q) := fun q => by
    have h := mfderiv_comp q ((S.isLocalDiffeomorph_T i).contMDiff.mdifferentiableAt (by simp))
      (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp) (x := q))
    rw [mfderiv_eq_fderiv] at h
    rw [h]
    exact ((S.isLocalDiffeomorph_T i _).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (SolidTorus.bijective_differential_cover q)
  have h : HasFDerivAt (S.coverTube i)
      ((fderiv ℝ (S.T i ∘ SolidTorus.cover) (f p)).comp (f : (ℝ × ℂ) →L[ℝ] ℝ × ℂ)) p :=
    (((contMDiff_iff_contDiff.1 hs).differentiable (by simp) _).hasFDerivAt).comp p f.hasFDerivAt
  rw [h.fderiv]
  exact (hb _).comp f.bijective

/-- The link of the cores in space, framed by the first fields of the tubes. -/
def coreLink : Link where
  numComponents := S.n
  curve i t := S.coverTube i (t, 0)
  smooth i := (S.contDiff_coverTube i).comp (contDiff_id.prodMk contDiff_const)
  periodic i t := S.periodic_coverTube i t 0
  deriv_ne_zero i t h := by
    have hd : HasDerivAt (fun t => S.coverTube i (t, 0)) (fderiv ℝ (S.coverTube i) (t, 0) (1, 0))
        t := ((S.contDiff_coverTube i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
    rw [hd.deriv] at h
    exact one_ne_zero (congrArg Prod.fst ((S.bijective_fderiv_coverTube i (t, 0)).1
      (h.trans (map_zero _).symm)))
  eq_imp i j s t h :=
    let ⟨e, _, k, hk⟩ := S.coverTube_eq i j (s, 0) (t, 0) h
    ⟨e, k, hk⟩

lemma isOpenTubeFamily : S.coreLink.IsOpenTubeFamily S.coverTube where
  smooth := S.contDiff_coverTube
  periodic := S.periodic_coverTube
  deriv_bijective := S.bijective_fderiv_coverTube
  eq_imp := S.coverTube_eq
  core _ _ := rfl

/-- The framed link of the cores. -/
def framedCoreLink : SpatialFramedLink :=
  ⟨S.coreLink, Link.normalField S.coverTube 1, S.isOpenTubeFamily.isFraming_normalField⟩

/-- The complement of the link of the cores is that of the cores of the tubes. -/
lemma complement_coreLink :
    S.coreLink.complement = (⋃ i, range fun z : Circle => S.T i (z, 0))ᶜ := by
  rw [Link.complement, Link.image, compl_inj_iff]
  refine iUnion_congr fun i => Set.ext fun x => ⟨?_, ?_⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨z, rfl⟩
    refine ⟨Complex.arg z / (2 * Real.pi), ?_⟩
    show S.T i (Circle.exp (2 * Real.pi * (Complex.arg z / (2 * Real.pi))), 0) = _
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]

/-- The point of the tube at distance one from the core, at the parameter zero. -/
def meridianBase (i : Fin S.coreLink.numComponents) : ↥S.coreLink.complement :=
  ⟨S.coverTube i (0, 1), fun h => by
    obtain ⟨j, t, e⟩ := mem_iUnion.1 h
    exact one_ne_zero (S.coverTube_eq j i (t, 0) (0, 1) e).2.1.symm⟩

/-- The circle of the disc of radius one of a tube at the parameter zero, off the link. -/
def meridianPath (i : Fin S.coreLink.numComponents) : Path (S.meridianBase i) (S.meridianBase i)
    where
  toFun t := ⟨S.coverTube i (0, unitPoint t), fun h => by
    obtain ⟨j, s, e⟩ := mem_iUnion.1 h
    exact Circle.coe_ne_zero _ (S.coverTube_eq j i (s, 0) (0, _) e).2.1.symm⟩
  continuous_toFun := ((S.contDiff_coverTube i).continuous.comp (continuous_const.prodMk
    (by unfold unitPoint; fun_prop))).subtype_mk _
  source' := Subtype.ext (by simp [meridianBase, unitPoint])
  target' := Subtype.ext (by simp [meridianBase, unitPoint, Circle.exp_two_pi])

/-- The circles about one tube do not link the cores of the others. -/
lemma angleHom_meridian_apply_of_ne {i j : Fin S.coreLink.numComponents} (hij : j ≠ i) :
    (S.coreLink.angleHom (S.coreLink.complementMap (S.meridianBase i))
      (FundamentalGroup.map S.coreLink.complementMap (S.meridianBase i)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (S.meridianPath i))))).toAdd j =
      0 := by
  have hu : ContDiff ℝ ∞ unitPoint := by
    have e : unitPoint = fun t : ℝ => Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) :=
      funext fun t => by simp [unitPoint, Circle.coe_exp]
    rw [e]
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
        contDiff_const).cexp
  have hm : ∀ r : ℝ, ContDiff ℝ ∞ fun t => S.coverTube i (0, (r : ℂ) * unitPoint t) := fun r =>
    (S.contDiff_coverTube i).comp (contDiff_const.prodMk (contDiff_const.mul hu))
  have hdis : ∀ r : ℝ, ∀ k, k ≠ i →
      AreDisjointLoops (fun t => S.coverTube i (0, (r : ℂ) * unitPoint t))
        (S.coreLink.curve k) := fun r k hk =>
    { contDiff_left := (hm r).of_le (by simp)
      contDiff_right := (S.coreLink.smooth k).of_le (by simp)
      periodic_left := fun t => by
        simp [unitPoint, mul_add, Circle.exp_add, Circle.exp_two_pi]
      periodic_right := S.coreLink.periodic k
      apply_ne := fun s t e => hk (S.coverTube_eq i k _ (t, 0) e).1.symm }
  have hall : ∀ k, AreDisjointLoops (fun t => S.coverTube i (0, unitPoint t))
      (S.coreLink.curve k) := fun k =>
    { contDiff_left := ((S.contDiff_coverTube i).comp (contDiff_const.prodMk hu)).of_le (by simp)
      contDiff_right := (S.coreLink.smooth k).of_le (by simp)
      periodic_left := fun t => by simp [unitPoint, mul_add, Circle.exp_add, Circle.exp_two_pi]
      periodic_right := S.coreLink.periodic k
      apply_ne := fun s t e => Circle.coe_ne_zero _ (S.coverTube_eq i k _ (t, 0) e).2.1 }
  rw [S.coreLink.isLinkingHom_angleHom (S.meridianBase i) _ hall (S.meridianPath i)
    (fun t => rfl) j]
  refine linkingNumber_eq_of_eq_intCast _ ?_
  have hf : ContDiff ℝ ∞
      (Function.uncurry fun r t : ℝ => S.coverTube i (0, (r : ℂ) * unitPoint t)) :=
    (S.contDiff_coverTube i).comp (contDiff_const.prodMk
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (hu.comp contDiff_snd)))
  have key := gaussLinkingIntegral_eq_of_homotopy
    (Γ := fun (r : ℝ) t => S.coverTube i (0, (r : ℂ) * unitPoint t))
    (Δ := fun _ => S.coreLink.curve j) hf.continuous (contDiff_deriv_snd hf).continuous
    ((S.coreLink.smooth j).continuous.comp continuous_snd)
    (((S.coreLink.smooth j).continuous_deriv (by simp)).comp continuous_snd)
    (fun r => hdis r j hij) 1 0
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul] at key
  rw [key]
  simp [gaussLinkingIntegral, Matrix.det_fin_three]

/-- The circle of the disc of a tube links its component once, in one of the two senses, and no
other component. -/
theorem angleHom_meridian_eq_single (i : Fin S.coreLink.numComponents) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧
      (S.coreLink.angleHom (S.coreLink.complementMap (S.meridianBase i))
        (FundamentalGroup.map S.coreLink.complementMap (S.meridianBase i)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (S.meridianPath i))))).toAdd =
        Pi.single i d := by
  set w₀ := S.coreLink.complementMap (S.meridianBase i)
  set v := fun k => (S.coreLink.angleHom (S.coreLink.complementMap (S.meridianBase k))
    (FundamentalGroup.map S.coreLink.complementMap (S.meridianBase k)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (S.meridianPath k))))).toAdd with hv
  obtain ⟨μ, hμ, hgen⟩ := S.isOpenTubeFamily.exists_meridianLoops.{0} w₀
  have hval : ∀ k, (S.coreLink.angleHom w₀ (μ k)).toAdd = v k := fun k => by
    obtain ⟨y, c, l, hl, hμk⟩ := hμ k
    obtain rfl : y = S.coreLink.complementMap (S.meridianBase k) := Subtype.ext (by
      rw [← show (l 0).1 = y.1 from congrArg Subtype.val l.source, hl]
      simp [meridianBase, Link.complementMap, unitPoint])
    obtain rfl : l = (S.meridianPath k).map S.coreLink.complementMap.continuous :=
      Path.ext (funext fun t => Subtype.ext (hl t))
    rw [hμk, angleHom_trans_conj]
    rfl
  refine ⟨v i i, ?_, funext fun j => ?_⟩
  · let Q : FundamentalGroup ↥(S.coreLink.sphereImage)ᶜ w₀ →*
        Multiplicative (ZMod (v i i).natAbs) :=
      (AddMonoidHom.toMultiplicative ((Int.castAddHom (ZMod (v i i).natAbs)).comp
        (Pi.evalAddMonoidHom (fun _ => ℤ) i))).comp (S.coreLink.angleHom w₀)
    have hQ : Q = 1 := hgen _ Q fun k => by
      show Multiplicative.ofAdd (((S.coreLink.angleHom w₀ (μ k)).toAdd i : ℤ) :
        ZMod (v i i).natAbs) = 1
      rw [hval, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd]
      by_cases hk : k = i
      · subst hk
        exact Int.natAbs_dvd.2 dvd_rfl
      · rw [show v k i = 0 from S.angleHom_meridian_apply_of_ne (Ne.symm hk)]
        exact dvd_zero _
    obtain ⟨γ, hγ⟩ := S.framedCoreLink.exists_angleHom_toAdd_eq w₀ (Pi.single i 1)
    have h1 : Multiplicative.ofAdd (((S.coreLink.angleHom w₀ γ).toAdd i : ℤ) :
        ZMod (v i i).natAbs) = 1 := DFunLike.congr_fun hQ γ
    have hone : (S.coreLink.angleHom w₀ γ).toAdd i = 1 :=
      (congrFun hγ i).trans (Pi.single_eq_same (M := fun _ => ℤ) i 1)
    rw [hone, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    exact Int.natAbs_eq_iff.1 (Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.1 h1))
  · by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj]
      exact S.angleHom_meridian_apply_of_ne hj

end Canon.Skein.SurgeryCores
