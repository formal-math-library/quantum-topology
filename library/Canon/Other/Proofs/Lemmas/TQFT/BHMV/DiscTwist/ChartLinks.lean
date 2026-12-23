import Canon.Other.Proofs.Lemmas.Skein.EmbeddedProjection
import Canon.Other.Proofs.Lemmas.Skein.FlatLift
import Canon.Other.Proofs.Lemmas.Skein.Torus.HandleTwist
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscTwist.Chart

/-!
# Cores and twists in a round chart about a meridian disc

In a round chart about a meridian disc the parallel cores of the round tube are parallels of the
boundary curve high in the collar, vertically framed, and the twist of the cylinder is, between two
heights of the collar, the twist of the boundary surface along the band.

## Main results

* `Canon.DiscTwist.exists_coreLink`: the cores as a power of the curve;
* `Canon.DiscTwist.chartTurn_collar`: the twist between two heights.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology Real

namespace Canon.DiscTwist

open SolidTorus (tubeFactor contDiff_tubeFactor coverPoint windingCurve windingFraming)
open LayerCrossing (squash squashSlope hasDerivAt_squash strictMono_squash abs_squash_lt)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The share of a turn at a height of the chart. -/
def turnShare (z : ℝ) : ℝ := Band.step (across z)

lemma contDiff_turnShare : ContDiff ℝ ∞ turnShare := Band.contDiff_step.comp contDiff_across

lemma half_le_across {z : ℝ} (hz : 7 / 8 ≤ z) : 1 / 2 ≤ across z := by
  have h : squash 1 (3 / 8) ≤ squash 1 (z - 1 / 2) :=
    (strictMono_squash one_pos).monotone (by linarith)
  have h' : (1 : ℝ) / 4 ≤ squash 1 (3 / 8) := by
    rw [squash, le_div_iff₀ (by positivity), ← le_div_iff₀' (by norm_num), Real.sqrt_le_iff]
    constructor <;> norm_num
  rw [across]
  linarith

lemma turnShare_of_le {z : ℝ} (hz : z ≤ 1 / 8) : turnShare z = 0 := by
  have h := half_le_across (z := 1 - z) (by linarith)
  have e : across (1 - z) = -across z := by
    simp only [across, squash, show 1 - z - 1 / 2 = -(z - 1 / 2) by ring, neg_sq, neg_div]
    ring
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma turnShare_of_ge {z : ℝ} (hz : 7 / 8 ≤ z) : turnShare z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith [half_le_across hz])

/-- The circles of radius at least one go above the height `3/2`. -/
lemma three_halves_lt_circleHeight {ρ : ℝ} (hρ : 1 ≤ ρ) : 3 / 2 < circleHeight ρ := by
  have h1 : Real.exp (3 * π) < spread * squash 1 1 := by
    have e : √(13 / 4) / (3 / 2) * squash 1 1 = √(13 / 8) / (3 / 2) := by
      rw [squash, one_pow, show (1 : ℝ) + 1 = 2 by norm_num,
        show (13 : ℝ) / 8 = 13 / 4 / 2 by norm_num, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
    rw [spread, mul_assoc, e, show 4 * π = 3 * π + π by ring, Real.exp_add, mul_assoc]
    refine lt_mul_of_one_lt_right (Real.exp_pos _) ?_
    have h2 : (4 : ℝ) ≤ Real.exp π := by linarith [Real.add_one_le_exp π, Real.pi_gt_three]
    have h3 : (1 : ℝ) ≤ √(13 / 8) := Real.one_le_sqrt.2 (by norm_num)
    rw [mul_div_assoc', one_lt_div (by norm_num)]
    nlinarith
  have h2 : spread * squash 1 1 ≤ spread * squash 1 ρ :=
    mul_le_mul_of_nonneg_left ((strictMono_squash one_pos).monotone hρ) spread_pos.le
  rw [circleHeight, lt_div_iff₀ (by positivity), Real.lt_log_iff_exp_lt
    (spread_mul_squash_pos (one_pos.trans_le hρ)), show 3 / 2 * (2 * π) = 3 * π by ring]
  linarith

/-- The circle of a point determines the height of its place on the disc. -/
lemma circleHeight_sqrt_axisSq {q : E3} {σ s : ℝ} (h : planarPoint q = polarExp σ s) :
    circleHeight √(RoundTube.axisSq q) = σ := by
  have := congrArg norm h
  rw [norm_planarPoint, norm_polarExp] at this
  rw [circleHeight, this, Real.log_exp, mul_div_cancel_left₀ _ (by positivity)]

/-- The radius of a point of a circle below the height `3/2` is less than one. -/
lemma axisSq_lt_one {q : E3} {σ s : ℝ} (h : planarPoint q = polarExp σ s) (hσ : σ ≤ 3 / 2) :
    RoundTube.axisSq q < 1 := by
  by_contra hc
  linarith [three_halves_lt_circleHeight (Real.one_le_sqrt.2 (not_lt.1 hc)),
    circleHeight_sqrt_axisSq h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {U : TopologicalSpace.Opens E3}
  {c : F × openUnitInterval → U}
  {hc : IsBoundaryCollar (Skein.thickeningOrientation o) ((standardOrientation 3).restrict U) c}
  {γ : SimpleClosedCurve I F} {d : openUnitDisc → U} (D : DiscPlane hc γ d)
  {e : ℝ × ℝ → F} (he : IsAnnularBand I e) {η : ℝ} {Γ : E3 → E3}

omit [I.Boundaryless] in
include he in
/-- The parallels of the core of a band have the class of the core. -/
lemma exists_parallel [T2Space F] (hcore : ∀ t, e (t, 0) = γ t) (a : ℝ) {R : Type*} [CommRing R]
    (A : Rˣ) :
    ∃ δ : SimpleClosedCurve I F, (∀ t, δ t = e (t, a)) ∧
      SkeinAlgebra.mk o R A δ.flatLift = SkeinAlgebra.mk o R A γ.flatLift := by
  have hb : ∀ b : ℝ, IsAnnularBand I (e ∘ Prod.map id fun y => y + b) := fun b =>
    Band.isAnnularBand_comp_prod he (u := id) contDiff_id (fun _ => rfl) (fun x => by simp)
      (contDiff_id.add contDiff_const) (fun x => by simp)
  choose Φ hΦ using fun s : ℝ => (hb ((1 - s) * a)).exists_coreCurve
  have hΦ' : ∀ s t, Φ s t = e (t, (1 - s) * a) := fun s t => by simp [hΦ s t]
  refine ⟨Φ 0, fun t => by simp [hΦ'], SkeinAlgebra.mk_eq_of_isIsotopic o R A
    (SimpleClosedCurve.IsIsotopic.flatLift ⟨Φ, ?_, rfl, ?_⟩)⟩
  · rw [show (fun p : ℝ × ℝ => Φ p.1 p.2) = fun p => e (p.2, (1 - p.1) * a) from
      funext fun p => hΦ' p.1 p.2]
    exact he.contMDiff.comp (contMDiff_snd.prodMk_space
      ((contMDiff_const.sub contMDiff_fst).mul contMDiff_const))
  · exact congrArg range (funext fun t => by simp [hΦ', hcore])

/-- The places in the band of the cores of the tube, in angle and transverse coordinates. -/
def corePlace (η : ℝ) (x : ℝ × ℂ) : ℝ × ℝ :=
  (x.1 / (2 * π), η * across (1 / 2 + 3 / 8 * (tubeFactor x.2).re))

/-- The radius of the circles of the tube, in transverse coordinates. -/
def coreRadius (x : ℝ × ℂ) : ℝ := 3 / 2 * Real.exp ((tubeFactor x.2).im / 4)

lemma one_le_coreRadius (x : ℝ × ℂ) : 1 ≤ coreRadius x := by
  have h := abs_le.1 ((Complex.abs_im_le_norm _).trans
    (SolidTorus.norm_tube_snd_lt_one ((Circle.exp x.1), x.2)).le)
  have h' := Real.add_one_le_exp ((tubeFactor x.2).im / 4)
  simp only [SolidTorus.tube, coreRadius, tubeFactor] at h h' ⊢
  linarith

lemma contDiff_corePlace (η : ℝ) : ContDiff ℝ ∞ (corePlace η) :=
  (contDiff_fst.div_const _).prodMk (contDiff_const.mul (contDiff_across.comp
    (contDiff_const.add (contDiff_const.mul (Complex.reCLM.contDiff.comp
      (contDiff_tubeFactor.comp contDiff_snd))))))

lemma contDiff_circleHeight_coreRadius : ContDiff ℝ ∞ fun x => circleHeight (coreRadius x) := by
  have h : ContDiff ℝ ∞ coreRadius := contDiff_const.mul (Real.contDiff_exp.comp
    ((Complex.imCLM.contDiff.comp (contDiff_tubeFactor.comp contDiff_snd)).div_const _))
  exact ((contDiff_const.mul ((LayerCrossing.contDiff_squash one_pos).comp h)).log
    fun x => (spread_mul_squash_pos (one_pos.trans_le (one_le_coreRadius x))).ne').div_const _

/-- The collar at the place in the band and the height of the disc of a point of the tube. -/
def coreMap (D : DiscPlane hc γ d) (e : ℝ × ℝ → F) (η : ℝ) (x : ℝ × ℂ) : F × openUnitInterval :=
  (e (corePlace η x), D.height (circleHeight (coreRadius x)))

variable (hband : ∀ q σ s, 1 ≤ σ → planarPoint q = polarExp σ s →
  Γ q = c (e (s, η * across (q 2)), D.height σ))

include hband in
omit [I.Boundaryless] in
/-- The tube of the chart lies in the collar. -/
lemma comp_tube_cover :
    Γ ∘ RoundTube.tube ∘ SolidTorus.cover = Subtype.val ∘ c ∘ coreMap D e η := funext fun x => by
  show Γ (RoundTube.spin (SolidTorus.cover (x.1, tubeFactor x.2))) = _
  rw [RoundTube.spin_cover]
  show Γ !₂[3 + coreRadius x * Real.cos x.1, coreRadius x * Real.sin x.1,
    1 / 2 + 3 / 8 * (tubeFactor x.2).re] = _
  rw [hband _ _ (x.1 / (2 * π)) ?_
    (planarPoint_circle (one_pos.trans_le (one_le_coreRadius x)) _ _)]
  · rfl
  · linarith [three_halves_lt_circleHeight (one_le_coreRadius x)]

/-- The rate at which the radius of a core grows along its framing. -/
def coreRate (m : ℕ) : ℝ :=
  deriv circleHeight (3 / 2) * (3 / 8 / √((m : ℝ) ^ 2 + 2))

omit [I.Boundaryless] in
lemma deriv_height_mul_coreRate_pos (m : ℕ) :
    0 < deriv (fun u => (D.height u : ℝ)) 2 * coreRate m :=
  mul_pos (D.deriv_height_pos _) (mul_pos (deriv_circleHeight_pos (by norm_num))
    (div_pos (by norm_num) (Real.sqrt_pos.2 (by positivity))))

/-- The place across the band of a core. -/
def coreAcross (m : ℕ) : ℝ := across (1 / 2 + 3 / 8 * (tubeFactor ((m : ℝ) : ℂ)).re)

lemma coreAcross_injective : Injective coreAcross := fun m n h => by
  have h2 : (tubeFactor ((m : ℝ) : ℂ)).re = (tubeFactor ((n : ℝ) : ℂ)).re := by
    have := across_injective h
    linarith
  have h' := SolidTorus.tubeFactor_injective (Complex.ext h2 (by simp [tubeFactor]))
  exact_mod_cast h'

omit [I.Boundaryless] in
include he in
/-- Along the framing of a core only the height in the collar moves. -/
lemma tangentMap_coreMap (m : ℕ) (t : ℝ) {δ : SimpleClosedCurve I F}
    (hδ : ∀ t, δ t = e (t, η * coreAcross m)) :
    tangentMap 𝓘(ℝ, ℝ × ℂ) (I.prod 𝓘(ℝ)) (coreMap D e η)
        ⟨windingCurve 1 0 (m : ℝ) t, windingFraming 0 0 Complex.I t⟩ =
      δ.verticalBand (D.height 2) (deriv (fun u => (D.height u : ℝ)) 2 * coreRate m) t := by
  set x : ℝ × ℂ := windingCurve 1 0 (m : ℝ) t
  set v : ℝ × ℂ := windingFraming 0 0 Complex.I t
  have hx : x = (2 * π * t, ((m : ℝ) : ℂ)) := by simp [x, windingCurve, SolidTorus.turn]
  have hv : v = (0, Complex.I) := by simp [v, windingFraming, SolidTorus.turn]
  have hline : HasDerivAt (fun u : ℝ => x + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  -- along the framing the real part stands still and the imaginary part grows
  have hs : HasDerivAt (fun u : ℝ => √((m : ℝ) ^ 2 + u ^ 2 + 2))⁻¹ 0 0 := by
    have h0 : HasDerivAt (fun u : ℝ => (m : ℝ) ^ 2 + u ^ 2 + 2) 0 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_add ((m : ℝ) ^ 2)).add_const 2
    have h1 := (h0.sqrt (by positivity)).inv (by positivity)
    simpa using h1
  have hw : ∀ u : ℝ, tubeFactor (x + u • v).2 =
      (√((m : ℝ) ^ 2 + u ^ 2 + 2))⁻¹ • (⟨(m : ℝ), u⟩ : ℂ) := fun u => by
    have e1 : (x + u • v).2 = (⟨(m : ℝ), u⟩ : ℂ) := by
      rw [hx, hv]
      apply Complex.ext <;> simp
    rw [tubeFactor, e1, Complex.sq_norm, Complex.normSq_mk]
    ring_nf
  have hre : HasDerivAt (fun u : ℝ => (tubeFactor (x + u • v).2).re) 0 0 := by
    refine ((hs.mul_const (m : ℝ)).congr_of_eventuallyEq
      (.of_forall fun u => ?_)).congr_deriv (zero_mul _)
    rw [hw]
    simp
  have him : HasDerivAt (fun u : ℝ => (tubeFactor (x + u • v).2).im)
      (√((m : ℝ) ^ 2 + 2))⁻¹ 0 := by
    refine ((hs.mul (hasDerivAt_id (0 : ℝ))).congr_of_eventuallyEq
      (.of_forall fun u => ?_)).congr_deriv (by simp)
    rw [hw]
    simp
  have h0 : x + (0 : ℝ) • v = x := by simp
  have ha : HasDerivAt (fun u : ℝ => corePlace η (x + u • v)) (0, 0) 0 := by
    refine HasDerivAt.prodMk ?_ ?_
    · simpa [hx, hv] using hasDerivAt_const (0 : ℝ) (2 * π * t / (2 * π))
    · exact (((contDiff_across.differentiable (by simp) _).hasDerivAt.comp (0 : ℝ)
        ((hre.const_mul (3 / 8)).const_add (1 / 2))).const_mul η).congr_deriv (by simp)
  have hb : HasDerivAt (fun u : ℝ => circleHeight (coreRadius (x + u • v))) (coreRate m) 0 := by
    have hr : coreRadius x = 3 / 2 := by simp [coreRadius, hx, tubeFactor]
    have h := (hasDerivAt_circleHeight (one_pos.trans_le (one_le_coreRadius (x + (0 : ℝ) • v)))
      ).differentiableAt.hasDerivAt.comp (0 : ℝ) ((him.div_const 4).exp.const_mul (3 / 2))
    have e0 : (tubeFactor x.2).im = 0 := by simp [hx, tubeFactor]
    refine h.congr_deriv ?_
    rw [h0, hr, e0, coreRate, zero_div, Real.exp_zero]
    ring
  have hpd : DifferentiableAt ℝ (corePlace η) x :=
    (contDiff_corePlace η).differentiable (by simp) x
  have hbd : DifferentiableAt ℝ (fun y => circleHeight (coreRadius y)) x :=
    contDiff_circleHeight_coreRadius.differentiable (by simp) x
  have ea : fderiv ℝ (corePlace η) x v = (0, 0) :=
    (hpd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline h0.symm).unique ha
  have eb : fderiv ℝ (fun y => circleHeight (coreRadius y)) x v = coreRate m :=
    (hbd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline h0.symm).unique hb
  have hA := (he.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp x
    hpd.hasFDerivAt.hasMFDerivAt
  have hB := (D.contMDiff_height.mdifferentiableAt (by simp)).hasMFDerivAt.comp x
    hbd.hasFDerivAt.hasMFDerivAt
  have hρ : circleHeight (coreRadius x) = 2 := by
    rw [show coreRadius x = 3 / 2 by simp [coreRadius, hx, tubeFactor], circleHeight_three_halves]
  refine Bundle.TotalSpace.ext (Prod.ext ?_ ?_) (heq_of_eq ?_)
  · show e (corePlace η x) = δ t
    rw [hδ, hx]
    simp [corePlace, coreAcross]
  · show D.height _ = D.height 2
    rw [hρ]
  · show mfderiv 𝓘(ℝ, ℝ × ℂ) (I.prod 𝓘(ℝ)) (coreMap D e η) x v = _
    refine (congrArg (fun L => L v) (hA.prodMk hB).mfderiv).trans (Prod.ext ?_ ?_)
    · exact (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I e (corePlace η x)) ea).trans
        (ContinuousLinearMap.map_zero _)
    · refine (congrArg (mfderiv 𝓘(ℝ) 𝓘(ℝ) D.height _) eb).trans ((D.mfderiv_height _ _).trans ?_)
      rw [hρ]
      rfl

include hband he in
omit [I.Boundaryless] in
/-- **The cores.** Parallel cores of a round chart are a link high in the collar whose class is a
power of the class of the boundary curve of the disc. -/
theorem exists_coreLink [T2Space F] (hcore : ∀ t, e (t, 0) = γ t) (hη : 0 < η)
    (hΓ : ContMDiff (𝓡 3) (𝓡 3) ∞ Γ) (n : ℕ) {R : Type*} [CommRing R] (A : Rˣ) :
    ∃ L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval),
      L.image ⊆ univ ×ˢ {D.height 2} ∧
      SkeinAlgebra.mk o R A L = SkeinAlgebra.mk o R A γ.flatLift ^ n ∧
      tangentMap (I.prod 𝓘(ℝ)) (𝓡 3) (Subtype.val ∘ c) '' L.support =
        RoundTube.chartCores Γ n := by
  choose δ hδ hδmk using fun i : Fin n =>
    exists_parallel (o := o) he hcore (η * coreAcross (i : ℕ)) A
  have hd : Pairwise fun i j => Disjoint (δ i).range (δ j).range := fun i j hij =>
    disjoint_left.2 fun _ ⟨s, hs⟩ ⟨t, ht⟩ => hij (Fin.ext (coreAcross_injective
      (mul_left_cancel₀ hη.ne' ((he.injective_mod (s, η * coreAcross i) (t, η * coreAcross j)
        (by rw [← hδ, ← hδ, hs, ht])).1))))
  set w : Fin n → ℝ := fun i => deriv (fun u => (D.height u : ℝ)) 2 * coreRate i
  have hw : ∀ i, 0 < w i := fun i => by
    exact deriv_height_mul_coreRate_pos D (i : ℕ)
  let L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
    ⟨n, fun i t => (δ i).verticalBand (D.height 2) (w i) t,
      isFramedLinkBand_graphLift δ hd (h := fun _ _ => (D.height 2 : ℝ)) (w := fun i _ => w i)
        (fun _ => contDiff_const) (fun _ => contDiff_const) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => (D.height 2).2) fun i _ => hw i⟩
  refine ⟨L, ?_, ?_, ?_⟩
  · rintro p ⟨v, hv, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv
    exact ⟨mem_univ _, rfl⟩
  · rw [SkeinAlgebra.mk_eq_prod_of_isVerticallyFramed o R A (L := L)
      (fun i t => ⟨w i, hw i, rfl⟩) δ (fun i t => rfl) hd]
    simp only [hδmk]
    rw [List.ofFn_const, List.prod_replicate]
  · have hcm : ∀ y, MDifferentiableAt (I.prod 𝓘(ℝ)) (𝓡 3) (Subtype.val ∘ c) y := fun y =>
      (contMDiff_subtype_val.comp hc.contMDiff).mdifferentiableAt (n := ∞) (by simp)
    have hνm : ContMDiff 𝓘(ℝ, ℝ × ℂ) (I.prod 𝓘(ℝ)) ∞ (coreMap D e η) :=
      (he.contMDiff.comp (contDiff_corePlace η).contMDiff).prodMk
        (D.contMDiff_height.comp contDiff_circleHeight_coreRadius.contMDiff)
    rw [FramedLink.support, image_iUnion, RoundTube.chartCores]
    refine iUnion_congr fun i => ?_
    rw [← range_comp]
    refine congrArg range (funext fun t => ?_)
    show tangentMap (I.prod 𝓘(ℝ)) (𝓡 3) (Subtype.val ∘ c)
      ((δ i).verticalBand (D.height 2) (w i) t) = _
    rw [← tangentMap_coreMap D he (i : ℕ) t (hδ i),
      ← tangentMap_comp_at _ (hcm _) ((hνm.mdifferentiable (by simp)) _), coverPoint,
      ← tangentMap_comp_at _ ((hΓ.comp RoundTube.contMDiff_tube).mdifferentiableAt (by simp))
        (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp))]
    rw [show (Γ ∘ RoundTube.tube) ∘ SolidTorus.cover = (Subtype.val ∘ c) ∘ coreMap D e η from
      comp_tube_cover D hband]

/-! ### Between two heights -/

/-- The band thinned across. -/
def thinBand (e : ℝ × ℝ → F) (η : ℝ) : ℝ × ℝ → F := e ∘ Prod.map id (η * ·)

variable (hΓ : Skein.IsPositiveEmbedding (standardOrientation 3) Γ) (hη : 0 < η)
  (hmeet : ∀ q p, Γ q = c p → p.2 ∈ Icc (D.height (11 / 10)) (D.height (3 / 2)) →
    Real.exp (2 * π) < ‖planarPoint q‖)

/-- The heights between the circles `11/10` and `3/2`. -/
def twistHeights (D : DiscPlane hc γ d) : Set openUnitInterval :=
  Ioo (D.height (11 / 10)) (D.height (3 / 2))

include hband hmeet in
omit [I.Boundaryless] in
/-- The chart meets the collar between the two heights only in the band over that height. -/
lemma exists_of_apply_eq {q : E3} {p : F × openUnitInterval} (hq : Γ q = c p)
    (hp : p.2 ∈ twistHeights D) :
    ∃ σ s, 1 ≤ σ ∧ σ < 3 / 2 ∧ planarPoint q = polarExp σ s ∧
      p = (thinBand e η (s, across (q 2)), D.height σ) := by
  have hn := hmeet q p hq (Ioo_subset_Icc_self hp)
  obtain ⟨σ, s, hσ, hz⟩ := exists_polarExp_eq ((Real.one_le_exp (by positivity)).trans hn.le)
  rw [← hz, norm_polarExp, Real.exp_lt_exp] at hn
  have hσ1 : 1 < σ := by nlinarith [Real.pi_pos]
  have hp' : p = (thinBand e η (s, across (q 2)), D.height σ) :=
    hc.injective (Subtype.val_injective (hq.symm.trans (hband q σ s hσ1.le hz.symm)))
  refine ⟨σ, s, hσ1.le, ?_, hz.symm, hp'⟩
  rw [hp'] at hp
  exact D.strictMono_height.lt_iff_lt.1 hp.2

include hband hmeet in
omit [I.Boundaryless] in
/-- Between the two heights the collar misses the slab of the tube of the chart. -/
lemma disjoint_collar_slab :
    Disjoint (Subtype.val '' (c '' (univ ×ˢ twistHeights D)))
      (Γ '' BHMVPlanar.LongitudeColour.slab 3 (1 / 2) 1) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨_, ⟨p, ⟨-, hp⟩, rfl⟩, rfl⟩ ⟨q, hq, hqp⟩
  obtain ⟨σ, s, -, hσ, hz, -⟩ := exists_of_apply_eq D hband hmeet hqp hp
  linarith [axisSq_lt_one hz hσ.le, hq.1,
    show RoundTube.axisSq q = (q 0 - 3) ^ 2 + q 1 ^ 2 from rfl]

include he hband hmeet hΓ hη in
omit [I.Boundaryless] in
/-- **The twist in the chart.** Between the two heights it is the twist along the thinned band. -/
theorem chartTurn_collar {p : F × openUnitInterval} (hp : p.2 ∈ twistHeights D) :
    RoundTube.chartTurn Γ turnShare (c p) = (c (Band.twist (thinBand e η) 1 p.1, p.2) : E3) := by
  have hb : IsAnnularBand I (thinBand e η) := isAnnularBand_thin he hη
  by_cases hx : ((c p : U) : E3) ∈ range Γ
  · obtain ⟨q, hq⟩ := hx
    obtain ⟨σ, s, hσ1, hσ, hz, rfl⟩ := exists_of_apply_eq D hband hmeet hq hp
    rw [← hq, RoundTube.chartTurn, hΓ.1.injective.extend_apply, comp_apply,
      RoundTube.cappedTurn_of_le (by linarith [axisSq_lt_one hz hσ.le]), Band.twist_apply hb,
      hband _ σ (s + turnShare (q 2)) hσ1 ?_, RoundTube.axisRotation_apply_two]
    · simp [thinBand, Band.shear, turnShare]
    · rw [planarPoint_axisRotation, hz, polarExp, polarExp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
  · rw [RoundTube.chartTurn, extend_apply' _ _ _ (by simpa [mem_range] using hx), id_eq]
    by_cases hpb : p.1 ∈ range (thinBand e η)
    · obtain ⟨⟨s, y⟩, hy⟩ := hpb
      rw [← hy, Band.twist_apply_of_notMem_Icc hb 1]
      · rw [hy]
      · intro hy'
        obtain ⟨σ, hσ0, hσ⟩ := D.exists_height p.2
          ((D.strictMono_height (by norm_num)).trans hp.1)
        have hσ1 : 11 / 10 < σ ∧ σ < 3 / 2 :=
          ⟨D.strictMono_height.lt_iff_lt.1 (hσ ▸ hp.1), D.strictMono_height.lt_iff_lt.1 (hσ ▸ hp.2)⟩
        have hn : ‖polarExp σ s‖ < spread := by
          rw [norm_polarExp]
          refine lt_of_lt_of_le
            (Real.exp_lt_exp.2 (show 2 * π * σ < 3 * π by nlinarith [Real.pi_pos]))
            ?_
          have h1 := three_halves_lt_circleHeight le_rfl
          rw [circleHeight, lt_div_iff₀ (by positivity),
            Real.lt_log_iff_exp_lt (spread_mul_squash_pos one_pos),
            show 3 / 2 * (2 * π) = 3 * π by ring] at h1
          nlinarith [spread_pos, (abs_lt.1 (abs_squash_lt one_pos (1 : ℝ))).2]
        obtain ⟨q, hq, hq'⟩ := exists_slabPoint_eq (η := η) hn (y := y)
          (abs_lt.2 ⟨by linarith [hy'.1], by linarith [hy'.2]⟩)
        refine hx ⟨q, ?_⟩
        rw [hband q σ s (by linarith [hσ1.1]) hq, hq', hσ]
        exact congrArg (fun z => ((c z : U) : E3)) (Prod.ext hy rfl)
    · rw [Band.twist_of_notMem hpb]

include hΓ in
omit [I.Boundaryless] in
/-- Outside the handlebody nothing is moved. -/
lemma chartTurn_eventuallyEq_id (hU : MapsTo Γ univ (U : Set E3)) {x : E3} (hx : x ∉ U) :
    RoundTube.chartTurn Γ turnShare =ᶠ[𝓝 x] id := by
  have hC : IsClosed (Γ '' RoundTube.cylinder) :=
    (RoundTube.isCompact_cylinder.image hΓ.2.1.continuous).isClosed
  filter_upwards [hC.isOpen_compl.mem_nhds fun ⟨q, _, hq⟩ => hx (hq ▸ hU (mem_univ q))] with y hy
  by_cases hyr : y ∈ range Γ
  · obtain ⟨q, rfl⟩ := hyr
    rw [RoundTube.chartTurn, hΓ.1.injective.extend_apply, comp_apply,
      RoundTube.cappedTurn_of_notMem (fun _ => turnShare_of_le) (fun _ => turnShare_of_ge)
        fun hq => hy ⟨q, hq, rfl⟩]
    rfl
  · exact extend_apply' _ _ _ (by simpa [mem_range] using hyr)

end Canon.DiscTwist

end
