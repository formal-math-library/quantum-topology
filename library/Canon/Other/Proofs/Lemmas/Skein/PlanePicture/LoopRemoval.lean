import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.HalfPlaneChart
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Schoenflies
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.Chain
import Canon.Other.Proofs.Skein.SkeinModule.Lift

/-!
# A free loop of a picture

A loop of a picture in an open rectangle over which the rest of the link has no point bounds a
disc there, by the smooth Schoenflies theorem, so it is a trivial circle and contributes the
factor `-(A² + A⁻²)`.

## Main results

* `Canon.Skein.PlanePicture.exists_loop_removal`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.PlanePicture

open FrameParity PlaneCurves

/-- An odd increasing map of the line onto `(-1,1)`. -/
def shrink (x : ℝ) : ℝ := x / √(1 + x ^ 2)

/-- The inverse of `shrink` on `(-1,1)`. -/
def expand (v : ℝ) : ℝ := v / √(1 - v ^ 2)

lemma sqrt_one_add_sq_pos (x : ℝ) : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)

lemma contDiff_shrink : ContDiff ℝ ∞ shrink :=
  contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun _ => by positivity)
    fun x => (sqrt_one_add_sq_pos x).ne'

lemma abs_shrink_lt_one (x : ℝ) : |shrink x| < 1 := by
  rw [shrink, abs_div, abs_of_pos (sqrt_one_add_sq_pos x), div_lt_one (sqrt_one_add_sq_pos x)]
  exact (Real.lt_sqrt (abs_nonneg _)).2 (by rw [sq_abs]; linarith)

lemma expand_shrink (x : ℝ) : expand (shrink x) = x := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + x ^ 2 by positivity)
  have h0 := sqrt_one_add_sq_pos x
  have h1 : 1 - shrink x ^ 2 = (√(1 + x ^ 2))⁻¹ ^ 2 := by
    rw [shrink, div_pow, inv_pow, hs]; field_simp; ring
  rw [expand, h1, Real.sqrt_sq (inv_nonneg.2 h0.le), shrink]
  field_simp

lemma shrink_expand {v : ℝ} (hv : |v| < 1) : shrink (expand v) = v := by
  have hp : 0 < 1 - v ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg v]
  have hs := Real.sq_sqrt hp.le
  have h0 := Real.sqrt_pos.2 hp
  have h1 : 1 + expand v ^ 2 = (√(1 - v ^ 2))⁻¹ ^ 2 := by
    rw [expand, div_pow, inv_pow, hs]; field_simp; ring
  rw [shrink, h1, Real.sqrt_sq (inv_nonneg.2 h0.le), expand]
  field_simp

lemma contDiffOn_expand : ContDiffOn ℝ ∞ expand (Ioo (-1) 1) := fun v hv => by
  have hp : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  exact (contDiffAt_id.div ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt hp.ne')
    (Real.sqrt_pos.2 hp).ne').contDiffWithinAt

/-- The open rectangle with centre `m` and half sides `a`, `b`. -/
def rectangle (m : ℂ) (a b : ℝ) : Set ℂ := {w | |w.re - m.re| < a ∧ |w.im - m.im| < b}

/-- The plane as an open rectangle. -/
def toRectangle (m : ℂ) (a b : ℝ) (w : ℂ) : ℂ :=
  ⟨m.re + a * shrink w.re, m.im + b * shrink w.im⟩

/-- An open rectangle as the plane. -/
def ofRectangle (m : ℂ) (a b : ℝ) (w : ℂ) : ℂ :=
  ⟨expand ((w.re - m.re) / a), expand ((w.im - m.im) / b)⟩

variable {m : ℂ} {a b : ℝ}

lemma contDiff_toRectangle : ContDiff ℝ ∞ (toRectangle m a b) :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    ((contDiff_const.add (contDiff_const.mul (contDiff_shrink.comp Complex.reCLM.contDiff))).prodMk
      (contDiff_const.add (contDiff_const.mul (contDiff_shrink.comp Complex.imCLM.contDiff))))

lemma toRectangle_mem (ha : 0 < a) (hb : 0 < b) (w : ℂ) :
    toRectangle m a b w ∈ rectangle m a b := by
  constructor <;> simp [toRectangle, abs_mul, abs_of_pos, ha, hb, abs_shrink_lt_one]

lemma ofRectangle_toRectangle (ha : 0 < a) (hb : 0 < b) (w : ℂ) :
    ofRectangle m a b (toRectangle m a b w) = w := by
  apply Complex.ext <;> simp [ofRectangle, toRectangle, ha.ne', hb.ne', expand_shrink]

lemma toRectangle_ofRectangle (ha : 0 < a) (hb : 0 < b) {w : ℂ} (hw : w ∈ rectangle m a b) :
    toRectangle m a b (ofRectangle m a b w) = w := by
  have h1 : |(w.re - m.re) / a| < 1 := by
    rw [abs_div, abs_of_pos ha, div_lt_one ha]; exact hw.1
  have h2 : |(w.im - m.im) / b| < 1 := by
    rw [abs_div, abs_of_pos hb, div_lt_one hb]; exact hw.2
  apply Complex.ext <;>
    simp [ofRectangle, toRectangle, shrink_expand h1, shrink_expand h2] <;> field_simp <;> ring

lemma contDiffOn_ofRectangle (ha : 0 < a) (hb : 0 < b) :
    ContDiffOn ℝ ∞ (ofRectangle m a b) (rectangle m a b) := fun w hw => by
  have h1 : (w.re - m.re) / a ∈ Ioo (-1 : ℝ) 1 := by
    rw [mem_Ioo, ← abs_lt, abs_div, abs_of_pos ha, div_lt_one ha]; exact hw.1
  have h2 : (w.im - m.im) / b ∈ Ioo (-1 : ℝ) 1 := by
    rw [mem_Ioo, ← abs_lt, abs_div, abs_of_pos hb, div_lt_one hb]; exact hw.2
  refine (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp w
    (f := fun w : ℂ => (expand ((w.re - m.re) / a), expand ((w.im - m.im) / b)))
    (ContDiffAt.prodMk ?_ ?_)).contDiffWithinAt
  · exact (contDiffOn_expand.contDiffAt (isOpen_Ioo.mem_nhds h1)).comp w
      ((Complex.reCLM.contDiff.sub contDiff_const).div_const _).contDiffAt
  · exact (contDiffOn_expand.contDiffAt (isOpen_Ioo.mem_nhds h2)).comp w
      ((Complex.imCLM.contDiff.sub contDiff_const).div_const _).contDiffAt

lemma isOpen_rectangle : IsOpen (rectangle m a b) :=
  (isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
    (isOpen_lt (Complex.continuous_im.sub continuous_const).abs continuous_const)

/-- The chart of space over a rectangle of the picture, its height along the normal. -/
def rectangleChart (m : ℂ) (a b : ℝ) (p : E3) : E3 :=
  spacePoint (toRectangle m a b ⟨2 * p 0, -(2 * p 1)⟩) + p 2 • normal

lemma contDiff_rectangleChart : ContDiff ℝ ∞ (rectangleChart m a b) := by
  have hp := fun k : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff (n := ∞)
  exact (contDiff_spacePoint.comp (contDiff_toRectangle.comp
    (Complex.equivRealProdCLM.symm.contDiff.comp ((contDiff_const.mul (hp 0)).prodMk
      (contDiff_const.mul (hp 1)).neg)))).add ((hp 2).smul contDiff_const)

lemma shadow_rectangleChart (p : E3) :
    shadow (rectangleChart m a b p) = toRectangle m a b ⟨2 * p 0, -(2 * p 1)⟩ := by
  apply Complex.ext <;> simp [rectangleChart, shadow, spacePoint, normal]

lemma injective_rectangleChart (ha : 0 < a) (hb : 0 < b) :
    Injective (rectangleChart m a b) := fun p q h => by
  have h1 := congrArg shadow h
  rw [shadow_rectangleChart, shadow_rectangleChart] at h1
  have h2 := congrArg (ofRectangle m a b) h1
  rw [ofRectangle_toRectangle ha hb, ofRectangle_toRectangle ha hb] at h2
  have h3 := congrArg (fun x : E3 => x 1) h
  obtain ⟨e0, e1⟩ := Complex.ext_iff.1 h2
  simp [rectangleChart, spacePoint, normal] at e0 e1 h3
  ext k
  fin_cases k <;> simp <;> linarith

lemma tangentMap_rectangleChart (p : E3) :
    tangentMap (𝓡 3) (𝓡 3) (rectangleChart m a b) ⟨p, vertical⟩ =
      (⟨rectangleChart m a b p, normal⟩ : TangentBundle (𝓡 3) E3) := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show (mfderiv (𝓡 3) (𝓡 3) (rectangleChart m a b) p vertical : E3) = _
  rw [mfderiv_eq_fderiv]
  have h1 : HasDerivAt (fun t : ℝ => p + t • vertical) vertical 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add p
  have h2 := (contDiff_rectangleChart (m := m) (a := a) (b := b)).differentiable (by simp)
    (p + (0 : ℝ) • vertical) |>.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h3 : (fun t : ℝ => rectangleChart m a b (p + t • vertical)) =
      fun t => rectangleChart m a b p + t • normal := by
    funext t
    simp [rectangleChart, vertical, add_smul]
    abel
  rw [zero_smul, add_zero] at h2
  rw [comp_def, h3] at h2
  exact h2.unique (by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const normal).const_add (rectangleChart m a b p))

lemma deriv_shrink_pos (x : ℝ) : 0 < deriv shrink x := by
  have hp : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hs := Real.sq_sqrt hp.le
  have h0 := sqrt_one_add_sq_pos x
  have h : HasDerivAt shrink (1 / ((1 + x ^ 2) * √(1 + x ^ 2))) x := by
    refine ((hasDerivAt_id x).div ((((hasDerivAt_id x).pow 2).const_add 1).sqrt hp.ne')
      h0.ne').congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Pi.pow_apply]
    field_simp
    rw [hs]
    ring
  rw [h.deriv]
  positivity

lemma isPositiveEmbedding_rectangleChart (ha : 0 < a) (hb : 0 < b) :
    IsPositiveEmbedding (standardOrientation 3) (rectangleChart m a b) := by
  refine isPositiveEmbedding_of_isOrientationPreserving contDiff_rectangleChart.contMDiff
    (injective_rectangleChart ha hb) fun q => ?_
  show PreservesOrientation (differential (𝓡 3) (𝓡 3) (rectangleChart m a b) q).toLinearMap
    (euclideanOrientation 3) (euclideanOrientation 3)
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  have hcoord : ∀ k : Fin 3, HasFDerivAt (fun p : E3 => p k)
      (EuclideanSpace.proj (𝕜 := ℝ) k) q := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have hd := fun x => (contDiff_shrink.differentiable (by simp) x).hasDerivAt
  have hx := (((hd (2 * q 0)).comp_hasFDerivAt q ((hcoord 0).const_mul 2)).const_mul a).const_add
    m.re
  have hz := (((hd (-(2 * q 1))).comp_hasFDerivAt q ((hcoord 1).const_mul 2).neg).const_mul
    b).const_add m.im
  have key : ∀ v : E3, fderiv ℝ (rectangleChart m a b) q v =
      !₂[a * (deriv shrink (2 * q 0) * (2 * v 0)), v 2,
        b * (deriv shrink (-(2 * q 1)) * -(2 * v 1))] := fun v => by
    have hf := (contDiff_rectangleChart (m := m) (a := a) (b := b)).differentiable (by simp) q
      |>.hasFDerivAt
    have hk : ∀ k : Fin 3, HasFDerivAt (fun p => rectangleChart m a b p k)
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ (rectangleChart m a b) q)) q := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp q hf
    have e0 := DFunLike.congr_fun ((hk 0).unique (hx.congr_of_eventuallyEq (.of_forall fun p => by
      simp [rectangleChart, toRectangle, spacePoint, normal]))) v
    have e1 := DFunLike.congr_fun ((hk 1).unique ((hcoord 2).congr_of_eventuallyEq
      (.of_forall fun p => by simp [rectangleChart, spacePoint, normal]))) v
    have e2 := DFunLike.congr_fun ((hk 2).unique (hz.congr_of_eventuallyEq (.of_forall fun p => by
      simp [rectangleChart, toRectangle, spacePoint, normal]))) v
    simp at e0 e1 e2
    ext k
    fin_cases k <;> simp [e0, e1, e2]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, differential, mfderiv_eq_fderiv,
    ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  erw [key, key, key]
  simp
  have := deriv_shrink_pos (2 * q 0)
  have := deriv_shrink_pos (-(2 * q 1))
  positivity

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- The rest of a link with a loop apart from it in the picture is a link. -/
lemma exists_rest_link {c : ℝ → ℂ} (hc : Continuous c) (hper : Periodic c 1)
    (hin : range c ⊆ rectangle m a b) {Q : Set (TangentBundle (𝓡 3) E3)}
    (hQ : ∀ p ∈ Q, shadow p.proj ∉ rectangle m a b) {L : FramedLink (𝓡 3) E3}
    (hL : L.support = Q ∪ framedPoint '' range c) :
    ∃ L₀ : FramedLink (𝓡 3) E3, L₀.support = Q := by
  classical
  have hmem : ∀ i t, L.band i t ∈ Q ∨ shadow (L.band i t).proj ∈ range c := fun i t => by
    rcases hL.subset (mem_iUnion.2 ⟨i, t, rfl⟩) with h | ⟨w, hw, e⟩
    exacts [.inl h, .inr (by rw [← e, proj_framedPoint, shadow_spacePoint]; exact hw)]
  have hcl : IsClosed (range c) := (hper.compact_of_continuous one_ne_zero hc).isClosed
  have key : ∀ i s t, L.band i s ∈ Q → L.band i t ∈ Q := fun i s t h => by
    set g : ℝ → ℂ := fun u => shadow (L.band i u).proj
    have hg : Continuous g :=
      continuous_shadow.comp (L.isFramedLinkBand.contMDiff_proj i).continuous
    have heq : g ⁻¹' range c = g ⁻¹' rectangle m a b := Subset.antisymm (preimage_mono hin)
      fun u hu => (hmem i u).elim (fun hq => absurd hu (hQ _ hq)) id
    rcases isClopen_iff.1 ⟨hcl.preimage hg, heq ▸ isOpen_rectangle.preimage hg⟩ with h0 | h0
    · exact (hmem i t).resolve_right fun ht => (h0.subset ht).elim
    · exact absurd (hin (h0.superset (mem_univ s) :)) (hQ _ h)
  let e := Fintype.equivFin {i : Fin L.numComponents // L.band i 0 ∈ Q}
  refine ⟨⟨_, fun k => L.band (e.symm k).1, fun k => L.isFramedLinkBand.smooth _,
    fun k => L.isFramedLinkBand.periodic _,
    fun i j s t h => (L.isFramedLinkBand.injective _ _ s t h).imp
      (fun he => e.symm.injective (Subtype.val_injective he)) id,
    fun k => L.isFramedLinkBand.independent _⟩, Set.ext fun p => ?_⟩
  simp only [FramedLink.support, mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨k, t, rfl⟩
    exact key _ 0 t (e.symm k).2
  · intro hp
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 (hL.superset (.inl hp))
    exact ⟨e ⟨i, key i t 0 hp⟩, t, by simp⟩

/-- **A free loop of a picture is a factor.** The rest of the link has no point over the
rectangle in which the loop runs. -/
theorem exists_loop_removal {c : ℝ → ℂ} (hc : IsLoop c) (ha : 0 < a) (hb : 0 < b)
    (hin : range c ⊆ rectangle m a b) {Q : Set (TangentBundle (𝓡 3) E3)}
    (hQ : ∀ p ∈ Q, shadow p.proj ∉ rectangle m a b) {L L₀ : FramedLink (𝓡 3) E3}
    (h₀ : L₀.support = Q) (hL : L.support = Q ∪ framedPoint '' range c) :
    SkeinModule.mk (standardOrientation 3) R A L =
      -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • SkeinModule.mk (standardOrientation 3) R A L₀ := by
  set e := toRectangle m a b
  set e' := ofRectangle m a b
  have hd : IsLoop (e' ∘ c) :=
    { contDiff := (contDiffOn_ofRectangle ha hb).comp_contDiff hc.contDiff
        fun t => hin (mem_range_self t)
      periodic := fun t => congrArg e' (hc.periodic t)
      inj := fun s t h => hc.inj s t (by
        have := congrArg e h
        change toRectangle m a b (ofRectangle m a b (c s)) =
          toRectangle m a b (ofRectangle m a b (c t)) at this
        rwa [toRectangle_ofRectangle ha hb (hin (mem_range_self s)),
          toRectangle_ofRectangle ha hb (hin (mem_range_self t))] at this)
      deriv_ne := fun t h => by
        have hcd : e ∘ (e' ∘ c) = c := funext fun s =>
          toRectangle_ofRectangle ha hb (hin (mem_range_self s))
        have hdiff : DifferentiableAt ℝ (e' ∘ c) t :=
          ((contDiffOn_ofRectangle ha hb).comp_contDiff hc.contDiff
            fun t => hin (mem_range_self t)).differentiable (by simp) t
        have := (((contDiff_toRectangle (m := m) (a := a) (b := b)).differentiable (by simp)
          ((e' ∘ c) t)).hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).deriv
        rw [hcd, h, map_zero] at this
        exact hc.deriv_ne t this }
  obtain ⟨T, ⟨K, hK, hfix⟩, hT⟩ := hd.exists_motion_image_sphere
  obtain ⟨T', hfix', hT'⟩ := exists_motion_conj isOpen_univ (isOpen_rectangle (m := m) (a := a)
    (b := b)) contDiff_toRectangle.contDiffOn (contDiffOn_ofRectangle ha hb)
    (fun w _ => toRectangle_mem ha hb w) (mapsTo_univ _ _)
    (fun w _ => ofRectangle_toRectangle ha hb w) (fun w hw => toRectangle_ofRectangle ha hb hw)
    T hK (subset_univ K) hfix
  have hKc : IsCompact (e '' K) :=
    hK.image (contDiff_toRectangle (m := m) (a := a) (b := b)).continuous
  have himg : T'.symm.toFun 1 '' range c = e '' Metric.sphere 0 1 := by
    have h1 : T'.toFun 1 '' (e '' Metric.sphere 0 1) = range c := by
      rw [image_image]
      rw [image_congr fun w _ => hT' 1 w (mem_univ w), ← image_image e (T.toFun 1), hT,
        ← range_comp]
      exact congrArg range (funext fun t => toRectangle_ofRectangle ha hb (hin (mem_range_self t)))
    rw [← h1, image_image]
    exact (image_congr fun w _ => T'.left_inv 1 w).trans (image_id' _)
  obtain ⟨L', hL', hiso⟩ := exists_isIsotopic_motion T'.symm hKc.isClosed (fun s x hx => by
      show T'.invFun s x = x
      conv_lhs => rw [← hfix' s x hx]
      exact T'.left_inv s x)
    (fun p hp h => hQ p hp (by
      obtain ⟨w, -, hw⟩ := h
      exact hw ▸ toRectangle_mem ha hb w)) hL
  rw [himg] at hL'
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso]
  refine SkeinModule.mk_trivialCircleExtension ⟨rectangleChart m a b,
    isPositiveEmbedding_rectangleChart ha hb, ?_, ?_⟩
  · rw [h₀, Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, -, hq⟩
    refine hQ p hp ?_
    rw [← hq, shadow_rectangleChart]
    exact toRectangle_mem ha hb _
  · rw [h₀, hL', localPiece]
    congr 1
    ext p
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hw
      have hn : w.re ^ 2 + w.im ^ 2 = 1 := by
        rw [← one_pow 2, ← hw, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      refine ⟨!₂[w.re / 2, -(w.im / 2), 0], ⟨⟨by simp; linarith, by simp⟩, fun k => ?_⟩, ?_⟩
      · fin_cases k <;> simp [abs_lt] <;> constructor <;> nlinarith
      · refine (tangentMap_rectangleChart _).trans ?_
        refine congrArg (fun x : E3 => (⟨x, normal⟩ : TangentBundle (𝓡 3) E3)) ?_
        have hw' : (⟨2 * (w.re / 2), 2 * (w.im / 2)⟩ : ℂ) = w := by
          apply Complex.ext <;> simp <;> ring
        simp [rectangleChart, e, hw']
    · rintro ⟨q, ⟨⟨h01, h2⟩, -⟩, rfl⟩
      refine ⟨_, ⟨⟨2 * q 0, -(2 * q 1)⟩, ?_, rfl⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, Complex.norm_def, Real.sqrt_eq_one]
        simp [Complex.normSq_apply]
        linarith
      · refine Eq.trans ?_ (tangentMap_rectangleChart q).symm
        refine congrArg (fun x : E3 => (⟨x, normal⟩ : TangentBundle (𝓡 3) E3)) ?_
        simp [rectangleChart, e, h2]

end Canon.Skein.PlanePicture

end
