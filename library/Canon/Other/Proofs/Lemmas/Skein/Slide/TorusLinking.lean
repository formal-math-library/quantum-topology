import Canon.Other.Proofs.Lemmas.Knot.Linking.MeridianLoop
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.SmallShift
import Canon.Other.Proofs.Lemmas.Knot.FramingNumber
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.LinkingForm.CrossingLoop
import Canon.Other.Proofs.Lemmas.Skein.Slide.PlumbedValue
import Canon.Other.Proofs.Lemmas.Skein.Slide.TorusWinding

/-!
# Linking numbers in an embedded thickened punctured torus

A curve of the punctured torus at a height in an embedded thickened punctured torus. Linking
numbers with the diagonal are the sums of those with the longitude and the meridian, the longitude
above the meridian links it once more than below it, and the vertical field has the linking
number of two heights as its framing number. So the diagonal has as framing number the sum of
those of the axes, twice their linking number and one.

## Main results

* `Canon.Skein.Slide.gaussLinkingIntegral_layer_x₃`
* `Canon.Skein.Slide.gaussLinkingIntegral_layer_x₃_self`
* `Canon.Skein.Slide.hasPushOffLinking_layerVelocity`
-/

noncomputable section

open Set Filter Function
open scoped Topology Manifold ContDiff Real

namespace Canon.Skein.Slide

open Torus FrameParity LinkingForm

variable {Ψ : punctured × openUnitInterval → E3}

/-- A curve of the punctured torus at the height `z` in an embedded thickened punctured torus. -/
def layer (Ψ : punctured × openUnitInterval → E3)
    (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) (z t : ℝ) : E3 :=
  Ψ (γ t, toHeight z)

/-- The velocity with which a layer leaves upwards, at half the unit speed. -/
def layerVelocity (Ψ : punctured × openUnitInterval → E3)
    (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) (z t : ℝ) : E3 :=
  deriv (fun s => layer Ψ γ (z + Real.sin (4 * s) / 8) t) 0

variable {γ δ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured}

lemma periodic_layer (Ψ : punctured × openUnitInterval → E3) (z : ℝ) :
    Periodic (layer Ψ γ z) 1 := fun t => by
  simp only [layer, γ.periodic t]

variable (hΨ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ Ψ)
include hΨ

/-- A layer moved through heights is smooth. -/
lemma contDiff_layer_comp (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hm : ∀ s, η s ∈ Ioo (0 : ℝ) 1) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => layer Ψ γ (η p.2) p.1 := by
  have hh : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ fun p : ℝ × ℝ => toHeight (η p.2) := by
    refine contMDiff_iff_val.2 ?_
    rw [show (fun p : ℝ × ℝ => ((toHeight (η p.2) : openUnitInterval) : ℝ)) = fun p => η p.2 from
      funext fun p => coe_toHeight (hm _)]
    exact (hη.comp contDiff_snd).contMDiff
  exact (hΨ.comp ((γ.contMDiff_toFun.comp contDiff_fst.contMDiff).prodMk hh)).contDiff

/-- A layer is smooth. -/
lemma contDiff_layer (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) (z : ℝ) :
    ContDiff ℝ ∞ (layer Ψ γ z) :=
  (hΨ.comp (γ.contMDiff_toFun.prodMk contMDiff_const)).contDiff

/-- The layers depend continuously on the parameter and the height. -/
lemma continuousOn_layer (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) :
    ContinuousOn (fun p : ℝ × ℝ => layer Ψ γ p.2 p.1) {p | p.2 ∈ Ioo (0 : ℝ) 1} := by
  refine hΨ.continuous.comp_continuousOn (continuousOn_iff_continuous_domRestrict.2 ?_)
  refine ((γ.contMDiff_toFun.continuous).comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_induced_rng.2 ?_)
  exact (continuous_snd.comp continuous_subtype_val).congr fun p => (coe_toHeight p.2).symm

/-- The framed point over a curve in the thickened punctured torus goes to the point of the layer
with its upward velocity. -/
lemma tangentMap_puncturedPoint_layer {z : ℝ} (hz : z ∈ Ioo (1 / 8 : ℝ) (7 / 8)) {t : ℝ}
    {v : ℝ × ℝ} (hv : (γ t : Canon.Torus) = angleMap 1 v) :
    tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) Ψ (puncturedPoint (1 / 2) v z) =
      ⟨layer Ψ γ z t, layerVelocity Ψ γ z t⟩ := by
  have hx : toPunctured v = γ t :=
    Subtype.ext ((coe_toPunctured (hv ▸ (γ t).2)).trans hv.symm)
  have hη : ∀ s : ℝ, z + Real.sin (4 * s) / 8 ∈ Ioo (0 : ℝ) 1 := fun s => by
    have := abs_le.1 (Real.abs_sin_le_one (4 * s))
    constructor <;> linarith [hz.1, hz.2]
  set h : ℝ → openUnitInterval := fun s => toHeight (z + Real.sin (4 * s) / 8) with hh
  have hhs : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ h := by
    refine contMDiff_iff_val.2 ?_
    rw [show (fun s => ((h s : openUnitInterval) : ℝ)) = fun s => z + Real.sin (4 * s) / 8 from
      funext fun s => coe_toHeight (hη s)]
    exact (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => z + Real.sin (4 * s) / 8).contMDiff
  have hd : mfderiv 𝓘(ℝ) 𝓘(ℝ) h 0 (1 : ℝ) = (1 / 2 : ℝ) := by
    have hc := mfderiv_comp (0 : ℝ) ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hhs.mdifferentiableAt (by simp)) (g := (Subtype.val : openUnitInterval → ℝ))
    rw [differential_height, show Subtype.val ∘ h = fun s : ℝ => z + Real.sin (4 * s) / 8 from
      funext fun s => coe_toHeight (hη s), mfderiv_eq_fderiv] at hc
    refine (DFunLike.congr_fun hc (1 : ℝ)).symm.trans ?_
    have h1 : HasDerivAt (fun s : ℝ => z + Real.sin (4 * s) / 8) (1 / 2) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul 4).sin.div_const 8
      norm_num at this
      exact this.const_add z
    exact (congrArg (fun D : ℝ →L[ℝ] ℝ => D 1) h1.hasFDerivAt.fderiv).trans (by simp)
  have h0 : h 0 = toHeight z := by simp [hh]
  have hcd : MDifferentiableAt 𝓘(ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (fun s => (γ t, h s)) 0 :=
    (contMDiff_const.prodMk hhs).mdifferentiableAt (n := ∞) (by simp)
  have hvel : layerVelocity Ψ γ z t = mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) Ψ
      (γ t, toHeight z) ((0, (1 / 2 : ℝ)) :
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) := by
    rw [layerVelocity, show (fun s => layer Ψ γ (z + Real.sin (4 * s) / 8) t) =
      Ψ ∘ fun s => (γ t, h s) from rfl, ← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv,
      mfderiv_comp (0 : ℝ) (hΨ.mdifferentiableAt (by simp)) hcd,
      mfderiv_prodMk mdifferentiableAt_const (hhs.mdifferentiableAt (by simp)), mfderiv_const, h0]
    exact congrArg (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) Ψ (γ t, toHeight z))
      (Prod.ext rfl hd)
  simp only [tangentMap, puncturedPoint, equivTangentBundleProd]
  refine Bundle.TotalSpace.ext (by simp only [layer, ← hx]; rfl) (heq_of_eq ?_)
  rw [hvel, ← hx]
  rfl

omit hΨ
variable (hinj : Injective Ψ)
include hinj

/-- Points of two layers are equal only at one height and one point. -/
lemma layer_eq_iff {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) {s t : ℝ} :
    layer Ψ γ a s = layer Ψ δ b t ↔ γ s = δ t ∧ a = b := by
  refine ⟨fun h => ?_, fun ⟨h, e⟩ => by rw [layer, layer, h, e]⟩
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hinj h)
  exact ⟨h₁, by simpa [coe_toHeight ha, coe_toHeight hb] using congrArg Subtype.val h₂⟩

/-- Layers at two heights are disjoint. -/
lemma layer_ne {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hab : a ≠ b)
    (s t : ℝ) : layer Ψ γ a s ≠ layer Ψ δ b t := fun h =>
  hab ((layer_eq_iff hinj ha hb).1 h).2

include hΨ

/-- Layers at two heights are disjoint loops. -/
lemma areDisjointLoops_layer {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hab : a ≠ b) : AreDisjointLoops (layer Ψ γ a) (layer Ψ δ b) :=
  ⟨(contDiff_layer hΨ γ a).of_le (by simp), (contDiff_layer hΨ δ b).of_le (by simp),
    periodic_layer Ψ a, periodic_layer Ψ b, layer_ne hinj ha hb hab⟩

omit hΨ hinj

/-- The winding of the phase along a loop is the Gauss integral. -/
lemma gaussLinkingIntegral_eq_of_hasLogShift_gaussPhase {α β : ℝ → E3}
    (h : AreDisjointLoops α β) {k : ℤ} (hk : HasLogShift (fun t => gaussPhase α (β t)) k) :
    gaussLinkingIntegral α β = k := by
  rw [← linkingNumber_cast h, linkingNumber_eq_of_hasLogShift h hk]

include hΨ

/-- A loop off a level of the torus links the diagonal at that level as it links the longitude and
the meridian there together. -/
theorem gaussLinkingIntegral_layer_x₃ {α : ℝ → E3} (hα : ContDiff ℝ 1 α) (hαp : Periodic α 1)
    {z : ℝ} (hne : ∀ (x : punctured) (s : ℝ), α s ≠ Ψ (x, toHeight z)) :
    gaussLinkingIntegral α (layer Ψ x₃ z) =
      gaussLinkingIntegral α (layer Ψ x₁ z) + gaussLinkingIntegral α (layer Ψ x₂ z) := by
  have hd : ∀ c, AreDisjointLoops α (layer Ψ c z) := fun c =>
    ⟨hα, (contDiff_layer hΨ c z).of_le (by simp), hαp, periodic_layer Ψ z,
      fun s t => hne (c t) s⟩
  have h₁ := hasLogShift_gaussPhase (hd x₁)
  have h₂ := hasLogShift_gaussPhase (hd x₂)
  have h₃ := hasLogShift_comp_x₃ (f := fun x => gaussPhase α (Ψ (x, toHeight z)))
    (continuous_gaussPhase_comp hα hαp
      (hΨ.continuous.comp (continuous_id.prodMk continuous_const)) hne)
    (fun x => gaussPhase_ne_zero _ _) h₁ h₂
  rw [gaussLinkingIntegral_eq_of_hasLogShift_gaussPhase (hd x₃) h₃, Int.cast_add,
    linkingNumber_cast, linkingNumber_cast]

/-- A layer may change its height where a loop is not. -/
theorem gaussLinkingIntegral_layer_height {α : ℝ → E3} (hα : ContDiff ℝ 1 α) (hαp : Periodic α 1)
    {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hne : ∀ z ∈ uIcc a b, ∀ s t, α s ≠ layer Ψ γ z t) :
    gaussLinkingIntegral α (layer Ψ γ a) = gaussLinkingIntegral α (layer Ψ γ b) := by
  set η : ℝ → ℝ := fun u => a + Real.smoothTransition u * (b - a) with hη
  have hηm : ∀ u, η u ∈ uIcc a b := fun u => by
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    rcases le_total a b with h | h
    · rw [uIcc_of_le h]
      constructor <;> simp only [hη] <;> nlinarith
    · rw [uIcc_of_ge h]
      constructor <;> simp only [hη] <;> nlinarith
  have hηi : ∀ u, η u ∈ Ioo (0 : ℝ) 1 := fun u =>
    (convex_Ioo (0 : ℝ) 1).ordConnected.uIcc_subset ha hb (hηm u)
  have hd : ∀ z ∈ uIcc a b, AreDisjointLoops α (layer Ψ γ z) := fun z hz =>
    ⟨hα, (contDiff_layer hΨ γ z).of_le (by simp), hαp, periodic_layer Ψ z, hne z hz⟩
  have hc : Continuous fun p : ℝ × ℝ => layer Ψ γ (η p.1) p.2 :=
    ((contDiff_layer_comp hΨ γ
      (contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)) hηi).continuous).comp
      continuous_swap
  have h := hasLogShift_of_homotopy (F := fun u t => gaussPhase α (layer Ψ γ (η u) t))
    (continuous_gaussPhase_comp hα hαp hc fun p s => hne _ (hηm p.1) s p.2)
    (fun u t => by simp only [periodic_layer Ψ (η u) t]) (fun u t => gaussPhase_ne_zero _ _)
    (a := 0) (hasLogShift_gaussPhase (hd _ (hηm 0))) 1
  have e₀ : η 0 = a := by simp [hη]
  have e₁ : η 1 = b := by simp [hη]
  rw [e₁] at h
  rw [gaussLinkingIntegral_eq_of_hasLogShift_gaussPhase (hd b right_mem_uIcc) h,
    linkingNumber_cast, e₀]

include hinj

/-- A layer below may change its height below the other. -/
lemma gaussLinkingIntegral_layer_move_left {a a' b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (ha' : a' ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (h : b ∉ uIcc a a') :
    gaussLinkingIntegral (layer Ψ γ a) (layer Ψ δ b) =
      gaussLinkingIntegral (layer Ψ γ a') (layer Ψ δ b) := by
  have hne : ∀ z ∈ uIcc a a', b ≠ z := fun z hz e => h (e ▸ hz)
  rw [gaussLinkingIntegral_comm (areDisjointLoops_layer hΨ hinj hb ha (hne a left_mem_uIcc)),
    gaussLinkingIntegral_comm (areDisjointLoops_layer hΨ hinj hb ha' (hne a' right_mem_uIcc))]
  exact gaussLinkingIntegral_layer_height hΨ ((contDiff_layer hΨ δ b).of_le (by simp))
    (periodic_layer Ψ b) ha ha' fun z hz =>
      layer_ne hinj hb ((convex_Ioo (0 : ℝ) 1).ordConnected.uIcc_subset ha ha' hz) (hne z hz)

/-- A layer above may change its height above the other. -/
lemma gaussLinkingIntegral_layer_move_right {a b b' : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) (hb' : b' ∈ Ioo (0 : ℝ) 1) (h : a ∉ uIcc b b') :
    gaussLinkingIntegral (layer Ψ γ a) (layer Ψ δ b) =
      gaussLinkingIntegral (layer Ψ γ a) (layer Ψ δ b') :=
  gaussLinkingIntegral_layer_height hΨ ((contDiff_layer hΨ γ a).of_le (by simp))
    (periodic_layer Ψ a) hb hb' fun z hz =>
      layer_ne hinj ha ((convex_Ioo (0 : ℝ) 1).ordConnected.uIcc_subset hb hb' hz)
        fun e => h (e ▸ hz)

/-- Only the order of two heights matters. -/
theorem gaussLinkingIntegral_layer_of_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    gaussLinkingIntegral (layer Ψ γ a) (layer Ψ δ b) =
      gaussLinkingIntegral (layer Ψ γ (1 / 4)) (layer Ψ δ (3 / 4)) := by
  have hA : a ∈ Ioo (0 : ℝ) 1 := ⟨ha, hab.trans hb⟩
  have hB : b ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans hab, hb⟩
  set a' := min a (1 / 4) with ha'
  set b' := max b (3 / 4) with hb'
  have hA' : a' ∈ Ioo (0 : ℝ) 1 := ⟨lt_min ha (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩
  have hB' : b' ∈ Ioo (0 : ℝ) 1 := ⟨hB.1.trans_le (le_max_left _ _), max_lt hb (by norm_num)⟩
  have l1 := min_le_left a (1 / 4 : ℝ)
  have l2 := min_le_right a (1 / 4 : ℝ)
  have r1 := le_max_left b (3 / 4 : ℝ)
  have r2 := le_max_right b (3 / 4 : ℝ)
  rw [gaussLinkingIntegral_layer_move_right hΨ hinj hA hB hB' (by
      rw [uIcc_of_le r1]; intro h; linarith [h.1]),
    gaussLinkingIntegral_layer_move_left hΨ hinj hA hA' hB' (by
      rw [uIcc_of_ge l1]; intro h; linarith [h.2]),
    gaussLinkingIntegral_layer_move_right hΨ hinj hA' hB' (b' := 3 / 4) (by norm_num) (by
      rw [uIcc_of_ge r2]; intro h; linarith [h.1]),
    gaussLinkingIntegral_layer_move_left hΨ hinj hA' (a' := 1 / 4) (by norm_num) (by norm_num) (by
      rw [uIcc_of_le l2]; intro h; linarith [h.2])]

/-- The vertical field of a layer has the linking number of two heights as framing number. -/
theorem hasPushOffLinking_layerVelocity {z : ℝ} (hz : z ∈ Ioo (1 / 8 : ℝ) (7 / 8))
    (hw : IsFraming (layer Ψ γ z) (layerVelocity Ψ γ z)) (hreg : ∀ t, deriv (layer Ψ γ z) t ≠ 0)
    {k : ℤ} (hk : gaussLinkingIntegral (layer Ψ γ (1 / 4)) (layer Ψ γ (3 / 4)) = k) :
    HasPushOffLinking (layer Ψ γ z) (layerVelocity Ψ γ z) k := by
  set η : ℝ → ℝ := fun s => z + Real.sin (4 * s) / 8 with hη
  have hηm : ∀ s, η s ∈ Ioo (0 : ℝ) 1 := fun s => by
    have := abs_le.1 (Real.abs_sin_le_one (4 * s))
    constructor <;> simp only [hη] <;> linarith [hz.1, hz.2]
  have hzm : z ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  set P : ℝ × ℝ → E3 := fun p => layer Ψ γ (η p.2) p.1
  have hP : ContDiff ℝ ∞ P := contDiff_layer_comp hΨ γ (by rw [hη]; fun_prop) hηm
  have hPs : IsShift (layer Ψ γ z) (layerVelocity Ψ γ z) P :=
    ⟨fun t => (hP.of_le (by simp)).contDiffAt, fun s => periodic_layer Ψ (η s),
      fun t => by simp [P, hη], fun t => by
        have h := (hP.differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt
          (f := fun s : ℝ => (t, s)) (0 : ℝ)
          ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)))
        exact h.deriv.symm⟩
  have hinjz : ∀ s t, layer Ψ γ z s = layer Ψ γ z t → ∃ n : ℤ, t = s + n := fun s t e =>
    γ.injective_mod s t ((layer_eq_iff hinj hzm hzm).1 e).1
  have hg1 : ContDiff ℝ 1 (layer Ψ γ z) := (contDiff_layer hΨ γ z).of_le (by simp)
  have hline := isShift_line hg1 (hw.smooth.of_le (by simp)) (periodic_layer Ψ z) hw.periodic
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      HasLogShift (fun t => gaussPhase (layer Ψ γ z) (P (t, s))) k := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < π / 4 by positivity)] with s hs
    have hsin := Real.sin_pos_of_pos_of_lt_pi (x := 4 * s) (by linarith [hs.1]) (by linarith [hs.2])
    have hlt : z < η s := by simp only [hη]; linarith
    have hd : AreDisjointLoops (layer Ψ γ z) (layer Ψ γ (η s)) :=
      areDisjointLoops_layer hΨ hinj hzm (hηm s) hlt.ne
    have hl : linkingNumber hd = k := linkingNumber_eq_of_eq_intCast hd
      ((gaussLinkingIntegral_layer_of_lt hΨ hinj hzm.1 hlt (hηm s).2).trans hk)
    exact hl ▸ hasLogShift_gaussPhase hd
  have hwind := hPs.eventually_hasLogShift hline hg1.continuous (periodic_layer Ψ z) hinjz hreg
    hw.ne_smul_deriv isOpen_univ (fun t => mem_univ _)
    ((continuousOn_gaussPhase hg1 (periodic_layer Ψ z)).mono
      fun x hx s e => hx.2 ⟨s, e⟩)
    (fun x _ => gaussPhase_ne_zero _ _) hev
  have hne := nhdsGT_le_nhdsNE 0 (hPs.eventually_segment_ne hline hg1.continuous
    (periodic_layer Ψ z) hinjz hreg hw.ne_smul_deriv)
  filter_upwards [hwind, hne] with s hs hn
  refine gaussLinkingIntegral_eq_of_hasLogShift_gaussPhase ⟨hg1,
    hg1.add ((hw.smooth.of_le (by simp)).const_smul s), periodic_layer Ψ z,
    fun t => by simp [periodic_layer Ψ z t, hw.periodic t], fun u t e => ?_⟩ hs
  exact hn 1 (by simp) t u (by simpa using e.symm)

omit hΨ hinj in
/-- A small meridian of the lower strand of a chart links a loop through that strand once. -/
private lemma exists_chart_meridian_linking {φ : E3 → E3}
    (hφ : IsPositiveEmbedding (standardOrientation 3) φ) {α : ℝ → E3} (hα : ContDiff ℝ 1 α)
    (hαp : Periodic α 1) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hQs : ∀ s ∈ Icc (1 / 6 : ℝ) (1 / 3),
      φ (crossingLoop s) = α (-2 * Real.cos (2 * π * s) * a))
    (hfree : ∀ t ∈ Icc a (1 - a), α t ≠ φ 0)
    (hmiss : ∀ η ∈ Ioo (0 : ℝ) 1, ∀ s t, φ (meridian η s) ≠ α t) :
    ∃ η ∈ Ioo (0 : ℝ) 1, HasLogShift (fun s => gaussPhase α (φ (meridian η s))) 1 := by
  obtain ⟨η, ⟨hη1, hlk⟩, hη0⟩ := ((eventually_linkingNumber_chart_meridian hφ hα.continuous hαp
    (g := fun v => v * a) (by fun_prop) hQs (by linarith [ha.2]) fun t ht =>
      hfree t ⟨by linarith [ht.1], by linarith [ht.2]⟩).and self_mem_nhdsWithin).exists
  have hd : AreDisjointLoops (φ ∘ meridian η) α :=
    ⟨((contDiff_of_isPositiveEmbedding hφ).of_le (by simp)).comp (contDiff_meridian η), hα,
      (periodic_meridian η).comp φ, hαp, hmiss η ⟨hη0, hη1⟩⟩
  have hres := hasLogShift_gaussPhase hd.symm
  rw [linkingNumber_comm hd, hlk hd] at hres
  exact ⟨η, ⟨hη0, hη1⟩, hres⟩

omit hΨ hinj in
/-- Angles of which the first is small lie in the punctured torus. -/
private lemma angleMap_mem_punctured_of_abs_lt {v : ℝ × ℝ} (hv : |v.1| < 1) :
    angleMap 1 v ∈ punctured :=
  angleMap_mem_punctured fun m _ hm _ => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hv
    rcases le_or_gt 0 m with hm0 | hm0
    · have : (0 : ℝ) ≤ m := mod_cast hm0
      nlinarith [Real.pi_gt_three]
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      nlinarith [Real.pi_gt_three]

omit hΨ hinj in
/-- The chart at the meeting point of the axes, in angles and height on the model cube. -/
private lemma comp_puncturedChart_apply (Ψ : punctured × openUnitInterval → E3) {x y z : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    Ψ (puncturedChart (modelPoint x y z)) =
      Ψ (toPunctured (x / 4, y / 4), toHeight (1 / 2 + z / 8)) := by
  simp only [puncturedChart, Window.planeMap, originWindow_angles, modelPoint_zero,
    modelPoint_one, modelPoint_two, squash_eq_self hx, squash_eq_self hy, squash_eq_self hz,
    modelScale, Window.height]
  ring_nf

/-- A small meridian of the meridian curve links it once. -/
private lemma exists_meridian_winding
    (ho : IsOrientationPreserving (thickeningOrientation puncturedOrientation)
      (standardOrientation 3) Ψ) :
    ∃ ρ σ : ℝ, ρ ∈ Ioo (0 : ℝ) (1 / 2) ∧ σ ∈ Ioo (0 : ℝ) (1 / 4) ∧
      HasLogShift (fun s => gaussPhase (layer Ψ x₂ (1 / 2))
        (layer Ψ x₁ (1 / 2 + σ * Real.sin (2 * π * s)) (-(ρ * Real.cos (2 * π * s))))) 1 := by
  have hπ := Real.pi_pos
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hchart : IsPositiveEmbedding (thickeningOrientation puncturedOrientation) puncturedChart :=
    .of_comp (puncturedInclusion_comp_puncturedChart ▸ originWindow.isPositiveEmbedding_chart)
      contMDiff_puncturedChart contMDiff_puncturedInclusion puncturedInclusion_injective
      isOrientationPreserving_puncturedInclusion
  have hφ : IsPositiveEmbedding (standardOrientation 3) (Ψ ∘ puncturedChart) :=
    hchart.comp hΨ hinj ho
  set a : ℝ := 1 / (8 * π) with hadef
  have ha : a ∈ Ioo (0 : ℝ) (1 / 2) := ⟨by positivity, by
    rw [hadef, div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_gt_three]⟩
  have hstrand : ∀ y : ℝ, |y| ≤ 1 →
      Ψ (puncturedChart (modelPoint 0 y 0)) = layer Ψ x₂ (1 / 2) (y * a) := fun y hy => by
    rw [comp_puncturedChart_apply Ψ (by norm_num) hy (by norm_num), layer]
    simp only [zero_div, add_zero]
    refine congrArg Ψ (Prod.ext (Subtype.ext ?_) rfl)
    rw [coe_toPunctured (angleMap_mem_punctured_of_abs_lt (by norm_num)), coe_x₂]
    congr 2
    rw [hadef]; field_simp; ring
  have hcm : ∀ η ∈ Ioo (0 : ℝ) 1, ∀ t, Ψ (puncturedChart (meridian η t)) =
      layer Ψ x₁ (1 / 2 + η / 8 * Real.sin (2 * π * t))
        (-(η / (8 * π) * Real.cos (2 * π * t))) := fun η hη t => by
    have h1 := Real.abs_cos_le_one (2 * π * t)
    have h2 := Real.abs_sin_le_one (2 * π * t)
    have hη' : |η| = η := abs_of_pos hη.1
    rw [meridian, comp_puncturedChart_apply Ψ
      (by rw [abs_mul, abs_neg, hη']; nlinarith [hη.1, hη.2]) (by norm_num)
      (by rw [abs_mul, hη']; nlinarith [hη.1, hη.2]), layer,
      show η * Real.sin (2 * π * t) / 8 = η / 8 * Real.sin (2 * π * t) by ring, zero_div]
    refine congrArg Ψ (Prod.ext (Subtype.ext ?_) rfl)
    rw [coe_toPunctured (angleMap_mem_punctured_of_abs_lt (by
      rw [abs_div, abs_mul, abs_neg, hη', abs_of_pos (four_pos (α := ℝ))]
      nlinarith [hη.1, hη.2])), coe_x₁]
    congr 2
    field_simp; ring
  have hmiss : ∀ η ∈ Ioo (0 : ℝ) 1, ∀ s t,
      Ψ (puncturedChart (meridian η s)) ≠ layer Ψ x₂ (1 / 2) t := fun η hη t u e => by
    rw [hcm η hη] at e
    have hmem : 1 / 2 + η / 8 * Real.sin (2 * π * t) ∈ Ioo (0 : ℝ) 1 := by
      have := abs_le.1 (Real.abs_sin_le_one (2 * π * t))
      constructor <;> nlinarith [hη.1, hη.2]
    obtain ⟨e₁, e₂⟩ := (layer_eq_iff hinj hmem hhalf).1 e
    have hsin : Real.sin (2 * π * t) = 0 :=
      (mul_eq_zero.1 (by linarith : η / 8 * Real.sin (2 * π * t) = 0)).resolve_left
        (by have := hη.1; positivity)
    have e₁' := congrArg Subtype.val e₁
    rw [coe_x₁, coe_x₂] at e₁'
    obtain ⟨⟨m, hm⟩, -⟩ := angleMap_one_eq_iff.1 e₁'
    simp only [zero_add] at hm
    have hm' : -(η / (8 * π) * Real.cos (2 * π * t)) = m :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)
    have hpos : 0 < η / (8 * π) := div_pos hη.1 (by positivity)
    have hb : |(m : ℝ)| < 1 := by
      have h1 : η / (8 * π) < 1 := by
        rw [div_lt_one (by positivity)]; nlinarith [hη.2, Real.pi_gt_three]
      rw [← hm', abs_neg, abs_mul, abs_of_pos hpos]
      nlinarith [Real.abs_cos_le_one (2 * π * t)]
    have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hb)
    rw [hm0, Int.cast_zero, neg_eq_zero, mul_eq_zero] at hm'
    simpa [hsin, hm'.resolve_left hpos.ne'] using Real.sin_sq_add_cos_sq (2 * π * t)
  have h0 : (Ψ ∘ puncturedChart) 0 = layer Ψ x₂ (1 / 2) 0 := by
    rw [show (0 : E3) = modelPoint 0 0 0 by ext i; fin_cases i <;> rfl, Function.comp_apply,
      hstrand 0 (by norm_num), zero_mul]
  obtain ⟨η, hη, h⟩ := exists_chart_meridian_linking hφ
    ((contDiff_layer hΨ x₂ (1 / 2)).of_le (by simp)) (periodic_layer Ψ _) ha
    (fun s hs => by
      obtain ⟨e, hy⟩ := crossingLoop_eq_modelPoint hs
      rw [Function.comp_apply, e, hstrand _ hy])
    (fun t ht e => by
      rw [h0] at e
      obtain ⟨n, hn⟩ := x₂.injective_mod _ _ ((layer_eq_iff hinj hhalf hhalf).1 e).1
      have h1 : (-1 : ℝ) < n := by linarith [ht.2, ha.1]
      have h2 : (n : ℝ) < 0 := by linarith [ht.1, ha.1]
      norm_cast at h1 h2
      omega) hmiss
  refine ⟨η / (8 * π), η / 8, ⟨div_pos hη.1 (by positivity), ?_⟩, ⟨by linarith [hη.1], by
    linarith [hη.2]⟩, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [hη.2, Real.pi_gt_three]
  · simpa only [Function.comp_apply, hcm η hη] using h

/-- The longitude above the meridian links it once more than below it. -/
theorem gaussLinkingIntegral_layer_cross
    (ho : IsOrientationPreserving (thickeningOrientation puncturedOrientation)
      (standardOrientation 3) Ψ) :
    gaussLinkingIntegral (layer Ψ x₁ (3 / 4)) (layer Ψ x₂ (1 / 4)) =
      gaussLinkingIntegral (layer Ψ x₂ (3 / 4)) (layer Ψ x₁ (1 / 4)) + 1 := by
  have m1 : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have m2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have m3 : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨ρ, σ, hρ, hσ, hk⟩ := exists_meridian_winding hΨ hinj ho
  have hd₁ := areDisjointLoops_layer (γ := x₂) (δ := x₁) hΨ hinj m2 m1 (by norm_num)
  have hd₃ := areDisjointLoops_layer (γ := x₂) (δ := x₁) hΨ hinj m2 m3 (by norm_num)
  have hg1 : ContDiff ℝ 1 (layer Ψ x₂ (1 / 2)) := (contDiff_layer hΨ x₂ _).of_le (by simp)
  have h := winding_sub_eq_of_punctured_annulus
    (g := fun v => gaussPhase (layer Ψ x₂ (1 / 2)) (layer Ψ x₁ v.2 v.1)) ?_
    (fun v => gaussPhase_ne_zero _ _) (fun x z => by simp only [periodic_layer Ψ z x])
    hρ hσ (hasLogShift_gaussPhase hd₁) (hasLogShift_gaussPhase hd₃) hk
  · rw [gaussLinkingIntegral_layer_move_right hΨ hinj m3 m1 m2
        (by rw [uIcc_of_le (by norm_num)]; intro h; linarith [h.2]),
      gaussLinkingIntegral_layer_move_left hΨ hinj m3 m2 m1
        (by rw [uIcc_of_ge (by norm_num)]; intro h; linarith [h.1]),
      ← gaussLinkingIntegral_comm
        (areDisjointLoops_layer (γ := x₁) (δ := x₂) hΨ hinj m3 m2 (by norm_num)),
      ← linkingNumber_cast hd₁, ← linkingNumber_cast hd₃]
    exact_mod_cast (by linarith : linkingNumber hd₃ = linkingNumber hd₁ + 1)
  refine (continuousOn_gaussPhase hg1 (periodic_layer Ψ _)).comp
    ((continuousOn_layer hΨ x₁).mono fun v hv => hv.1) fun v hv s e => ?_
  obtain ⟨e₁, e₂⟩ := (layer_eq_iff hinj m2 hv.1).1 e
  have e' := congrArg Subtype.val e₁
  rw [coe_x₁, coe_x₂] at e'
  obtain ⟨⟨n, hn⟩, -⟩ := angleMap_one_eq_iff.1 e'
  refine hv.2 e₂.symm (-n) (mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) ?_)
  push_cast
  linarith

/-- The diagonal above itself links as the axes do, each above itself and the meridian twice
above the longitude, and once more. -/
theorem gaussLinkingIntegral_layer_x₃_self
    (ho : IsOrientationPreserving (thickeningOrientation puncturedOrientation)
      (standardOrientation 3) Ψ) :
    gaussLinkingIntegral (layer Ψ x₃ (1 / 4)) (layer Ψ x₃ (3 / 4)) =
      gaussLinkingIntegral (layer Ψ x₁ (1 / 4)) (layer Ψ x₁ (3 / 4)) +
        gaussLinkingIntegral (layer Ψ x₂ (1 / 4)) (layer Ψ x₂ (3 / 4)) +
          2 * gaussLinkingIntegral (layer Ψ x₂ (3 / 4)) (layer Ψ x₁ (1 / 4)) + 1 := by
  have m1 : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have m3 : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hd : ∀ c c', AreDisjointLoops (layer Ψ c (3 / 4)) (layer Ψ c' (1 / 4)) := fun c c' =>
    areDisjointLoops_layer hΨ hinj m3 m1 (by norm_num)
  have hne : ∀ {a b : ℝ}, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 → a ≠ b →
      ∀ c (x : punctured) (s : ℝ), layer Ψ c a s ≠ Ψ (x, toHeight b) := fun ha hb hab c x s e => by
    have h := congrArg (fun q : punctured × openUnitInterval => (q.2 : ℝ)) (hinj e)
    simp only [coe_toHeight ha, coe_toHeight hb] at h
    exact hab h
  have add : ∀ c, gaussLinkingIntegral (layer Ψ c (3 / 4)) (layer Ψ x₃ (1 / 4)) =
      gaussLinkingIntegral (layer Ψ c (3 / 4)) (layer Ψ x₁ (1 / 4)) +
        gaussLinkingIntegral (layer Ψ c (3 / 4)) (layer Ψ x₂ (1 / 4)) := fun c =>
    gaussLinkingIntegral_layer_x₃ hΨ ((contDiff_layer hΨ c _).of_le (by simp))
      (periodic_layer Ψ _) (hne m3 m1 (by norm_num) c)
  rw [gaussLinkingIntegral_layer_x₃ hΨ ((contDiff_layer hΨ x₃ _).of_le (by simp))
      (periodic_layer Ψ _) (hne m1 m3 (by norm_num) x₃),
    gaussLinkingIntegral_comm (hd x₁ x₃), gaussLinkingIntegral_comm (hd x₂ x₃), add, add,
    gaussLinkingIntegral_layer_cross hΨ hinj ho, gaussLinkingIntegral_comm (hd x₁ x₁),
    gaussLinkingIntegral_comm (hd x₂ x₂)]
  ring

end Canon.Skein.Slide
