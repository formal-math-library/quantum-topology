import Canon.Sutured.Basic.Sanity
import Canon.Sutured.Models.BallCapMap
import Canon.Sutured.Models.BallShear

/-!
# The decomposition of the ball along the meridian disc

The two caps left by the product neighbourhood of the meridian disc are the images of two balls
with one suture each.  The band about the two arcs in which the sides of the neighbourhood meet
`R₋` and `R₊` lies on the disc and on a strip of the cap, and it ends on the old annulus: the
fibres over the ends of an arc run along the rim of the disc and along an edge of the annulus.

In the coordinates `u` of the source of `capMap`, with `u₂ ≥ 0` the side of the sphere, the band
is `{u₂ ≤ 0, -d ≤ u₁} ∪ {0 ≤ u₂ ≤ 1/2, d ≤ u₁}`, where `d` is the height of the edge.

## Main definitions

* `Sutured.Test.productPair`: two balls with one suture each.
* `Sutured.Test.productMap`: their map onto the two caps.
* `Sutured.Test.discBand`: the band about the two arcs.
-/

open scoped Manifold ContDiff Topology
open Module Set Manifold

noncomputable section

namespace Sutured.Test

/-- The rotation that carries the upper pole into the strip beside the band. -/
def frontTilt : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => !₂[u 1, -3 / 5 * u 0 + 4 / 5 * u 2, 4 / 5 * u 0 + 3 / 5 * u 2]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c u => by ext i; fin_cases i <;> simp <;> ring }

theorem frontTilt_apply (u : EuclideanSpace ℝ (Fin 3)) :
    frontTilt u = !₂[u 1, -3 / 5 * u 0 + 4 / 5 * u 2, 4 / 5 * u 0 + 3 / 5 * u 2] := rfl

theorem norm_frontTilt (u : EuclideanSpace ℝ (Fin 3)) : ‖frontTilt u‖ = ‖u‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_eq, norm_sq_eq]
  simp [frontTilt_apply]
  ring

theorem keepsPositive_frontTilt : KeepsPositive frontTilt := fun x hx => by
  rw [det_triple] at hx ⊢
  simp [frontTilt_apply]
  linarith

/-- The rotation by half a turn about the second axis, which exchanges the two caps and the two
sides of the sphere. -/
def halfTurn : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => !₂[-u 0, u 1, -u 2]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c u => by ext i; fin_cases i <;> simp }

theorem halfTurn_apply (u : EuclideanSpace ℝ (Fin 3)) : halfTurn u = !₂[-u 0, u 1, -u 2] := rfl

theorem norm_halfTurn (u : EuclideanSpace ℝ (Fin 3)) : ‖halfTurn u‖ = ‖u‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_eq, norm_sq_eq]
  simp [halfTurn_apply]

theorem keepsPositive_halfTurn : KeepsPositive halfTurn := fun x hx => by
  rw [det_triple] at hx ⊢
  simp [halfTurn_apply]
  linarith

/-- The half turn of the ball. -/
def turnBall (p : ClosedBall 3) : ClosedBall 3 :=
  ClosedBall.mk (halfTurn p.val) ((norm_halfTurn _).trans_le p.norm_val_le)

theorem turnBall_turnBall (p : ClosedBall 3) : turnBall (turnBall p) = p := by
  refine ClosedBall.ext ?_
  ext i
  fin_cases i <;> simp [turnBall, halfTurn_apply]

theorem continuous_turnBall : Continuous turnBall :=
  (halfTurn.continuous.comp ClosedBall.continuous_val).subtype_mk _

@[simp] theorem norm_val_turnBall (p : ClosedBall 3) : ‖(turnBall p).val‖ = ‖p.val‖ :=
  norm_halfTurn _

@[simp] theorem val_turnBall_zero (p : ClosedBall 3) : (turnBall p).val 0 = -p.val 0 := by
  simp [turnBall, halfTurn_apply]

@[simp] theorem val_turnBall_one (p : ClosedBall 3) : (turnBall p).val 1 = p.val 1 := by
  simp [turnBall, halfTurn_apply]

@[simp] theorem val_turnBall_two (p : ClosedBall 3) : (turnBall p).val 2 = -p.val 2 := by
  simp [turnBall, halfTurn_apply]

/-- The coordinates in which the band is described, as a map of the source ball. -/
def frontSource (p : ClosedBall 3) : ClosedBall 3 :=
  ClosedBall.mk (frontTilt (shear p).val) ((norm_frontTilt _).trans_le (shear p).norm_val_le)

theorem continuous_frontSource : Continuous frontSource :=
  (frontTilt.continuous.comp (ClosedBall.continuous_val.comp continuous_shear)).subtype_mk _

theorem injective_frontSource : Function.Injective frontSource := fun p q h => by
  refine injective_shear (ClosedBall.ext (sub_eq_zero.1 (norm_eq_zero.1 ?_)))
  have hv : frontTilt (shear p).val = frontTilt (shear q).val := congrArg ClosedBall.val h
  rw [← norm_frontTilt, map_sub, hv, sub_self, norm_zero]

theorem surjective_frontSource : Function.Surjective frontSource := by
  intro w
  let v : EuclideanSpace ℝ (Fin 3) :=
    !₂[-3 / 5 * w.val 1 + 4 / 5 * w.val 2, w.val 0, 4 / 5 * w.val 1 + 3 / 5 * w.val 2]
  have hv : frontTilt v = w.val := by
    ext i
    fin_cases i <;> simp [frontTilt_apply, v] <;> ring
  have hn : ‖v‖ ≤ 1 := by rw [← norm_frontTilt, hv]; exact w.norm_val_le
  obtain ⟨p, hp⟩ := surjective_shear (ClosedBall.mk v hn)
  exact ⟨p, ClosedBall.ext (by simp [frontSource, hp, hv])⟩

theorem norm_frontSource_eq_one_iff (p : ClosedBall 3) :
    ‖(frontSource p).val‖ = 1 ↔ ‖p.val‖ = 1 := by
  rw [show (frontSource p).val = frontTilt (shear p).val from rfl, norm_frontTilt,
    norm_shear_eq_one_iff]

/-- Where the source sphere goes: the caps and their complements. -/
theorem frontSource_levels {p : ClosedBall 3} (hp : ‖p.val‖ = 1) :
    (bandHeight 1 ≤ p.val 2 ↔
        edgeHeight ≤ (frontSource p).val 1 ∧ 2⁻¹ ≤ (frontSource p).val 2) ∧
      (p.val 2 ≤ bandHeight 1 ↔
        (frontSource p).val 1 ≤ edgeHeight ∨ (frontSource p).val 2 ≤ 2⁻¹) ∧
      (bandHeight (-1) ≤ p.val 2 ↔ -edgeHeight ≤ (frontSource p).val 1) ∧
      (p.val 2 ≤ bandHeight (-1) ↔ (frontSource p).val 1 ≤ -edgeHeight) := by
  have hd0 := edgeHeight_pos
  have hd := (abs_lt.1 abs_edgeHeight_lt).2
  have hh := abs_lt.1 (abs_bandHeight_lt_one 1)
  rw [bandHeight_neg]
  rcases (sq_two_le_one p.norm_val_le).lt_or_eq with hlt | heq
  · obtain ⟨⟨z, k⟩, rfl⟩ := exists_band_eq_of_sq_lt hp hlt
    set X := (z : ℂ).re
    set Y := (z : ℂ).im
    have hXY : X ^ 2 + Y ^ 2 = 1 := by
      rw [← Complex.sq_norm_sub_sq_re (z : ℂ), Circle.norm_coe]; ring
    set l := shearShift X Y + shearGain X Y * k
    have hs : shear (band (z, k)) = band (z, l) := by
      rw [← slice_rimPoint, shear_slice, ← slice_rimPoint]
      simp [rimPoint, l, X, Y]
    have hr : 0 < Real.sqrt (1 + l ^ 2) := by positivity
    have hu1 : (frontSource (band (z, k))).val 1 =
        (-3 / 5 * X + 4 / 5 * l) / Real.sqrt (1 + l ^ 2) := by
      show frontTilt (shear (band (z, k))).val 1 = _
      rw [hs]
      simp [frontTilt_apply, band, bandPoint, X, div_eq_inv_mul]
    have hu2 : (frontSource (band (z, k))).val 2 =
        (4 / 5 * X + 3 / 5 * l) / Real.sqrt (1 + l ^ 2) := by
      show frontTilt (shear (band (z, k))).val 2 = _
      rw [hs]
      simp [frontTilt_apply, band, bandPoint, X, div_eq_inv_mul]
    have hU := upperLevel_eq_max hXY
    have hg := shearGain_pos X Y
    have e1 : l - upperLevel X Y = shearGain X Y * (k - 1) := by
      simp only [l, shearShift, shearGain]; ring
    have e2 : l - lowerLevel X = shearGain X Y * (k + 1) := by
      simp only [l, shearShift, shearGain]; ring
    have k1 : 1 ≤ k ↔ max (edgeLevel X) (bandLevel X) ≤ l := by
      rw [← hU]; constructor <;> intro <;> nlinarith
    have k2 : k ≤ 1 ↔ l ≤ max (edgeLevel X) (bandLevel X) := by
      rw [← hU]; constructor <;> intro <;> nlinarith
    have k3 : -1 ≤ k ↔ lowerLevel X ≤ l := by constructor <;> intro <;> nlinarith
    have k4 : k ≤ -1 ↔ l ≤ lowerLevel X := by constructor <;> intro <;> nlinarith
    rw [← bandHeight_neg, val_band_two, bandHeight_le_iff, bandHeight_le_iff, bandHeight_le_iff,
      bandHeight_le_iff, k1, k2, k3, k4, max_le_iff, le_max_iff, hu1, hu2, le_div_iff₀ hr,
      le_div_iff₀ hr, le_div_iff₀ hr, div_le_iff₀ hr, div_le_iff₀ hr, div_le_iff₀ hr]
    simp only [edgeLevel, bandLevel, lowerLevel, planeLevel_le_iff abs_edgeHeight_lt,
      planeLevel_le_iff abs_half_lt, planeLevel_le_iff abs_neg_edgeHeight_lt,
      le_planeLevel_iff abs_edgeHeight_lt, le_planeLevel_iff abs_half_lt,
      le_planeLevel_iff abs_neg_edgeHeight_lt, and_self]
  · have hle := axisSq_add_sq_le p.norm_val_le
    rw [axisSq, heq] at hle
    have h0 : p.val 0 = 0 := sq_eq_zero_iff.1 (le_antisymm
      (by nlinarith [sq_nonneg (p.val 1)]) (sq_nonneg _))
    have hs : shear p = p := shear_of_le heq.ge
    have hu1 : (frontSource p).val 1 = 4 / 5 * p.val 2 := by
      simp [frontSource, hs, frontTilt_apply, h0]
    have hu2 : (frontSource p).val 2 = 3 / 5 * p.val 2 := by
      simp [frontSource, hs, frontTilt_apply, h0]
    rw [hu1, hu2]
    have hh0 : 0 < bandHeight 1 := bandHeight_zero ▸ bandHeight_lt_iff.2 one_pos
    rcases sq_eq_one_iff.1 heq with e | e <;> rw [e] <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      first
      | exact iff_of_true (by linarith) (by constructor <;> linarith)
      | exact iff_of_true (by linarith) (by linarith)
      | exact iff_of_false (by linarith) (fun h => by linarith [h.1])
      | exact iff_of_false (by linarith) (fun h => by rcases h with h | h <;> linarith)
      | exact iff_of_false (by linarith) (by linarith)

/-- The map of the ball onto the cap `m ≤ q₀`, taking the two caps of the source to what is left
of `R₊` and to `R₋` with the side of the disc, both less the band. -/
def frontMap (p : ClosedBall 3) : ClosedBall 3 :=
  capMap (frontSource p)

/-- The map onto the other cap. -/
def backMap (p : ClosedBall 3) : ClosedBall 3 :=
  turnBall (frontMap (turnBall p))

theorem continuous_frontMap : Continuous frontMap :=
  continuous_capMap.comp continuous_frontSource

theorem continuous_backMap : Continuous backMap :=
  continuous_turnBall.comp (continuous_frontMap.comp continuous_turnBall)

theorem injective_frontMap : Function.Injective frontMap :=
  injective_capMap.comp injective_frontSource

theorem range_frontMap : range frontMap = {q | meridianCut ≤ q.val 0} := by
  rw [show frontMap = capMap ∘ frontSource from rfl, surjective_frontSource.range_comp,
    range_capMap]

theorem range_backMap : range backMap = {q | q.val 0 ≤ -meridianCut} := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    have : meridianCut ≤ (frontMap (turnBall p)).val 0 :=
      meridianCut_le_capMap_zero _
    show (backMap p).val 0 ≤ _
    simp [backMap]; linarith
  · intro hq
    obtain ⟨p, hp⟩ : turnBall q ∈ range frontMap := by
      rw [range_frontMap]
      show meridianCut ≤ (turnBall q).val 0
      simp
      linarith [show q.val 0 ≤ -meridianCut from hq]
    exact ⟨turnBall p, by rw [backMap, turnBall_turnBall, hp, turnBall_turnBall]⟩

/-- Two balls with one suture each. -/
def productPair :
    SuturedManifold ((ClosedBall.orientation 3).sum (ClosedBall.orientation 3)) :=
  bandPair (show (-1 : ℝ) < 1 by norm_num) (show (-1 : ℝ) < 1 by norm_num)

/-- Their map onto the two caps. -/
def productMap : ClosedBall 3 ⊕ ClosedBall 3 → ClosedBall 3 :=
  Sum.elim frontMap backMap

theorem range_productMap : range productMap = {q | meridianCut ≤ |q.val 0|} := by
  rw [productMap, Sum.elim_range, range_frontMap, range_backMap]
  ext q
  simp [le_abs, le_neg]

theorem isClosedEmbedding_productMap : Topology.IsClosedEmbedding productMap := by
  refine (continuous_frontMap.sumElim continuous_backMap).isClosedEmbedding ?_
  refine injective_frontMap.sumElim (fun p q h => ?_) fun p q h => ?_
  · have h' := injective_frontMap (by
      simpa [backMap, turnBall_turnBall] using congrArg turnBall h)
    simpa [turnBall_turnBall] using congrArg turnBall h'
  · have h1 : frontMap p ∈ {q | meridianCut ≤ q.val 0} := range_frontMap ▸ mem_range_self p
    have h2 : backMap q ∈ {q | q.val 0 ≤ -meridianCut} := range_backMap ▸ mem_range_self q
    simp only [mem_ofPred_eq, h] at h1 h2
    linarith [meridianCut_pos]

theorem norm_eq_one_of_frontMap {p : ClosedBall 3}
    (h : ‖(frontMap p).val‖ = 1 ∨ (frontMap p).val 0 = meridianCut) : ‖p.val‖ = 1 :=
  (norm_frontSource_eq_one_iff p).1 (norm_eq_one_of_capMap h)

theorem norm_eq_one_of_backMap {p : ClosedBall 3}
    (h : ‖(backMap p).val‖ = 1 ∨ (backMap p).val 0 = -meridianCut) : ‖p.val‖ = 1 := by
  rw [← norm_val_turnBall]
  exact norm_eq_one_of_frontMap (h.imp (fun h => by simpa [backMap] using h)
    fun h => by simpa [backMap] using h)

/-- The map is smooth inside and keeps positive frames there. -/
theorem frontMap_interior {p : ClosedBall 3} (hp : ‖p.val‖ < 1) :
    ContDiffAt ℝ ∞ (capPoint ∘ frontTilt ∘ shearPoint) p.val ∧
      KeepsPositive (fderiv ℝ (capPoint ∘ frontTilt ∘ shearPoint) p.val) := by
  have hn : ‖(frontSource p).val‖ < 1 := lt_of_le_of_ne (frontSource p).norm_val_le
    fun e => hp.ne ((norm_frontSource_eq_one_iff p).1 e)
  have hu : axisSq (frontTilt (shearPoint p.val)) < 1 := axisSq_lt_one hn
  have hcap := contDiffAt_capPoint hu
  have hsh := contDiffAt_shearPoint hp
  have hti : ContDiffAt ℝ ∞ (frontTilt ∘ shearPoint) p.val :=
    frontTilt.contDiff.contDiffAt.comp p.val hsh
  refine ⟨hcap.comp p.val hti, KeepsPositive.fderiv_comp (F := frontTilt ∘ shearPoint)
    (hti.differentiableAt (by simp)) (hcap.differentiableAt (by simp))
    (keepsPositive_fderiv_capPoint hu) (KeepsPositive.fderiv_comp
      (hsh.differentiableAt (by simp)) frontTilt.differentiableAt ?_
      (keepsPositive_fderiv_shearPoint hp))⟩
  rw [frontTilt.fderiv]
  exact keepsPositive_frontTilt

theorem norm_frontMap_lt {p : ClosedBall 3} (hp : ‖p.val‖ < 1) : ‖(frontMap p).val‖ < 1 :=
  lt_of_le_of_ne (frontMap p).norm_val_le fun e => hp.ne (norm_eq_one_of_frontMap (Or.inl e))

theorem frontMap_smooth {p : ClosedBall 3} (hp : ‖p.val‖ < 1) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ frontMap p ∧
      ∀ v, IsPositiveFrame (ClosedBall.orientation 3) p v →
        IsPositiveFrame (ClosedBall.orientation 3) (frontMap p)
          fun k => mfderiv (𝓡∂ 3) (𝓡∂ 3) frontMap p (v k) := by
  obtain ⟨hd, hk⟩ := frontMap_interior hp
  have hc := contMDiffAt_of_val continuous_frontMap (fun _ => rfl) hd (norm_frontMap_lt hp)
  exact ⟨hc, fun v => isPositiveFrame_of_val (fun _ => rfl) (hd.differentiableAt (by simp)) hc hk⟩

theorem backMap_smooth {p : ClosedBall 3} (hp : ‖p.val‖ < 1) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ backMap p ∧
      ∀ v, IsPositiveFrame (ClosedBall.orientation 3) p v →
        IsPositiveFrame (ClosedBall.orientation 3) (backMap p)
          fun k => mfderiv (𝓡∂ 3) (𝓡∂ 3) backMap p (v k) := by
  have hp' : ‖(turnBall p).val‖ < 1 := by rwa [norm_val_turnBall]
  obtain ⟨hd, hk⟩ := frontMap_interior hp'
  set F := capPoint ∘ frontTilt ∘ shearPoint
  have hd' : ContDiffAt ℝ ∞ (halfTurn ∘ F ∘ halfTurn) p.val :=
    halfTurn.contDiff.contDiffAt.comp p.val (hd.comp p.val halfTurn.contDiff.contDiffAt)
  have hn : ‖(backMap p).val‖ < 1 := by
    rw [backMap, norm_val_turnBall]; exact norm_frontMap_lt hp'
  have hc := contMDiffAt_of_val (F := halfTurn ∘ F ∘ halfTurn) continuous_backMap (fun _ => rfl)
    hd' hn
  refine ⟨hc, fun v => isPositiveFrame_of_val (F := halfTurn ∘ F ∘ halfTurn) (fun _ => rfl)
    (hd'.differentiableAt (by simp)) hc (KeepsPositive.fderiv_comp (F := F ∘ halfTurn)
      ((hd.comp p.val halfTurn.contDiff.contDiffAt).differentiableAt (by simp))
      halfTurn.differentiableAt ?_ (KeepsPositive.fderiv_comp halfTurn.differentiableAt
        (hd.differentiableAt (by simp)) hk ?_))⟩ <;>
  · rw [halfTurn.fderiv]
    exact keepsPositive_halfTurn

theorem contMDiffOn_productMap :
    ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ productMap
      ((𝓡∂ 3).interior (ClosedBall 3 ⊕ ClosedBall 3)) := by
  intro p hp
  rw [ModelWithCorners.interior_disjointUnion, ClosedBall.interior_eq] at hp
  refine ContMDiffAt.contMDiffWithinAt ?_
  rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · exact contMDiffAt_sumElim_inl (frontMap_smooth hx).1
  · exact contMDiffAt_sumElim_inr (backMap_smooth hx).1

theorem isPositiveFrame_productMap {p : ClosedBall 3 ⊕ ClosedBall 3}
    (hp : p ∈ (𝓡∂ 3).interior (ClosedBall 3 ⊕ ClosedBall 3))
    {v : Fin 3 → TangentSpace (𝓡∂ 3) p}
    (hv : IsPositiveFrame ((ClosedBall.orientation 3).sum (ClosedBall.orientation 3)) p v) :
    IsPositiveFrame (ClosedBall.orientation 3) (productMap p)
      fun k => mfderiv (𝓡∂ 3) (𝓡∂ 3) productMap p (v k) := by
  rw [ModelWithCorners.interior_disjointUnion, ClosedBall.interior_eq] at hp
  rcases hp with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · rw [show mfderiv (𝓡∂ 3) (𝓡∂ 3) productMap (Sum.inl x : ClosedBall 3 ⊕ ClosedBall 3) =
        mfderiv (𝓡∂ 3) (𝓡∂ 3) frontMap x by
      rw [← Manifold.mfderiv_comp_inl, productMap, Sum.elim_comp_inl]]
    exact (frontMap_smooth hx).2 v hv
  · rw [show mfderiv (𝓡∂ 3) (𝓡∂ 3) productMap (Sum.inr x : ClosedBall 3 ⊕ ClosedBall 3) =
        mfderiv (𝓡∂ 3) (𝓡∂ 3) backMap x by
      rw [← Manifold.mfderiv_comp_inr, productMap, Sum.elim_comp_inr]]
    exact (backMap_smooth hx).2 v hv

/-! ### The band -/

/-- The band's extent into the strip of the sphere at the time `s`. -/
def bandDepth (s : ℝ) : ℝ := max s 0 / 2

/-- The band's progress across the disc at the time `s`. -/
def bandDrop (s : ℝ) : ℝ := max (-s) 0

/-- The top of the fibre at the parameter `τ`. -/
def bandTop (τ e : ℝ) : ℝ := Real.sqrt (1 - e ^ 2 - τ ^ 2 * (1 - edgeHeight ^ 2 - e ^ 2))

/-- The height of the band. -/
def bandRise (τ s : ℝ) : ℝ :=
  (1 - bandDrop s) * bandTop τ (bandDepth s) - bandDrop s * edgeHeight

/-- The first coordinate of the band. -/
def bandAcross (τ s : ℝ) : ℝ :=
  τ * Real.sqrt (1 - bandDepth s ^ 2 - min (bandRise τ s) edgeHeight ^ 2)

/-- The band in the coordinates of the source of `capMap`. -/
def bandSource (τ s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[bandAcross τ s, bandRise τ s, bandDepth s -
    Real.sqrt (1 - bandAcross τ s ^ 2 - bandRise τ s ^ 2 - bandDepth s ^ 2)]

theorem bandSource_apply (τ s : ℝ) : bandSource τ s 0 = bandAcross τ s ∧
    bandSource τ s 1 = bandRise τ s ∧ bandSource τ s 2 = bandDepth s -
      Real.sqrt (1 - bandAcross τ s ^ 2 - bandRise τ s ^ 2 - bandDepth s ^ 2) := by
  simp [bandSource]

section Band

variable {τ s : ℝ} (hτ : τ ^ 2 ≤ 1) (hs : s ∈ Icc (-1 : ℝ) 1)

include hs in
theorem bandDepth_bounds :
    0 ≤ bandDepth s ∧ bandDepth s ≤ 2⁻¹ ∧ 0 ≤ bandDrop s ∧ bandDrop s ≤ 1 ∧
      (bandDepth s = 0 ∨ bandDrop s = 0) := by
  obtain ⟨h1, h2⟩ := hs
  rcases le_total s 0 with h | h
  · simp only [bandDepth, bandDrop, max_eq_right h, max_eq_left (neg_nonneg.2 h)]
    exact ⟨by norm_num, by norm_num, by linarith, by linarith, Or.inl (by norm_num)⟩
  · simp only [bandDepth, bandDrop, max_eq_left h, max_eq_right (neg_nonpos.2 h)]
    exact ⟨by linarith, by linarith, le_rfl, by norm_num, Or.inr trivial⟩

include hs in
theorem edge_room : 0 < 1 - edgeHeight ^ 2 - bandDepth s ^ 2 := by
  obtain ⟨h1, h2, -⟩ := bandDepth_bounds hs
  nlinarith [sq_edgeHeight]

include hτ hs in
theorem bandTop_spec :
    bandTop τ (bandDepth s) ^ 2 =
        1 - bandDepth s ^ 2 - τ ^ 2 * (1 - edgeHeight ^ 2 - bandDepth s ^ 2) ∧
      edgeHeight ≤ bandTop τ (bandDepth s) := by
  have h := edge_room hs
  have h' : edgeHeight ^ 2 ≤
      1 - bandDepth s ^ 2 - τ ^ 2 * (1 - edgeHeight ^ 2 - bandDepth s ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hτ h.le]
  exact ⟨Real.sq_sqrt ((sq_nonneg _).trans h'), Real.le_sqrt_of_sq_le h'⟩

include hτ hs in
theorem bandRise_bounds :
    -edgeHeight ≤ bandRise τ s ∧ bandRise τ s ≤ bandTop τ (bandDepth s) ∧
      0 < 1 - bandDepth s ^ 2 - min (bandRise τ s) edgeHeight ^ 2 := by
  obtain ⟨-, -, h1, h2, -⟩ := bandDepth_bounds hs
  obtain ⟨-, hg⟩ := bandTop_spec hτ hs
  have hd := edgeHeight_pos
  have hlo : -edgeHeight ≤ bandRise τ s := by
    unfold bandRise
    nlinarith [mul_nonneg (sub_nonneg.2 h2)
      (show 0 ≤ bandTop τ (bandDepth s) + edgeHeight by linarith)]
  refine ⟨hlo, ?_, ?_⟩
  · unfold bandRise; nlinarith [mul_nonneg h1 hd.le]
  · have : min (bandRise τ s) edgeHeight ^ 2 ≤ edgeHeight ^ 2 :=
      sq_le_sq.2 ((abs_le.2 ⟨le_min hlo (by linarith), min_le_right _ _⟩).trans_eq
        (abs_of_pos hd).symm)
    linarith [edge_room hs]

include hτ hs in
theorem bandResidual :
    0 ≤ 1 - bandAcross τ s ^ 2 - bandRise τ s ^ 2 - bandDepth s ^ 2 ∧
      (0 < bandDepth s →
        1 - bandAcross τ s ^ 2 - bandRise τ s ^ 2 - bandDepth s ^ 2 = 0) := by
  obtain ⟨h1, hg⟩ := bandTop_spec hτ hs
  obtain ⟨hlo, hhi, hpos⟩ := bandRise_bounds hτ hs
  obtain ⟨-, -, -, -, hor⟩ := bandDepth_bounds hs
  have hd := edgeHeight_pos
  have hu : bandAcross τ s ^ 2 =
      τ ^ 2 * (1 - bandDepth s ^ 2 - min (bandRise τ s) edgeHeight ^ 2) := by
    rw [bandAcross, mul_pow, Real.sq_sqrt hpos.le]
  refine ⟨?_, fun he => ?_⟩
  · rcases le_total (bandRise τ s) edgeHeight with h | h
    · rw [min_eq_left h] at hu hpos
      nlinarith [mul_le_mul_of_nonneg_right hτ hpos.le]
    · rw [min_eq_right h] at hu
      nlinarith [pow_le_pow_left₀ (hd.le.trans h) hhi 2]
  · have hr : bandDrop s = 0 := hor.resolve_left he.ne'
    have hf : bandRise τ s = bandTop τ (bandDepth s) := by simp [bandRise, hr]
    rw [hf, min_eq_right hg] at hu
    rw [hf]
    nlinarith

include hτ hs in
theorem norm_bandSource : ‖bandSource τ s‖ = 1 := by
  obtain ⟨e0, e1, e2⟩ := bandSource_apply τ s
  obtain ⟨hR, hR0⟩ := bandResidual hτ hs
  refine norm_eq_one_of_sum_sq ?_
  rw [e0, e1, e2, sub_sq, Real.sq_sqrt hR]
  rcases (bandDepth_bounds hs).1.lt_or_eq with h | h
  · rw [hR0 h, Real.sqrt_zero]; linarith [hR0 h]
  · rw [← h]; ring

include hτ hs in
/-- The band lies in its region. -/
theorem bandSource_mem : -edgeHeight ≤ bandSource τ s 1 ∧
    (bandSource τ s 2 ≤ 0 ∨ (edgeHeight ≤ bandSource τ s 1 ∧ bandSource τ s 2 ≤ 2⁻¹)) := by
  obtain ⟨-, e1, e2⟩ := bandSource_apply τ s
  obtain ⟨h0, hhalf, -, -, hor⟩ := bandDepth_bounds hs
  obtain ⟨hR, hR0⟩ := bandResidual hτ hs
  refine ⟨e1 ▸ (bandRise_bounds hτ hs).1, ?_⟩
  rw [e1, e2]
  rcases h0.lt_or_eq with h | h
  · refine Or.inr ⟨?_, by rw [hR0 h]; simp [hhalf]⟩
    simpa [bandRise, hor.resolve_left h.ne'] using (bandTop_spec hτ hs).2
  · exact Or.inl (by rw [← h]; simp)

include hτ hs in
/-- The band meets the old annulus only over the ends of the arc. -/
theorem sq_eq_one_of_bandSource_annulus (h2 : 0 ≤ bandSource τ s 2)
    (h1 : bandSource τ s 1 ≤ edgeHeight) : τ ^ 2 = 1 := by
  obtain ⟨-, e1, e2⟩ := bandSource_apply τ s
  rw [e1] at h1
  rw [e2] at h2
  obtain ⟨hR, hR0⟩ := bandResidual hτ hs
  obtain ⟨-, -, hpos⟩ := bandRise_bounds hτ hs
  rw [min_eq_left h1] at hpos
  have hzero : 1 - bandAcross τ s ^ 2 - bandRise τ s ^ 2 - bandDepth s ^ 2 = 0 := by
    rcases (bandDepth_bounds hs).1.lt_or_eq with h | h
    · exact hR0 h
    · refine le_antisymm (Real.sqrt_eq_zero'.1 (le_antisymm ?_ (Real.sqrt_nonneg _))) hR
      rw [← h] at h2 ⊢
      linarith
  rw [bandAcross, min_eq_left h1, mul_pow, Real.sq_sqrt hpos.le] at hzero
  by_contra hne
  have := mul_pos (sub_pos.2 (lt_of_le_of_ne hτ hne)) hpos
  nlinarith

include hτ in
theorem bandSource_zero :
    bandSource τ 0 = !₂[τ * Real.sqrt (1 - edgeHeight ^ 2), bandTop τ 0, 0] := by
  have hs : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨h1, hg⟩ := bandTop_spec hτ hs
  have he : bandDepth 0 = 0 := by simp [bandDepth]
  rw [he] at h1 hg
  have hf : bandRise τ 0 = bandTop τ 0 := by simp [bandRise, bandDrop, he]
  have hu : bandAcross τ 0 = τ * Real.sqrt (1 - edgeHeight ^ 2) := by
    simp [bandAcross, hf, min_eq_right hg, he]
  have hR : 1 - bandAcross τ 0 ^ 2 - bandTop τ 0 ^ 2 = 0 := by
    rw [hu, mul_pow, Real.sq_sqrt (by nlinarith [sq_edgeHeight]), h1]; ring
  rw [bandSource, hf, he, zero_pow two_ne_zero, sub_zero, hR, Real.sqrt_zero, sub_zero, hu]

include hτ hs in
theorem injective_bandSource {τ' s' : ℝ} (hτ' : τ' ^ 2 ≤ 1) (hs' : s' ∈ Icc (-1 : ℝ) 1)
    (h : bandSource τ s = bandSource τ' s') : τ = τ' ∧ s = s' := by
  have hm : ∀ {τ s : ℝ}, τ ^ 2 ≤ 1 → s ∈ Icc (-1 : ℝ) 1 →
      max (bandSource τ s 2) 0 = bandDepth s := fun {τ s} hτ hs => by
    obtain ⟨-, -, e2⟩ := bandSource_apply τ s
    obtain ⟨hR, hR0⟩ := bandResidual hτ hs
    rw [e2]
    rcases (bandDepth_bounds hs).1.lt_or_eq with he | he
    · rw [hR0 he, Real.sqrt_zero, sub_zero, max_eq_left he.le]
    · rw [← he]; exact max_eq_right (by simp)
  have he : bandDepth s = bandDepth s' := by rw [← hm hτ hs, ← hm hτ' hs', h]
  obtain ⟨a0, a1, -⟩ := bandSource_apply τ s
  obtain ⟨b0, b1, -⟩ := bandSource_apply τ' s'
  have hf : bandRise τ s = bandRise τ' s' := by rw [← a1, ← b1, h]
  have hu : bandAcross τ s = bandAcross τ' s' := by rw [← a0, ← b0, h]
  rw [bandAcross, bandAcross, ← he, ← hf] at hu
  have hτe : τ = τ' :=
    mul_right_cancel₀ (Real.sqrt_pos.2 (bandRise_bounds hτ hs).2.2).ne' hu
  subst hτe
  have hg := (bandTop_spec hτ hs).2
  have hd := edgeHeight_pos
  rw [bandRise, bandRise, ← he] at hf
  have hr : bandDrop s = bandDrop s' := by
    refine mul_right_cancel₀
      (show bandTop τ (bandDepth s) + edgeHeight ≠ 0 by linarith) ?_
    linarith
  have e : ∀ t : ℝ, t = 2 * bandDepth t - bandDrop t := fun t => by
    rw [bandDepth, bandDrop]
    rcases le_total t 0 with ht | ht
    · rw [max_eq_right ht, max_eq_left (neg_nonneg.2 ht)]; ring
    · rw [max_eq_left ht, max_eq_right (neg_nonpos.2 ht)]; ring
  exact ⟨rfl, by rw [e s, e s', he, hr]⟩

end Band

/-- The band fills its region. -/
theorem exists_bandSource_eq {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1)
    (h1 : -edgeHeight ≤ u 1) (h2 : u 2 ≤ 0 ∨ (edgeHeight ≤ u 1 ∧ u 2 ≤ 2⁻¹)) :
    ∃ τ ∈ Icc (-1 : ℝ) 1, ∃ s ∈ Icc (-1 : ℝ) 1, bandSource τ s = u := by
  have hn := sum_sq_of_norm_eq_one hu
  have hd := edgeHeight_pos
  set e := max (u 2) 0 with he
  have he0 : 0 ≤ e := le_max_right _ _
  have he' : e ≤ 2⁻¹ := max_le (by rcases h2 with h | ⟨-, h⟩ <;> linarith) (by norm_num)
  have hee : e ^ 2 ≤ u 2 ^ 2 := by
    rcases le_total (u 2) 0 with h | h
    · rw [he, max_eq_right h, zero_pow two_ne_zero]; positivity
    · rw [he, max_eq_left h]
  have hlow : min (u 1) edgeHeight ^ 2 ≤ edgeHeight ^ 2 :=
    sq_le_sq.2 ((abs_le.2 ⟨le_min h1 (by linarith), min_le_right _ _⟩).trans_eq
      (abs_of_pos hd).symm)
  have hmin : min (u 1) edgeHeight ^ 2 ≤ u 1 ^ 2 := by
    rcases le_total (u 1) edgeHeight with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]; exact pow_le_pow_left₀ hd.le h 2
  have he2 : e ^ 2 ≤ 1 / 4 := by nlinarith
  have hM : 0 < 1 - e ^ 2 - min (u 1) edgeHeight ^ 2 := by linarith [sq_edgeHeight]
  set M := Real.sqrt (1 - e ^ 2 - min (u 1) edgeHeight ^ 2)
  have hM0 : 0 < M := Real.sqrt_pos.2 hM
  have hM2 : M ^ 2 = 1 - e ^ 2 - min (u 1) edgeHeight ^ 2 := Real.sq_sqrt hM.le
  set τ := u 0 / M with hτd
  have hτM : τ * M = u 0 := div_mul_cancel₀ _ hM0.ne'
  have hτ2 : τ ^ 2 ≤ 1 := by
    rw [hτd, div_pow, div_le_one (by positivity), hM2]; linarith
  set g := bandTop τ e with hg
  have hg2' : edgeHeight ^ 2 ≤ 1 - e ^ 2 - τ ^ 2 * (1 - edgeHeight ^ 2 - e ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hτ2
      (show 0 ≤ 1 - edgeHeight ^ 2 - e ^ 2 by linarith [sq_edgeHeight])]
  have hg2 : g ^ 2 = 1 - e ^ 2 - τ ^ 2 * (1 - edgeHeight ^ 2 - e ^ 2) :=
    Real.sq_sqrt ((sq_nonneg _).trans hg2')
  have hgd : edgeHeight ≤ g := Real.le_sqrt_of_sq_le hg2'
  -- in the strip the point is at the top of its fibre
  have htop : edgeHeight ≤ u 1 → g ^ 2 = 1 - e ^ 2 - u 0 ^ 2 := fun h => by
    rw [hg2, ← hτM, mul_pow, hM2, min_eq_right h]; ring
  have hfg : u 1 ≤ g := by
    rcases le_total (u 1) edgeHeight with h | h
    · linarith
    · exact le_of_pow_le_pow_left₀ two_ne_zero (by linarith) (by rw [htop h]; linarith)
  set r := (g - u 1) / (g + edgeHeight) with hrd
  have hr0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have hr1 : r ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hor : e = 0 ∨ r = 0 := by
    rcases h2 with h | ⟨h, -⟩
    · exact Or.inl (max_eq_right h)
    rcases he0.lt_or_eq with hpos | hz
    · refine Or.inr ?_
      have heq : e = u 2 := max_eq_left (by
        by_contra hc; rw [he, max_eq_right (le_of_not_ge hc)] at hpos; exact lt_irrefl _ hpos)
      have hge : g = u 1 := (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1
        (by rw [htop h, heq]; linarith)
      rw [hrd, hge, sub_self, zero_div]
    · exact Or.inl hz.symm
  refine ⟨τ, abs_le.1 ((sq_le_one_iff_abs_le_one τ).1 hτ2), 2 * e - r,
    ⟨by linarith, by linarith⟩, ?_⟩
  have hde : bandDepth (2 * e - r) = e := by
    rcases hor with h | h
    · rw [bandDepth, h, max_eq_right (by linarith), zero_div]
    · rw [bandDepth, h, max_eq_left (by linarith)]; ring
  have hdr : bandDrop (2 * e - r) = r := by
    rcases hor with h | h
    · rw [bandDrop, h, max_eq_left (by linarith)]; ring
    · rw [bandDrop, h, max_eq_right (by linarith)]
  have hne : g + edgeHeight ≠ 0 := by linarith
  have hf : bandRise τ (2 * e - r) = u 1 := by
    rw [bandRise, hde, hdr, ← hg, hrd]
    field_simp
    ring
  have ha : bandAcross τ (2 * e - r) = u 0 := by rw [bandAcross, hf, hde]; exact hτM
  have hz : e - Real.sqrt (1 - u 0 ^ 2 - u 1 ^ 2 - e ^ 2) = u 2 := by
    rcases le_total (u 2) 0 with h | h
    · rw [he, max_eq_right h, zero_pow two_ne_zero, sub_zero,
        show 1 - u 0 ^ 2 - u 1 ^ 2 = (-u 2) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
      ring
    · rw [he, max_eq_left h, show 1 - u 0 ^ 2 - u 1 ^ 2 - u 2 ^ 2 = 0 by linarith,
        Real.sqrt_zero, sub_zero]
  rw [bandSource, ha, hf, hde, hz]
  ext i; fin_cases i <;> simp

/-- The region of the band in the coordinates of the source of `capMap`. -/
def bandRegion : Set (ClosedBall 3) :=
  {u | ‖u.val‖ = 1 ∧ -edgeHeight ≤ u.val 1 ∧
    (u.val 2 ≤ 0 ∨ (edgeHeight ≤ u.val 1 ∧ u.val 2 ≤ 2⁻¹))}

/-- The two arcs in which the sides of the neighbourhood meet `R₋` and `R₊`. -/
def rimArcs : Set (ClosedBall 3) :=
  {q | ‖q.val‖ = 1 ∧ ((q.val 0 = -meridianCut ∧ q.val 2 ≤ -(Real.sqrt 2)⁻¹) ∨
    (q.val 0 = meridianCut ∧ (Real.sqrt 2)⁻¹ ≤ q.val 2))}

/-- The parameter along the arcs. -/
def arcParam (q : ClosedBall 3) : ℝ := q.val 1 / (capScale * Real.sqrt (1 - edgeHeight ^ 2))

theorem capScale_mul_edgeHeight : capScale * edgeHeight = (Real.sqrt 2)⁻¹ :=
  (pow_left_inj₀ (mul_nonneg capScale_pos.le edgeHeight_pos.le) (by positivity) two_ne_zero).1
    (by rw [mul_pow, sq_capScale, sq_edgeHeight, sq_inv_sqrt_two]; norm_num)

theorem sqrt_one_sub_edgeHeight_pos : 0 < Real.sqrt (1 - edgeHeight ^ 2) :=
  Real.sqrt_pos.2 (by rw [sq_edgeHeight]; norm_num)

theorem sq_arcParam_le {q : ClosedBall 3} (hq : q ∈ rimArcs) : arcParam q ^ 2 ≤ 1 := by
  obtain ⟨hn, hor⟩ := hq
  have h := sum_sq_of_norm_eq_one hn
  have h0 : q.val 0 ^ 2 = 1 / 33 ∧ 1 / 2 ≤ q.val 2 ^ 2 := by
    rcases hor with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a]
    · rw [neg_sq, sq_meridianCut, ← sq_inv_sqrt_two, ← neg_sq (q.val 2)]
      exact ⟨rfl, pow_le_pow_left₀ (by positivity) (by linarith) 2⟩
    · rw [sq_meridianCut, ← sq_inv_sqrt_two]
      exact ⟨rfl, pow_le_pow_left₀ (by positivity) b 2⟩
  rw [arcParam, div_pow, mul_pow, sq_capScale, Real.sq_sqrt (by rw [sq_edgeHeight]; norm_num),
    sq_edgeHeight, div_le_one (by norm_num)]
  linarith [h0.1, h0.2]

/-- The band in the cap `m ≤ q₀`, by the parameter along the arc. -/
def capBand (a : ↥rimArcs × Icc (-1 : ℝ) 1) : ClosedBall 3 :=
  capMap (ClosedBall.mk (bandSource (arcParam a.1) a.2)
    (norm_bandSource (sq_arcParam_le a.1.2) a.2.2).le)

/-- The band about the two arcs. -/
def discBand (a : ↥rimArcs × Icc (-1 : ℝ) 1) : ClosedBall 3 :=
  if 0 ≤ (a.1 : ClosedBall 3).val 0 then capBand a else turnBall (capBand a)

theorem turnBall_mem_rimArcs {q : ClosedBall 3} (hq : q ∈ rimArcs) : turnBall q ∈ rimArcs := by
  refine ⟨by simpa using hq.1, ?_⟩
  rcases hq.2 with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inr ⟨by simp [a], by simp; linarith⟩
  · exact Or.inl ⟨by simp [a], by simp; linarith⟩

theorem arcParam_turnBall (q : ClosedBall 3) : arcParam (turnBall q) = arcParam q := by
  simp [arcParam]

/-- An arc in the cap `m ≤ q₀` is recovered from its parameter. -/
theorem capMap_bandSource_zero {q : ClosedBall 3} (hq : q ∈ rimArcs) (h0 : 0 ≤ q.val 0) :
    capMap (ClosedBall.mk (bandSource (arcParam q) 0)
      (norm_bandSource (sq_arcParam_le hq) (by norm_num)).le) = q := by
  have hn : ‖bandSource (arcParam q) 0‖ = 1 :=
    norm_bandSource (sq_arcParam_le hq) (by norm_num)
  obtain ⟨hq0, hq2⟩ : q.val 0 = meridianCut ∧ (Real.sqrt 2)⁻¹ ≤ q.val 2 :=
    hq.2.resolve_left fun h => by linarith [meridianCut_pos, h.1]
  set u : ClosedBall 3 := ClosedBall.mk (bandSource (arcParam q) 0) hn.le
  have hu : u.val = !₂[arcParam q * Real.sqrt (1 - edgeHeight ^ 2), bandTop (arcParam q) 0, 0] :=
    bandSource_zero (sq_arcParam_le hq)
  have h2 : u.val 2 = 0 := by simp [hu]
  have e0 := capMap_zero_of_nonpos (p := u) hn h2.le
  have e1 : (capMap u).val 1 = q.val 1 := by
    rw [val_capMap_one, hu]
    simp [arcParam]
    field_simp [capScale_pos.ne', sqrt_one_sub_edgeHeight_pos.ne']
  have e2 : (capMap u).val 2 = q.val 2 := by
    have hc := sum_sq_of_norm_eq_one ((norm_capMap_eq_one_iff (p := u) hn).2 h2.ge)
    have hs := sum_sq_of_norm_eq_one hq.1
    rw [e0, e1] at hc
    rw [hq0] at hs
    refine (pow_left_inj₀ ?_ (le_trans (by positivity) hq2) two_ne_zero).1 (by linarith)
    rw [val_capMap_two, hu]
    simpa [bandTop] using mul_nonneg capScale_pos.le (Real.sqrt_nonneg _)
  refine ClosedBall.ext ?_
  ext i
  fin_cases i
  exacts [e0.trans hq0.symm, e1, e2]

theorem discBand_zero (q : ↥rimArcs) : discBand (q, ⟨0, by norm_num⟩) = q := by
  by_cases h : 0 ≤ (q : ClosedBall 3).val 0
  · rw [discBand, if_pos h]
    exact capMap_bandSource_zero q.2 h
  · rw [discBand, if_neg h]
    have e := capMap_bandSource_zero (turnBall_mem_rimArcs q.2)
      (by simp; linarith [not_le.1 h])
    simp only [arcParam_turnBall] at e
    rw [show capBand (q, ⟨0, by norm_num⟩) = turnBall q from e, turnBall_turnBall]

theorem ne_zero_of_mem_rimArcs {q : ClosedBall 3} (hq : q ∈ rimArcs) : q.val 0 ≠ 0 := by
  rcases hq.2 with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a]
  exacts [(neg_lt_zero.2 meridianCut_pos).ne, meridianCut_pos.ne']

theorem continuous_capBand : Continuous capBand := by
  refine continuous_capMap.comp (Continuous.subtype_mk ?_ _)
  have ht : Continuous fun a : ↥rimArcs × Icc (-1 : ℝ) 1 => arcParam a.1 :=
    (((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      ClosedBall.continuous_val).comp (continuous_subtype_val.comp continuous_fst)).div_const _
  have hb : Continuous fun p : ℝ × ℝ => bandSource p.1 p.2 := by
    unfold bandSource bandAcross bandRise bandTop bandDepth bandDrop
    fun_prop
  exact hb.comp (ht.prodMk (continuous_subtype_val.comp continuous_snd))

theorem isEmbedding_discBand : Topology.IsEmbedding discBand := by
  have hco : Continuous fun a : ↥rimArcs × Icc (-1 : ℝ) 1 => (a.1 : ClosedBall 3).val 0 :=
    ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      ClosedBall.continuous_val).comp (continuous_subtype_val.comp continuous_fst)
  have hc : Continuous discBand := by
    refine continuous_if (fun a ha => absurd ?_ (ne_zero_of_mem_rimArcs a.1.2))
      continuous_capBand.continuousOn (continuous_turnBall.comp continuous_capBand).continuousOn
    exact (frontier_le_subset_eq continuous_const hco ha).symm
  have hclosed : IsClosed rimArcs := by
    have hi : ∀ i : Fin 3, Continuous fun q : ClosedBall 3 => q.val i := fun i =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
        ClosedBall.continuous_val
    exact (isClosed_eq ClosedBall.continuous_val.norm continuous_const).inter
      (((isClosed_eq (hi 0) continuous_const).inter (isClosed_le (hi 2) continuous_const)).union
        ((isClosed_eq (hi 0) continuous_const).inter (isClosed_le continuous_const (hi 2))))
  have := isCompact_iff_compactSpace.1 hclosed.isCompact
  refine (hc.isClosedEmbedding ?_).isEmbedding
  intro a b hab
  have hpos : ∀ a : ↥rimArcs × Icc (-1 : ℝ) 1, 0 < (capBand a).val 0 := fun a =>
    meridianCut_pos.trans_le (meridianCut_le_capMap_zero _)
  have key : capBand a = capBand b ∧
      (0 ≤ (a.1 : ClosedBall 3).val 0 ↔ 0 ≤ (b.1 : ClosedBall 3).val 0) := by
    have h1 := congrArg (fun q : ClosedBall 3 => q.val 0) hab
    unfold discBand at hab h1
    have := hpos a
    have := hpos b
    split_ifs at hab h1 with ha hb hb
    · exact ⟨hab, iff_of_true ha hb⟩
    · simp at h1; linarith
    · simp at h1; linarith
    · exact ⟨by simpa [turnBall_turnBall] using congrArg turnBall hab, iff_of_false ha hb⟩
  obtain ⟨hτ, hs⟩ := injective_bandSource (sq_arcParam_le a.1.2) a.2.2 (sq_arcParam_le b.1.2)
    b.2.2 (congrArg ClosedBall.val (injective_capMap key.1))
  refine Prod.ext ?_ (Subtype.ext hs)
  have h1 : (a.1 : ClosedBall 3).val 1 = (b.1 : ClosedBall 3).val 1 := by
    have hd := (mul_pos capScale_pos sqrt_one_sub_edgeHeight_pos).ne'
    exact (div_left_inj' hd).1 hτ
  have hn1 := sum_sq_of_norm_eq_one a.1.2.1
  have hn2 := sum_sq_of_norm_eq_one b.1.2.1
  rw [h1] at hn1
  have hm := meridianCut_pos
  have hh : 0 < (Real.sqrt 2)⁻¹ := by positivity
  refine Subtype.ext (ClosedBall.ext ?_)
  ext i
  rcases a.1.2.2 with ⟨p0, p2⟩ | ⟨p0, p2⟩ <;> rcases b.1.2.2 with ⟨q0, q2⟩ | ⟨q0, q2⟩
  · fin_cases i
    exacts [p0.trans q0.symm, h1, by
      change (a.1 : ClosedBall 3).val 2 = (b.1 : ClosedBall 3).val 2
      rw [p0] at hn1; rw [q0] at hn2
      exact neg_inj.1 ((pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1
        (by rw [neg_sq, neg_sq]; linarith))]
  · have := key.2.2 (by linarith); linarith
  · have := key.2.1 (by linarith); linarith
  · fin_cases i
    exacts [p0.trans q0.symm, h1, by
      change (a.1 : ClosedBall 3).val 2 = (b.1 : ClosedBall 3).val 2
      rw [p0] at hn1; rw [q0] at hn2
      exact (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1 (by linarith)]

/-- The band fills the images of its region in the two caps. -/
theorem range_discBand :
    range discBand = capMap '' bandRegion ∪ turnBall '' (capMap '' bandRegion) := by
  have hin : ∀ a, capBand a ∈ capMap '' bandRegion := fun a => by
    refine mem_image_of_mem capMap ?_
    simp only [bandRegion, mem_ofPred_eq, ClosedBall.val_mk]
    exact ⟨norm_bandSource (sq_arcParam_le a.1.2) a.2.2,
      bandSource_mem (sq_arcParam_le a.1.2) a.2.2⟩
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨a, rfl⟩
    rw [discBand]
    split_ifs
    exacts [Or.inl (hin a), Or.inr (mem_image_of_mem _ (hin a))]
  have hout : ∀ u ∈ bandRegion, ∃ a : ↥rimArcs × Icc (-1 : ℝ) 1,
      0 ≤ (a.1 : ClosedBall 3).val 0 ∧ capBand a = capMap u := by
    rintro u ⟨hu, h1, h2⟩
    obtain ⟨τ, hτ, s, hs, he⟩ := exists_bandSource_eq hu h1 h2
    have hτ2 : τ ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one τ).2 (abs_le.2 hτ)
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    set w : ClosedBall 3 := ClosedBall.mk (bandSource τ 0) (norm_bandSource hτ2 h0).le
    have hw : w.val = !₂[τ * Real.sqrt (1 - edgeHeight ^ 2), bandTop τ 0, 0] :=
      bandSource_zero hτ2
    have hwn : ‖w.val‖ = 1 := norm_bandSource hτ2 h0
    have hw2 : w.val 2 = 0 := by simp [hw]
    have hmem : capMap w ∈ rimArcs := by
      refine ⟨(norm_capMap_eq_one_iff hwn).2 hw2.ge,
        Or.inr ⟨capMap_zero_of_nonpos hwn hw2.le, ?_⟩⟩
      rw [val_capMap_two, hw, ← capScale_mul_edgeHeight]
      have hg := (bandTop_spec hτ2 h0).2
      simp only [bandDepth, max_self, zero_div] at hg
      simpa using mul_le_mul_of_nonneg_left hg capScale_pos.le
    have hp : arcParam (capMap w) = τ := by
      rw [arcParam, val_capMap_one, hw]
      simp
      field_simp [capScale_pos.ne', sqrt_one_sub_edgeHeight_pos.ne']
    refine ⟨(⟨capMap w, hmem⟩, ⟨s, hs⟩),
      meridianCut_pos.le.trans (meridianCut_le_capMap_zero w), ?_⟩
    exact congrArg capMap (ClosedBall.ext (by simp [hp, he]))
  rintro q (⟨u, hu, rfl⟩ | ⟨-, ⟨u, hu, rfl⟩, rfl⟩)
  · obtain ⟨a, h0, e⟩ := hout u hu
    exact ⟨a, by rw [discBand, if_pos h0, e]⟩
  · obtain ⟨a, h0, e⟩ := hout u hu
    refine ⟨(⟨turnBall a.1, turnBall_mem_rimArcs a.1.2⟩, a.2), ?_⟩
    have hne := ne_zero_of_mem_rimArcs a.1.2
    rw [discBand, if_neg (by simp; exact lt_of_le_of_ne h0 hne.symm), ← e]
    congr 1

theorem annuli_ballSutured_eq : ballSutured.annuli =
    {q | ‖q.val‖ = 1 ∧ -(Real.sqrt 2)⁻¹ ≤ q.val 2 ∧ q.val 2 ≤ (Real.sqrt 2)⁻¹} := by
  rw [annuli_ballSutured]
  ext q
  simp [abs_le]

/-- The band meets the annulus only over the ends of the arcs. -/
theorem mem_annuli_of_discBand (a : ↥rimArcs × Icc (-1 : ℝ) 1)
    (h : discBand a ∈ ballSutured.annuli) : (a.1 : ClosedBall 3) ∈ ballSutured.annuli := by
  rw [annuli_ballSutured_eq] at h ⊢
  obtain ⟨hn, h1, h2⟩ := h
  have hcb : ‖(capBand a).val‖ = 1 ∧ |(capBand a).val 2| ≤ (Real.sqrt 2)⁻¹ := by
    unfold discBand at hn h1 h2
    split_ifs at hn h1 h2
    · exact ⟨hn, abs_le.2 ⟨h1, h2⟩⟩
    · simp at hn h1 h2
      exact ⟨hn, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hu := norm_bandSource (sq_arcParam_le a.1.2) a.2.2
  have h3 := (norm_capMap_eq_one_iff (p := ClosedBall.mk _ hu.le) hu).1 hcb.1
  have h4 : bandSource (arcParam a.1) a.2 1 ≤ edgeHeight := by
    have h5 := (abs_le.1 hcb.2).2
    rw [capBand, val_capMap_two, ← capScale_mul_edgeHeight] at h5
    exact le_of_mul_le_mul_left h5 capScale_pos
  have hτ := sq_eq_one_of_bandSource_annulus (sq_arcParam_le a.1.2) a.2.2 h3 h4
  obtain ⟨hq, hor⟩ := a.1.2
  have hs := sum_sq_of_norm_eq_one hq
  rw [arcParam, div_pow, div_eq_one_iff_eq (pow_pos (mul_pos capScale_pos
    sqrt_one_sub_edgeHeight_pos) 2).ne', mul_pow, sq_capScale,
    Real.sq_sqrt (by rw [sq_edgeHeight]; norm_num), sq_edgeHeight] at hτ
  have h20 : (a.1 : ClosedBall 3).val 0 ^ 2 = 1 / 33 := by
    rcases hor with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · rw [neg_sq, sq_meridianCut]
    · rw [sq_meridianCut]
  have h22 : |(a.1 : ClosedBall 3).val 2| ≤ (Real.sqrt 2)⁻¹ :=
    abs_le_of_sq_le_sq (by rw [sq_inv_sqrt_two]; linarith) (by positivity)
  exact ⟨hq, abs_le.1 h22⟩

/-! ### The sides of the new sutured manifold -/

/-- What becomes the annuli: the old annulus off the slab and the band. -/
def newBands : Set (ClosedBall 3) :=
  (ballSutured.annuli ∩ {q | meridianCut ≤ |q.val 0|}) ∪ range discBand

theorem newBands_eq : newBands = {q | (q ∈ ballSutured.annuli ∧ meridianCut ≤ |q.val 0|) ∨
    q ∈ capMap '' bandRegion ∨ turnBall q ∈ capMap '' bandRegion} := by
  rw [newBands, range_discBand]
  ext q
  refine or_congr Iff.rfl (or_congr Iff.rfl ⟨?_, fun h => ⟨_, h, turnBall_turnBall q⟩⟩)
  rintro ⟨r, hr, rfl⟩
  rwa [turnBall_turnBall]

theorem turnBall_mem_annuli_iff (q : ClosedBall 3) :
    turnBall q ∈ ballSutured.annuli ↔ q ∈ ballSutured.annuli := by
  simp only [annuli_ballSutured_eq, mem_ofPred_eq, norm_val_turnBall, val_turnBall_two, neg_le_neg_iff]
  constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, by linarith, by linarith⟩

theorem turnBall_mem_newBands_iff (q : ClosedBall 3) : turnBall q ∈ newBands ↔ q ∈ newBands := by
  simp only [newBands_eq, mem_ofPred_eq, turnBall_turnBall, turnBall_mem_annuli_iff,
    val_turnBall_zero, abs_neg]
  tauto

theorem turnBall_mem_cap_iff (q : ClosedBall 3) (σ : ℝ) :
    turnBall q ∈ cap σ ↔ q ∈ cap (-σ) := by
  simp [cap]

/-- On the cap `m ≤ q₀`: the annuli and the two sides off them, in the source. -/
theorem frontMap_sets {p : ClosedBall 3} (hp : ‖p.val‖ = 1) :
    (frontMap p ∈ newBands ↔ p ∈ (bandBall (show (-1 : ℝ) < 1 by norm_num)).annuli) ∧
      ((frontMap p ∈ cap 1 ∨ (frontMap p).val 0 = -meridianCut) ∧ frontMap p ∉ newBands ↔
        p ∈ (bandBall (show (-1 : ℝ) < 1 by norm_num)).rPlus \
          (bandBall (show (-1 : ℝ) < 1 by norm_num)).annuli) ∧
      ((frontMap p ∈ cap (-1) ∨ (frontMap p).val 0 = meridianCut) ∧ frontMap p ∉ newBands ↔
        p ∈ (bandBall (show (-1 : ℝ) < 1 by norm_num)).rMinus \
          (bandBall (show (-1 : ℝ) < 1 by norm_num)).annuli) := by
  obtain ⟨l1, l2, l3, l4⟩ := frontSource_levels hp
  set u := frontSource p
  have hu : ‖u.val‖ = 1 := (norm_frontSource_eq_one_iff p).2 hp
  have hq2 : (frontMap p).val 2 = capScale * u.val 1 := val_capMap_two u
  have hq0 : meridianCut ≤ (frontMap p).val 0 := meridianCut_le_capMap_zero u
  have hm := meridianCut_pos
  have hd := edgeHeight_pos
  have hS := capScale_pos
  have habs : meridianCut ≤ |(frontMap p).val 0| := hq0.trans (le_abs_self _)
  have hne : (frontMap p).val 0 ≠ -meridianCut := fun h => by linarith
  have hann : frontMap p ∈ ballSutured.annuli ↔
      0 ≤ u.val 2 ∧ -edgeHeight ≤ u.val 1 ∧ u.val 1 ≤ edgeHeight := by
    rw [annuli_ballSutured_eq, mem_ofPred_eq, hq2, ← capScale_mul_edgeHeight, ← mul_neg,
      mul_le_mul_iff_of_pos_left hS, mul_le_mul_iff_of_pos_left hS, frontMap,
      norm_capMap_eq_one_iff hu]
  have hplus : frontMap p ∈ cap 1 ↔ 0 ≤ u.val 2 ∧ edgeHeight ≤ u.val 1 := by
    rw [cap, mem_ofPred_eq, one_mul, hq2, ← capScale_mul_edgeHeight,
      mul_le_mul_iff_of_pos_left hS, frontMap, norm_capMap_eq_one_iff hu]
  have hminus : frontMap p ∈ cap (-1) ↔ 0 ≤ u.val 2 ∧ u.val 1 ≤ -edgeHeight := by
    rw [cap, mem_ofPred_eq, neg_one_mul, hq2, ← capScale_mul_edgeHeight, le_neg, ← mul_neg,
      mul_le_mul_iff_of_pos_left hS, frontMap, norm_capMap_eq_one_iff hu]
  have hside : (frontMap p).val 0 = meridianCut ↔ u.val 2 ≤ 0 := capMap_zero_eq_iff hu
  have hband : frontMap p ∈ newBands ↔
      -edgeHeight ≤ u.val 1 ∧ (u.val 1 ≤ edgeHeight ∨ u.val 2 ≤ 2⁻¹) := by
    have h1 : frontMap p ∈ capMap '' bandRegion ↔ u ∈ bandRegion :=
      injective_capMap.mem_set_image
    have h2 : turnBall (frontMap p) ∉ capMap '' bandRegion := by
      rintro ⟨w, -, hw⟩
      have := meridianCut_le_capMap_zero w
      rw [hw, val_turnBall_zero] at this
      linarith
    rw [newBands_eq, mem_ofPred_eq, or_iff_left h2, and_iff_left habs, hann, h1]
    simp only [bandRegion, mem_ofPred_eq, hu, true_and]
    constructor
    · rintro (⟨-, a, b⟩ | ⟨a, b | ⟨-, b⟩⟩)
      exacts [⟨a, Or.inl b⟩, ⟨a, Or.inr (b.trans (by norm_num))⟩, ⟨a, Or.inr b⟩]
    · rintro ⟨a, b⟩
      rcases le_total (u.val 2) 0 with c | c
      · exact Or.inr ⟨a, Or.inl c⟩
      rcases le_total (u.val 1) edgeHeight with d | d
      · exact Or.inl ⟨c, a, d⟩
      · rcases b with b | b
        · exact Or.inl ⟨c, a, b⟩
        · exact Or.inr ⟨a, Or.inr ⟨d, b⟩⟩
  have hA : p ∈ (bandBall (show (-1 : ℝ) < 1 by norm_num)).annuli ↔
      -edgeHeight ≤ u.val 1 ∧ (u.val 1 ≤ edgeHeight ∨ u.val 2 ≤ 2⁻¹) := by
    rw [annuli_bandBall, mem_ofPred_eq, and_iff_right hp, l3, l2]
  refine ⟨hband.trans hA.symm, ?_, ?_⟩
  · show _ ↔ (‖p.val‖ = 1 ∧ bandHeight 1 ≤ p.val 2) ∧ _
    rw [or_iff_left hne, hplus, hband, hA, and_iff_right hp, l1]
    refine and_congr_left fun h => ?_
    constructor
    · rintro ⟨a, b⟩
      refine ⟨b, le_of_lt (not_le.1 fun c => h ⟨by linarith, Or.inr c⟩)⟩
    · rintro ⟨a, b⟩
      exact ⟨by linarith [show (0 : ℝ) < 2⁻¹ by norm_num], a⟩
  · show _ ↔ (‖p.val‖ = 1 ∧ p.val 2 ≤ bandHeight (-1)) ∧ _
    rw [hminus, hside, hband, hA, and_iff_right hp, l4]
    refine and_congr_left fun h => ⟨?_, fun a => ?_⟩
    · rintro (⟨-, a⟩ | a)
      · exact a
      · exact le_of_lt (not_le.1 fun c => h ⟨c, Or.inr (a.trans (by norm_num))⟩)
    · rcases le_total (u.val 2) 0 with c | c
      exacts [Or.inr c, Or.inl ⟨c, a⟩]

theorem turnBall_bandBall_sets (p : ClosedBall 3) :
    (turnBall p ∈ (bandBall (show (-1 : ℝ) < 1 by norm_num)).annuli ↔
        p ∈ (bandBall (show (-1 : ℝ) < 1 by norm_num)).annuli) ∧
      (turnBall p ∈ (bandBall (show (-1 : ℝ) < 1 by norm_num)).rPlus ↔
        p ∈ (bandBall (show (-1 : ℝ) < 1 by norm_num)).rMinus) ∧
      (turnBall p ∈ (bandBall (show (-1 : ℝ) < 1 by norm_num)).rMinus ↔
        p ∈ (bandBall (show (-1 : ℝ) < 1 by norm_num)).rPlus) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [annuli_bandBall, mem_ofPred_eq, norm_val_turnBall, val_turnBall_two, bandHeight_neg]
    constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, by linarith, by linarith⟩
  all_goals
    simp only [bandBall, mem_ofPred_eq, norm_val_turnBall, val_turnBall_two, bandHeight_neg]
    constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by linarith⟩

/-- The two sides and the annuli of the pair of balls, in the ball. -/
theorem productMap_images :
    productMap '' productPair.annuli = newBands ∧
      productMap '' productPair.rPlus = closure
        (((cap 1 ∩ {q | meridianCut ≤ |q.val 0|}) ∪ {q | q.val 0 = -meridianCut}) \ newBands) ∧
      productMap '' productPair.rMinus = closure
        (((cap (-1) ∩ {q | meridianCut ≤ |q.val 0|}) ∪ {q | q.val 0 = meridianCut}) \ newBands) := by
  have hm := meridianCut_pos
  set B := bandBall (show (-1 : ℝ) < 1 by norm_num) with hB
  have hsphA : ∀ p ∈ B.annuli, ‖p.val‖ = 1 := fun p hp => by
    rw [hB, annuli_bandBall] at hp; exact hp.1
  -- every point in question has its preimage on the sphere
  have hpre : ∀ q, (‖q.val‖ = 1 ∧ meridianCut ≤ |q.val 0|) ∨ q.val 0 = meridianCut ∨
      q.val 0 = -meridianCut → ∃ p, ‖p.val‖ = 1 ∧ (frontMap p = q ∨ backMap p = q) := by
    intro q hq
    obtain ⟨r, rfl⟩ : q ∈ range productMap := by
      rw [range_productMap]
      rcases hq with h | h | h
      exacts [h.2, show meridianCut ≤ |q.val 0| by rw [h, abs_of_pos hm],
        show meridianCut ≤ |q.val 0| by rw [h, abs_neg, abs_of_pos hm]]
    rcases r with p | p
    · refine ⟨p, norm_eq_one_of_frontMap (hq.imp And.left fun h => ?_), Or.inl rfl⟩
      refine h.resolve_right fun h => ?_
      have := meridianCut_le_capMap_zero (frontSource p)
      change (frontMap p).val 0 = _ at h
      rw [show capMap (frontSource p) = frontMap p from rfl, h] at this
      linarith
    · refine ⟨p, norm_eq_one_of_backMap (hq.imp And.left fun h => ?_), Or.inr rfl⟩
      refine h.resolve_left fun h => ?_
      have := range_backMap ▸ mem_range_self (f := backMap) p
      change (backMap p).val 0 = _ at h
      rw [mem_ofPred_eq, h] at this
      linarith
  have hbands : ∀ q ∈ newBands,
      (‖q.val‖ = 1 ∧ meridianCut ≤ |q.val 0|) ∨ q.val 0 = meridianCut ∨
        q.val 0 = -meridianCut := by
    intro q hq
    rw [newBands_eq] at hq
    have hw : ∀ w ∈ bandRegion,
        ‖(capMap w).val‖ = 1 ∨ (capMap w).val 0 = meridianCut := fun w hw =>
      (le_total 0 (w.val 2)).imp (norm_capMap_eq_one_iff hw.1).2
        (capMap_zero_of_nonpos hw.1)
    rcases hq with ⟨h, h'⟩ | ⟨w, hw', rfl⟩ | ⟨w, hw', e⟩
    · rw [annuli_ballSutured_eq] at h; exact Or.inl ⟨h.1, h'⟩
    · exact (hw w hw').imp
        (fun h => ⟨h, (meridianCut_le_capMap_zero w).trans (le_abs_self _)⟩) Or.inl
    · have h0 := meridianCut_le_capMap_zero w
      rcases hw w hw' with h | h
      · refine Or.inl ⟨by rw [e, norm_val_turnBall] at h; exact h, ?_⟩
        rw [e, val_turnBall_zero] at h0
        exact h0.trans (neg_le_abs _)
      · rw [e, val_turnBall_zero] at h
        exact Or.inr (Or.inr (by linarith))
  have hback : ∀ p, ‖p.val‖ = 1 →
      (backMap p ∈ newBands ↔ p ∈ B.annuli) ∧
      ((backMap p ∈ cap 1 ∨ (backMap p).val 0 = -meridianCut) ∧ backMap p ∉ newBands ↔
        p ∈ B.rPlus \ B.annuli) ∧
      ((backMap p ∈ cap (-1) ∨ (backMap p).val 0 = meridianCut) ∧ backMap p ∉ newBands ↔
        p ∈ B.rMinus \ B.annuli) := by
    intro p hp
    obtain ⟨f1, f2, f3⟩ := frontMap_sets (p := turnBall p) (by simpa using hp)
    obtain ⟨t1, t2, t3⟩ := turnBall_bandBall_sets p
    simp only [backMap, turnBall_mem_newBands_iff, turnBall_mem_cap_iff, val_turnBall_zero,
      neg_neg]
    refine ⟨f1.trans t1, ?_, ?_⟩
    · rw [mem_sdiff, t1, t3] at f3
      rw [hB, mem_sdiff, ← f3, neg_inj]
    · rw [mem_sdiff, t1, t2] at f2
      rw [hB, mem_sdiff, ← f2, neg_eq_iff_eq_neg]
  have he := isClosedEmbedding_productMap
  refine ⟨?_, ?_, ?_⟩
  · rw [productPair, annuli_bandPair, productMap, image_union, image_image, image_image]
    ext q
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      exacts [(frontMap_sets (hsphA p hp)).1.2 hp, (hback p (hsphA p hp)).1.2 hp]
    · intro hq
      obtain ⟨p, hp, rfl | rfl⟩ := hpre q (hbands q hq)
      exacts [Or.inl ⟨p, (frontMap_sets hp).1.1 hq, rfl⟩, Or.inr ⟨p, (hback p hp).1.1 hq, rfl⟩]
  all_goals
    show productMap '' (Sum.inl '' _ ∪ Sum.inr '' _) = _
  · rw [← closure_bandBall_rPlus (show (-1 : ℝ) < 1 by norm_num),
      ← Topology.IsClosedEmbedding.inl.closure_image_eq,
      ← Topology.IsClosedEmbedding.inr.closure_image_eq, ← closure_union, ← he.closure_image_eq]
    congr 1
    rw [productMap, image_union, image_image, image_image]
    ext q
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · obtain ⟨h, hn⟩ := (frontMap_sets hp.1.1).2.1.2 hp
        exact ⟨h.imp (fun h => ⟨h, (range_productMap ▸ mem_range_self (f := productMap)
          (Sum.inl p) : frontMap p ∈ _)⟩) id, hn⟩
      · obtain ⟨h, hn⟩ := (hback p hp.1.1).2.1.2 hp
        exact ⟨h.imp (fun h => ⟨h, (range_productMap ▸ mem_range_self (f := productMap)
          (Sum.inr p) : backMap p ∈ _)⟩) id, hn⟩
    · rintro ⟨hq, hn⟩
      obtain ⟨p, hp, rfl | rfl⟩ := hpre q (hq.elim (fun h => Or.inl ⟨h.1.1, h.2⟩)
        fun h => Or.inr (Or.inr h))
      exacts [Or.inl ⟨p, (frontMap_sets hp).2.1.1 ⟨hq.imp And.left id, hn⟩, rfl⟩,
        Or.inr ⟨p, (hback p hp).2.1.1 ⟨hq.imp And.left id, hn⟩, rfl⟩]
  · rw [← closure_bandBall_rMinus (show (-1 : ℝ) < 1 by norm_num),
      ← Topology.IsClosedEmbedding.inl.closure_image_eq,
      ← Topology.IsClosedEmbedding.inr.closure_image_eq, ← closure_union, ← he.closure_image_eq]
    congr 1
    rw [productMap, image_union, image_image, image_image]
    ext q
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · obtain ⟨h, hn⟩ := (frontMap_sets hp.1.1).2.2.2 hp
        exact ⟨h.imp (fun h => ⟨h, (range_productMap ▸ mem_range_self (f := productMap)
          (Sum.inl p) : frontMap p ∈ _)⟩) id, hn⟩
      · obtain ⟨h, hn⟩ := (hback p hp.1.1).2.2.2 hp
        exact ⟨h.imp (fun h => ⟨h, (range_productMap ▸ mem_range_self (f := productMap)
          (Sum.inr p) : backMap p ∈ _)⟩) id, hn⟩
    · rintro ⟨hq, hn⟩
      obtain ⟨p, hp, rfl | rfl⟩ := hpre q (hq.elim (fun h => Or.inl ⟨h.1.1, h.2⟩)
        fun h => Or.inr (Or.inl h))
      exacts [Or.inl ⟨p, (frontMap_sets hp).2.2.1 ⟨hq.imp And.left id, hn⟩, rfl⟩,
        Or.inr ⟨p, (hback p hp).2.2.1 ⟨hq.imp And.left id, hn⟩, rfl⟩]

theorem range_discBand_subset_image_boundary :
    range discBand ⊆ productMap '' (𝓡∂ 3).boundary (ClosedBall 3 ⊕ ClosedBall 3) := fun q hq => by
  obtain ⟨r, hr, rfl⟩ : q ∈ productMap '' productPair.annuli :=
    productMap_images.1.symm ▸ Or.inr hq
  refine mem_image_of_mem _ ?_
  rw [boundary_twoBalls]
  rw [productPair, annuli_bandPair] at hr
  rcases hr with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;> rw [annuli_bandBall] at hp
  exacts [⟨p, hp.1, Or.inl rfl⟩, ⟨p, hp.1, Or.inr rfl⟩]

end Sutured.Test
