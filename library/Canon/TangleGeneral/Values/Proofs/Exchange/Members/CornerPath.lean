import Canon.CobordismGeneral.Values.Proofs.StepPath.Path
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.CornerCaps
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.CornerSegments

/-!
# From the corner at the second handle to the corner of the standard cubic

In values of the planar members which allow the sheared functions and the saddles of the exchange
the corner at the second handle is joined to the corner of the standard cubic of a pair, with the
height and the intervals of the last direction a quarter: the saddle bends, the height shrinks,
the intervals grow, the profile lowers and turns.  One covector serves all along, as the second
forms stay positive along `(1, 2)`.

## Main definitions

* `TangleGeneral.Values.cubicGrid`, `cornerCubicHeight`: the intervals and the height of the end.
* `TangleGeneral.Values.cubicCorner`: the corner of the cubic.

## Main results

* `TangleGeneral.Values.π₀_mk_exchangeCorner_eq_cubicCorner`: **the two corners are joined.**
-/

open CategoryTheory Simplicial Opposite Set CobordismLow
open CobordismGeneral.Generation CobordismGeneral.Exchange CobordismGeneral.Sites.ExchangePlane
open CobordismGeneral.Values (consIndex cornerPlane foldPlane gammaGrid gammaEdge centredPairGrid
  pairEdge edgeGrid linearGrid linearGrid_lo linearGrid_hi linearGrid_zero linearGrid_one
  isSaddleCorner_bend isSaddleCorner_grow
  isSaddleCorner_lower isSaddleCorner_turn bendTime turnCovector fderiv_fderiv_foldPlane
  fibreDeriv_foldPlane linearGrid_turned_lo linearGrid_turned_hi linearGrid_grow_lo
  linearGrid_grow_hi linearGrid_grow_level_lo linearGrid_grow_level_hi)
open CobordismLow.Local (pairIndex pairCorner)
open CobordismLow.Sites (pairGrid pairProfile)
open Canon (mapSpace)
open Canon.Bordism
open scoped ContDiff unitInterval

noncomputable section

namespace TangleGeneral.Values

variable {Z : Local.Diagram 3} {τ : ModelTheory Z}

/-- The time of the movements at a parameter. -/
def cornerTime (t : ℝ) : I :=
  ⟨Real.smoothTransition t, Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

/-- It is smooth as a number. -/
theorem contDiff_cornerTime : ContDiff ℝ ∞ fun t ↦ (cornerTime t : ℝ) :=
  Real.smoothTransition.contDiff

/-- It starts at zero and ends at one. -/
theorem cornerTime_ends : cornerTime 0 = 0 ∧ cornerTime 1 = 1 :=
  ⟨Subtype.ext Real.smoothTransition.zero, Subtype.ext Real.smoothTransition.one⟩

/-- Intervals moving linearly move smoothly. -/
theorem isSmoothMotion_linearGrid (D D' : MovingGrid Unit fun r ↦ (pairIndex r).len)
    (A A' : MovingGrid Unit fun _ : Fin 1 ↦ 1) {φ : ℝ → I} (hφ : ContDiff ℝ ∞ fun t ↦ (φ t : ℝ))
    {scale : ℝ → ℝ} (hs : ∀ t, 0 < scale t) (hs' : ContDiff ℝ ∞ scale) :
    IsSmoothMotion (linearGrid D D') (linearGrid A A') φ scale where
  pos := hs
  contDiff_scale := hs'
  contDiff_pair r y := by simp only [linearGrid_lo, linearGrid_hi]; constructor <;> fun_prop
  contDiff_edge y := by simp only [linearGrid_lo, linearGrid_hi]; constructor <;> fun_prop

/-- Movements which agree at two times give the same intervals there. -/
theorem cornerMotion_congr {D D' : MovingGrid I fun r ↦ (pairIndex r).len}
    {A A' : MovingGrid I fun _ : Fin 1 ↦ 1} {φ φ' : ℝ → I} {s s' : ℝ → ℝ}
    (h : IsSmoothMotion D A φ s) (h' : IsSmoothMotion D' A' φ' s') {t t' : ℝ} (hs : s t = s' t')
    (hD : ∀ r y, D.lo r y (φ t) = D'.lo r y (φ' t') ∧ D.hi r y (φ t) = D'.hi r y (φ' t'))
    (hA : ∀ y, A.lo 0 y (φ t) = A'.lo 0 y (φ' t') ∧ A.hi 0 y (φ t) = A'.hi 0 y (φ' t')) :
    (∀ r y, (cornerMotion h).lo r y t = (cornerMotion h').lo r y t') ∧
      ∀ r y, (cornerMotion h).hi r y t = (cornerMotion h').hi r y t' :=
  ⟨Fin.cases (fun y ↦ (hA y).1) fun r y ↦ by
      show _ * _ = _ * _
      rw [(hD r y).1, hs],
    Fin.cases (fun y ↦ (hA y).2) fun r y ↦ by
      show _ * _ = _ * _
      rw [(hD r y).2, hs]⟩

/-- The second form of a profile less a square along `(1, 2)`. -/
theorem foldPlane_positive {ν : ℝ × I → ℝ} (hν : IsSmoothAlongFibres ν univ) {p : I} {z : Coord 2}
    (h : 1 < deriv (deriv fun t ↦ ν (t, p)) (z 1)) :
    0 < fderiv ℝ (fderiv ℝ fun z ↦ foldPlane ν (z, p)) z ![1, 2] ![1, 2] := by
  rw [fderiv_fderiv_foldPlane hν]
  simp
  linarith

/-- The second derivative of a scaled square. -/
theorem deriv_deriv_mul_sq (k m b : ℝ) : deriv (deriv fun x ↦ k * x ^ 2 - m) b = k * 2 := by
  rw [show (deriv fun x : ℝ ↦ k * x ^ 2 - m) = fun x ↦ k * (2 * x) from funext fun x ↦
    (((hasDerivAt_pow 2 x).const_mul k).sub_const m).deriv.trans (by norm_num)]
  simp

/-- The second form of the square less a square is positive along `(1, 2)`. -/
theorem foldPlane_sq_positive {p : I} {z : Coord 2} :
    0 < fderiv ℝ (fderiv ℝ fun z ↦ foldPlane (fun x : ℝ × I ↦ x.1 ^ 2) (z, p)) z ![1, 2] ![1, 2] :=
  foldPlane_positive (IsSmoothAlongFibres.of_contDiff (g := fun b : ℝ ↦ b ^ 2) (by fun_prop))
    (by
      have := deriv_deriv_mul_sq 1 0 (z 1)
      simp only [one_mul, sub_zero] at this
      rw [this]
      norm_num)

/-! ### The segments -/

/-- **Bending the saddle.** -/
theorem isScaledCorner_bend :
    IsScaledCorner (gammaGrid I) (gammaEdge I) cornerTime (fun _ ↦ 1)
      (bentProfile (-1) bendTime) := by
  have hbox : ∀ t, ∀ z ∈ cornerPlane (gammaGrid I) (gammaEdge I) t,
      -z 0 - 3 / 16 * (1 - (t : ℝ)) * z 1 ≤ 1 / 2 ∧
        abs (-z 0 - 3 / 16 * (1 - (t : ℝ)) * z 1) ≤ 5 ∧ abs (z 1) ≤ 1 / 16 := fun t z hz ↦ by
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ := hz
    simp [gammaGrid, gammaEdge, edgeGrid, Sites.Exchange.boxGrid] at h₁ h₂ h₃ h₄
    exact ⟨by nlinarith [t.2.1, t.2.2],
      abs_le.2 ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩,
      abs_le.2 ⟨by linarith, by linarith⟩⟩
  refine
    { pos := fun _ ↦ one_pos
      contDiff_scale := contDiff_const
      contDiff_pair := fun _ _ ↦ ⟨contDiff_const, contDiff_const⟩
      contDiff_edge := fun _ ↦ ⟨contDiff_const, contDiff_const⟩
      isSaddleCorner := ⟨_, _, isSaddleCorner_bend⟩
      smooth := ?_
      bound := fun t z hz ↦ ?_
      window := fun t ↦ ?_
      positive := fun t z hz hd ↦ ?_ }
  · have := contDiff_cornerTime
    simp only [bentProfile, bendTime, bent, ContinuousMap.coe_mk, one_mul]
    fun_prop
  · obtain ⟨-, ha, hb⟩ := hbox _ z hz
    have := abs_bent_le (cornerTime t).2 ha hb
    simp only [bentProfile, bendTime, ContinuousMap.coe_mk, one_mul, neg_mul, abs_neg]
    linarith
  · norm_num [gammaGrid, Sites.Exchange.boxGrid]
  · obtain rfl := bentProfile_eq_zero_of_critical (by norm_num) (show bendTime t ∈ _ from t.2)
      (by simpa [bendTime] using (hbox t z hz).1) hd
    rw [planeForm_bentProfile (show (-1 : ℝ) * -1 = 1 by norm_num)]
    simp [bendTime]
    nlinarith [t.2.1, t.2.2, sq_nonneg (1 - (t : ℝ))]

/-- The scale falling to a quarter. -/
def cornerScale (t : ℝ) : ℝ := 1 - 3 / 4 * Real.smoothTransition t

/-- **Shrinking the height.** -/
theorem isScaledCorner_shrink :
    IsScaledCorner (linearGrid (gammaGrid Unit) (centredPairGrid Unit))
      (linearGrid (gammaEdge Unit) (pairEdge Unit)) (fun _ ↦ 0) cornerScale
      (foldPlane fun x : ℝ × I ↦ x.1 ^ 2) := by
  have hs : ∀ t, 1 / 4 ≤ cornerScale t ∧ cornerScale t ≤ 1 := fun t ↦ by
    have := Real.smoothTransition.nonneg t
    have := Real.smoothTransition.le_one t
    constructor <;> simp only [cornerScale] <;> linarith
  refine
    { toIsSmoothMotion := isSmoothMotion_linearGrid _ _ _ _ contDiff_const
        (fun t ↦ lt_of_lt_of_le (by norm_num) (hs t).1)
        (contDiff_const.sub (contDiff_const.mul Real.smoothTransition.contDiff))
      isSaddleCorner := ⟨_, _, isSaddleCorner_grow⟩
      smooth := ?_
      bound := fun t z hz ↦ ?_
      window := fun t ↦ ?_
      positive := fun t z _ _ ↦ ?_ }
  · have : ContDiff ℝ ∞ cornerScale :=
      contDiff_const.sub (contDiff_const.mul Real.smoothTransition.contDiff)
    simp only [foldPlane]
    fun_prop
  · obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hz
    simp [gammaEdge, edgeGrid] at h₁ h₂
    rw [linearGrid_grow_lo] at h₃
    rw [linearGrid_grow_hi] at h₄
    simp at h₃ h₄
    obtain ⟨hl, hu⟩ := hs t
    rw [abs_le]
    simp only [foldPlane]
    constructor <;> nlinarith
  · obtain ⟨hl, hu⟩ := hs t
    rw [linearGrid_grow_level_lo, linearGrid_grow_level_hi]
    simp
    constructor <;> linarith
  · exact foldPlane_sq_positive

/-- **Growing the intervals.** -/
theorem isScaledCorner_grow :
    IsScaledCorner (linearGrid (gammaGrid Unit) (centredPairGrid Unit))
      (linearGrid (gammaEdge Unit) (pairEdge Unit)) cornerTime (fun _ ↦ 1 / 4)
      (foldPlane fun x : ℝ × I ↦ x.1 ^ 2) := by
  refine
    { toIsSmoothMotion := isSmoothMotion_linearGrid _ _ _ _ contDiff_cornerTime
        (fun _ ↦ by norm_num) contDiff_const
      isSaddleCorner := ⟨_, _, isSaddleCorner_grow⟩
      smooth := ?_
      bound := fun t z hz ↦ ?_
      window := fun t ↦ ?_
      positive := fun t z _ _ ↦ ?_ }
  · simp only [foldPlane]
    fun_prop
  · obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hz
    simp [gammaEdge, pairEdge, edgeGrid] at h₁ h₂
    rw [linearGrid_grow_lo] at h₃
    rw [linearGrid_grow_hi] at h₄
    simp at h₃ h₄
    obtain ⟨ht, ht'⟩ := (cornerTime t).2
    rw [abs_le]
    simp only [foldPlane]
    constructor <;> nlinarith
  · obtain ⟨ht, ht'⟩ := (cornerTime t).2
    rw [linearGrid_grow_level_lo, linearGrid_grow_level_hi]
    simp
    constructor <;> linarith
  · exact foldPlane_sq_positive

/-- **Lowering the profile.** -/
theorem isScaledCorner_lower :
    IsScaledCorner (centredPairGrid I) (pairEdge I) cornerTime (fun _ ↦ 1 / 4)
      (foldPlane fun x : ℝ × I ↦ (1 + (x.2 : ℝ) / 2) * x.1 ^ 2 - (x.2 : ℝ)) := by
  refine
    { pos := fun _ ↦ by norm_num
      contDiff_scale := contDiff_const
      contDiff_pair := fun _ _ ↦ ⟨contDiff_const, contDiff_const⟩
      contDiff_edge := fun _ ↦ ⟨contDiff_const, contDiff_const⟩
      isSaddleCorner := ⟨_, _, isSaddleCorner_lower⟩
      smooth := ?_
      bound := fun t z hz ↦ ?_
      window := fun t ↦ ?_
      positive := fun t z _ _ ↦ ?_ }
  · have := contDiff_cornerTime
    simp only [foldPlane]
    fun_prop
  · obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hz
    simp [pairEdge, edgeGrid] at h₁ h₂
    simp [centredPairGrid, Sites.Exchange.boxGrid] at h₃ h₄
    obtain ⟨ht, ht'⟩ := (cornerTime t).2
    have hb : z 1 ^ 2 ≤ 6 := by nlinarith
    rw [abs_le]
    simp only [foldPlane]
    constructor <;> nlinarith
  · norm_num [centredPairGrid, Sites.Exchange.boxGrid]
  · refine foldPlane_positive (IsSmoothAlongFibres.of_contDiff_param
      (g := fun x : ℝ × ℝ ↦ (1 + x.2 / 2) * x.1 ^ 2 - x.2) (by fun_prop) (φ := fun t : I ↦ (t : ℝ))
        continuous_subtype_val univ) ?_
    dsimp only
    rw [deriv_deriv_mul_sq]
    linarith [t.2.1]

/-- **Turning to the standard cubic**, read at moving or fixed times. -/
theorem isScaledCorner_turn {φ : ℝ → I} (hφ : ContDiff ℝ ∞ fun t ↦ (φ t : ℝ)) :
    IsScaledCorner (linearGrid (centredPairGrid Unit) (pairGrid Unit))
      (linearGrid (pairEdge Unit) (pairEdge Unit)) φ (fun _ ↦ 1 / 4)
      (foldPlane fun x : ℝ × I ↦ turnedProfile x.2 x.1) := by
  have hlin : linearGrid (pairEdge Unit) (pairEdge Unit) = pairEdge I := by
    have hl : ∀ r x (t : I), (linearGrid (pairEdge Unit) (pairEdge Unit)).lo r x t =
        (pairEdge I).lo r x t := fun r x t ↦ by simp [pairEdge, edgeGrid]; ring
    have hh : ∀ r x (t : I), (linearGrid (pairEdge Unit) (pairEdge Unit)).hi r x t =
        (pairEdge I).hi r x t := fun r x t ↦ by simp [pairEdge, edgeGrid]; ring
    exact MovingGrid.ext_ends (funext₂ fun r x ↦ ContinuousMap.ext (hl r x))
      (funext₂ fun r x ↦ ContinuousMap.ext (hh r x))
  have hplane : ∀ (t : I) z, z ∈ cornerPlane (linearGrid (centredPairGrid Unit) (pairGrid Unit))
      (linearGrid (pairEdge Unit) (pairEdge Unit)) t →
      (-9 < z 0 ∧ z 0 < 9) ∧ z 1 ∈ Ioo (turnedLo (t : ℝ) 1) (turnedHi (t : ℝ) 3) := fun t z hz ↦ by
    rw [hlin] at hz
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hz
    rw [linearGrid_turned_lo] at h₃
    rw [linearGrid_turned_hi] at h₄
    exact ⟨by simpa [pairEdge, edgeGrid] using And.intro h₁ h₂, h₃, h₄⟩
  refine
    { toIsSmoothMotion := isSmoothMotion_linearGrid _ _ _ _ hφ (fun _ ↦ by norm_num)
        contDiff_const
      isSaddleCorner := ⟨_, _, hlin ▸ isSaddleCorner_turn⟩
      smooth := ?_
      bound := fun t z hz ↦ ?_
      window := fun t ↦ ?_
      positive := fun t z hz hd ↦ ?_ }
  · have : ContDiff ℝ ∞ fun z : (Fin 2 → ℝ) × ℝ ↦ (φ z.2 : ℝ) := hφ.comp contDiff_snd
    simp only [foldPlane, turnedProfile]
    fun_prop
  · obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hplane _ z hz
    simp [turnedLo, turnedHi] at h₃ h₄
    obtain ⟨ht, ht'⟩ := (φ t).2
    have hY : -3 ≤ z 1 - (φ t : ℝ) ∧ z 1 - (φ t : ℝ) ≤ 3 := by constructor <;> nlinarith
    have hY2 : (z 1 - (φ t : ℝ)) ^ 2 ≤ 9 := sq_le_sq' hY.1 hY.2 |>.trans (by norm_num)
    have hY3 : abs ((φ t : ℝ) * (z 1 - (φ t : ℝ)) ^ 3) ≤ 27 := by
      have h₅ : abs (z 1 - (φ t : ℝ)) ^ 3 ≤ 3 ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_le.2 hY) 3
      rw [abs_mul, abs_pow, abs_of_nonneg ht]
      nlinarith [mul_le_mul ht' h₅ (by positivity) zero_le_one]
    obtain ⟨h₅, h₆⟩ := abs_le.1 hY3
    rw [abs_le]
    simp only [foldPlane, turnedProfile]
    constructor <;> nlinarith
  · show -1 ≤ 1 / 4 * ((1 - (φ t : ℝ)) * -3 + (φ t : ℝ) * -3) ∧
      1 / 4 * ((1 - (φ t : ℝ)) * (1 / 8) + (φ t : ℝ) * (1 / 8)) ≤ 1
    constructor <;> linarith
  · have hν : IsSmoothAlongFibres (fun x : ℝ × I ↦ turnedProfile x.2 x.1) univ :=
      IsSmoothAlongFibres.of_contDiff_param (g := fun x : ℝ × ℝ ↦ turnedProfile x.2 x.1)
        contDiff_turnedProfile (φ := fun t : I ↦ (t : ℝ)) continuous_subtype_val univ
    have hd₁ : deriv (fun x ↦ turnedProfile t x) (z 1) = 0 := by
      simpa [fibreDeriv_foldPlane hν] using
        congrArg (fun f : Coord 2 →L[ℝ] ℝ ↦ f (Pi.single 1 1)) hd
    obtain ⟨hz₁, -⟩ :=
      eq_of_turnedProfile_critical (by linarith [t.2.1]) t.2.2 (hplane t z hz).2 hd₁
    refine foldPlane_positive hν ?_
    have h2 : deriv (deriv fun x ↦ turnedProfile t x) (t : ℝ) = 3 := by
      rw [show (deriv fun x ↦ turnedProfile t x) =
        fun x ↦ 3 * (x - (t : ℝ)) * (1 + (t : ℝ) * (x - (t : ℝ)) / 2) from
          funext fun x ↦ (hasDerivAt_turnedProfile t x).deriv]
      have h' := (hasDerivAt_id' (t : ℝ)).sub_const (t : ℝ)
      exact ((h'.const_mul 3).mul (((h'.const_mul (t : ℝ)).div_const 2).const_add 1)).deriv.trans
        (by simp)
    rw [hz₁, h2]
    norm_num

/-! ### The ends -/

/-- The intervals of the corner of the cubic. -/
def cubicGrid : SolidGrid ℝ ((consIndex (.mk 1) 2).obj pairIndex) :=
  cornerMotion (isScaledCorner_turn (φ := fun _ ↦ 1) contDiff_const).toIsSmoothMotion

/-- The height of the cubic. -/
def cornerCubicHeight (z : (Fin 2 → ℝ) × ℝ) : ℝ :=
  (pairProfile 0 (z.1 1) - z.1 0 ^ 2) / 4

/-- The intervals of the last two directions are those of a pair, the last a quarter. -/
theorem cubicGrid_apply (r : Fin 2) (y : Fin ((pairIndex r).len + 1)) (t : ℝ) :
    cubicGrid.lo r.succ y t = (if r = 1 then 1 / 4 else 1) * (pairGrid Unit).lo r y () ∧
      cubicGrid.hi r.succ y t = (if r = 1 then 1 / 4 else 1) * (pairGrid Unit).hi r y () := by
  simp [cubicGrid, cornerMotion]

/-- Those of the first direction of the plane. -/
theorem cubicGrid_apply_zero (y : Fin 2) (t : ℝ) :
    cubicGrid.lo 0 y t = (![-9, 8] : Fin 2 → ℝ) y ∧
      cubicGrid.hi 0 y t = (![-8, 9] : Fin 2 → ℝ) y := by
  simp [cubicGrid, cornerMotion, pairEdge, edgeGrid]

/-- **The cubic gives models on the faces of the corner.** -/
theorem isShapeModel_cubic (hτ : τ.AllowsMorse) :
    IsShapeModel τ (consIndex (.mk 1) 2) pairCorner cubicGrid cornerCubicHeight := by
  have e : cornerCubicHeight = fun z : (Fin 2 → ℝ) × ℝ ↦
      1 / 4 * foldPlane (fun x : ℝ × I ↦ turnedProfile x.2 x.1) (z.1, 1) := funext fun z ↦ by
    simp [cornerCubicHeight, foldPlane, turnedProfile_one]
    ring
  rw [e]
  exact fun {J} f hf ↦ (isScaledCorner_turn (φ := fun _ ↦ 1) contDiff_const).isShapeModel hτ f hf

/-- **The corner of the cubic.** -/
def cubicCorner (hτ : τ.AllowsMorse) : (shape pairCorner).toDiagram ⟶ edgePlane Z :=
  IsShapeModel.memberMap (isShapeModel_cubic hτ) (0 : ℝ)

/-- **The corner at the second handle is joined to that of the cubic.** -/
theorem π₀_mk_exchangeCorner_eq_cubicCorner (hτ : τ.AllowsSheared) (hm : τ.AllowsMorse) :
    SSet.π₀.mk (mapSpace.ofHom (exchangeCorner hτ)) =
      SSet.π₀.mk (mapSpace.ofHom (cubicCorner hm)) := by
  have hb : IsShapeModel τ (consIndex (.mk 1) 2) pairCorner _ _ := fun f hf ↦
    isScaledCorner_bend.isShapeModel hm f hf
  have hs : IsShapeModel τ (consIndex (.mk 1) 2) pairCorner _ _ := fun f hf ↦
    isScaledCorner_shrink.isShapeModel hm f hf
  have hg : IsShapeModel τ (consIndex (.mk 1) 2) pairCorner _ _ := fun f hf ↦
    isScaledCorner_grow.isShapeModel hm f hf
  have hl : IsShapeModel τ (consIndex (.mk 1) 2) pairCorner _ _ := fun f hf ↦
    isScaledCorner_lower.isShapeModel hm f hf
  have ht : IsShapeModel τ (consIndex (.mk 1) 2) pairCorner _ _ := fun f hf ↦
    (isScaledCorner_turn contDiff_cornerTime).isShapeModel hm f hf
  obtain ⟨h0, h1⟩ := cornerTime_ends
  have hs0 : cornerScale 0 = 1 ∧ cornerScale 1 = 1 / 4 := by
    constructor <;> simp [cornerScale]; norm_num
  have e₀ : exchangeCorner hτ = hb.memberMap (0 : ℝ) := by
    have hrow : ∀ v : Fin 4, v ≠ 0 →
        cutRows.lo v = (gammaGrid I).lo 0 v 0 ∧ cutRows.hi v = (gammaGrid I).hi 0 v 0 :=
      fun v hv ↦ by
        fin_cases v <;> first
          | exact absurd rfl hv
          | norm_num [cutRows, Strips.four, gammaGrid, Sites.Exchange.boxGrid]
    have hstrip : ∀ v : Fin 3, v ≠ 2 →
        lastStrips.lo (cornerStrip.toOrderHom v) = (gammaGrid I).lo 1 v 0 ∧
          lastStrips.hi (cornerStrip.toOrderHom v) = (gammaGrid I).hi 1 v 0 := fun v hv ↦ by
        fin_cases v <;> first
          | exact absurd rfl hv
          | (norm_num [lastStrips, Strips.two, gammaGrid, Sites.Exchange.boxGrid]
             first | rfl | decide)
    refine IsShapeModel.memberMap_congr_faces _ hb (0 : ℝ) 0 (fun {J} f hf r y ↦ ?_) fun z ↦ ?_
    · obtain ⟨a, b, rfl⟩ : ∃ a b : ℕ, J = op (DimensionTwo.DualPart.cellIndex a b) :=
        ⟨(J.unop 0).len, (J.unop 1).len,
          Opposite.unop_injective (funext fun i ↦ by fin_cases i <;> rfl)⟩
      obtain ⟨α, β, rfl⟩ : ∃ (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌), f = pairMap α β :=
        ⟨f.unop 0, f.unop 1, Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl)⟩
      obtain ⟨hα, hβ, -⟩ := pairMap_mem_pairCorner hf
      induction r using Fin.cases with
      | zero =>
        change Fin 2 at y
        fin_cases y <;>
          norm_num [cornerMotion, gammaEdge, edgeGrid, cutLayout, SolidGrid.withRows,
            exchangeSolid, SolidGrid.reindex, directionStrips, leftCuts, Strips.four,
            MemberLayout.configurationIncl, between, SimplexCategory.mkOfLe] <;>
          exact ⟨rfl, rfl⟩
      | succ r =>
        fin_cases r
        · show cutRows.lo (α.toOrderHom y) =
              1 * (gammaGrid I).lo 0 (α.toOrderHom y) (cornerTime 0) ∧
            cutRows.hi (α.toOrderHom y) = 1 * (gammaGrid I).hi 0 (α.toOrderHom y) (cornerTime 0)
          rw [one_mul, one_mul, h0]
          exact hrow _ (hα y)
        · show (1 - -1) / 2 * lastStrips.lo (cornerStrip.toOrderHom (β.toOrderHom y)) +
              (1 + -1) / 2 * lastStrips.lo (cornerStrip.toOrderHom (β.toOrderHom y)) =
              1 * (gammaGrid I).lo 1 (β.toOrderHom y) (cornerTime 0) ∧
            (1 - -1) / 2 * lastStrips.hi (cornerStrip.toOrderHom (β.toOrderHom y)) +
              (1 + -1) / 2 * lastStrips.hi (cornerStrip.toOrderHom (β.toOrderHom y)) =
              1 * (gammaGrid I).hi 1 (β.toOrderHom y) (cornerTime 0)
          rw [one_mul, one_mul, h0, (hstrip _ (hβ y)).1, (hstrip _ (hβ y)).2]
          constructor <;> ring
    · simp [cutLayout, exchangeHeight, bentProfile, bendTime, h0, sheared, time, bent]
      ring
  have e₁ : hb.memberMap (1 : ℝ) = hs.memberMap (0 : ℝ) := by
    obtain ⟨hlo, hhi⟩ := cornerMotion_congr isScaledCorner_bend.toIsSmoothMotion
      isScaledCorner_shrink.toIsSmoothMotion (t := 1) (t' := 0) hs0.1.symm
      (fun r y ↦ (linearGrid_zero (gammaGrid Unit) (centredPairGrid Unit) r y).imp Eq.symm Eq.symm)
      fun y ↦ (linearGrid_zero (gammaEdge Unit) (pairEdge Unit) 0 y).imp Eq.symm Eq.symm
    exact hb.memberMap_congr hs 1 0 hlo hhi fun z ↦ by
      simp [bentProfile, bendTime, foldPlane, h1, hs0, bent_one]
  have e₂ : hs.memberMap (1 : ℝ) = hg.memberMap (0 : ℝ) := by
    obtain ⟨hlo, hhi⟩ := cornerMotion_congr isScaledCorner_shrink.toIsSmoothMotion
      isScaledCorner_grow.toIsSmoothMotion (t := 1) (t' := 0) hs0.2 (by simp [h0]) (by simp [h0])
    exact hs.memberMap_congr hg 1 0 hlo hhi fun z ↦ by simp [foldPlane, hs0]
  have e₃ : hg.memberMap (1 : ℝ) = hl.memberMap (0 : ℝ) := by
    obtain ⟨hlo, hhi⟩ := cornerMotion_congr isScaledCorner_grow.toIsSmoothMotion
      isScaledCorner_lower.toIsSmoothMotion (t := 1) (t' := 0) rfl
      (fun r y ↦ by rw [h1]; exact linearGrid_one (gammaGrid Unit) (centredPairGrid Unit) r y)
      fun y ↦ by rw [h1]; exact linearGrid_one (gammaEdge Unit) (pairEdge Unit) 0 y
    exact hg.memberMap_congr hl 1 0 hlo hhi fun z ↦ by simp [foldPlane, h0]
  have e₄ : hl.memberMap (1 : ℝ) = ht.memberMap (0 : ℝ) := by
    obtain ⟨hlo, hhi⟩ := cornerMotion_congr isScaledCorner_lower.toIsSmoothMotion
      (isScaledCorner_turn contDiff_cornerTime).toIsSmoothMotion (t := 1) (t' := 0) rfl
      (fun r y ↦ by
        rw [h0]
        exact (linearGrid_zero (centredPairGrid Unit) (pairGrid Unit) r y).imp Eq.symm Eq.symm)
      fun y ↦ by
        rw [h0]
        exact (linearGrid_zero (pairEdge Unit) (pairEdge Unit) 0 y).imp Eq.symm Eq.symm
    exact hl.memberMap_congr ht 1 0 hlo hhi fun z ↦ by
      simp [foldPlane, h0, h1, turnedProfile]
      ring
  have e₅ : ht.memberMap (1 : ℝ) = cubicCorner hm := by
    obtain ⟨hlo, hhi⟩ := cornerMotion_congr
      (isScaledCorner_turn contDiff_cornerTime).toIsSmoothMotion
      (isScaledCorner_turn (φ := fun _ ↦ 1) contDiff_const).toIsSmoothMotion (t := 1) (t' := 0) rfl
      (by simp [h1]) (by simp [h1])
    exact ht.memberMap_congr (isShapeModel_cubic hm) 1 0 hlo hhi fun z ↦ by
      simp [cornerCubicHeight, foldPlane, h1, turnedProfile_one]
      ring
  rw [e₀, hb.π₀_mk_memberMap 0 1, e₁, hs.π₀_mk_memberMap 0 1, e₂, hg.π₀_mk_memberMap 0 1, e₃,
    hl.π₀_mk_memberMap 0 1, e₄, ht.π₀_mk_memberMap 0 1, e₅]

end TangleGeneral.Values
