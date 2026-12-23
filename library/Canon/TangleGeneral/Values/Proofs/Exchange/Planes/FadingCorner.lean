import Canon.CobordismGeneral.Values.Proofs.LowerUnits.BirthPath
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.MemberSlides
import Canon.TangleGeneral.Values.Proofs.Exchange.Planes.RegularBirths

/-!
# The row of a birth of the exchange fades to a parabola

At an end of the exchange the function below the middle row is a positive factor times the height
over a parabola, sheared.  The factor moves to one and then the shear away while the intervals
move to those of the plane with the wider last one.  So where models without critical points are
allowed, the row of a birth gives a map out of the corner of a configuration into the bottom plane
in the component of that of the parabola over the strips of the plane.

## Main definitions

* `TangleGeneral.Values.birthStartGrid`, `birthCornerGrid`: the intervals at the two ends.
* `TangleGeneral.Values.fadingSolid`, `fadingHeight`: the path.

## Main results

* `TangleGeneral.Values.isShapeModel_fading`: **the path consists of models.**
* `TangleGeneral.Values.fading_zero`, `fading_one`: its ends.
-/

open CategoryTheory Simplicial Opposite Set HigherCat
open CobordismLow (MovingGrid)
open CobordismLow.Local (pairIndex pairCorner)
open CobordismGeneral.Generation (exchangeRows leftCuts rightCuts directionStrips lastStrips
  lastStrips_bounds planeDir planeSpan lastSpan)
open CobordismGeneral.Values (IsBirthEnd birthPlane birthFactor birthHeight fadingGrid fadingFactor
  fadingShear fadingTime isRegularModel_fading isBirthPlane_corner)
open CobordismGeneral.Sites.ExchangePlane (sheared time)
open scoped ContDiff unitInterval

noncomputable section

namespace TangleGeneral.Values

variable {ε : ℝ} (hε : |ε| ≤ 1) (θ : pairIndex ⟶ pairIndex)

/-- The intervals of the exchange over the corner of the row of a birth. -/
def birthStartGrid : SolidGrid ℝ ((appendZeroFunctor 2 1).obj pairIndex) :=
  (exchangeSolid (fun _ ↦ ε) contDiff_const (fun _ ↦ hε) _).reindex
    ((appendZeroFunctor 2 1).map θ)

/-- The strips of the exchange over that corner in the plane. -/
def birthCornerGrid : MovingGrid PUnit fun r ↦ (pairIndex r).len :=
  (birthPlane hε).reindex fun r ↦ (θ r).toOrderHom

/-- **The intervals moving to those of the plane.** -/
def fadingSolid : SolidGrid ℝ ((appendZeroFunctor 2 1).obj pairIndex) :=
  (birthStartGrid hε θ).mix (planeConst (birthCornerGrid hε θ)) gridTime contDiff_times.1
    fun _ ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The sheared first time on the way. -/
def fadingFirst (ε : ℝ) (z : (Fin 2 → ℝ) × ℝ) : ℝ :=
  ε * z.1 0 - 3 / 16 * (1 - gridTime z.2) * z.1 1

/-- **The function on the way.** -/
def fadingHeight (ε : ℝ) (z : (Fin 2 → ℝ) × ℝ) : ℝ :=
  ε * (birthFactor (valueTime z.2) (fadingFirst ε z) * birthHeight (fadingFirst ε z) (z.1 1))

/-- The function is smooth. -/
theorem contDiff_fadingHeight : ContDiff ℝ ∞ (fadingHeight ε) := by
  have := contDiff_times.1
  have := contDiff_times.2
  unfold fadingHeight fadingFirst birthFactor birthHeight
  fun_prop

/-- The moment of the fading of continuous times with the factor and the moves of a time. -/
def fadingParam (x : ℝ) : I :=
  ⟨(valueTime x + gridTime x) / 2,
    div_nonneg (add_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
      zero_le_two,
    (div_le_one two_pos).2 (le_trans (add_le_add (Real.smoothTransition.le_one _)
      (Real.smoothTransition.le_one _)) one_add_one_eq_two.le)⟩

/-- Its factor and its moves. -/
theorem fadingParam_times (x : ℝ) :
    fadingFactor (fadingParam x) = valueTime x ∧
      (fadingTime (fadingParam x) : ℝ) = gridTime x := by
  have h₀ : 0 ≤ gridTime x := Real.smoothTransition.nonneg _
  have h₁ : valueTime x ≤ 1 := Real.smoothTransition.le_one _
  have e : 2 * ((valueTime x + gridTime x) / 2) = valueTime x + gridTime x := by ring
  change min (2 * ((valueTime x + gridTime x) / 2)) 1 = _ ∧
    max (2 * ((valueTime x + gridTime x) / 2) - 1) 0 = _
  rw [e]
  rcases gridTime_eq_zero_or x with h | h <;> rw [h]
  · exact ⟨by rw [add_zero, min_eq_left h₁], by rw [add_zero, max_eq_right (by linarith)]⟩
  · exact ⟨min_eq_right (by linarith), by rw [max_eq_left (by linarith)]; ring⟩

/-- The intervals on a face are those of the fading at the moment. -/
theorem fadingSolid_eq {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J) (r : Fin 3)
    (y : Fin (((appendZeroFunctor 2 1).obj J.unop r).len + 1)) (x : ℝ) :
    ((fadingSolid hε θ).reindex ((appendZeroFunctor 2 1).map f.unop)).lo r y x =
        (CobordismGeneral.Values.planeFace (fadingGrid 0 hε θ) f.unop).lo r y (fadingParam x) ∧
      ((fadingSolid hε θ).reindex ((appendZeroFunctor 2 1).map f.unop)).hi r y x =
        (CobordismGeneral.Values.planeFace (fadingGrid 0 hε θ) f.unop).hi r y (fadingParam x) := by
  have e := (fadingParam_times x).2
  fin_cases r <;>
    simp [fadingSolid, fadingGrid, birthStartGrid, birthCornerGrid, planeConst, planeEnd,
      SolidGrid.mix, SolidGrid.reindex, MovingGrid.comap, MovingGrid.mix, MovingGrid.reindex,
      exchangeSolid, CobordismGeneral.Generation.exchangeGrid,
      CobordismGeneral.Generation.stripGrid, CobordismGeneral.Values.cellGrid, e, neg_div]

/-- In the plane the intervals do not move. -/
theorem planeEnds_fading {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op pairIndex ⟶ J) (r : Fin 2)
    (y : Fin (((appendZeroFunctor 2 1).obj J.unop r.castSucc).len + 1))
    (x : ℝ) :
    ((fadingSolid hε θ).reindex ((appendZeroFunctor 2 1).map f.unop)).lo r.castSucc y x =
        (planeConst (selectedGrid (birthCornerGrid hε θ) f)).lo r.castSucc y x ∧
      ((fadingSolid hε θ).reindex ((appendZeroFunctor 2 1).map f.unop)).hi r.castSucc y x =
        (planeConst (selectedGrid (birthCornerGrid hε θ) f)).hi r.castSucc y x := by
  have key : ∀ g A B : ℝ, A = B → (1 - g) * A + g * B = B := fun g A B e ↦ by rw [e]; ring
  constructor
  · refine (key (gridTime x) _ _ ?_).trans ?_ <;> fin_cases r <;> rfl
  · refine (key (gridTime x) _ _ ?_).trans ?_ <;> fin_cases r <;> rfl

variable {θ} (h : IsBirthEnd ε θ)

include h in
/-- On the way the function is bounded over the corner. -/
theorem abs_fadingHeight_le {x : ℝ} {z : Fin 2 → ℝ}
    (hz : ε * z 0 ∈ Icc (-(1 / 1024)) (9 / 2) ∧ z 1 ∈ Icc (-2) (-(1 / 32))) :
    |fadingHeight ε (z, x)| ≤ 400 := by
  obtain ⟨⟨hx₁, hx₂⟩, hb₁, hb₂⟩ := hz
  have hg₀ : 0 ≤ gridTime x := Real.smoothTransition.nonneg _
  have hg₁ : gridTime x ≤ 1 := Real.smoothTransition.le_one _
  have hv₀ : 0 ≤ valueTime x := Real.smoothTransition.nonneg _
  have hv₁ : valueTime x ≤ 1 := Real.smoothTransition.le_one _
  have ha : fadingFirst ε (z, x) ∈ Icc (-(1 / 1024) : ℝ) 5 := by
    unfold fadingFirst
    constructor <;> nlinarith
  have hf : |birthFactor (valueTime x) (fadingFirst ε (z, x))| ≤ 5 := by
    unfold birthFactor
    rw [abs_le]
    constructor <;> nlinarith [ha.1, ha.2]
  have hh : |birthHeight (fadingFirst ε (z, x)) (z 1)| ≤ 33 := by
    unfold birthHeight
    rw [abs_le]
    constructor <;> nlinarith [ha.1, ha.2]
  rw [fadingHeight, abs_mul, h.abs_eq, one_mul, abs_mul]
  exact (mul_le_mul hf hh (abs_nonneg _) (by norm_num)).trans (by norm_num)

variable {Z : Local.Diagram 3} {τ : ModelTheory Z} (hτ : τ.AllowsRegular)

include hτ in
/-- **The path consists of models.** -/
theorem isShapeModel_fading :
    IsShapeModel τ (appendZeroFunctor 2 1) pairCorner (fadingSolid h.abs_eq.le θ)
      (fadingHeight ε) := by
  intro J f hf
  have hε := h.abs_eq.le
  set G := (fadingSolid hε θ).reindex ((appendZeroFunctor 2 1).map f.unop) with hG
  let B := ContinuousMap.const I planeFraming
  have hl := isSome_colour_vertexIndex f.unop
  have hm := isRegularModel_fading (j := 0) (c := 0) h hε (Nat.zero_le _) B
    (CobordismLow.Local.vertexIndex 1 f.unop) hf hl
  have hlo := fun r y x ↦ (fadingSolid_eq hε θ f r y x).1
  have hhi := fun r y x ↦ (fadingSolid_eq hε θ f r y x).2
  have hbox : ∀ x, ∀ z ∈ G.box x, z ∈ planeSpan (j := 0)
      (CobordismGeneral.Values.planeFace (fadingGrid 0 hε θ) f.unop) (fadingParam x) :=
    fun x z hz ↦ Fin.forall_fin_two.2
      ⟨⟨(hlo 0 0 x) ▸ (hz 0).1, (hhi 0 _ x) ▸ (hz 0).2⟩,
        ⟨(hlo 1 0 x) ▸ (hz 1).1, (hhi 1 _ x) ▸ (hz 1).2⟩⟩
  have hq : ∀ x, (fun z ↦ fadingHeight ε (z, x)) =
      fun z ↦ CobordismGeneral.Values.birthProfile ε fadingFactor fadingShear
        (z, fadingParam x) := fun x ↦ funext fun z ↦ by
    obtain ⟨e₁, e₂⟩ := fadingParam_times x
    simp [fadingHeight, fadingFirst, CobordismGeneral.Values.birthProfile, fadingShear, e₁, e₂]
  have hd : ∀ x (z v : Fin 2 → ℝ), fderiv ℝ (fadingHeight ε) (z, x) (v, 0) =
      Canon.Bordism.fibreDeriv (CobordismGeneral.Values.birthProfile ε fadingFactor fadingShear)
        (z, fadingParam x) v := fun x z v ↦ by
    have e : HasFDerivAt (fun w ↦ fadingHeight ε (w, x)) _ z :=
      HasFDerivAt.comp (g := fadingHeight ε) z
        (contDiff_fadingHeight.differentiable (by simp) (z, x)).hasFDerivAt
        (hasFDerivAt_prodMk_left z x)
    rw [hq x] at e
    exact (congrArg (· v) e.fderiv).symm
  have hlast : ∀ x, G.span 2 x = lastSpan (j := 0)
      (CobordismGeneral.Values.planeFace (fadingGrid 0 hε θ) f.unop) (fadingParam x) := fun x ↦ by
    simp only [SolidGrid.span, lastSpan, hG]
    rw [hlo, hhi]
    rfl
  have hzero : ∀ x, ∀ z ∈ G.box x, (∀ r, fderiv ℝ (fadingHeight ε) (z, x) (Pi.single r 1, 0) = 0) →
      False := fun x z hz e ↦ hm.ne_zero _ z (hbox x z hz) (ContinuousLinearMap.coe_injective
    (LinearMap.pi_ext' fun r ↦ LinearMap.ext_ring ((hd x z _).symm.trans (e r))))
  have hsolid : IsSolidModel G (fadingHeight ε) :=
    { smooth := contDiff_fadingHeight
      bound := fun x z hz ↦ abs_fadingHeight_le h
        ((isBirthPlane_corner h hε (CobordismLow.Local.vertexIndex 1 f.unop) hf hl).span ⟨⟩ z
          (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
      window := fun x ↦ ?_
      first_plane := fun y x z hz hy hI ↦ hm.first_plane y _ z (hbox x z hz)
        ⟨(hlo 0 y x) ▸ hy.1, (hhi 0 y x) ▸ hy.2⟩ (hlast x ▸ (congrFun (hq x) z) ▸ hI)
      second_plane := fun y x z hz hy e hI ↦ hm.second_plane y _ z (hbox x z hz)
        ⟨(hlo 1 y x) ▸ hy.1, (hhi 1 y x) ▸ hy.2⟩ ((hd x z _).symm.trans e)
        (hlast x ▸ (congrFun (hq x) z) ▸ hI)
      critical := fun y x z hz e ↦ (hzero x z hz e).elim }
  · refine ⟨hsolid, hτ hsolid fun x z hz _ ↦ ?_⟩
    by_contra e
    push Not at e
    exact hzero x z hz e
  -- the box is that of the corner in the plane, and the last interval is small
  · refine ⟨lt_of_eq_of_lt ?_ (hz 0).1, lt_of_lt_of_eq (hz 0).2 ?_⟩
    · exact (planeEnds_fading hε θ f 0 0 x).1.symm
    · exact (planeEnds_fading hε θ f 0 _ x).2
  · refine ⟨lt_of_eq_of_lt ?_ (hz 1).1, lt_of_lt_of_eq (hz 1).2 ?_⟩
    · exact (planeEnds_fading hε θ f 1 0 x).1.symm
    · exact (planeEnds_fading hε θ f 1 _ x).2
  · have hg₀ : 0 ≤ gridTime x := Real.smoothTransition.nonneg _
    have hg₁ : gridTime x ≤ 1 := Real.smoothTransition.le_one _
    have key : ∀ (A L c : ℝ), L = ((1 - ε) / 2 + (1 + ε) / 2) * A → -1 ≤ A ∧ A ≤ 1 →
        -1 ≤ c ∧ c ≤ 1 → -1 ≤ (1 - gridTime x) * L + gridTime x * c ∧
          (1 - gridTime x) * L + gridTime x * c ≤ 1 := fun A L c e hA hc ↦ by
      rw [show L = A by rw [e]; ring]
      constructor <;> nlinarith [hA.1, hA.2, hc.1, hc.2]
    have hs : ∀ y : ℕ, -1 ≤ lastStrips.lo y ∧ lastStrips.hi y ≤ 1 ∧
        lastStrips.lo y < lastStrips.hi y := fun y ↦
      ⟨le_trans (by norm_num) (lastStrips_bounds y).1,
        (lastStrips_bounds y).2.1.trans (by norm_num), lastStrips.lo_lt_hi y⟩
    constructor
    · refine (key (lastStrips.lo _) _ (-(1 / 100)) (add_mul _ _ _).symm
        ⟨(hs _).1, (hs _).2.2.le.trans (hs _).2.1⟩ (by norm_num)).1
    · refine (key (lastStrips.hi _) _ (1 / 100) (add_mul _ _ _).symm
        ⟨(hs _).1.trans (hs _).2.2.le, (hs _).2.1⟩ (by norm_num)).2

/-- **At the start the path is the row of the exchange.** -/
theorem fading_zero (h : IsBirthEnd ε θ) :
    (∀ r y, (fadingSolid h.abs_eq.le θ).lo r y 0 = (birthStartGrid h.abs_eq.le θ).lo r y 0 ∧
      (fadingSolid h.abs_eq.le θ).hi r y 0 = (birthStartGrid h.abs_eq.le θ).hi r y 0) ∧
      ∀ z, fadingHeight ε (z, 0) = exchangeHeight (fun _ : ℝ ↦ ε) (z, 0) := by
  refine ⟨fun r y ↦ ?_, fun z ↦ ?_⟩
  · simp [fadingSolid, SolidGrid.mix, times_ends.1]
  · simp only [fadingHeight, fadingFirst, exchangeHeight, times_ends.1, times_ends.2.1,
      birthFactor, birthHeight, sheared, time]
    rcases h.sign with rfl | rfl <;> ring

/-- **At the end it is the parabola over the strips of the plane.** -/
theorem fading_one (h : IsBirthEnd ε θ) :
    (∀ r y, (fadingSolid h.abs_eq.le θ).lo r y 1 =
        (planeSolid (birthCornerGrid h.abs_eq.le θ) (birthCornerGrid h.abs_eq.le θ)).lo r y 0 ∧
      (fadingSolid h.abs_eq.le θ).hi r y 1 =
        (planeSolid (birthCornerGrid h.abs_eq.le θ) (birthCornerGrid h.abs_eq.le θ)).hi r y 0) ∧
      ∀ z, fadingHeight ε (z, 1) = movingHeight ε (fun x ↦ x.1 ^ 2 - ε * x.1) (z, 0) := by
  refine ⟨fun r y ↦ ?_, fun z ↦ ?_⟩
  · simp [fadingSolid, planeSolid, planeConst, SolidGrid.mix, times_ends.2.2.1]
  · simp only [fadingHeight, fadingFirst, movingHeight, CobordismGeneral.Values.planeHeight,
      times_ends.2.2.1, times_ends.2.2.2, birthFactor, birthHeight]
    rcases h.sign with rfl | rfl <;> ring

end TangleGeneral.Values

end
