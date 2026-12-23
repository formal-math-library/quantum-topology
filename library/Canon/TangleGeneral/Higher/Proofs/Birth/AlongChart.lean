import Canon.TangleGeneral.Higher.Proofs.Birth.AlongSet
import Canon.TangleGeneral.Higher.Proofs.Birth.Contract
import Canon.TangleGeneral.Higher.Proofs.Birth.FoldTangent

/-!
# Birth charts contracted along their axis

Where a birth chart holds the points of the axis under a point, the contracted points form an
aligned birth chart with the contracted height, the same rows and the contracted shift.

## Main definitions

* `TangleGeneral.Higher.alongDom p dom ζ T`: the coordinates of the contracted chart.

## Main results

* `TangleGeneral.Higher.IsBirthChart.alongPoint_row`: the rows.
* `TangleGeneral.Higher.IsBirthChart.along`: **the contracted chart.**
-/

open Set Filter HigherBord
open CobordismGeneral.Generation
open CobordismGeneral.Sites (hasDerivAt_add_smul)
open scoped ContDiff Topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)}

/-- The coordinates over which a chart holds the points of the axis to contract. -/
def alongDom (p : Fin (n + 1)) (dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)))
    (ζ T : (Fin (l + 1) → ℝ) → ℝ) : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) :=
  {q | HoldsAxis p dom q.2 (ζ q.2) (T q.2) (q.1 p)}

/-- The parameters of the axis in a domain. -/
def axisDom (p : Fin (n + 1)) (dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))) :
    Set (ℝ × (Fin (l + 1) → ℝ)) :=
  {z | (Pi.single p z.1, z.2) ∈ dom}

namespace IsBirthChart

variable {M M' : Set (Total 0 (k + (n + 1)) l)}
  {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} {ζ T : (Fin (l + 1) → ℝ) → ℝ}
  (h : IsBirthChart p M dom φ F sh)
include h

/-- The linear part is the difference across the axis of the points across it at scale `0`. -/
theorem fderiv_horizontal_cross (X' : ℝ) (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) :
    fderiv ℝ (fun y ↦ horizontal k n (φ (y, q.2))) (Pi.single p X') (axisCross p q.1) =
      horizontal k n (acrossPath p φ F 0 (Pi.single p X' + axisCross p q.1, q.2)) -
        horizontal k n (φ (Pi.single p X', q.2)) := by
  rw [h.acrossPath_zero]
  funext i
  simp [horizontal, axisCross_eq_self p (axisCross_self p q.1)]

/-- The axis of a chart is smooth. -/
theorem contDiffOn_axisCurve :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin (l + 1) → ℝ) ↦ axisCurve p φ z.2 z.1) (axisDom p dom) :=
  h.contDiffOn_horizontal.comp
    (((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin (n + 1) ↦ ℝ) ∞ p).comp contDiff_fst).prodMk
      contDiff_snd).contDiffOn fun _ hz ↦ hz

/-- So is each of its slices. -/
theorem differentiableAt_axisCurve {w : Fin (l + 1) → ℝ} {X : ℝ} (hX : (Pi.single p X, w) ∈ dom) :
    DifferentiableAt ℝ (axisCurve p φ w) X :=
  (horizontal k n).differentiableAt.comp X (((h.contDiffAt_slice hX).differentiableAt
    (by simp)).comp X
      ((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin (n + 1) ↦ ℝ) ∞ p).differentiable (by simp) X))

/-- **The rows read the coordinates, moved by the chord of the shift.** -/
theorem alongPoint_row {c t : ℝ} {q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)}
    (hq : HoldsAxis p dom q.2 c t (q.1 p)) (i : Fin (n + 1)) (hi : i ≤ p)
    (hi' : (p : ℕ) + 1 ≤ n + i) :
    alongPoint p φ F c t q ⟨k + n + i - ((p : ℕ) + 1), by omega⟩ =
      q.1 i + axisChord (fun Y ↦ sh (Y, q.2)) c t (q.1 p) i := by
  have hr : k + n + i - ((p : ℕ) + 1) < k + n := by
    have := Fin.le_def.1 hi
    omega
  set X' := c + t • (q.1 p - c)
  have hb : ((Pi.single p X' + axisCross p q.1 : Fin (n + 1) → ℝ), q.2, (0 : ℝ)) ∈
      blowDom p dom :=
    ⟨by simpa [X'] using hq.shrunk, by simpa [X', axisScale_zero] using hq.shrunk⟩
  have e₁ := h.acrossPath_row (q := (Pi.single p X' + axisCross p q.1, q.2)) hb i hi hi'
  have e₃ := h.row_eq _ hq.shrunk i hi hi'
  have e₂ := congrFun (h.fderiv_horizontal_cross X' q) ⟨_, hr⟩
  dsimp only at e₁ e₃
  -- the chord of the axis in the row
  have hsh : DifferentiableAt ℝ (fun Y ↦ sh (Y, q.2)) c :=
    (h.contDiff_shift.differentiable (by simp) _).comp c
      (differentiableAt_id.prodMk (differentiableAt_const q.2))
  have hrow : ∀ {Y : ℝ}, (Pi.single p Y, q.2) ∈ dom →
      axisCurve p φ q.2 Y ⟨_, hr⟩ = (Pi.single p Y : Fin (n + 1) → ℝ) i + sh (Y, q.2) i :=
    fun {Y} hY ↦ by
      have e := h.row_eq _ hY i hi hi'
      dsimp only at e
      rwa [Pi.single_eq_same] at e
  have hchord : axisChord (axisCurve p φ q.2) c t (q.1 p) ⟨_, hr⟩ =
      (Pi.single p (q.1 p) : Fin (n + 1) → ℝ) i +
        axisChord (fun Y ↦ sh (Y, q.2)) c t (q.1 p) i := by
    rw [axisChord_apply (h.differentiableAt_axisCurve hq.centre), axisChord_apply hsh]
    rcases eq_or_ne i p with rfl | hne
    · simp only [Pi.single_eq_same, h.shift_axis, axisChord_const, add_zero]
      refine (axisChord_congr ?_ ?_).trans axisChord_id
      · filter_upwards [(h.isOpen.preimage ((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ)
          i).prodMk (continuous_const (y := q.2)))).eventually_mem hq.centre] with Y hY
        simpa [h.shift_axis] using hrow hY
      · simpa [h.shift_axis] using hrow hq.shrunk
    · rw [Pi.single_eq_of_ne hne, zero_add]
      refine axisChord_congr ?_ ?_
      · filter_upwards [(h.isOpen.preimage ((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ)
          p).prodMk (continuous_const (y := q.2)))).eventually_mem hq.centre] with Y hY
        simpa [hne] using hrow hY
      · simpa [hne] using hrow hq.shrunk
  show Fin.snoc (α := fun _ ↦ ℝ) _ _ (⟨_, hr⟩ : Fin (k + n)).castSucc = _
  rw [Fin.snoc_castSucc, Pi.add_apply, hchord, e₂]
  simp only [horizontal, Pi.sub_apply, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.proj_apply]
  show _ + _ + (acrossPath p φ F 0 _ ⟨k + n + i - ((p : ℕ) + 1), _⟩ -
    φ _ ⟨k + n + i - ((p : ℕ) + 1), _⟩) = _
  rw [e₁, e₃]
  rcases eq_or_ne i p with rfl | hne
  · simp [X', add_comm, h.shift_axis, axisCross_self]
  · simp [X', hne, axisCross_apply]
    ring

variable (hn : 1 ≤ n)
include hn

/-- The coordinate of the axis of a contracted point. -/
theorem alongPoint_axisDir {c t : ℝ} {q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)}
    (hq : HoldsAxis p dom q.2 c t (q.1 p)) : alongPoint p φ F c t q (axisDir k n) = q.1 p := by
  have hsh : DifferentiableAt ℝ (fun Y ↦ sh (Y, q.2)) c :=
    (h.contDiff_shift.differentiable (by simp) _).comp c
      (differentiableAt_id.prodMk (differentiableAt_const q.2))
  rw [show axisDir k n = (⟨k + n + p - ((p : ℕ) + 1), by omega⟩ : Fin (k + (n + 1))) from
      Fin.ext (show k + n - 1 = k + n + (p : ℕ) - ((p : ℕ) + 1) by omega),
    h.alongPoint_row hq p le_rfl (by omega), axisChord_apply hsh]
  simp [h.shift_axis, axisChord_const]

/-- The contracted points are injective in the coordinates. -/
theorem eq_of_alongPoint_eq {x x' : Fin (n + 1) → ℝ} {w : Fin (l + 1) → ℝ} {c t : ℝ}
    (hx : HoldsAxis p dom w c t (x p)) (hx' : HoldsAxis p dom w c t (x' p))
    (he : alongPoint p φ F c t (x, w) = alongPoint p φ F c t (x', w)) : x = x' := by
  have hp : x p = x' p := by
    have e := congrFun he (axisDir k n)
    rwa [h.alongPoint_axisDir hn (q := (x, w)) hx, h.alongPoint_axisDir hn (q := (x', w)) hx'] at e
  have hh := congrArg (horizontal k n) he
  simp only [alongPoint, hp] at hh
  have e : ∀ (a : Fin (k + n) → ℝ) (b : ℝ), horizontal k n (Fin.snoc a b) = a := fun a b ↦
    funext fun i ↦ by simp [horizontal]
  rw [e, e, add_right_inj, ← sub_eq_zero, ← map_sub] at hh
  have := h.eq_zero_of_horizontal hx'.shrunk hh ((h.isAxisFunction w).axis _ _ (by simp))
  rw [← single_add_axisCross p x, ← single_add_axisCross p x', hp, sub_eq_zero.1 this]

variable (hζ : ContDiff ℝ ∞ ζ) (hT : ContDiff ℝ ∞ T)
include hζ hT

omit hn hT in
/-- The core of the axis about the centres is open. -/
theorem isOpen_axisCore : IsOpen (starCore (axisDom p dom) ζ) :=
  isOpen_starCore (h.isOpen.preimage (((continuous_single p).comp continuous_fst).prodMk
    continuous_snd)) hζ.continuous

omit hn in
/-- The coordinates form an open set. -/
theorem isOpen_alongDom : IsOpen (alongDom p dom ζ T) :=
  (h.isOpen.preimage (((continuous_single p).comp ((continuous_apply p).comp continuous_fst))
    |>.prodMk continuous_snd)).inter ((h.isOpen_axisCore hζ).preimage
      (((hζ.continuous.comp continuous_snd).add ((hT.continuous.comp continuous_snd).smul
        (((continuous_apply p).comp continuous_fst).sub (hζ.continuous.comp continuous_snd)))
        ).prodMk continuous_snd))

omit hn hT in
/-- There the chord of the axis is the contraction of the axis. -/
theorem contractAbout_axisCurve {q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)}
    (hq : q ∈ alongDom p dom ζ T) :
    contractAbout (fun z : ℝ × (Fin (l + 1) → ℝ) ↦ axisCurve p φ z.2 z.1) ζ (T q.2)
        (q.1 p, q.2) =
      axisChord (axisCurve p φ q.2) (ζ q.2) (T q.2) (q.1 p) :=
  contractAbout_eq_axisChord (h.isOpen_axisCore hζ) hζ
    (fun _ hz _ ha ↦ shrinkPoint_mem_starCore hz ha)
    (h.contDiffOn_axisCurve.mono starCore_subset) (T q.2) (q.1 p) hq.2

omit hn in
/-- The points are smooth. -/
theorem contDiffOn_alongPoint :
    ContDiffOn ℝ ∞ (fun q ↦ alongPoint p φ F (ζ q.2) (T q.2) q) (alongDom p dom ζ T) := by
  have hX : ContDiff ℝ ∞ fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦ q.1 p :=
    (contDiff_apply ℝ ℝ p).comp contDiff_fst
  have hs : ContDiff ℝ ∞ fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
      shrinkPoint ζ (T q.2) (q.1 p, q.2) :=
    (hζ.comp contDiff_snd).add ((hT.comp contDiff_snd).smul (hX.sub (hζ.comp contDiff_snd)))
  have hsingle := contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin (n + 1) ↦ ℝ) ∞ p
  refine contDiffOn_pi.2 fun i ↦ ?_
  induction i using Fin.lastCases with
  | last =>
    simpa [alongPoint, contractHeight, shrinkPoint] using (contDiff_contractHeight (p := p)
      h.contDiff_height hζ (hT.comp contDiff_snd) contDiff_id).contDiffOn
  | cast i =>
    have h₁ : ContDiffOn ℝ ∞ (fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
        contractAbout (fun z : ℝ × (Fin (l + 1) → ℝ) ↦ axisCurve p φ z.2 z.1) ζ (T q.2)
          (q.1 p, q.2) i) (alongDom p dom ζ T) :=
      contDiffOn_pi.1 (contDiffOn_contractAbout (h.isOpen_axisCore hζ) hζ
        (fun _ hz _ ha ↦ shrinkPoint_mem_starCore hz ha)
        (h.contDiffOn_axisCurve.mono starCore_subset) (hT.comp contDiff_snd).contDiffOn
        (hX.prodMk contDiff_snd).contDiffOn fun q hq ↦ hq.2) i
    have h₂ := (contDiffOn_pi.1 (h.contDiffOn_horizontal.comp
      ((hsingle.comp hs).prodMk contDiff_snd).contDiffOn
        (fun q (hq : q ∈ alongDom p dom ζ T) ↦ hq.shrunk))) i
    have h₃ := (contDiffOn_pi.1 (h.contDiffOn_acrossPath.comp
      (((hsingle.comp hs).add ((axisCross p).contDiff.comp contDiff_fst)).prodMk
        (contDiff_snd.prodMk contDiff_const)).contDiffOn
      (fun q (hq : q ∈ alongDom p dom ζ T) ↦
        (⟨by simpa [shrinkPoint] using hq.shrunk,
          by simpa [axisScale_zero, shrinkPoint] using hq.shrunk⟩ :
          ((Pi.single p (shrinkPoint ζ (T q.2) (q.1 p, q.2)) + axisCross p q.1 : Fin (n + 1) → ℝ),
            q.2, (0 : ℝ)) ∈ blowDom p dom)))) i.castSucc
    refine (h₁.add (h₃.sub h₂)).congr fun q hq ↦ ?_
    simp only [alongPoint, Fin.snoc_castSucc, Pi.add_apply, h.contractAbout_axisCurve hζ hq]
    rw [h.fderiv_horizontal_cross]
    simp [horizontal, shrinkPoint]

/-- The points are an immersion of each member. -/
theorem injective_fderiv_alongPoint {q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)}
    (hq : q ∈ alongDom p dom ζ T) :
    Function.Injective (fderiv ℝ (fun x ↦ alongPoint p φ F (ζ q.2) (T q.2) (x, q.2)) q.1) := by
  obtain ⟨x, w⟩ := q
  have hO := h.isOpen_alongDom hζ hT (T := T)
  have hP : DifferentiableAt ℝ (fun y ↦ alongPoint p φ F (ζ w) (T w) (y, w)) x :=
    (((h.contDiffOn_alongPoint hζ hT).contDiffAt (hO.mem_nhds hq)).comp x
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have hvp : v p = 0 := by
    refine ((hasFDerivAt_pi'.1 hP.hasFDerivAt (axisDir k n)).unique
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) p).hasFDerivAt
        |>.congr_of_eventuallyEq ?_) |> fun e ↦ DFunLike.congr_fun e v).symm.trans
          (congrFun hv (axisDir k n))
    exact ((Continuous.prodMk_left _).continuousAt.eventually (hO.mem_nhds hq)).mono
      fun y hy ↦ h.alongPoint_axisDir hn (q := (y, w)) hy
  set X' := ζ w + T w • (x p - ζ w)
  set D := fderiv ℝ (fun y ↦ horizontal k n (φ (y, w))) (Pi.single p X')
  have hl : HasDerivAt (fun a : ℝ ↦ x + a • v) v 0 := hasDerivAt_add_smul _ _ _
  have h₁ : HasDerivAt (fun a : ℝ ↦ horizontal k n
      (alongPoint p φ F (ζ w) (T w) (x + a • v, w))) 0 0 := by
    have := (horizontal k n).hasFDerivAt.comp_hasDerivAt 0
      (hP.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp))
    rw [hv, map_zero] at this
    exact this
  have h₂ : HasDerivAt (fun a : ℝ ↦ axisChord (axisCurve p φ w) (ζ w) (T w) (x p) +
      (D (axisCross p x) + a • D v)) (D v) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (D v)).const_add (D (axisCross p x))).const_add
      (axisChord (axisCurve p φ w) (ζ w) (T w) (x p))
  have hD : D v = 0 := (h₂.congr_of_eventuallyEq (.of_forall fun a ↦ funext fun i ↦ by
    simp [alongPoint, horizontal, hvp, X', D, axisCross_eq_self p hvp])).unique h₁
  exact h.eq_zero_of_horizontal hq.shrunk hD ((h.isAxisFunction w).axis _ _ hvp)

/-- **The contracted chart.** -/
theorem along
    (hM : ∀ (y : Fin (k + (n + 1)) → ℝ) (s : ExtSimplex l), ((0 : Fin 0 → ℝ), y, s) ∈ M' ↔
      ∃ x, (x, s.1) ∈ alongDom p dom ζ T ∧ alongPoint p φ F (ζ s.1) (T s.1) (x, s.1) = y) :
    IsBirthChart p M' (alongDom p dom ζ T)
      (fun q ↦ alongPoint p φ F (ζ q.2) (T q.2) q)
      (fun q ↦ contractHeight p F ζ (T q.2) q) (contractShift sh ζ T) where
  isOpen := h.isOpen_alongDom hζ hT
  contDiffOn := h.contDiffOn_alongPoint hζ hT
  injective_fderiv q hq := h.injective_fderiv_alongPoint hn hζ hT hq
  injOn := fun ⟨x, w⟩ hq ⟨x', w'⟩ hq' he ↦ by
    obtain ⟨hφ, rfl : w = w'⟩ := Prod.mk.inj he
    exact Prod.ext (h.eq_of_alongPoint_eq hn hq hq' hφ) rfl
  mem_iff := hM
  contDiff_height := contDiff_contractHeight h.contDiff_height hζ (hT.comp contDiff_snd)
    contDiff_id
  isAxisFunction w := isAxisFunction_contractHeight h.contDiff_height (h.isAxisFunction w) (T w)
  contDiff_shift := contDiffOn_univ.1 (contDiffOn_contractAbout isOpen_univ hζ
    (fun _ _ _ _ ↦ mem_univ _) h.contDiff_shift.contDiffOn (hT.comp contDiff_snd).contDiffOn
    contDiffOn_id fun _ _ ↦ mem_univ _)
  shift_axis z := by
    rw [contractShift, contractAbout_eq_axisChord isOpen_univ hζ (fun _ _ _ _ ↦ mem_univ _)
      h.contDiff_shift.contDiffOn _ _ (mem_univ _),
      axisChord_apply (a := fun Y ↦ sh (Y, z.2))
        ((h.contDiff_shift.differentiable (by simp) _).comp _
        (differentiableAt_id.prodMk (differentiableAt_const z.2)))]
    simp [h.shift_axis, axisChord_const]
  last_eq _ _ := by simp [alongPoint, contractHeight, shrinkPoint]
  row_eq q hq i hi hi' := (h.alongPoint_row hq i hi hi').trans (by
    rw [contractShift, contractAbout_eq_axisChord isOpen_univ hζ (fun _ _ _ _ ↦ mem_univ _)
      h.contDiff_shift.contDiffOn _ _ (mem_univ _)])

end IsBirthChart

end TangleGeneral.Higher
