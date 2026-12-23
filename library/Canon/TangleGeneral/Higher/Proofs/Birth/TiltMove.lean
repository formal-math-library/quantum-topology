import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenStage
import Canon.TangleGeneral.Higher.Proofs.Birth.MoveOfCoordinates
import Canon.TangleGeneral.Higher.Proofs.Birth.TiltRoom
import Canon.TangleGeneral.Higher.Proofs.Birth.TriangularCut

/-!
# The isotopy which tilts the profile of a birth

The last time goes to the one flattened by a multiple of the room of the tilt, plus the rise of
the tilt at the axis coordinate.  This is an isotopy of the positions, triangular in the axis
coordinate and the last time.  Where the span of the axis is inside that of the tilt it pulls the
boxes inside the old ones back into the old ones, so it keeps all cuts before the last.

## Main definitions

* `TangleGeneral.Higher.tiltStage`: the time of the tilt at a stage.
* `TangleGeneral.Higher.tiltRise`: the rise of the last time.
* `TangleGeneral.Higher.IsTiltRoom.tiltAmbient`: the isotopy.

## Main results

* `TangleGeneral.Higher.IsTiltRoom.pullback_tiltAmbient_last`: how it pulls back.
* `TangleGeneral.Higher.IsTiltRoom.pullback_tiltAmbient_mem`: boxes go into boxes.
* `TangleGeneral.Higher.IsTiltRoom.isCutInto_tiltAmbient`: cuts are kept off the last direction.
-/

open Set HigherBord Function
open TangleGeneral.Generation (AmbientMove)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {d l : ℕ} {ax last : Fin d} {T : (Fin (l + 1) → ℝ) → ℝ}
  {g : ℝ × (Fin (l + 1) → ℝ) → ℝ} {P Q A B bot top : (Fin (l + 1) → ℝ) → ℝ}

/-- The time of the tilt at a stage: that at a parameter, smoothly started. -/
def tiltStage (T : (Fin (l + 1) → ℝ) → ℝ) (w : (Fin (l + 1) → ℝ) × ℝ) : ℝ :=
  Real.smoothTransition (w.2 * T w.1)

/-- The rise of the last time at a stage. -/
def tiltRise (ax : Fin d) (g : ℝ × (Fin (l + 1) → ℝ) → ℝ) (P Q : (Fin (l + 1) → ℝ) → ℝ)
    (T : (Fin (l + 1) → ℝ) → ℝ) (q : (Fin d → ℝ) × ((Fin (l + 1) → ℝ) × ℝ)) : ℝ :=
  tiltStage T q.2 * (spanTiltRate g P Q q.2.1 * (q.1 ax - spanInflection g q.2.1))

/-- The flattening at a stage. -/
def tiltFactor (g : ℝ × (Fin (l + 1) → ℝ) → ℝ) (P Q A B bot top : (Fin (l + 1) → ℝ) → ℝ)
    (T : (Fin (l + 1) → ℝ) → ℝ) (w : (Fin (l + 1) → ℝ) × ℝ) : ℝ :=
  tiltStage T w * tiltFlattening g P Q A B bot top w.1

/-- The rise only sees the axis coordinate. -/
theorem tiltRise_congr {y y' : Fin d → ℝ} {w : (Fin (l + 1) → ℝ) × ℝ} (h : y ax = y' ax) :
    tiltRise ax g P Q T (y, w) = tiltRise ax g P Q T (y', w) := by
  simp [tiltRise, h]

/-- The tilted positions. -/
def tiltCoords (ax last : Fin d) (g : ℝ × (Fin (l + 1) → ℝ) → ℝ)
    (P Q A B bot top : (Fin (l + 1) → ℝ) → ℝ) (T : (Fin (l + 1) → ℝ) → ℝ)
    (q : (Fin d → ℝ) × ((Fin (l + 1) → ℝ) × ℝ)) : Fin d → ℝ :=
  flattenMove ax last (fun z ↦ g (z.1, z.2.1)) (tiltFactor g P Q A B bot top T) q +
    Pi.single last (tiltRise ax g P Q T q)

/-- The positions before the tilt. -/
def untiltCoords (ax last : Fin d) (g : ℝ × (Fin (l + 1) → ℝ) → ℝ)
    (P Q A B bot top : (Fin (l + 1) → ℝ) → ℝ) (T : (Fin (l + 1) → ℝ) → ℝ)
    (q : (Fin d → ℝ) × ((Fin (l + 1) → ℝ) × ℝ)) : Fin d → ℝ :=
  unflattenMove ax last (fun z ↦ g (z.1, z.2.1)) (tiltFactor g P Q A B bot top T)
    (q.1 - Pi.single last (tiltRise ax g P Q T q), q.2)

namespace IsTiltRoom

variable (h : IsTiltRoom g P Q A B bot top)
include h

/-- The flattening at a stage is not negative. -/
theorem tiltFactor_nonneg (T : (Fin (l + 1) → ℝ) → ℝ) (w : (Fin (l + 1) → ℝ) × ℝ) :
    0 ≤ tiltFactor g P Q A B bot top T w :=
  mul_nonneg (Real.smoothTransition.nonneg _) (h.tiltFlattening_nonneg _)

/-- The stages are smooth. -/
theorem contDiff_tiltRise (hT : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (tiltRise ax g P Q T) ∧ ContDiff ℝ ∞ (tiltFactor g P Q A B bot top T) := by
  have hw : ContDiff ℝ ∞ fun w : (Fin (l + 1) → ℝ) × ℝ ↦ tiltStage T w :=
    Real.smoothTransition.contDiff.comp (contDiff_snd.mul (hT.comp contDiff_fst))
  refine ⟨?_, hw.mul (h.contDiff_tiltFlattening.comp contDiff_fst)⟩
  have hp : ContDiff ℝ ∞ fun q : (Fin d → ℝ) × ((Fin (l + 1) → ℝ) × ℝ) ↦ q.2.1 :=
    contDiff_fst.comp contDiff_snd
  refine (hw.comp contDiff_snd).mul ?_
  convert ((h.contDiff_spanTiltRate.comp hp).mul ((contDiff_apply ℝ ℝ ax).comp contDiff_fst)).sub
    ((h.contDiff_spanTiltRate_mul (F := Prod.snd) contDiff_snd).comp hp) using 1
  funext q
  simp only [Function.comp_apply]
  ring

/-- The tilted positions are smooth. -/
theorem contDiff_tiltCoords (hT : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (tiltCoords ax last g P Q A B bot top T) :=
  (contDiff_flattenMove (h.smooth.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
    (h.contDiff_tiltRise (ax := ax) hT).2).add
      ((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin d ↦ ℝ) ∞ last).comp
        (h.contDiff_tiltRise hT).1)

/-- The positions before the tilt are smooth. -/
theorem contDiff_untiltCoords (hT : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (untiltCoords ax last g P Q A B bot top T) := by
  obtain ⟨hr, ha⟩ := h.contDiff_tiltRise (ax := ax) hT
  have hc : ∀ i, ContDiff ℝ ∞ fun q : (Fin d → ℝ) × ((Fin (l + 1) → ℝ) × ℝ) ↦
      (q.1 - (Pi.single last (tiltRise ax g P Q T q) : Fin d → ℝ)) i := fun i ↦
    (contDiff_apply ℝ ℝ i).comp (contDiff_fst.sub
      ((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin d ↦ ℝ) ∞ last).comp hr))
  have ha' := ha.comp (contDiff_snd (E := Fin d → ℝ))
  refine contDiff_pi.2 fun i ↦ ?_
  obtain rfl | hi := eq_or_ne i last
  · simp only [untiltCoords, unflattenMove, update_self]
    exact ((hc i).add (ha'.mul (h.smooth.comp ((hc ax).prodMk
      (contDiff_fst.comp contDiff_snd))))).div (contDiff_const.add ha') fun q ↦
        (add_pos_of_pos_of_nonneg one_pos (h.tiltFactor_nonneg T q.2)).ne'
  · simpa [untiltCoords, unflattenMove, hi] using hc i

/-- **The tilt as an isotopy.** -/
def tiltAmbient (hne : ax ≠ last) (hT : ContDiff ℝ ∞ T) : AmbientMove 0 d l :=
  AmbientMove.ofCoordinates (tiltCoords ax last g P Q A B bot top T)
    (untiltCoords ax last g P Q A B bot top T) (h.contDiff_tiltCoords hT)
    (h.contDiff_untiltCoords hT)
    (fun y w ↦ by
      have e : tiltRise ax g P Q T (tiltCoords ax last g P Q A B bot top T (y, w), w) =
          tiltRise ax g P Q T (y, w) :=
        tiltRise_congr (by simp [tiltCoords, flattenMove, hne])
      simp only [untiltCoords, e]
      simp only [tiltCoords, add_sub_cancel_right]
      exact unflattenMove_flattenMove hne (h.tiltFactor_nonneg T w))
    (fun y w ↦ by
      have e : tiltRise ax g P Q T (untiltCoords ax last g P Q A B bot top T (y, w), w) =
          tiltRise ax g P Q T (y, w) :=
        tiltRise_congr (by simp [untiltCoords, unflattenMove, hne])
      simp only [tiltCoords, e]
      simp only [untiltCoords, flattenMove_unflattenMove hne (h.tiltFactor_nonneg T w),
        sub_add_cancel])
    fun y w ↦ by
      simp [untiltCoords, unflattenMove, tiltRise, tiltFactor, tiltStage,
        Real.smoothTransition.zero]

/-- It moves the last coordinate alone. -/
theorem pullback_tiltAmbient_of_ne (hne : ax ≠ last) (hT : ContDiff ℝ ∞ T) (x : Total 0 d l)
    {i : Fin d} (hi : i ≠ last) : ((h.tiltAmbient hne hT).pullback x).2.1 i = x.2.1 i := by
  rw [tiltAmbient, AmbientMove.pullback_ofCoordinates]
  simp [untiltCoords, unflattenMove, hi]

/-- **How it pulls back** the last coordinate. -/
theorem pullback_tiltAmbient_last (hne : ax ≠ last) (hT : ContDiff ℝ ∞ T) (x : Total 0 d l) :
    (1 + tiltFactor g P Q A B bot top T (x.2.2.1, 1)) *
        ((h.tiltAmbient hne hT).pullback x).2.1 last =
      x.2.1 last - tiltRise ax g P Q T (x.2.1, (x.2.2.1, 1)) +
        tiltFactor g P Q A B bot top T (x.2.2.1, 1) * g (x.2.1 ax, x.2.2.1) := by
  rw [tiltAmbient, AmbientMove.pullback_ofCoordinates]
  have := (add_pos_of_pos_of_nonneg one_pos (h.tiltFactor_nonneg T (x.2.2.1, 1))).ne'
  simp only [untiltCoords, unflattenMove, update_self, Pi.sub_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne hne, sub_zero]
  field_simp

variable {K K' : Fin d → ℕ} {I : ∀ i, IntSimplex (K i) l} {J : ∀ i, IntSimplex (K' i) l}

/-- **Boxes inside the old ones go into the old ones**, when their span of the axis is inside that
of the tilt and its levels are inside the old ones. -/
theorem pullback_tiltAmbient_mem (hne : ax ≠ last) (hT : ContDiff ℝ ∞ T)
    (hJI : boxFamily J ⊆ boxFamily I)
    (hspan : ∀ s : ExtSimplex l,
      Ioo ((J ax).a 0 s) ((J ax).b (Fin.last _) s) ⊆ Icc (A s.1) (B s.1))
    (hbot : ∀ s : ExtSimplex l, (I last).a 0 s ≤ bot s.1)
    (htop : ∀ s : ExtSimplex l, top s.1 ≤ (I last).b (Fin.last _) s)
    (x : Total 0 d l) (hx : x.2 ∈ boxFamily J) :
    ((h.tiltAmbient hne hT).pullback x).2 ∈ boxFamily I := by
  intro i
  have hs : ((h.tiltAmbient hne hT).pullback x).2.2 = x.2.2 := rfl
  obtain rfl | hi := eq_or_ne i last
  · obtain ⟨h₁, h₂⟩ := hJI hx i
    have hX := hspan x.2.2 (mem_Ioo.2 (hx ax))
    obtain ⟨g₁, g₂⟩ := h.value_mem_levels hX
    obtain ⟨r₁, r₂⟩ := h.abs_rise_le hX
    have hτ := Real.smoothTransition.nonneg (1 * T x.2.2.1)
    have ha := h.tiltFactor_nonneg T (x.2.2.1, 1)
    have e := h.pullback_tiltAmbient_last hne hT x
    have q₁ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans r₁) hτ
    have q₂ := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans r₂) hτ
    have b₁ := hbot x.2.2
    have b₂ := htop x.2.2
    simp only [tiltRise, tiltFactor, tiltStage] at e ha
    rw [hs]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left b₁ ha, mul_le_mul_of_nonneg_left b₂ ha]
  · rw [hs, h.pullback_tiltAmbient_of_ne hne hT x hi]
    exact hJI hx i

/-- **The tilt keeps cuts inside the old intervals** in the directions before the last, all of
whose later coordinates include both the axis and the height; the last is left to the levels. -/
theorem isCutInto_tiltAmbient (hne : ax ≠ last) (hT : ContDiff ℝ ∞ T) {n : ℕ}
    {ρ : PBordSimplex 0 n d K l} (hlast : ∀ i, i ≤ last) (hax : ∀ i, i ≠ last → i ≤ ax)
    (hold : ∀ i, i ≠ last → ∀ j, ∀ x : Total 0 d l, x.2 ∈ boxFamily J →
      (h.tiltAmbient hne hT).pullback x ∈ ρ.M → (J i).a j x.2.2 ≤ x.2.1 i →
      x.2.1 i ≤ (J i).b j x.2.2 → IsSubmersiveOnAt (n + l) (Total.toAmbient '' ρ.M)
        (cutProj 0 d l i) (Submodule.prod ⊤ (simplexDirection l))
          ((h.tiltAmbient hne hT).pullback x).toAmbient)
    (hend : ∀ j, ∀ x : Total 0 d l, (h.tiltAmbient hne hT).pullback x ∈ ρ.M →
      x.2 ∈ boxFamily J → (J last).a j x.2.2 ≤ x.2.1 last → x.2.1 last ≤ (J last).b j x.2.2 →
      IsSubmersiveOnAt (n + l)
        (Total.toAmbient '' ((h.tiltAmbient hne hT).pullback ⁻¹' ρ.M)) (cutProj 0 d l last)
        (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient) :
    (h.tiltAmbient hne hT).IsCutInto ρ J := by
  intro i j x hx hbox h₁ h₂
  obtain rfl | hi := eq_or_ne i last
  · exact hend j x hx hbox h₁ h₂
  have hco := fun (y : Total 0 d l) (a : Fin d) (ha : a ≠ last) ↦
    h.pullback_tiltAmbient_of_ne hne hT y ha
  refine AmbientMove.isSubmersiveOnAt_cutProj_pullback _ ρ (fun y y' hyy' ↦ ?_)
    (hold i hi j x hbox hx h₁ h₂)
  have key : y.2.1 ax = y'.2.1 ax → (y.2.1 last = y'.2.1 last ↔
      ((h.tiltAmbient hne hT).pullback y).2.1 last =
        ((h.tiltAmbient hne hT).pullback y').2.1 last) := fun hX ↦ by
    have e := h.pullback_tiltAmbient_last hne hT y
    have e' := h.pullback_tiltAmbient_last hne hT y'
    rw [hyy', hX, tiltRise_congr (y := y.2.1) (y' := y'.2.1) hX] at e
    have hpos := add_pos_of_pos_of_nonneg one_pos (h.tiltFactor_nonneg T (y'.2.2.1, 1))
    refine ⟨fun he ↦ mul_left_cancel₀ hpos.ne' ?_, fun he ↦ ?_⟩
    · rw [e, e', he]
    · rw [he] at e
      linarith
  constructor <;> intro hyp a ha
  · obtain rfl | ha' := eq_or_ne a last
    · exact (key (hyp ax (hax i hi))).1 (hyp a ha)
    · rw [hco y a ha', hco y' a ha', hyp a ha]
  · have hX := hyp ax (hax i hi)
    rw [hco y ax hne, hco y' ax hne] at hX
    obtain rfl | ha' := eq_or_ne a last
    · exact (key hX).2 (hyp a ha)
    · rw [← hco y a ha', ← hco y' a ha', hyp a ha]

end IsTiltRoom

end TangleGeneral.Higher
