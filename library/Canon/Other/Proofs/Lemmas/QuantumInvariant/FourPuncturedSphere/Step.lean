import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.Turn
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.Moves
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.Pushes

/-!
# A half turn below or above a state

Four strands capped by a state may be turned above: what lies below the state gets turned by half
a turn and a crossing appears between two strands, which is resolved into the two states. Turned
about the first axis the same holds for a state below.

## Main definitions

* `Canon.FourPuncturedSphere.topPart`: the part of a closure above the window;
* `Canon.FourPuncturedSphere.flatTurn`: the half turn motion at all heights.

## Main results

* `Canon.FourPuncturedSphere.exists_step_top`, `Canon.FourPuncturedSphere.exists_step_bottom`.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology ComplexConjugate

namespace Canon.FourPuncturedSphere

open Skein Skein.PlanePicture Skein.FrameParity
open SpaceBracket (push moved support_moved isIsotopic_moved)

/-- The half turn motion run for the same time at all heights. -/
def flatTurn (c t : ℝ) : AmbientIsotopy := heightTurn c (fun _ => t) contDiff_const

/-- The end of the motion keeps the heights. -/
theorem heightTurn_apply_two {c : ℝ} {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (p : E3) :
    (heightTurn c τ hτ).toFun 1 p 2 = p 2 := by
  rw [heightTurn_one_apply, pictureEquiv_apply]
  simp

/-- The half turn motion commutes with vertical translations. -/
theorem push_flatTurn_lifting (c t a : ℝ) (p : TangentBundle (𝓡 3) E3) :
    push (flatTurn c t) (push (lifting a) p) = push (lifting a) (push (flatTurn c t) p) := by
  refine push_push_eq (funext fun x => ?_) p
  simp only [comp_apply, lifting_toFun_one, flatTurn, heightTurn_one_apply]
  have h : planeCoord (x + upward a) = planeCoord x := by
    apply Complex.ext <;> simp [planeCoord_apply, upward]
  rw [h]
  ext k
  fin_cases k <;> simp [upward]

/-- The half turn about the first axis reverses the motion. -/
theorem push_flatTurn_flipPoint (c t : ℝ) (p : TangentBundle (𝓡 3) E3) :
    push (flatTurn c t) (flipPoint p) = flipPoint (push (flatTurn c (-t)) p) := by
  rw [flipPoint, flipPoint, push_negPoint]
  refine congrArg negPoint (push_push_eq (funext fun x => ?_) p)
  simp only [comp_apply, flipping_toFun_one, flatTurn, heightTurn_one_apply]
  have h : planeCoord (!₂[x 0, -x 1, -x 2] : E3) = conj (planeCoord x) := by
    apply Complex.ext <;> simp [planeCoord_apply]
  rw [h, turnPath_conj]
  ext k
  fin_cases k <;> simp

/-- Below the caps a state is four vertical lines. -/
theorem mem_upperState_of_lt {i : Fin 2} {w : ℂ} (hw : w.im < 2) :
    w ∈ upperState i ↔ w.re ∈ ({-1, 0, 1, 2} : Set ℝ) := by
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  have h5 : (0 : ℝ) ≤ 5 := by norm_num
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · intro h
    have : ∀ {c k h : ℝ}, 0 < k → 3 ≤ h → w ∈ range (cap c k h) →
        w.re = c + k / 2 ∨ w.re = c - k / 2 := fun hk hh hm => by
      rcases (mem_range_cap_iff (by linarith)).1 hm with h' | h'
      · linarith [(capTop_bounds hk h').2.2.1]
      · exact h'.1
    fin_cases i
    · change w ∈ upperState 0 at h
      rw [upperState_zero] at h
      rcases h with h | h <;>
        rcases this (by norm_num) (by norm_num) h with e | e <;> norm_num [e]
    · change w ∈ upperState 1 at h
      rw [upperState_one] at h
      rcases h with h | h <;>
        rcases this (by norm_num) (by norm_num) h with e | e <;> norm_num [e]
  · intro h
    fin_cases i
    · show w ∈ upperState 0
      rw [upperState_zero, mem_union, mem_range_cap_iff h3, mem_range_cap_iff h3]
      rcases h with e | e | e | e <;> norm_num [e] <;>
        first | exact .inl (.inr (by linarith)) | exact .inr (.inr (by linarith))
    · show w ∈ upperState 1
      rw [upperState_one, mem_union, mem_range_cap_iff h3, mem_range_cap_iff h5]
      rcases h with e | e | e | e <;> norm_num [e] <;>
        first | exact .inl (.inr (by linarith)) | exact .inr (.inr (by linarith))

/-- In the window of a crossing a state is the straight pair. -/
theorem upperState_inter_window (d i : Fin 2) :
    upperState i ∩ upperRegion ∩ window (capCentre d 0) =
      straightPair (capCentre d 0) ∩ window (capCentre d 0) := by
  ext w
  simp only [mem_inter_iff]
  refine and_congr_left fun hw => ?_
  obtain ⟨a, b, e, f⟩ := mem_window.1 hw
  rw [mem_upperState_of_lt b, and_iff_left (show w ∈ upperRegion from a)]
  simp only [mem_insert_iff, mem_singleton_iff, straightPair, mem_ofPred_eq]
  fin_cases d <;> simp [capCentre] at e f ⊢ <;> constructor <;> intro h <;>
    casesm* _ ∨ _ <;> first | linarith | (norm_num [*])

variable {S : Type*} [CommRing S] {A : Sˣ}

/-- A state turned at the height zero: the crossing is resolved. -/
theorem exists_step (d i : Fin 2) {R : Set (TangentBundle (𝓡 3) E3)}
    (hR : ∀ x ∈ R, x.proj 2 ≤ -2) {L : FramedLink (𝓡 3) E3}
    (hL : L.support = R ∪ framedPoint '' (upperState i ∩ upperRegion)) :
    ∃ Ld Li : FramedLink (𝓡 3) E3,
      Ld.support = push (flatTurn (capCentre d 0) (1 / 2)) '' R ∪
          framedPoint '' (upperState d ∩ upperRegion) ∧
      Li.support = push (flatTurn (capCentre d 0) (1 / 2)) '' R ∪
          framedPoint '' (upperState i ∩ upperRegion) ∧
      SkeinModule.mk (standardOrientation 3) S A L =
        ((A : S) * if i = d then -((A : S) ^ 2 + (↑A⁻¹ : S) ^ 2) else 1) •
            SkeinModule.mk (standardOrientation 3) S A Ld +
          (↑A⁻¹ : S) • SkeinModule.mk (standardOrientation 3) S A Li := by
  set c := capCentre d 0 with hc
  set Q := push (flatTurn c (1 / 2)) '' R
  set X := upperState i ∩ upperRegion with hX
  have hQ : ∀ p ∈ Q, 2 ≤ |p.proj 2| := by
    rintro _ ⟨p, hp, rfl⟩
    rw [SpaceBracket.proj_push, flatTurn, heightTurn_apply_two]
    exact le_abs.2 (.inr (by linarith [hR p hp]))
  have hXW : X ∩ window c = straightPair c ∩ window c := by
    rw [hX, hc]; exact upperState_inter_window d i
  have hout : ∀ w ∈ X \ window c,
      push (heightTurn c crossTime contDiff_crossTime) (framedPoint w) = framedPoint w := by
    rintro w ⟨hw, hn⟩
    rcases lt_or_ge w.im 2 with hlt | hge
    · refine push_heightTurn_of_far _ ?_
      have h1 : 3 / 2 ≤ |w.re - c| := not_lt.1 fun h =>
        hn ⟨abs_lt.2 ⟨hw.2, hlt⟩, h⟩
      rw [show planeCoord (framedPoint w).proj - (c : ℂ) = ((w.re - c : ℝ) : ℂ) by
        apply Complex.ext <;> simp [planeCoord_apply, spacePoint], Complex.norm_real,
        Real.norm_eq_abs]
      linarith
    · refine push_heightTurn_of_zero _ ?_
      have h : (framedPoint w).proj 2 = w.im := by simp [spacePoint]
      rw [h]
      filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < w.im by linarith)] with z hz
      exact crossTime_of_ge (le_of_lt hz)
  have hwin : push (heightTurn c crossTime contDiff_crossTime) '' (framedPoint '' (X ∩ window c)) =
      crossedStrands c := by
    rw [hXW, image_image, crossedStrands]
    ext p
    constructor
    · rintro ⟨w, ⟨hw, h1, -⟩, rfl⟩
      obtain ⟨side, e⟩ : ∃ side, w = ⟨c + cond side (1 / 2) (-(1 / 2)), w.im⟩ := by
        rcases hw with h | h
        · exact ⟨true, Complex.ext h rfl⟩
        · exact ⟨false, Complex.ext (h.trans (sub_eq_add_neg _ _)) rfl⟩
      rw [e]
      show push _ (framedPoint _) ∈ _
      rw [push_crossTurn_straight]
      exact mem_iUnion.2 ⟨side, w.im, abs_lt.1 h1, rfl⟩
    · intro hp
      obtain ⟨side, z, hz, rfl⟩ := mem_iUnion.1 hp
      refine ⟨⟨c + cond side (1 / 2) (-(1 / 2)), z⟩, ⟨?_, abs_lt.2 hz, ?_⟩,
        push_crossTurn_straight c side z⟩
      · cases side <;> simp [straightPair, sub_eq_add_neg]
      · cases side <;> simp <;> norm_num
  have hlow : push (heightTurn c crossTime contDiff_crossTime) '' R = Q :=
      image_congr fun p hp => by
    refine push_heightTurn_congr _ _ ?_
    filter_upwards [Iio_mem_nhds (show p.proj 2 < -(1 / 2) by linarith [hR p hp])] with z hz
    exact crossTime_of_le (le_of_lt hz)
  set L' := moved (heightTurn c crossTime contDiff_crossTime) L
  have hL' : L'.support = Q ∪ framedPoint '' (X \ window c) ∪ crossedStrands c := by
    rw [support_moved, hL, image_union, hlow, union_assoc]
    congr 1
    conv_lhs => rw [← sdiff_union_inter X (window c), image_union, image_union, hwin]
    congr 1
    rw [image_image]
    exact image_congr hout
  obtain ⟨LA, LB, hA, hB, hmk⟩ :=
    exists_crossing_resolution (R := S) (A := A) c hQ hXW hL'
  obtain ⟨Ld, hd, hsm⟩ := exists_smoothed_state (A := A) d i (R := Q)
    (by
      rintro _ ⟨p, hp, rfl⟩
      rw [SpaceBracket.proj_push, flatTurn, heightTurn_apply_two]
      exact hR p hp) (L := LA) hA
  refine ⟨Ld, LB, hd, hB, ?_⟩
  rw [SkeinModule.mk_eq_mk_of_isIsotopic (isIsotopic_moved
    (heightTurn c crossTime contDiff_crossTime) L), hmk, hsm, smul_smul]

/-- The part of a closure above its window, in coordinates centred in the middle. -/
def topPart (i : Fin 2) : Set ℂ :=
  (fun w => w + ((4 : ℝ) : ℂ) * Complex.I) '' (upperState i ∩ upperRegion)

/-- The translated framed picture. -/
theorem push_lifting_image (a : ℝ) (W : Set ℂ) :
    push (lifting a) '' (framedPoint '' W) =
      framedPoint '' ((fun w => w + (a : ℂ) * Complex.I) '' W) := by
  rw [image_image, image_image]
  exact image_congr fun w _ => push_lifting_framedPoint a w

/-- **A half turn below a state.** -/
theorem exists_step_top (d i : Fin 2) {R : Set (TangentBundle (𝓡 3) E3)}
    (hR : ∀ x ∈ R, x.proj 2 ≤ 2) {L : FramedLink (𝓡 3) E3}
    (hL : L.support = R ∪ framedPoint '' topPart i) :
    ∃ Ld Li : FramedLink (𝓡 3) E3,
      Ld.support = push (flatTurn (capCentre d 0) (1 / 2)) '' R ∪ framedPoint '' topPart d ∧
      Li.support = push (flatTurn (capCentre d 0) (1 / 2)) '' R ∪ framedPoint '' topPart i ∧
      SkeinModule.mk (standardOrientation 3) S A L =
        ((A : S) * if i = d then -((A : S) ^ 2 + (↑A⁻¹ : S) ^ 2) else 1) •
            SkeinModule.mk (standardOrientation 3) S A Ld +
          (↑A⁻¹ : S) • SkeinModule.mk (standardOrientation 3) S A Li := by
  have hback : ∀ p : TangentBundle (𝓡 3) E3, push (lifting 4) (push (lifting (-4)) p) = p :=
    fun p => by
      rw [push_lifting, push_lifting]
      refine TotalSpace.ext ?_ HEq.rfl
      show p.proj + upward (-4) + upward 4 = p.proj
      ext k
      fin_cases k <;> simp [upward]
  obtain ⟨Ld, Li, hd, hi, hmk⟩ := exists_step (A := A) d i (R := push (lifting (-4)) '' R)
    (by
      rintro _ ⟨p, hp, rfl⟩
      rw [push_lifting]
      simp [upward]
      linarith [hR p hp]) (L := moved (lifting (-4)) L)
    (by
      rw [support_moved, hL, image_union, push_lifting_image, topPart, image_image]
      congr 1
      rw [image_image]
      refine image_congr fun w _ => congrArg framedPoint ?_
      push_cast
      ring)
  have hcomm : push (lifting 4) '' (push (flatTurn (capCentre d 0) (1 / 2)) ''
      (push (lifting (-4)) '' R)) = push (flatTurn (capCentre d 0) (1 / 2)) '' R := by
    rw [image_image, image_image]
    exact image_congr fun p _ => by rw [← push_flatTurn_lifting, hback]
  refine ⟨moved (lifting 4) Ld, moved (lifting 4) Li, ?_, ?_, ?_⟩
  · rw [support_moved, hd, image_union, hcomm, push_lifting_image, topPart]
  · rw [support_moved, hi, image_union, hcomm, push_lifting_image, topPart]
  · rw [SkeinModule.mk_eq_mk_of_isIsotopic (isIsotopic_moved (lifting (-4)) L), hmk,
      SkeinModule.mk_eq_mk_of_isIsotopic (isIsotopic_moved (lifting 4) Ld),
      SkeinModule.mk_eq_mk_of_isIsotopic (isIsotopic_moved (lifting 4) Li)]

/-- The framed part below, seen after a half turn about the first axis. -/
theorem flipPoint_image (W : Set ℂ) :
    flipPoint '' (framedPoint '' W) = framedPoint '' (conj '' W) := by
  rw [image_image, image_image]
  exact image_congr fun w _ => flipPoint_framedPoint w

/-- **A half turn above a state below.** -/
theorem exists_step_bottom (d j : Fin 2) {R : Set (TangentBundle (𝓡 3) E3)}
    (hR : ∀ x ∈ R, -2 ≤ x.proj 2) {L : FramedLink (𝓡 3) E3}
    (hL : L.support = R ∪ framedPoint '' (conj '' topPart j)) :
    ∃ Ld Lj : FramedLink (𝓡 3) E3,
      Ld.support = push (flatTurn (capCentre d 0) (-(1 / 2))) '' R ∪
          framedPoint '' (conj '' topPart d) ∧
      Lj.support = push (flatTurn (capCentre d 0) (-(1 / 2))) '' R ∪
          framedPoint '' (conj '' topPart j) ∧
      SkeinModule.mk (standardOrientation 3) S A L =
        ((A : S) * if j = d then -((A : S) ^ 2 + (↑A⁻¹ : S) ^ 2) else 1) •
            SkeinModule.mk (standardOrientation 3) S A Ld +
          (↑A⁻¹ : S) • SkeinModule.mk (standardOrientation 3) S A Lj := by
  obtain ⟨L₁, h₁, iso₁⟩ := exists_isIsotopic_flip L
  obtain ⟨Ld, Lj, hd, hj, hmk⟩ := exists_step_top (A := A) d j (R := flipPoint '' R)
    (by
      rintro _ ⟨p, hp, rfl⟩
      rw [proj_flipPoint]
      simp
      linarith [hR p hp]) (L := L₁)
    (by
      rw [h₁, hL, image_union, flipPoint_image, image_image, image_image]
      simp)
  obtain ⟨Ld', hd', iso₂⟩ := exists_isIsotopic_flip Ld
  obtain ⟨Lj', hj', iso₃⟩ := exists_isIsotopic_flip Lj
  have hcomm : flipPoint '' (push (flatTurn (capCentre d 0) (1 / 2)) '' (flipPoint '' R)) =
      push (flatTurn (capCentre d 0) (-(1 / 2))) '' R := by
    rw [image_image, image_image]
    exact image_congr fun p _ => by rw [push_flatTurn_flipPoint, flipPoint_flipPoint]
  refine ⟨Ld', Lj', ?_, ?_, ?_⟩
  · rw [hd', hd, image_union, hcomm, flipPoint_image]
  · rw [hj', hj, image_union, hcomm, flipPoint_image]
  · rw [SkeinModule.mk_eq_mk_of_isIsotopic iso₁, hmk,
      SkeinModule.mk_eq_mk_of_isIsotopic iso₂, SkeinModule.mk_eq_mk_of_isIsotopic iso₃]

end Canon.FourPuncturedSphere

end
