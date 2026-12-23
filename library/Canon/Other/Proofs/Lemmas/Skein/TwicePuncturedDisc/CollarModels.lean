import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.CollarMap
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.KinkIsotopy

/-!
# Curves of the collar deformed inside the inner tube

Inside the inner tube, beside any link outside it, the longitude and the two diagonals of a small
torus are round circles of radius `3` with vertical and with turning framing, the meridian is a
small upright circle, and squeezing the disc into the tube keeps the circles of radius `3`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Function

namespace Canon.Skein.TwicePuncturedDisc

open Skein.Torus

/-- The inner tube in the thickened disc. -/
def innerPart : Set (twicePuncturedDisc × openUnitInterval) := spaceToDisc '' innerTube

/-- The round circle of radius `3` at the middle height. -/
def roundPoint (t : ℝ) : (ℝ × ℝ) × ℝ := ((3 * cos (2 * π * t), 3 * sin (2 * π * t)), 1 / 2)

/-- The framing of the round circle with radial part `A` and vertical part `B`. -/
def roundFrame (A B : ℝ → ℝ) (t : ℝ) : (ℝ × ℝ) × ℝ :=
  ((A t * cos (2 * π * t), A t * sin (2 * π * t)), B t)

lemma twistedCircle_eq (σ t : ℝ) :
    (twistedCircle σ t).1 = roundPoint t ∧
      (twistedCircle σ t).2 = roundFrame (fun s => σ * cos (2 * π * s))
        (fun s => sin (2 * π * s)) t := by
  simp [twistedCircle, roundPoint, roundFrame]
  constructor <;> ring

lemma hasDerivAt_roundPoint (t : ℝ) : HasDerivAt roundPoint
    ((3 * (-(2 * π) * sin (2 * π * t)), 3 * (2 * π * cos (2 * π * t))), 0) t :=
  (((hasDerivAt_cos_two_pi_mul t).const_mul 3).prodMk
    ((hasDerivAt_sin_two_pi_mul t).const_mul 3)).prodMk (hasDerivAt_const t _)

lemma axisSq_roundPoint (t : ℝ) : axisSq (roundPoint t) = 9 := by
  simp only [axisSq, roundPoint]
  linear_combination 9 * sin_sq_add_cos_sq (2 * π * t)

lemma roundPoint_mem_innerTube (t : ℝ) : roundPoint t ∈ innerTube := by
  show (2 * (√(axisSq (roundPoint t)) - 3)) ^ 2 + (3 * ((roundPoint t).2 - 1 / 2)) ^ 2 < 1 / 4
  rw [axisSq_roundPoint, show
      √(9 : ℝ) = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq]; norm_num]
  norm_num [roundPoint]

lemma roundPoint_injective {s t : ℝ} (h : roundPoint s = roundPoint t) : ∃ k : ℤ, t = s + k := by
  simp only [roundPoint, Prod.mk.injEq] at h
  exact exists_int_of_cos_sin (by linarith [h.1.1]) (by linarith [h.1.2])

lemma roundFrame_independent {A B : ℝ → ℝ} {t : ℝ} (h : A t ≠ 0 ∨ B t ≠ 0) :
    LinearIndependent ℝ ![deriv roundPoint t, roundFrame A B t] := by
  rw [(hasDerivAt_roundPoint t).deriv]
  refine independent_of_radial (p := (roundPoint t).1) (k := A t / 3) ?_ ?_ fun h0 => ?_
  · have e := sin_sq_add_cos_sq (2 * π * t)
    simp only [roundPoint]
    nlinarith [pi_pos]
  · simp [roundFrame, roundPoint]
    constructor <;> ring
  · simp only [roundFrame, Prod.mk_eq_zero, mul_eq_zero] at h0
    obtain ⟨⟨h1, h2⟩, h3⟩ := h0
    rcases h with h | h
    · have := sin_sq_add_cos_sq (2 * π * t)
      rw [h1.resolve_left h, h2.resolve_left h] at this
      norm_num at this
    · exact h h3

lemma isDiscSpaceLink_round {A B : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (pA : Periodic A 1) (pB : Periodic B 1) (hne : ∀ t, A t ≠ 0 ∨ B t ≠ 0) :
    IsDiscSpaceLink (n := 1) (fun _ => roundPoint) fun _ => roundFrame A B := by
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ t => innerTube_subset (roundPoint_mem_innerTube t),
    fun _ t => ?_, fun _ t => ?_, fun i j s t h => ⟨Subsingleton.elim i j, roundPoint_injective h⟩,
    fun _ t => roundFrame_independent (hne t)⟩
  · unfold roundPoint; fun_prop
  · unfold roundFrame; fun_prop
  · simp only [roundPoint, sin_two_pi_mul_add_one, cos_two_pi_mul_add_one]
  · simp only [roundFrame, sin_two_pi_mul_add_one, cos_two_pi_mul_add_one, pA t, pB t]

/-! ### The squeezed disc -/

/-- The round circle moved so that the right puncture tends to its centre. -/
def movedRound (a t : ℝ) : (ℝ × ℝ) × ℝ := roundPoint t - ((2 * (1 - a), 0), 0)

lemma movedRound_mem {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (t : ℝ) : movedRound a t ∈ offAxis := by
  show 0 < axisSq (movedRound a t)
  have e := sin_sq_add_cos_sq (2 * π * t)
  simp only [axisSq, movedRound, roundPoint, Prod.fst_sub, Prod.snd_sub, sub_zero]
  nlinarith [ha.1, ha.2, cos_le_one (2 * π * t), neg_one_le_cos (2 * π * t)]

lemma deriv_movedRound (a t : ℝ) : deriv (movedRound a) t = deriv roundPoint t :=
  deriv_sub_const _

lemma fderiv_tubeMap_round (A B : ℝ → ℝ) (t : ℝ) :
    tubeMap (roundPoint t) = roundPoint t ∧
      fderiv ℝ tubeMap (roundPoint t) (roundFrame A B t) =
        roundFrame (fun s => A s / 24) (fun s => B s / 10) t := by
  have h : roundPoint t ∈ offAxis := by show 0 < axisSq _; rw [axisSq_roundPoint]; norm_num
  obtain ⟨D, hD, hDf, -⟩ := hasFDerivAt_tubeMap h
  have h9 : √(9 : ℝ) = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq]; norm_num
  have hk : tubeFactor 9 = 1 := by simp [tubeFactor, tubeRadius, h9]
  refine ⟨?_, ?_⟩
  · simp [tubeMap, squeezeSpace, axisSq_roundPoint, hk]
    simp [roundPoint]
  · rw [hD.fderiv, hDf, axisSq_roundPoint, hk, h9, show tubeRadius 9 = 3 by simp [tubeRadius]]
    simp only [roundPoint, roundFrame, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
    have e := sin_sq_add_cos_sq (2 * π * t)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · linear_combination (-(23 / 24) * A t * cos (2 * π * t)) * e
    · linear_combination (-(23 / 24) * A t * sin (2 * π * t)) * e
    · ring

/-- The squeezed circle while the disc moves. -/
lemma isDiscSpaceLink_squeezed {A B : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (pA : Periodic A 1) (pB : Periodic B 1) (hne : ∀ t, A t ≠ 0 ∨ B t ≠ 0) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) : IsDiscSpaceLink (n := 1) (fun _ t => tubeMap (movedRound a t))
      fun _ t => fderiv ℝ tubeMap (movedRound a t) (roundFrame A B t) := by
  have hround := isDiscSpaceLink_round hA hB pA pB hne
  have hV : ContDiff ℝ ∞ (movedRound a) := by unfold movedRound roundPoint; fun_prop
  exact isDiscSpaceLink_pushforward (V := fun _ : Fin 1 => movedRound a)
    (F := fun _ : Fin 1 => roundFrame A B) (Q := {p | p ∈ offAxis ∧ p.2 ∈ Ioo (0 : ℝ) 1})
    (isOpen_offAxis.inter (isOpen_Ioo.preimage continuous_snd))
    (contDiffOn_tubeMap.mono fun p hp => hp.1) (injOn_tubeMap.mono fun p hp => hp.1)
    (fun p hp => injective_fderiv_tubeMap hp.1)
    (fun p hp => innerTube_subset (tubeMap_mem hp.1 hp.2))
    (fun _ => hV) hround.smooth_framing
    (fun _ t => ⟨movedRound_mem ha t, by norm_num [movedRound, roundPoint]⟩)
    (fun i t => congrArg (· - ((2 * (1 - a), 0), 0)) (hround.periodic i t))
    hround.periodic_framing
    (fun i j s t h => hround.injective i j s t (sub_left_inj.1 h))
    fun i t => (deriv_movedRound a t).symm ▸ hround.independent i t

lemma movedRound_zero (t : ℝ) : movedRound 0 t = roundPoint t - ((2, 0), 0) := by
  simp [movedRound]

lemma movedRound_one (t : ℝ) : movedRound 1 t = roundPoint t := by
  simp [movedRound, Prod.mk_zero_zero]

lemma isDiscSpaceLink_squeezed_start {A B : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (pA : Periodic A 1) (pB : Periodic B 1) (hne : ∀ t, A t ≠ 0 ∨ B t ≠ 0) :
    IsDiscSpaceLink (n := 1) (fun _ t => discTubeMap (roundPoint t))
      fun _ t => fderiv ℝ discTubeMap (roundPoint t) (roundFrame A B t) := by
  have h := isDiscSpaceLink_squeezed hA hB pA pB hne (a := 0) (by simp)
  simp only [movedRound_zero, ← fderiv_discTubeMap] at h
  exact h

lemma disjoint_image_of_mem_innerTube {n : ℕ} {X F : Fin n → ℝ → (ℝ × ℝ) × ℝ}
    (h : IsDiscSpaceLink X F) (hX : ∀ i t, X i t ∈ innerTube)
    {C : FramedLink discModel (twicePuncturedDisc × openUnitInterval)}
    (hC : Disjoint C.image innerPart) : Disjoint h.link.image C.image := by
  rw [IsDiscSpaceLink.image_link]
  refine hC.symm.mono_left (iUnion_subset fun i => range_subset_iff.2 fun t => ?_)
  exact mem_image_of_mem _ (hX i t)

lemma isIsotopic_squeezed {A B : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (pA : Periodic A 1) (pB : Periodic B 1) (hne : ∀ t, A t ≠ 0 ∨ B t ≠ 0)
    (h₀ : IsDiscSpaceLink (n := 1) (fun _ t => discTubeMap (roundPoint t))
      fun _ t => fderiv ℝ discTubeMap (roundPoint t) (roundFrame A B t))
    (h₁ : IsDiscSpaceLink (n := 1) (fun _ => roundPoint)
      fun _ => roundFrame (fun s => A s / 24) fun s => B s / 10)
    (C : FramedLink discModel (twicePuncturedDisc × openUnitInterval))
    (hC : Disjoint C.image innerPart) (hd : Disjoint h₀.link.image C.image)
    (hd₁ : Disjoint h₁.link.image C.image) :
    (h₀.link.union C hd).IsIsotopic (h₁.link.union C hd₁) := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
    (smoothTransition.contDiff : ContDiff ℝ ∞ _).comp contDiff_fst
  have hV : ContDiff ℝ ∞ fun p : ℝ × ℝ => movedRound (smoothTransition p.1) p.2 := by
    unfold movedRound roundPoint; fun_prop
  have hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => roundFrame A B p.2 :=
    ((isDiscSpaceLink_round hA hB pA pB hne).smooth_framing 0).comp contDiff_snd
  have hWG := contDiff_pushforward isOpen_offAxis contDiffOn_tubeMap hV hF
    fun p => movedRound_mem (smoothTransition_mem p.1) p.2
  refine h₀.isIsotopic_union h₁ (fun _ p => tubeMap (movedRound (smoothTransition p.1) p.2))
    (fun _ p => fderiv ℝ tubeMap (movedRound (smoothTransition p.1) p.2) (roundFrame A B p.2))
    (fun _ => hWG.1) (fun _ => hWG.2)
    (fun u _ => ?_)
    (fun _ t => ?_) (fun _ t => ?_) C hC
    (fun u _ _ t => mem_image_of_mem _ (tubeMap_mem (movedRound_mem (smoothTransition_mem u) t)
      (by norm_num [movedRound, roundPoint]))) hd hd₁
  · simp only []
    exact isDiscSpaceLink_squeezed hA hB pA pB hne (smoothTransition_mem u)
  · show tubeMap (movedRound (smoothTransition 0) t) = _ ∧ _
    rw [smoothTransition.zero, movedRound_zero]
    exact ⟨rfl, by rw [fderiv_discTubeMap]⟩
  · show tubeMap (movedRound (smoothTransition 1) t) = _ ∧
      fderiv ℝ tubeMap (movedRound (smoothTransition 1) t) _ = _
    rw [smoothTransition.one, movedRound_one]
    exact fderiv_tubeMap_round A B t

lemma isIsotopic_round_scale {A B : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (pA : Periodic A 1) (pB : Periodic B 1) (hne : ∀ t, A t ≠ 0 ∨ B t ≠ 0)
    (h₁ : IsDiscSpaceLink (n := 1) (fun _ => roundPoint)
      fun _ => roundFrame (fun s => A s / 24) fun s => B s / 10)
    (h₂ : IsDiscSpaceLink (n := 1) (fun _ => roundPoint) fun _ => roundFrame A B)
    (C : FramedLink discModel (twicePuncturedDisc × openUnitInterval))
    (hC : Disjoint C.image innerPart) (hd : Disjoint h₁.link.image C.image)
    (hd₂ : Disjoint h₂.link.image C.image) :
    (h₁.link.union C hd).IsIsotopic (h₂.link.union C hd₂) := by
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      roundFrame (fun s => ((1 - smoothTransition p.1) / 24 + smoothTransition p.1) * A s)
        (fun s => ((1 - smoothTransition p.1) / 10 + smoothTransition p.1) * B s) p.2 := by
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
      (smoothTransition.contDiff : ContDiff ℝ ∞ _).comp contDiff_fst
    have := hA.comp (contDiff_snd (E := ℝ) (F := ℝ))
    have := hB.comp (contDiff_snd (E := ℝ) (F := ℝ))
    unfold roundFrame
    fun_prop
  refine h₁.isIsotopic_union h₂ (fun _ p => roundPoint p.2)
    (fun _ p => roundFrame (fun s => ((1 - smoothTransition p.1) / 24 + smoothTransition p.1) * A s)
      (fun s => ((1 - smoothTransition p.1) / 10 + smoothTransition p.1) * B s) p.2)
    (fun i => (h₂.smooth i).comp contDiff_snd) (fun _ => hG) (fun u _ => ?_)
    (fun _ t => by simp [smoothTransition.zero, roundFrame]; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> first | ring1 | exact Or.inl (by ring1))
    (fun _ t => by simp [smoothTransition.one, roundFrame]) C hC
    (fun u _ _ t => mem_image_of_mem _ (roundPoint_mem_innerTube t)) hd hd₂
  have hm := smoothTransition_mem u
  simp only []
  exact isDiscSpaceLink_round (contDiff_const.mul hA) (contDiff_const.mul hB)
    (fun t => congrArg (_ * ·) (pA t)) (fun t => congrArg (_ * ·) (pB t))
    fun t => (hne t).imp (mul_ne_zero (by linarith [hm.1, hm.2]))
      (mul_ne_zero (by linarith [hm.1, hm.2]))

/-- The circles of radius `3`, squeezed into the tube, are those circles. -/
theorem isIsotopic_squeezed_round {A B : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (pA : Periodic A 1) (pB : Periodic B 1) (hne : ∀ t, A t ≠ 0 ∨ B t ≠ 0)
    (h₀ : IsDiscSpaceLink (n := 1) (fun _ t => discTubeMap (roundPoint t))
      fun _ t => fderiv ℝ discTubeMap (roundPoint t) (roundFrame A B t))
    (h₂ : IsDiscSpaceLink (n := 1) (fun _ => roundPoint) fun _ => roundFrame A B)
    (C : FramedLink discModel (twicePuncturedDisc × openUnitInterval))
    (hC : Disjoint C.image innerPart) (hd : Disjoint h₀.link.image C.image)
    (hd₂ : Disjoint h₂.link.image C.image) :
    (h₀.link.union C hd).IsIsotopic (h₂.link.union C hd₂) := by
  have h₁ := isDiscSpaceLink_round (A := fun s => A s / 24) (B := fun s => B s / 10)
    (hA.div_const _) (hB.div_const _) (fun t => congrArg (· / 24) (pA t))
    (fun t => congrArg (· / 10) (pB t)) fun t => by simpa using hne t
  have hd₁ := disjoint_image_of_mem_innerTube h₁ (fun _ t => roundPoint_mem_innerTube t) hC
  exact .trans _ _ _ (isIsotopic_squeezed hA hB pA pB hne h₀ h₁ C hC hd hd₁)
    (isIsotopic_round_scale hA hB pA pB hne h₁ h₂ C hC hd₁ hd₂)

end Canon.Skein.TwicePuncturedDisc

end
