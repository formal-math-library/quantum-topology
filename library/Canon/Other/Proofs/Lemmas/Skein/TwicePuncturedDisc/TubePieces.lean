import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.SpaceMap

/-!
# Pieces of the thickened disc inside a tube round a circle

Squeezing the plane radially maps the thickened disc, shifted so that one puncture is the centre,
into a tube round the circle of radius `3` at the middle height, and the thickened plane into a
small ball on that circle. Both maps preserve orientation.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Function

namespace Canon.Skein.TwicePuncturedDisc

/-- The squared distance of a point from the vertical axis. -/
def axisSq (p : (ℝ × ℝ) × ℝ) : ℝ := p.1.1 ^ 2 + p.1.2 ^ 2

/-- The inner half of the tube round the circle of radius `3` at the middle height. -/
def innerTube : Set ((ℝ × ℝ) × ℝ) :=
  {p | (2 * (√(axisSq p) - 3)) ^ 2 + (3 * (p.2 - 1 / 2)) ^ 2 < 1 / 4}

lemma innerTube_subset : innerTube ⊆ discRegion := fun p hp => by
  have hp : (2 * (√(axisSq p) - 3)) ^ 2 + (3 * (p.2 - 1 / 2)) ^ 2 < 1 / 4 := hp
  have h1 : |2 * (√(axisSq p) - 3)| < 1 / 2 :=
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (3 * (p.2 - 1 / 2))]) (by norm_num)
  have h2 : |3 * (p.2 - 1 / 2)| < 1 / 2 :=
    abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (2 * (√(axisSq p) - 3))]) (by norm_num)
  rw [abs_lt] at h1 h2
  have hn : √(axisSq p) ^ 2 = axisSq p := sq_sqrt (by unfold axisSq; positivity)
  refine ⟨mem_twicePuncturedDisc.2 ⟨?_, ?_, ?_⟩, by constructor <;> linarith⟩
  · show axisSq p < 16
    rw [← hn]; nlinarith
  all_goals
    intro h
    have : axisSq p = 4 := by simp [axisSq, h]; norm_num
    rw [this, show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)] at h1
    linarith

/-- Radial squeezing by the factor `k` of the squared distance from the axis. -/
def squeezeSpace (k : ℝ → ℝ) (p : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ := (k (axisSq p) • p.1, p.2)

/-- The differential of a radial squeezing and its Jacobian. -/
lemma hasFDerivAt_squeezeSpace {k : ℝ → ℝ} {k' : ℝ} {p : (ℝ × ℝ) × ℝ}
    (hk : HasDerivAt k k' (axisSq p)) :
    ∃ D : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ, HasFDerivAt (squeezeSpace k) D p ∧
      (∀ f, D f = (k (axisSq p) • f.1 + (2 * k' * (p.1.1 * f.1.1 + p.1.2 * f.1.2)) • p.1, f.2)) ∧
      triple (D ((1, 0), 0)) (D ((0, 1), 0)) (D ((0, 0), 1)) =
        k (axisSq p) * (k (axisSq p) + 2 * k' * axisSq p) := by
  have hf : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => q.1)
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) p := hasFDerivAt_fst
  have hn : HasFDerivAt axisSq _ p := (hf.fst.pow 2).add (hf.snd.pow 2)
  have h : HasFDerivAt (squeezeSpace k) _ p :=
    ((hk.comp_hasFDerivAt p hn).smul hf).prodMk hasFDerivAt_snd
  refine ⟨_, h, fun f => ?_, ?_⟩
  · simp [smul_smul, Prod.ext_iff]
    constructor <;> first | ring1 | exact Or.inl (by ring1)
  · simp [triple, axisSq]
    ring

lemma injOn_squeezeSpace {k : ℝ → ℝ} {S : Set ((ℝ × ℝ) × ℝ)}
    (hk : ∀ p ∈ S, k (axisSq p) ≠ 0)
    (hmono : ∀ p ∈ S, ∀ q ∈ S, k (axisSq p) ^ 2 * axisSq p = k (axisSq q) ^ 2 * axisSq q →
      axisSq p = axisSq q) : InjOn (squeezeSpace k) S := fun p hp q hq h => by
  have h1 : k (axisSq p) • p.1 = k (axisSq q) • q.1 := congrArg Prod.fst h
  have e : axisSq p = axisSq q := hmono p hp q hq <| by
    have := congrArg (fun v : ℝ × ℝ => v.1 ^ 2 + v.2 ^ 2) h1
    simp only [axisSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this ⊢
    linear_combination this
  rw [← e] at h1
  exact Prod.ext (smul_right_injective _ (hk p hp) h1) (congrArg (fun x : (ℝ × ℝ) × ℝ => x.2) h :)

/-! ### The piece round the circle -/

/-- The squared distance `n` from the axis is sent to this distance from it. -/
def tubeRadius (n : ℝ) : ℝ := 3 + (n - 9) / (8 * (n + 9))

/-- The factor of the squeezing into the tube. -/
def tubeFactor (n : ℝ) : ℝ := tubeRadius n / √n

lemma tubeRadius_mem {n : ℝ} (hn : 0 ≤ n) : tubeRadius n ∈ Icc (23 / 8 : ℝ) (25 / 8) := by
  unfold tubeRadius
  constructor
  · have : -(1 / 8) ≤ (n - 9) / (8 * (n + 9)) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  · have : (n - 9) / (8 * (n + 9)) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith

lemma hasDerivAt_tubeFactor {n : ℝ} (hn : 0 < n) :
    HasDerivAt tubeFactor (9 / (4 * (n + 9) ^ 2 * √n) - tubeRadius n / (2 * n * √n)) n := by
  have hs : √n ≠ 0 := (sqrt_pos.2 hn).ne'
  have hR : HasDerivAt tubeRadius _ n :=
    ((((hasDerivAt_id n).sub_const 9).div (((hasDerivAt_id n).add_const 9).const_mul 8)
      (by simp only [id]; positivity)).const_add 3)
  have hq := sq_sqrt hn.le
  refine (hR.div (hasDerivAt_sqrt hn.ne') hs).congr_deriv ?_
  simp only [id, tubeRadius]
  field_simp
  ring_nf
  rw [hq]
  ring

lemma tubeFactor_pos {n : ℝ} (hn : 0 < n) : 0 < tubeFactor n :=
  div_pos (lt_of_lt_of_le (by norm_num) (tubeRadius_mem hn.le).1) (sqrt_pos.2 hn)

/-- The part of space off the vertical axis. -/
def offAxis : Set ((ℝ × ℝ) × ℝ) := {p | 0 < axisSq p}

lemma isOpen_offAxis : IsOpen offAxis := isOpen_lt continuous_const (by unfold axisSq; fun_prop)

/-- Space off the axis squeezed into the tube. -/
def tubeMap (p : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  ((squeezeSpace tubeFactor p).1, 1 / 2 + 1 / 10 * (p.2 - 1 / 2))

lemma contDiffOn_tubeMap : ContDiffOn ℝ ∞ tubeMap offAxis := by
  intro p hp
  have hp : 0 < axisSq p := hp
  have hn : ContDiffAt ℝ ∞ axisSq p := by unfold axisSq; fun_prop
  have hd : 8 * (axisSq p + 9) ≠ 0 := by positivity
  have hR : ContDiffAt ℝ ∞ (fun q => tubeRadius (axisSq q)) p :=
    contDiffAt_const.add ((hn.sub contDiffAt_const).div
      (contDiffAt_const.mul (hn.add contDiffAt_const)) hd)
  have hk : ContDiffAt ℝ ∞ (fun q => tubeFactor (axisSq q)) p :=
    hR.div (hn.sqrt hp.ne') (sqrt_pos.2 hp).ne'
  exact ((hk.smul contDiffAt_fst).prodMk (by fun_prop)).contDiffWithinAt

lemma injOn_tubeMap : InjOn tubeMap offAxis := fun p hp q hq h => by
  have hz : p.2 = q.2 := by
    have := congrArg Prod.snd h
    simp only [tubeMap] at this
    linarith
  refine injOn_squeezeSpace (fun r hr => (tubeFactor_pos hr).ne') (fun r hr r' hr' e => ?_) hp hq
    (Prod.ext (congrArg (fun x : (ℝ × ℝ) × ℝ => x.1) h :) hz)
  have key : ∀ n, 0 < n → tubeFactor n ^ 2 * n = tubeRadius n ^ 2 := fun n hn => by
    rw [tubeFactor, div_pow, sq_sqrt hn.le, div_mul_cancel₀ _ hn.ne']
  rw [key _ hr, key _ hr'] at e
  have m1 := (tubeRadius_mem (le_of_lt hr)).1
  have m2 := (tubeRadius_mem (le_of_lt hr')).1
  have e' : tubeRadius (axisSq r) = tubeRadius (axisSq r') :=
    (sq_eq_sq₀ (by linarith) (by linarith)).1 e
  simp only [tubeRadius, add_right_inj] at e'
  have h1 : 0 < axisSq r := hr
  have h2 : 0 < axisSq r' := hr'
  rw [div_eq_div_iff (by positivity) (by positivity)] at e'
  linarith

lemma tubeMap_mem {p : (ℝ × ℝ) × ℝ} (hp : p ∈ offAxis) (hz : p.2 ∈ Ioo (0 : ℝ) 1) :
    tubeMap p ∈ innerTube := by
  have hp : 0 < axisSq p := hp
  have hR := tubeRadius_mem hp.le
  have he : √(axisSq (tubeMap p)) = tubeRadius (axisSq p) := by
    rw [show axisSq (tubeMap p) = tubeRadius (axisSq p) ^ 2 by
      have hs : √(axisSq p) ≠ 0 := (sqrt_pos.2 hp).ne'
      simp only [tubeMap, squeezeSpace, tubeFactor]
      show (tubeRadius (axisSq p) / √(axisSq p) * p.1.1) ^ 2 +
        (tubeRadius (axisSq p) / √(axisSq p) * p.1.2) ^ 2 = _
      field_simp
      rw [sq_sqrt hp.le, axisSq], sqrt_sq (by linarith [hR.1])]
  show (2 * (√(axisSq (tubeMap p)) - 3)) ^ 2 + (3 * ((tubeMap p).2 - 1 / 2)) ^ 2 < 1 / 4
  rw [he]
  simp only [tubeMap]
  nlinarith [hR.1, hR.2, hz.1, hz.2]

lemma hasFDerivAt_tubeMap {p : (ℝ × ℝ) × ℝ} (hp : p ∈ offAxis) :
    ∃ D : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ, HasFDerivAt tubeMap D p ∧
      (∀ f, D f = (tubeFactor (axisSq p) • f.1 +
        (2 * (9 / (4 * (axisSq p + 9) ^ 2 * √(axisSq p)) -
            tubeRadius (axisSq p) / (2 * axisSq p * √(axisSq p))) *
          (p.1.1 * f.1.1 + p.1.2 * f.1.2)) • p.1, 1 / 10 * f.2)) ∧
      0 < triple (D ((1, 0), 0)) (D ((0, 1), 0)) (D ((0, 0), 1)) := by
  have hp : 0 < axisSq p := hp
  obtain ⟨D, hD, hDf, hT⟩ := hasFDerivAt_squeezeSpace (hasDerivAt_tubeFactor hp)
  have hf : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => q.2)
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) p := hasFDerivAt_snd
  have h : HasFDerivAt tubeMap _ p :=
    hD.fst.prodMk (((hf.sub_const (1 / 2)).const_mul (1 / 10)).const_add (1 / 2))
  refine ⟨_, h, fun f => by simp [hDf], ?_⟩
  have hpos : 0 < tubeFactor (axisSq p) + 2 * (9 / (4 * (axisSq p + 9) ^ 2 * √(axisSq p)) -
      tubeRadius (axisSq p) / (2 * axisSq p * √(axisSq p))) * axisSq p := by
    have hs : 0 < √(axisSq p) := sqrt_pos.2 hp
    calc (0 : ℝ) < 9 * axisSq p / (2 * (axisSq p + 9) ^ 2 * √(axisSq p)) := by positivity
      _ = _ := by rw [tubeFactor]; field_simp; ring
  have := mul_pos (mul_pos (tubeFactor_pos hp) hpos) (show (0 : ℝ) < 1 / 10 by norm_num)
  rw [← hT] at this
  refine this.trans_eq ?_
  simp [hDf, triple]
  ring

lemma injective_fderiv_tubeMap {p : (ℝ × ℝ) × ℝ} (hp : p ∈ offAxis) :
    Injective (fderiv ℝ tubeMap p) := by
  obtain ⟨D, hD, -, hT⟩ := hasFDerivAt_tubeMap hp
  rw [hD.fderiv]
  exact injective_of_triple_pos hT

/-- The disc, shifted so that its right puncture is on the axis, squeezed into the tube. -/
def discTubeMap (p : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ := tubeMap (p - ((2, 0), 0))

lemma sub_mem_offAxis {p : (ℝ × ℝ) × ℝ} (hp : p ∈ discRegion) : p - ((2, 0), 0) ∈ offAxis := by
  show 0 < axisSq (p - ((2, 0), 0))
  have h := (mem_twicePuncturedDisc.1 hp.1).2.1
  by_contra hh
  simp only [axisSq, Prod.fst_sub, Prod.snd_sub, sub_zero] at hh
  have h1 : p.1.1 - 2 = 0 := by nlinarith
  have h2 : p.1.2 = 0 := by nlinarith
  exact h (Prod.ext (by simp; linarith) (by simpa using h2))

lemma discTubeMap_mem {p : (ℝ × ℝ) × ℝ} (hp : p ∈ discRegion) : discTubeMap p ∈ innerTube :=
  tubeMap_mem (sub_mem_offAxis hp) (by simpa using hp.2)

lemma contDiffOn_discTubeMap : ContDiffOn ℝ ∞ discTubeMap discRegion :=
  contDiffOn_tubeMap.comp (contDiff_id.sub contDiff_const).contDiffOn fun _ hp => sub_mem_offAxis hp

lemma injOn_discTubeMap : InjOn discTubeMap discRegion := fun p hp q hq h => by
  simpa using injOn_tubeMap (sub_mem_offAxis hp) (sub_mem_offAxis hq) h

lemma fderiv_discTubeMap (p : (ℝ × ℝ) × ℝ) :
    fderiv ℝ discTubeMap p = fderiv ℝ tubeMap (p - ((2, 0), 0)) :=
  fderiv_comp_sub (f := tubeMap) _

/-! ### The piece in a small ball -/

/-- The factor of the squeezing of the plane into the unit disc. -/
def ballFactor (n : ℝ) : ℝ := (√(1 + n))⁻¹

/-- The thickened plane squeezed into a small ball on the circle, its unit circle upright. -/
def ballMapSpace (p : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  ((3 + 1 / 20 * (squeezeSpace ballFactor p).1.1, -(1 / 20 * (p.2 - 1 / 2))),
    1 / 2 + 1 / 20 * (squeezeSpace ballFactor p).1.2)

lemma axisSq_nonneg (p : (ℝ × ℝ) × ℝ) : 0 ≤ axisSq p := by unfold axisSq; positivity

lemma contDiff_ballMapSpace : ContDiff ℝ ∞ ballMapSpace := by
  have hn : ContDiff ℝ ∞ axisSq := by unfold axisSq; fun_prop
  have hk : ContDiff ℝ ∞ fun q => ballFactor (axisSq q) :=
    ((contDiff_const.add hn).sqrt fun q => by linarith [axisSq_nonneg q]).inv fun q =>
      (sqrt_pos.2 (by linarith [axisSq_nonneg q])).ne'
  have hs : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => ballFactor (axisSq q) • q.1 :=
    hk.smul contDiff_fst
  exact ((contDiff_const.add (contDiff_const.mul hs.fst)).prodMk
    (contDiff_const.mul (contDiff_snd.sub contDiff_const)).neg).prodMk
      (contDiff_const.add (contDiff_const.mul hs.snd))

lemma ballMapSpace_injective : Injective ballMapSpace := fun p q h => by
  simp only [ballMapSpace, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hk : ∀ r : (ℝ × ℝ) × ℝ, ballFactor (axisSq r) ≠ 0 := fun r =>
    inv_ne_zero (sqrt_pos.2 (by linarith [axisSq_nonneg r])).ne'
  refine injOn_squeezeSpace (S := univ) (fun r _ => hk r) (fun r _ r' _ e => ?_) (mem_univ p)
    (mem_univ q) (Prod.ext (Prod.ext (by linarith) (by linarith))
      (show p.2 = q.2 by linarith))
  have hpos : ∀ s : (ℝ × ℝ) × ℝ, 0 < 1 + axisSq s := fun s => by linarith [axisSq_nonneg s]
  simp only [ballFactor, inv_pow, sq_sqrt (hpos _).le, inv_mul_eq_div] at e
  rw [div_eq_div_iff (hpos r).ne' (hpos r').ne'] at e
  linarith

lemma ballMapSpace_mem (p : (ℝ × ℝ) × ℝ) (hz : p.2 ∈ Ioo (0 : ℝ) 1) :
    ballMapSpace p ∈ innerTube := by
  have hn := axisSq_nonneg p
  have hk : (squeezeSpace ballFactor p).1.1 ^ 2 + (squeezeSpace ballFactor p).1.2 ^ 2 ≤ 1 := by
    have e : (squeezeSpace ballFactor p).1.1 ^ 2 + (squeezeSpace ballFactor p).1.2 ^ 2 =
        axisSq p / (1 + axisSq p) := by
      simp only [squeezeSpace, ballFactor, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow,
        inv_pow, sq_sqrt (show 0 ≤ 1 + axisSq p by linarith)]
      rw [axisSq]; ring
    rw [e, div_le_one (by linarith)]
    linarith
  set u := (squeezeSpace ballFactor p).1.1 with hu
  set v := (squeezeSpace ballFactor p).1.2 with hv
  have hb : -1 ≤ u ∧ u ≤ 1 := by constructor <;> nlinarith
  have hb' : -1 ≤ v ∧ v ≤ 1 := by constructor <;> nlinarith
  show (2 * (√(axisSq (ballMapSpace p)) - 3)) ^ 2 + (3 * ((ballMapSpace p).2 - 1 / 2)) ^ 2 < 1 / 4
  have hlo : 59 / 20 ≤ √(axisSq (ballMapSpace p)) := by
    rw [le_sqrt (by norm_num) (axisSq_nonneg _)]
    simp only [axisSq, ballMapSpace, ← hu]
    nlinarith
  have hhi : √(axisSq (ballMapSpace p)) ≤ 63 / 20 := by
    rw [sqrt_le_left (by norm_num)]
    simp only [axisSq, ballMapSpace, ← hu]
    nlinarith [hz.1, hz.2]
  rw [show (ballMapSpace p).2 = 1 / 2 + 1 / 20 * v from rfl]
  nlinarith

lemma fderiv_ballMapSpace_pos (p : (ℝ × ℝ) × ℝ) :
    0 < triple (fderiv ℝ ballMapSpace p ((1, 0), 0)) (fderiv ℝ ballMapSpace p ((0, 1), 0))
      (fderiv ℝ ballMapSpace p ((0, 0), 1)) := by
  have hn : 0 < 1 + axisSq p := by linarith [axisSq_nonneg p]
  have hk : HasDerivAt ballFactor _ (axisSq p) :=
    (((hasDerivAt_id (axisSq p)).const_add 1).sqrt hn.ne').inv (sqrt_pos.2 hn).ne'
  obtain ⟨D, hD, hDf, hT⟩ := hasFDerivAt_squeezeSpace hk
  have hf : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => q.2)
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) p := hasFDerivAt_snd
  have h : HasFDerivAt ballMapSpace _ p :=
    (((hD.fst.fst.const_mul (1 / 20)).const_add 3).prodMk
      ((hf.sub_const (1 / 2)).const_mul (1 / 20)).neg).prodMk
      ((hD.fst.snd.const_mul (1 / 20)).const_add (1 / 2))
  rw [h.fderiv]
  have hs : 0 < √(1 + axisSq p) := sqrt_pos.2 hn
  calc (0 : ℝ) < (1 / 20) ^ 3 * ((√(1 + axisSq p))⁻¹ * ((√(1 + axisSq p))⁻¹ / (1 + axisSq p))) :=
      by positivity
    _ = (1 / 20) ^ 3 * triple (D ((1, 0), 0)) (D ((0, 1), 0)) (D ((0, 0), 1)) := by
      rw [hT, ballFactor]
      simp only [id]
      field_simp
      rw [sq_sqrt hn.le]
      ring
    _ = _ := by simp [hDf, triple]; ring

end Canon.Skein.TwicePuncturedDisc

end
